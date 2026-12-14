import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Bit-parallel propagation and its soundness proof are adapted from
   proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2.lean on main,
   including the checker originally contributed by Michael Siebert. Apache-2.0.
   The following branch certificates are generated for the present initial colours. -/

namespace OMA.Endpoint109H3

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
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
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
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk


set_option maxHeartbeats 75000000 in
private theorem closed75 : ClosedState 218 (0x2000000000000000000000800003000000008000000000000000000, 0xa000000000000000000000800000000000000000) :=
(br 135
(br 155
(br 123
(br 97
(k 5 7 0x12d39929b1bec18a23a2dc61a37b4185458a415a2948fd6753)
(br 89
(k 5 8 0x474a98b1e8da22a61b76a9e4bdf6cd2c611d62a16a61533293ca9876ca463b18ff46eb)
(k 5 7 0x73126314e65f070a1d8266a0ca59363074b5044dad63a1f6730e6ad05741ad59acb)))
(br 73
(br 97
(k 6 9 0x1db2b12db5becb5aa68b2a70317354d66eb1415ad030304766f59d4df21c4b37684bcce37acdd763)
(br 79
(k 6 8 0x14f0ef3cd8c1f6827d9db271e658cc1d3c398a99d69f738e94d07356d664ea50ef3b6c62f81dd8ce631460e96c13075111d5a8bf76d8e4ee1)
(br 89
(k 4 5 0x21c49e96b1a44356825e9194bd8aeb)
(k 6 10 0xe3314c1ad645893a26ad4881bd0a1831d3f6aa4358aad709a70859495c315f32f52b2c37e3a0ae43be4ed899531e45ab05c2bf))))
(br 113
(br 121
(k 5 7 0x16b113b5a2c8e89bb59cc0b56588d364751623a5ab2c37b1ce763)
(k 6 8 0x136638cd3855a5356219a93d4d67110b3749410c1a9d3dfa0dec71aa8ab0df72909b1966f27eb609b30c877b0e177d8c7ea2ea71d))
(br 43
(br 193
(k 6 8 0x18a384bef901658abf3ed86630cd30e561e68188d96730864ace6334fbb187099b1129e6fc769683)
(k 5 7 0xbd4a5076316b7db0c5f97a32e521db4997c4c5ad3638488b3596f3))
(k 6 10 0xad0e179b2c162eba9afce621cb7418e95c52b2228ea56734bc28276a6f1e5ec1db5970a3b8f39d4c3363a15b5570bcc875b)))))
(br 151
(br 148
(br 164
(br 93
(k 3 5 0xe31357c89d6d6b)
(k 6 9 0x4d8f761c34bdc9c7e8aad6d530ad428b537dae3b511e689cb44761a1ccb2decb2b064e3f4b59231da896b56c16b6f76c4e5aa124f3d))
(br 160
(k 5 7 0x59c61a2644ebf2b2da1f76da8921aadac4ad2a3dc908e137bcd97632275b)
(br 166
(k 5 8 0xa9bdc49c45e0542466a22fdc2ed26286c2493986fb)
(k 6 9 0x5b45d61b531f649c5ddb5db550edb184ad66ed59c76d8eb244cf3ad83dd66c3212302ed426da0b3c0bb5094ad8ea73d))))
(br 134
(br 166
(k 5 8 0x98a6ce10255d3234d8adc8d53938b6e042c4b3b7ab679b1c2424cbb769eec3)
(br 164
(k 5 8 0xe10bf769f62b7231675384c9c98a122dea9acc748ff235e92370a6c0e6b3a99f6c3)
(k 6 8 0x12723a93d4c30e4e84a6218684e45314c82c5da955ecf44767224ebd1f6e1aa83ecf7b48d1acb2c2beb3b7db6634b)))
(br 106
(br 166
(k 5 8 0x11d0e9243311d31984d8c2cec6296fb4a884bcd9654eb7271762ecbe25566eb095769eec3)
(br 158
(k 5 8 0x59bb481d04c30b3769866318632d5b93a64669d661af432ec659eb6f3)
(k 5 8 0x8ed448aa3b3113355256a5ac6426b659d031872baf893a44eb30d7a3ade741)))
(br 99
(k 6 10 0x731f279b2c44e1254d2376a6c10979b2c70afce612a728e5a6c244755a385495fbb45e6aa798f3848fd89d04875b12744d7e3cd96931418997ebb)
(br 169
(br 78
(k 5 5 0x44dfb391495e909a6c74bc91d9c94d0c584a66a33d)
(br 166
(k 4 6 0x26c2688b396aa254f2bf21230d2630deeb3)
(k 6 7 0xb7d543062a8ece45d45ed96325945ec65fa10974af63b49089bb56616637c4c59c25320c13dd673916680d8d7b3d)))
(br 164
(k 3 4 0xb330c9e9d624d1713)
(k 6 8 0x27a4c53d72dec919f68e8a5db4cb406aa2134d4752dadc8491aaa58d5b9e8809cc446ab631975ba09632c6398af2356e9b67)))))))
(br 165
(br 99
(k 6 8 0x41aec65a4e4f411c256d6753e3b391554769e20c536826fc8ede22d7629432e827349c65d3d2731)
(br 134
(k 6 9 0x105af91da985c4ed48c9ca48831d91cf48ece493870adf6b8e8c132f512ec658baa9a5777dbe4731)
(br 106
(br 152
(k 6 8 0x7f4ad270aef31ce455e74127a3ae2b1129e2d683b687353d971d07f0ff6f1b8255faa6c24e64f64e4845dd9e9f23)
(k 6 7 0x29f0915f75cac59e3327121919213dec6445217594f2cea7c8e3a2cc499678314165bcc909daa0c8e4f3d))
(br 169
(k 6 8 0x26e3a93acc0e6b3b3bdc3ad275997e9311d0b559c25239e91d9cdbc2136f48d1d9e9273dc75a4e569d)
(k 5 8 0x2bf630cb498b33fe0c42596f39ec844755ba094f4767a1965723a7e9fe6323)))))
(br 149
(br 169
(br 73
(k 6 9 0x44c7bbac89838acdd61fab3315873d0c382859bae53490eb24e7596661e3ebe1d70144ece3aeff41)
(k 6 9 0xc590c9ed8c3ad675f01bc9f21a74404868159d9c418bf85eeb49ce75b094cf6c60b1adefe7384839acdd6f7))
(br 148
(br 175
(k 5 9 0xcb1d83b59a75a7509399fc638cb39a4c3c891c4d824f612bb)
(br 171
(k 5 7 0xbb0fe44cc319673499bc1ce929eb9c212cb2d6c34997657)
(k 5 8 0xeb2829ec4c0fe3ad2b4d62862cf5312d69ed26da436a3631099ea82282c5b1a724e43bcc6a367)))
(br 134
(k 5 6 0x24eaccf466a6323061be64e2bec39c8b1a6cc348e634d)
(br 106
(k 6 9 0xf90afbe586588eb10549b0cde2a35f29a30ced499ef63d3b173d306093619bc61b1c4cc26ce58cc3186c712673af9512ef1741)
(k 4 6 0x16b0eda0d9c2ed05a48eda0d7d8b)))))
(br 147
(br 158
(br 145
(k 6 9 0x1976f129a09da7f022b8d8676d7cafd6c66d8b64e5a2ed8260ea2252c19fd5bb182ccfe2bd8c4e9cc8684b60aeedf4f)
(k 6 8 0xe3252c1394213650f9b2d3c315f276d7e531321a3a441bb652718e314d94e0df6282cb196d51093ec83290a15a966e379d8c2de5210971ca6bf5b))
(br 160
(br 169
(br 183
(k 5 6 0x14f15559bbc617266162a1fb1d3b6aa0e5d19ccb3981d1d8e9b49)
(k 5 8 0xb31662cdde46477d5458f1e4a7274941a269315f41986086870437ed24b1bbd66e3))
(br 177
(k 6 9 0x24c3f92659d312cb55ccb54418cb1cc768ed819f63b3f8f349ca4aa8cb2b8a4b2de6196577ddbc455f62becb2cde6e3)
(br 181
(k 5 7 0xb7b2caac0d130d54a66235481a2729aad5c24d861054b4872989a074f)
(br 145
(k 6 8 0x196d514d98a92aaca47482ef06c9d9dfae3074cb565c185d8b3c1ca460c2bd9dfae3ab859dfae3b4821d2a779cc1c6874aaeedf4f)
(k 5 7 0xca71d7cab85db8c5947671d7ece0e9b3cb69f83)))))
(br 156
(br 96
(k 5 6 0x55474c1456e522aa91a9c342b6ad768add4e9f1d15552471d5e4624671a46b72d)
(br 150
(k 4 5 0x2aaa492938eaf230e3c1874b4468bb6475b)
(k 6 9 0x70d7c334c3c28c34990c62955949c61a27695538d0dc68f4949c61875386a14862a693149a98e9ad9cc86c0d3b51)))
(br 152
(br 166
(k 6 7 0x20632cfb79dac3f8354e709ab8949c7831d2779776fa7c8c306b7c8e9e1c6f384871bcc1c78f86ca5f763)
(k 5 9 0x8ad8c3956586c8c3f4778e3be8426fef93becb0d0f9a8951566deb2cb6474f))
(k 5 8 0x57c38e5232c3463ae32e32979d8d5b0edada1a19a52bb65217984ba5c723)))))
(br 145
(br 158
(br 167
(br 168
(k 5 6 0x1a7b1dbc8e87ea02e361e2c475aa484c11cdc783)
(br 177
(k 4 6 0xd5528bd8e821cca5ea759aef)
(br 180
(k 6 9 0x7eaec22dc77f0fd5ddbc5d8acd9c989323f5875f71967b7e4c4a4fdb786685f61bf5c78b080a759b5b)
(k 5 8 0xc53bca9d7c60dc65e838f32c1cc579afcb47c8653a58a2b68b778b7262fd1664dbbe5b6f))))
(br 175
(k 5 7 0xed03f72ae361d6410171e55866fcc4b796f4ea521717eb0dc713)
(k 6 9 0x6a9c676c751322630d1d1c7139c8b3b1838d87592c6a8c76ce17b3f50161d6477c741f57e30c5645c4edf53)))
(br 160
(br 167
(br 126
(k 5 9 0x2a57971a53712ae5d81cf075754406fcae4ef36971830e02732eedf6720353)
(k 5 7 0x136e923a8992d80b147193294d448986aaf63aef0c7aa9da38e3ae1))
(br 171
(k 6 7 0x4044b6628ee5ca9913476b63b5131ab1daad442ab2976a3ae11c622767ad8c0c251daa8d54a4aa99322783b3b8e62fd)
(k 6 8 0x1630efb7d54545167b8809df63b7d9cb4929b19132c6a8c24a88e9316d231ec71db381fb4d446ab0909b74837b16f2aac76df5b)))
(br 156
(k 6 9 0x37c345c71d2df13195aa8e329a656aafd98d7c3b579b383a60b1394822705809fac3345c75720a07eb8d870589868d6c76d263b53)
(br 152
(br 167
(br 113
(k 5 7 0x7eb945987ec25767f0acae2fd809de6908655c404df6f459513f576c1)
(k 6 8 0x731aa94a0c30d3630c83b189b30c834587e9de8326ce76f196599514a706167630ef599cede7f10d7e8468d5c1d45f2355d2bb))
(k 5 8 0x86d7c848b1c24fe0869fea226dfb090e37eb0eaf4d))
(k 5 6 0x15111da8d5c1c6a577aa34f29e8990d38e1238d875f)))))
(br 148
(k 6 8 0x184af9dc59eaa1ded65ac1dd7783a8ad3410f93a63a39c5baa2e982ce4628c577860ab4cd183050dec57c9094b5db3d)
(k 5 9 0x16f7cd4c0e36093b830708e95eead3a60d4e3b3923a1d31d63822d525ac15c72d))))))))
(br 137
(br 99
(br 151
(br 147
(k 5 7 0xad1864b2a6b397681a4c5697e5ad6f5398ca4a06454fd8c87d4265a6b)
(br 129
(k 4 5 0x29d151d270bf453d6b5396b45d26f5)
(br 189
(k 5 8 0x98a8a1ac22d8677159a7a9e72fd28b151864dd458b9615ad5b2ee9f2d)
(k 5 9 0x2e70b173a7ad695a9c3b94584919a9870986143394cbf52d25b09a48b5d449bd162f6f))))
(br 127
(k 6 9 0x6fd9539b8cb5162737125a8babd0c5047a90574c75299c83a69260e2f57306b286b22ed76f1d2b5dee5b4f)
(br 111
(br 122
(k 4 6 0x1050ae37ca420737378af83159126b7d466f17)
(k 6 9 0xbe359bc9192b9695c8ea0b17032eaf230d73737854eaea7a571d08318ee270c8cae27295d5d43141a8cde2efd))
(br 95
(k 5 6 0x2df432ae247575382eedf438495c54501729eb17)
(br 167
(br 55
(br 53
(k 6 8 0x5041eb419cc7434c137aca4a08abaf72d8e8ad3a4698b1aba4ef594dac9492782d4c1fae19c8a2dee6e34d831a76f5ee5b17)
(k 4 5 0xa724e45d1d81a4c24cee2f87eab5c68b))
(br 47
(k 6 9 0x9ba737b08d69dbcd633072a9e720471d30ede273838192c252b5a2f2dbd8bb0967d93adc4a48ea53178c860deb2945e5a49e4657)
(k 5 6 0xcb25a4a45dc8cfa5723a948e982a4618af53a65b17)))
(k 2 3 0x919bd17))))))
(br 127
(br 105
(br 167
(k 6 9 0x1175085ec2e6e5ee5efd01fa0f061eb7914135936c5556ae4def7210bbb994945f0618a7f252bbbd8c52ec15b498eaca949aedf2d)
(k 5 6 0xe14b6d76f29225b49b5decb98c3ab9833597b16b96d5e1737))
(k 6 9 0x8c8b11df832436596d3ca08a4d043be538313988dee5b570935082ba2c4328485a6dd20869b628a78a7c8726430639bdec568ce10a835ea2d4edf))
(br 113
(br 147
(k 6 9 0x13d9196517741968c364c325864340cdf5f0430fd1faee46968f93f4be334930ad35adc7c9fac337d3c64896d5d76ef)
(k 5 7 0x2bf6f0fd9188745e5a22f2d25a7ec8c96a2eefabd3c4a66e4769f03))
(br 78
(br 111
(br 150
(k 5 7 0x53c4587730e87672725466f17022f6babd17262aeafacdd72b)
(br 156
(k 5 9 0x80a0a7ea3b5325623b87a9d5c8b8e7a9a2c10573ca69e9b82c98659d4e477b23b03)
(k 6 9 0x95cf42a723a0a7a48e62fd07ecde621eb3794c0c7a92b9e93d47491cc5fa1ea8eca607512525f64656a024a63a424a9bae5745)))
(br 129
(br 95
(k 5 6 0x12f1afaba5f41094a82f549d7c2e6a8cbd4e3d52737)
(k 6 9 0x939fc08ecf64213538d33fd3caa8ad1fc931552cb376295361a9ea224cb2937a791da9a9e7216588943370a9b14bd53b9c53b4e8b2f))
(br 117
(br 95
(k 4 5 0xb309650d372ba0cab8fe63)
(k 6 9 0x3d50106e93599ac12d66a72861cf4349cb092dc3a4f2baf9fc1ada639c931fc0970b24e8a968fd672f08ed15a6324a1ca48ed165aef))
(br 105
(br 147
(k 5 8 0x3e9bc7285997f3d82be410e6b2dc264fa34accde14e6320d7ef51eaef)
(br 150
(k 5 8 0x57c7a8af2f0a1316b74f4dc3f81dd6c7fa797e22f4f77d5c315d2272a7d25ea04f43d3ddf6f)
(br 144
(k 5 8 0x7ae2e7b5f2734f4dc4f52baf90b4de9f8714e4a54528a3ba794f3f891bd57e3d5df57)
(k 6 10 0x14f26e0e597cc6de2f73729e22f5997dbe72123a7c74a7ce42735957e4642e5f7b0afded17919394765f6fa29174dd310fe5fc8cafcaeaefd))))
(br 33
(br 189
(k 5 8 0x15b1ca64a9c4154e7f28a9ca5a4a52d414df4f27a5164696cbc53bbc264fa43986bf)
(br 213
(k 4 7 0xe5165569ca6f2fc91bbc2732db3835c8ea72f)
(k 6 8 0x15f1665b8ec7795c2ccde979de1dccb1d877cb4af29087ab99656ca719a3eacc979de6bc58abc8caf45)))
(k 5 8 0x3242bacc344fe2b87f2fc7714e3fb798c1f2c96181f4de82a9cf62ccd6344c319272a9cc77b))))))
(br 64
(br 155
(br 111
(k 6 8 0x476e21177191a2e5ed03c195c60c3b653532b903af8b7d64b9d462e930432b95317a5714515e3b994587e95c7ed7ea2a7)
(br 95
(k 5 7 0x7c850c2c4d90aa77ab4c0c72f538ed49c0c11641d7d4e47616eb)
(br 151
(k 5 8 0x5f29c5991504fb9ce54f7b0be45cae2e65f0fd4f6f17b8592d49bac151c3d4d7b5cd4f03)
(k 5 7 0x1d6a718329e061fa93c2c1868525a9da6086b340cdf4f))))
(br 162
(br 111
(k 6 9 0x474819061d3438eca44594f8e91d53e032d161a186694ac32f442d861375353e1d1617ae960ce4918b3228be4b5d72b)
(br 147
(br 55
(k 4 5 0x29c3f94e630a13b8c3539ec10de6b3)
(br 151
(k 4 7 0x3beaa9c9e6b31122cc76f5292396cf0b)
(k 6 9 0x830874864685aec2cd0e3b539394bba78ed166bb166f319653b96be7f0ed5896e2157f438f93b41d9db552c2e5afafc6990eef)))
(br 129
(k 5 6 0x4a57f43029dcf3d90d3c212bd1795527280d05eb2f)
(br 117
(k 5 7 0x2de55d7e77d0c77cac2eda22fc5e4b5ea1fcbb24d664b6172f)
(br 105
(k 6 8 0x22e5fd5c729775f1df2b12d4a6f60fe859bc2ee47871d9291173fcb6df4f1665da162243d4bf672b8bb42cb595ef63d48e9cb6b0beb9d9edf2f)
(k 5 6 0x57c3be2e48ebe3b05d7797e57129af9654b69e484bf066599fe4621659cb65f6f))))))
(br 169
(br 129
(k 4 5 0x9b0b52c57e93127a785eb9e5ea7)
(k 6 8 0x45aaf41151c38e917a8eb06f639d17391de24e5ebdc9c2575f538a74592f30f2b4d92655d214e485927510a0dd62a7942566eb))
(br 161
(k 6 10 0x8b25e4bc87271f27992f778bf12d2bbbeae0c52f65ae920af910996abeefb7aec57e424242feaeaf91c5bd5f1f92dab97539b8bac57e7a4be3b03)
(br 158
(br 171
(k 5 7 0x485090799bdde24355b5955afc9caa8d3b2890d56d634e2f4f)
(k 5 7 0x12f75ade3d45398aef93d6c9592f968ed1eac917b7ad564f5f1177792d69862bbc69bd64f4f))
(br 156
(k 5 8 0x1eab5506ab2f32aa0d6c17196c8dbf57045b360a37e3a127c1bd47abbe5b4f)
(br 160
(br 29
(k 5 7 0x1df278aaf459a5655d27aabb449ee32d074cb69f1d)
(k 6 7 0xc94ac49e5f67247571be4b64f4f25640e5e55437a5eafd9e4f8b05a9bdda12ab31ea3d6c2a13165a4644b566d13157a1f))
(k 5 8 0x48493cbcab8b3cbd4f2af953094f4bcee5c5553ce4f2d))))))))
(br 50
(br 155
(br 111
(k 5 8 0xaf151eb2115a2fcc3808569bd178e85e95c9cc5f0e8b1dac1117459d72d)
(br 95
(k 5 7 0xb715585dec7e8fd7c8d11218edadead308b98ca2cbd4e22d27030835392754e16eb)
(k 6 9 0x14ee54b429c60d7b9ca4f0b698e511772c0cdf4f2722e749b793953c8e9cb45bd9535bd3903f69d14b5af72d758699cb451530c77353ce6072f)))
(br 105
(br 167
(k 5 8 0xf505d9edeb2d1ea3d4de45ddf571eb2705e9beae3d64e3b27a4f64e3bc56ba461bd65b6f)
(k 6 8 0x15723a11c7ac8e5b4907ad5d7e45d23778aac8ebe0bb6b42cf597d14174aeb7884dbeb63beae247554aebf3d))
(br 111
(k 6 9 0x13d25a84d16aa27b6f56c96d5e7323145506422831d9692d2a68b9cd3c4f4cd27a4b6ca831d2adaa88b15a73cb63a22e7343326425d72b)
(br 129
(k 4 5 0x7f2e28e8ed1eb43aaafc505eb2f)
(br 117
(k 6 11 0x244a0a2e50c90d0414e3fbd8ed238b1284bb45c39e497a2c95895afe8273c24778a4afcefa18adc5cbdd265f2d)
(br 147
(br 93
(k 5 7 0x2835f53c7ad0c4167a76b042d6823b6470925e768b57a96f59dd20eb834bddf2d)
(br 33
(k 5 7 0x12f0fc82b0509167a7a5e77cb4a28ed2f50b6090b96dec53e8a42d82848ef2cf2f1eaaad3e5bab)
(k 6 9 0xed4244e6ce57ee32d0538fe8a4f479bb5820b1a28eda4d547a9df393ce5a18c6b1397a9da79cb4577b)))
(k 5 8 0x1d32d0775f1ea3e58abf11729e5796bbc28723848284e2f50773fba43fbcc84917a7bbe5b6f)))))))
(br 111
(br 167
(k 4 4 0xc9117394b4599d222deb21)
(k 6 9 0x15525b512ab6b0307559ec8429d164e5d771b7d0cb795122c758ed81a4e6f53256504e74b686182c512d7ae0c3151549d4e6e25af53b64757))
(br 151
(k 6 8 0x76cb44b6ce5ec5db5b4c176d6212b3a9bac476a2a29539cc0c8a87a9f4a7aa85d699158c89cd9e5b27)
(br 119
(k 5 7 0x42460e5b4f0c1d3e5b572aed3096d0d2babbac25b4f5d9a61772d498b5b4ca0cb6af27)
(br 95
(k 4 6 0x1099eb1481bb440e6e5bd03a1bd4aba6eeb)
(k 6 8 0x2cc5568b2354c2ee5a84d0c91862b06e9968749577acb4fe59c9ebe45d9715ad53aabb4c192dbd9514b47f5dbd64f4f)))))))))))
(br 139
(br 167
(br 129
(br 63
(k 5 8 0xd348d8326269a467691d71de42c58e628d348d775118a6a9c73d)
(br 47
(k 5 7 0x294659cca311d6a8fd4758e6b07ad8e6e931162066e4c419d444dcf2699ad8ea723ae3)
(k 6 10 0x1aabb29c023b5d167a4dc354d6bb186a7a893c5189e886d534c8eb1cd649909475c61513c9ad4e6f)))
(br 165
(br 150
(br 142
(k 5 7 0x5641ea7f6a9ff510b31fc3fd06da07a9ccfeb3a4dbc5b68226f835ceb35b)
(br 127
(k 4 9 0x1511a641daca8841862e24a5519776334edf41)
(k 6 8 0xef16f7788cacddb6310d2ce720b38c9a2edb1b34a086ad44bbc68c4d85492d65f65f510d6df6b618a5de26df41b192f25e2b5635905f63d05caf5)))
(br 144
(k 5 7 0x3966ef50e9b7a5e5666f1d15f18b719ca5f452de5b579af869bfca539ee250c84acc7fb4ed73d)
(k 6 10 0x52c74292b6b4ede3fea24743a4c52fd666e1056aae2a0cf646525194e4a8ab71d97bf4059df5ab5112651d6e5f09)))
(br 171
(k 6 7 0x13da0c852d1417e882c86730b20a27afd4e477c8683430a75186b385a6534b7c24a2909a0bf43d576648f572cb4ff23)
(br 177
(br 93
(k 4 5 0x739dc7a9fcff11d90a5aef)
(k 6 9 0x424749c23a6126b1213fbec0e7a2a533990c2c0ff238488cd0d230f5568a572bee4208c98a572f8fe1ace337bee5ac7))
(br 183
(k 6 9 0x4b41c72d728cd30e72fb0e6394a6a8b214b4be2e6733fc8c9692d18739b988e8e12931d7ece6161cb4521aa2c2477cb646d30831eb411de46bb)
(k 4 7 0x11d272fb08e9c272ce4316da80c8616d3))))))
(br 151
(br 117
(br 89
(k 6 9 0x57d6b129a692a778ef1291c47e77cdd260d58cd34954dedf631791a76fa48e65853a4b52b177612d23bd25aa42c37a4e6f4b)
(k 6 9 0xbb056b4cbe9309328c344c51fb0cee0e631652a30c58a850ac65ac32fd6c619462dcada8cbe34dde3b1035d82336fc793749d8da66b))
(br 97
(k 5 7 0x4f31a9cc71d216349ba6564adf6d31635397703)
(br 177
(br 47
(k 5 9 0xc4ab3374345666ea50a39ba1acd286545599ba1af522a256a58eb4c79873d0e3a24c9ba9deb03)
(br 57
(k 5 6 0x24d0b3cc5097ec7141358bf1ad27032b61d8ee1ea931d35b5f87a9fd674b)
(br 37
(k 6 9 0xe73be861fcef79aec5d8e74dd4e286bb7983b0fe56cdea7518bb10937a9d674b23a849e6176a577b4c50d7703)
(k 5 7 0x1470d2deb517e86a7228435afc519430d84a440ba63358472d5dea52b6518a5d6cc634cd6e1))))
(br 57
(br 197
(k 5 9 0x5bd41adbcc7a87f59823b19498508bc179bc93adb2de74b07eafd2703)
(k 5 7 0x12b8e8f33edc2d32d70308adcc65bd5262e6b385885acc525667f1a67997edf4b))
(k 4 5 0x17ea726ef324c8e9c303)))))
(br 155
(br 111
(br 73
(k 5 7 0x14559d8d03059d8e3a09cdbec71d31d2c8e87a91abf2f9fe0c58ad8d8743)
(k 6 8 0x12db9ac7512c67fd2c24751399fe25b51b19aca292129a5068b39918a31d6b3a592335dbc54702a28a8a8b63d3890c8cc31aedf5b))
(br 127
(k 6 8 0x1633ec28b151a262d46c62a28ad8d4e29eb6eb1736991d518bfb583fad85f869c75637149973106318e1589633963b715ad4f4b)
(br 119
(k 6 7 0x16395c74ad92dac95bb19c22b7210d590cb5eb4b16351896dcd4b2df635991552c18b15b1a4da6eb)
(br 95
(k 5 7 0x96d8c385fa30dd2d315970887163499cdeb4b20258d4b163a89ac236c6a1a4c468c961a9deb03)
(k 5 5 0x5ec90a5b6328224deb030b3498b1accd63cc498c559d8d4eeb)))))
(br 149
(br 127
(k 6 9 0xa292dafbac8290d416720a15463b41849490a563a4c62aec5de3d5f96d8c5f8f328293b082fd265dd46c6544730c74314ef322222551a0a4ebf4b)
(br 111
(k 5 9 0x732cc9498e424949436aaccc73594352caf830bfb1ec628b6361d6c3f5870b)
(br 119
(k 5 6 0xadd1696732126a8f52b7094568b631264a43ac55a6eb)
(br 95
(k 5 7 0xb18fd399a2e918e52cc77686aba5222bf4b1db6339c24c3)
(k 5 7 0xb1bd42ccd3358d324cb353bac1eb4b398399cf0d4a6c61498aa73290b3345a673c35d67f)))))
(br 161
(br 127
(k 5 6 0xdf94d8c0836fd8e535f1419887e8a38ad065357)
(br 111
(k 6 9 0x18721642e623a43d6822cdcf6d56e53630f5569922630d0f284ca546870e98587717c9ca0c63c0526c3)
(k 6 8 0x179988c939e53630e3a09316a9ce871c25654b1eb034398631c7a9f729b1afc48e960e35dcc6c6ef)))
(br 165
(br 150
(br 175
(br 173
(k 4 5 0x918a1799cc51a4687146eb)
(k 6 9 0x9e87adbd39b083cedf6110659cf6da344bf2de6a8e960d62831d6b3a49fc0ecbe2c50617f632cc3fd6283a48f565a4c9e98e2fdaa3bc3b20dfebb))
(br 183
(br 127
(k 6 8 0x18d4652526770b0dcd463ecf315ad31f6b9a8cae18b6d4997c31dd218e572ed5a176a3149a0dcd4283)
(br 119
(k 5 8 0x436e3635645146896763b8a42a0bd43cd0e27473436c709)
(br 63
(k 6 8 0x161b68f51671da49395b55bc59ccb687da843993ad10f539ace921097484b7aa0c6690d2dcc77a97eb763079c24398764abd56687)
(k 3 4 0x2da28eb76319687))))
(br 179
(k 5 7 0x21ddb0907358f3ef510e758436a2ad8eec6df29a2c6d5a093d2230d0b19cd9237b56e2ef)
(br 171
(k 5 7 0x8727242dd6df07fb89eac590b21abb75bbc62a925ae7aff)
(k 5 7 0x109073cfbd4586c675b7cc190d5d96185bbc316c29e852526bf0fe49bec2ed42434e95fa0ea2ff)))))
(br 156
(k 6 8 0x31c6289d58d9a75d14505425bdf6ff13da289e961b7d15c3232da2ce9218f6d32dbe5b4a4a0dff1d)
(br 158
(k 6 9 0x7ee2d451093d6be3bc599fede2e36f1ce58d7e8a2fc872de1a745afbadaa2eca307288c3f3175f53bcc569614996bab8a11dec5afb4dff21)
(k 4 5 0x37c6adbe134d084dbeb745))))
(br 175
(k 6 10 0x14914b311a6b197c59d314aa922735953469ab745c584e5453faff310f53fd26c67307d2966251498d8cbe253454f42965a2fe133139b54c3)
(br 171
(k 6 7 0x2ecd640566872922b745968a8d3662424e51fae11faf5a0afc3f4e19c832d0e61dbe6258c7ad06b6df)
(k 5 6 0x145109516821df8f96d8c8c8ef29a9196a7a2ec64b7e836f)))))))))
(br 145
(br 167
(br 147
(br 79
(br 93
(k 5 9 0x15c689663b1220d643dc4a48354ad34ae06ab3344770d03595d8a59b54c7)
(br 133
(k 5 8 0x62c324f2729833711d9b9050cbc5dc68a811fa304cd3cc3428367c294d416fa4df069d)
(br 173
(k 6 8 0x2dc7a8d63d486ad0ee41890e6c399478b2c6a2dfc5e1ccd6a503ba05465fce62a45bbd4ef0bee921839d14d6d1)
(k 6 10 0xc2d94514fa516a29edc4639666281f5669d31d97790b36a98e1063f1635466e8703547639acc27a0eca752b8b18e7371825b9fa52b54d783))))
(br 55
(br 114
(k 5 7 0x46b74897c1aa4e9e5a66b26e42d4b2df63182733c9fab3)
(br 142
(br 126
(k 4 5 0x206a70e6a5acc218e6e32e35b)
(br 104
(k 4 5 0x14560cbd15974c1456ca2dbdd34d)
(k 6 9 0x13d2423a583372a2b18d3b78e110a9cb48a7b1bbc1d85f0ad519dc1dc86514f6a7ad9c61d2b729cd64dd493a4f53bd6679)))
(br 86
(br 170
(k 4 5 0x9bc2c218e6e30e33d89d2a24334cd6a7)
(k 6 8 0x28b292a279304869ead31c6b78a76ad3a608f569dfc18b0d3344c54162bd4f226e9ea5af93b44c71a56ed296bd65363))
(k 5 7 0x4652d1acfb14e14ef562ca4436b635b441d9f67181948662a9cd755))))
(br 119
(k 5 8 0x58e7ab2a9cb1d6c4e8b152c732c78f598b338ca0dbd9657071acc4652c3b66e4ed8d9687)
(br 63
(br 101
(k 6 9 0x5352d32435566e50b77a92d64ca4395f67685b96641a7421966d50b348ae290ca5eb5521241894bd5922f3418e8a92cdcafd)
(br 31
(k 4 4 0x8319241a9c3a5c638d06bb)
(k 6 10 0x292b30b8ace950a8a532dc1d25662c4e317659bd506570fd5f4b18bd8e8f564de46620c58d22728cebe772a22ed426287b1ad4f03)))
(br 47
(br 114
(k 5 6 0x70b1c639c6cb18e0fd6e731963d471b2d6e6b0ad38d4a265eabb)
(br 105
(k 5 7 0xbb344a75285db442587ea748ba4295761a2732eeb629cbb2dcd6f5)
(br 150
(k 5 6 0xc7a5458eb70d0bb4a8ed65d9c1ad5bb194d2f63a3a468bd4488ad7c8d17aadd7749)
(br 60
(br 177
(k 6 7 0x14e48c34a4c741770d4895b8eba42391a2c4858e2bba88cd137b887186a471aed0cb569624c576f5)
(k 5 8 0x16f28a5299b711eaa6b245b8a353c7450ed2a2aec43576434a1d16e23a456976edaaa3b51))
(k 4 5 0xd1282bb27a5c61ae918e10e7d35576ed)))))
(k 6 8 0x19a8c72c2c28c6625a9c2b4cbad9ec5a55b8e9ca6a8a7869ac6a9762ec29e3b53086858c953a740ed4f0d3d8e63f))))))
(br 129
(br 83
(k 5 7 0xed13a424f5408fc2f9a6991ce1169b30dfabd0fe4742fbb427b45bfbf536e1)
(k 6 10 0x2f46396aa10d6c532c212992f5aa63862bd67a0aec798957544b2a7a4c6ae594e1a89ae6f830be1fc2b6e65f1d83ed246295ad5358fd1fd06bb))
(br 150
(br 183
(br 144
(k 4 7 0xe531501056be5964c603510ff430ae60e96ef)
(k 6 9 0x1fa31ea2cb131a8c0434d36ef074d0f1a3f6b2be83f69759ad8cd77c3472857808ed658b1b2c1d58e71c04de394639c7010fda5b2cfe52ddf67))
(br 165
(k 6 8 0x639aa752ca614afd26f258d55292c7292d5c19fc5057dcd90d4871658d1d1496a90f075b29220cb36a82b6997a99b7d868a53358ebb)
(br 171
(k 6 8 0x82b8cada8c1c68662951405fabb03b3587ac847a97da8d26b66f0cb90ab6df2e6ad95b32d01908f52f2254cbc1cc480d0ece1cc6f11dbed46927f)
(br 177
(k 6 8 0x284cb34cb2e14c28b31aa949ada62535105ba0d967f63e0ca4983a88f537ddf5b0c54f8a11aa63ab41ac76d305735951adb14be314a4accfebb)
(k 4 5 0x11dc18b2e145188339e0f26df)))))
(br 144
(br 165
(k 6 8 0x66cf4a28b2cbe1a1336557e7b790c3a9e7a3998e1773d86dc45150db8989182728e64461b719e93d476836f)
(br 171
(k 6 8 0x17117fb28cdb8d14378a2dc6865bdc230765a8cc41a783b896fa28df34d51b2cdc394b788b5ec75d24a545475eb41)
(br 177
(br 93
(k 5 6 0x2b6a4a7c14ea5749ea7f0c519aad7c86aa9461d6dd25046ad7dea5f)
(k 6 8 0xde35476a705b876d54a7066b062e3eb68587a97c569bd4ea91f62627f5bca77c8c32623fa6dd2c7))
(br 183
(br 93
(k 5 6 0x57166871dc749ea3f14ea091da894315c87458a53d5ca5f)
(k 6 8 0x7f08b394be5710198a6e1cb313ca526f08e95d510f52ba15460f461b05093985295c29caead0a72bc7516df))
(k 5 8 0x5d41c37556992a7086dc51da88459658ea9e8a5c5650ad53d14596820adafa9ce79edd5a787)))))
(br 132
(br 151
(k 5 6 0x544ad8a72958e29b0d59d77630a7b2ab60bdb2e1e934b)
(br 152
(br 111
(k 4 5 0x1511976f09918b6348992a7)
(k 6 9 0x55d4b14f631aa71adee51aa5ec04ab886aee969f1a6287715d983a8983106bb15f5273b511f2535d27ab4ec618369dbeae2aad52df45436967f))
(k 6 9 0x2ab571717a8edaad146f8aaa5451b2cde3a6222cefd0b3d5dfb550d36aaaf4d1aa3a6c61fa6f5e9c31d208e1119556df531297a8a774dc68b41)))
(br 165
(k 6 8 0x27b8d15970a62e52a270869dbd5957e638517d9884046fb798ee1a0d9c3985d4e26fcc58e22cf53849e8a2b4ce5b7cc61b71)
(br 171
(k 6 8 0x1294c44768260c6f14dbc955c19fe63670f5a28a69bec74a6824a4e31be5e5834f8cb5ccdec798dc494971536630d)
(br 162
(k 5 7 0x19314ebb151aa89d23a85a2f0edf0556637dc28df12a77b4ea6534df2ec378e71bd4e77b4ee36f)
(k 5 6 0x27b93143b88a743726df26272a1a50480b4c2faeece4f6e36f)))))))))
(br 147
(br 119
(br 199
(br 177
(k 5 7 0x14961d3ad121a3045ea9cd665bb41615a6ce3554dab41)
(k 5 8 0x34d1b4d5546995d6750c6369a0d1b2bb42cdeefd9c8a71cc71adec134eaa1d4cd2f42bb863b53))
(br 101
(k 4 5 0x48b445f9222b4f6ed0d5a59370f335b56c741)
(br 17
(br 79
(k 4 5 0x3dc68d6427706565ef871221ed9a6f)
(br 55
(k 5 7 0x7ab440875b52cf656c6ad8cd6a71c60cd9ed8d4eb3)
(k 6 8 0x56cf717a10286e1ea63e4cd1da9c598d321a5053dcb881b7d8d4e5706b5f85a94b58dee71d056687)))
(k 5 7 0x86d6c50c5e8ef0ea7086d8f0e245a60bd7f519bc0875bbf85a9fc19bdf0e9f))))
(br 151
(br 101
(br 121
(k 4 6 0x2b53a63ab27b206b18b7d8daa6b)
(k 6 10 0x2ceb19acfb029ea703359a723286d345fb84f631c48c3546ed0afac6538f643282a5acd3a58c506c66b6a8b18f652d663b21296a8e1af5))
(br 83
(br 134
(k 5 7 0x14d143b7949b2e1c569929d1227c8ad325ea28af5a68f570b4c5357664a3b09)
(br 99
(k 4 5 0x18b1d9215eeb75f0e9909f36f)
(br 106
(k 5 7 0x4f4a58bfd6cbfd7c77492ca5ec31d2f163a4f51d83a69b63212bbb7c843a69a3e566244d753)
(k 5 6 0x90d7c2a321b7d0c0c53cb863b5318baf879bd6c2486de15aed1d25e95570c76a69d))))
(br 74
(br 31
(k 5 6 0xb7e8ca5977431a23d4bf848ad17c3dafddb5b0736a89f30e1afb)
(br 59
(k 5 6 0x10d14abb146619bc519767f0d5488f61aa911ee9a2ede69f)
(k 5 7 0x1ac35bcc85884b4cd66f0ed3eca496fa6c36ce5be865f1767d89f14d212d5b1aecd703)))
(br 164
(br 29
(k 4 6 0x27456c6b76ab45a581b38bbadafc54f1eb3)
(br 47
(k 4 5 0x1cc7d8ed5697ed51f70d)
(br 38
(k 6 7 0x17f153c395356ef6bfd843d5ee0e77b54cd60f55f8ef7badd7c544d65ed435d90d858d1aff8118e86deeb767)
(k 5 7 0x7d9a2569dca9922399ac0c60bce75b1fafca98733b846b3))))
(br 173
(k 6 8 0xde4f9ac18ca69cd7e3f1222a6f73d58a21b4d689dc34cd5099a6c34d60f639afc7e0c5619ec56a44ee711f60f5689db4b4f472d361a5f)
(k 5 6 0x5bcaccf4b7890d8c4c6df676a89ed8cb3dbe1b4d))))))
(br 95
(br 175
(br 118
(k 5 7 0xed0e39cc45d9d24b71a1f2d14c476f509ba8a694184192d62e11625393ec3)
(k 6 9 0x1d35b106a71867c9ea081a2aef46d10f9076f59881eb553f54f0d9e8a730ce19bde4a49491d27ad366309))
(br 183
(k 6 9 0x30d427b1cca2c2c2f922bb07e65adc489f216abb7a85db443d6e3410b84b20cd13b4c32c87b18c6b42858d3b4150e1287)
(br 191
(k 5 6 0x1fdf653d8c3467f2ed0f571d27688ed245f5ea7dc868b5b)
(k 6 7 0x1ab4921611decc1d5c398d603b86a1d7685d9c5c4c326e87ab894d2463d0cb48e5bdd141cee208755bdcdc7f5b))))
(br 79
(br 175
(br 97
(k 4 4 0x244e90c56aaec2cd22f7)
(br 195
(k 5 7 0x19627672a2d842a2d54365a3de8b490d5435db3d)
(k 6 9 0x73ad97cb30689f4769a2cd4e9aa6b1664242f10eb61221a2912f9ccb304f4e8e6837b83b076d531d77a3)))
(br 191
(k 6 11 0x1419e94d2cb412823b4e9506fb3d6a85dcf61a504f707dd9693839bd8c65b061fc9b9acc3b2d5c21aed9e88741472d368b5b)
(br 177
(k 6 8 0x30c9e8de6b10d9687bd35aafb18627b852886b42e5a31d5283216cb2823cc9ed35aa085a55eb2db087bd36a629b810f25ddc61b49)
(k 5 7 0x14657c19495dd9c858c520c0bd4139acdef5306ae0cd6525761da74b0e1757))))
(br 175
(br 55
(br 156
(k 5 7 0xe13d44a70eb51fa28af9668f97ab44334a31ad4eed0c5ad833d6d4e599c6c3)
(br 121
(k 4 6 0xd671a34599da2cd7a692124b5a2f9212d5)
(k 6 9 0xa71864b6f25261256c6b186a776d547a819b4994e1d6a54cf912d7cb35a2162a30c6a776ab471966e5)))
(k 6 9 0x3f5391ee3e53b3d2aa435ea528a292d9cd844368a3d65b491eb3dc3ad420c1ad76d574996ed2b6284cba4871a5b8352c749c665d366309))
(k 6 8 0xad8b34a939254426fe832b8b329cdf5715b254762ecee3a4e3142b74194e3f0c915d461aca316e832aa9ebcec6cb))))))
(br 97
(br 111
(br 123
(k 5 8 0x13915b0731fa554a05752cdcbec523ab18af8a2964859bd8d065fc515235f23262cdce6b3)
(br 133
(k 3 3 0x74d6c629d357)
(br 173
(k 5 8 0x4e4a2a735f4dcbfd8c39c7a9d35f469c217e7328dfb6f26e26f7114da2caeae43)
(k 5 9 0x139083a289520e7209ca54e6b31fa83abdfc7e890d56aecb0a54a6e23864337))))
(br 151
(br 123
(br 169
(k 5 7 0xfd6883da94bd629dc1dc6f258bd11d4047e9d3da9c0961fa44e6b3)
(k 5 7 0x15f1372fd8c3c9666895b399739bd2423b4540880bd4adc753a2bef523a3c90152b15ab21))
(br 129
(k 5 7 0x765f09b04ed447e7ba98659ec9e8a51f97a70a6ec6a7)
(br 105
(k 6 9 0xe10a5ac9096a8c5212d515b2f936751aa3554a3fa686aafd32e9048477632136f5389bce49cdbc90d8eb6f5)
(k 5 7 0xbe3b0848a790ba5aa0bee986dbc26c0ded584a9dd2c7))))
(br 95
(k 5 8 0x16306753d7c3554f5715b749eb2d2b61aaa71eb5bb7c248083d65aa2d6ede29eaefd0af03)
(br 79
(br 175
(k 5 7 0x2aee30c56a98e55dc6bb27a2b6e3b8812d4a7703f12c5939acd22f7)
(k 6 9 0x42454ce60fc99a0bdc5145155b54e9b417bcdc859761a43f57745425c7570fdaba061dc3f4e6b30fd9c953a2d05ef7f))
(k 6 10 0x14ed355d031ef630d35beb6719ee29ce31a271bdd223dc7ba9ccf390d353cac136d3539c6136b72a438cf64da9def01)))))
(br 77
(br 119
(br 123
(k 6 8 0xfabd0a55a85ece458c6628c874576898b04bda0e3c4ac8ea956a34cc1202bda08d52f45eacdda23)
(k 6 7 0x4b6c614f454b6df410f51eb875a8d5a0835663413b5fa484b7cc47ae1ca2d045bcafb56625552ba2bb65b4b))
(br 95
(br 129
(k 5 8 0x55e525721ca4a6e6b1418e83f68276d5e622af4184e0c10631e3d0255c3d6af7f2b8632f65ea7)
(br 165
(k 6 8 0xf54b420dea4bdfaa71ea10e31bd65a10e53dbd2f7ed04396628e872cc43ac765aed057ab95b65e5e1fcc5a9ebe21c6595c7aae286a9edf09)
(br 105
(k 5 6 0x234fd1ea396ae968a70ae43d5dfb410d24bd412b745b79011aae52de350a7a29a6af09)
(k 5 8 0x212811f67ea5aa92ae1f7639088b18a3a56f4bd5f6ad8e12a7))))
(br 151
(br 123
(br 106
(k 4 5 0xde4f54981adc6283398d7aa7)
(k 6 9 0x1030c66f1e64f2424849f6f076d7c9a212519bd2a13c1ed8a8153d1423b2162a06474b7ce46989a53d1456e7257e8a652049e18a5ea8cdf37))
(br 129
(k 5 8 0xb3909af9fc5870e2f43149e3b47ee1a9886bd4ed3ccbd07c8ecde5448b1fb86c6a7)
(br 165
(br 132
(k 5 8 0xcb3844ae1a1fd6c17ae98ea562931d404de2f47ea71498e953808b7d8490d6ec62f6567f)
(k 5 7 0x5241c2ad7a9490e17ade56aa0c844c61a4c6824addafd))
(k 6 9 0x76a8d7b0475025ea9dd258dda3f0ed212a7b184254f63218a9399fc70a421394b6cf6f24363a095112d536b76307f4aab653dbe12d3))))
(br 175
(br 63
(br 132
(k 5 8 0x555434ac3d9f26a9632d2de3557f51458d36c61d44b0fccba585e9ed5316a52b5474ac6af31)
(k 5 7 0x436627ac847a8f7988f738545162f5c3ad4668cda292d3de6232deaed))
(k 5 8 0x1313d4f71ea606621ef4538494bd70eb51eeed15b1ef4952e5a2034b1e680bde6309))
(br 165
(k 5 8 0x27b4108ed9ca2dc682475dafd10e474de32d6a76cb459ec22c4b332e5a554c94066309)
(k 6 10 0x28b55a0c84a09db2d2c62bb1c2ce4e40cd2b67ab86fa9bf480ab72da0853ab745155a9967add0612d3))))))
(br 67
(br 132
(br 152
(k 6 9 0x4a43fc358f5f87f6fd5cb18d30bf6fbf6af7f12a809961675752d7e6fdbc649da20d292750d38eca1fcb72ec2ec76bf7c86b38ea75f)
(br 160
(k 6 8 0x15b4a58f5f88332d5b6fd5cb1862b7eaf7f1552435ba28d3166bb209be554ad9cc515eb29101a5a757f6f)
(k 6 9 0x76d54b797e6fd0c296bf0c95c686dfab873d6cad880afd3a2e2fd86d2c2cd766f95b5fd0ede5244359fa18b8d868b65286658c1a4be6bf2d)))
(br 122
(br 162
(k 6 10 0x5bbdc10a56bbc4b531a0b2e9625a90d06b76f1ef371965fd3e2ec3e65b793b45cee238643415f89d4b5bf571ee5d87f3ddbe5948189996be5db5f)
(br 155
(k 3 3 0x7bce440d7f57)
(br 148
(k 5 7 0xc0c86836f0f737edf431396f9397cd7c083413f8613b5415f81064b56afc2b6829cb2dbf57)
(k 5 7 0x3cd96b52dc80afc1ad6e65880cb57f6f14b486621f34b4c4a5d665b0d))))
(br 112
(k 5 7 0x65bb4545fb411db5f059bb5eeef141a59fabf15a3bd8a2b450886d455afd5f84e8fd86ab596df)
(br 102
(k 6 9 0xa5cb43be5b631574f8fd77d144f9de256620b52cd3ef7a2e8c4de6234429357968ef7bace8aed3ec4e5530d75f778b54183eeb677cb5462b596df)
(k 4 6 0x3153a71a7c165ee27696ef25232d3adf)))))
(br 177
(br 57
(br 132
(br 164
(k 3 4 0xbf06a9fd7f5f)
(br 173
(k 4 5 0x25295d14378c54fd042fe9b2f)
(k 6 8 0x4bc96d042bf973f9ef45145afa0c7b92a4645fd7e62534b7c345ba0e8a464e129a95ace95a0dfc0b398dbcfe5057e1674b17e59d365f01)))
(br 122
(br 123
(k 4 4 0x505391ab4b0c5598a6d056f45)
(k 6 9 0x19a62b7c1deaddbe962dcbf2b6d169c841df6f4bd5fa58779162dcb337d05a6314ef6fcb42fc9f17e4f4c54fe5cd617e9d34cff03))
(br 102
(k 6 8 0xef28c56b1c5886b33acca59a27dc8410cd1166eda598e56cef6fcb4315a25b8ed3ec5853e58b7d66f7)
(br 112
(k 5 9 0x1fc0f9b7b056663b7c316827dc84314ff030769ca82acd822cc599e45ba958af7)
(k 5 7 0x12d2422b65ad51f6e518eed0de40da231dda515030629d66f396f8ef1bead1bec506b4fb454b1d)))))
(br 47
(br 102
(k 5 7 0x6722c689f7211a2768ed43696639bf2d0a714e5bd15aa4a4a731868add06f7)
(br 122
(br 106
(k 4 6 0xf3a2a7a23b893be83210de5d9bf2d)
(br 134
(k 4 6 0x14b1de23aa7629a7211be3e505a2a9237e972d)
(k 6 7 0x27b210bf32e9669cb418b1d9c869d064217162ce48e8bf9ec84cb371392bf219e95f9685b97e6316e83408af29)))
(k 6 8 0x1db290ad76b1c76a8a90a5ad526e0c7456a8358772f8193731e7218f453565a5bc9ea572f0c59c8adbcccb371d2428ed79b546fb1d4b1d)))
(br 37
(br 112
(br 151
(k 4 7 0x23b2153de47ba06ed103c7a434110db0ab709)
(br 175
(k 5 8 0x1793b5291669d31c84c34bca124c49ccf5bef9084a9c4f566f76f89d20c51b2cff53)
(k 6 10 0x34c84afcb88aaa9ea69b8f756d57c7b7c3ed095f9de27a1f339aad4c9cdfc419554c59757273376f95c2cc3b166cb6f9de6f)))
(br 102
(br 132
(k 4 7 0x909fea28ccc4af95b97d2c436bf49)
(k 6 8 0x538c728a2c76a562cdf29d14e3bd6667296274bb689f72111a3ecad32e1630ef53ed8a3446abb4df77cb43b4fb3154e31440bbd66f7))
(br 82
(br 132
(k 5 5 0x28ac50a762b7c28a7c698e9a88d55044a91d53d158a7f)
(k 6 8 0x29c79cbc82a7c7bbbc5550695b7c27e16698d577853d846ad2d8af512f18e76d7cfe1453e1eed5778c53bdbf31))
(br 72
(k 6 8 0x3bc4fa841eeb36f9d46f95bb786abce5f510d362486a365a12f62accb13a85750bd429da62ccea50931354629ab1d196ed15f98c36a309)
(br 62
(br 132
(k 6 8 0xbb1763550d5a8bf21aa7afa344f9410b5a6cbd1b1912d2f529a0895132cb132a7a2b140996aa9cd62fd66d3)
(k 5 7 0x5146990115b3762c0c1fcbbaf8ae25371b7cb42ecbf6984c9e4d1778a70f294be48b1d58b21))
(k 5 7 0xeaef17656a5659b4c3f8649acb36992d18d55345de1d0a75f8d15a9768d))))))
(br 112
(k 6 10 0x4bc2cd824eb7c2ccbf72a1a5282769620cf353de462d04fb3ec842fc555dadfa094d514515db0d97c24978a706b9bb2dbf03)
(br 82
(k 6 9 0xa5a5e3b6be7f27a96bbc2bf2d7cb7c538a714e7f979de4ddbf1d19618d4e0f962aec3e58a34d5153cbc03b98b55d262d7cfe315bf09)
(br 72
(k 6 9 0x29e5f031a2639ab2d151131a8d2c3154f5f3f84195c6b5f83168b51262316836f0ed53d7dbe176c70c635b54bca8aa6c365f09)
(k 5 7 0x1fa9ebe7f0aebf062a9e6220e8adf196515730f3a2945a6d854e5bd410e93ad36b72f)))))))
(br 57
(br 197
(br 165
(k 6 8 0x30e4072e167534adee485a7adcbc84a022cdee514e11a276bd45fa5f09add7c1923f598425aab38082b88dde03bbd682849fc378bf978beb76f)
(br 129
(k 5 6 0x13e6b3dd670fe1dc6b7bd4c5f9ee2fc48a7cd75f)
(br 123
(br 162
(k 5 6 0x15356c76a135f2b23bea63bd3dafe1c2c33977ab6162b334e6f6f)
(k 6 8 0x54d6f12fa6cb41bf6fad8afe1c489a76fa685966ec9cc46fc76a7392ceaf8b2cbc84d7f0e17c4dd66df4bedf51))
(br 111
(k 5 9 0x9c86fb7d6c12d599fc6b4a86b7789ea737badd7ca88544af6f908162b32bdbe7337)
(k 5 8 0x3ec80901af9092bf454e48ea1341ad90b9bdbc7ab0e2b72d06fadd04adc26ded3)))))
(br 122
(br 165
(k 5 7 0x1550bf1fd6c968ef2fcadcbe82d5077dbe6296a5f0d216b785bdbc76d7eb745)
(br 88
(k 5 5 0x149504a49bf2d0d17b95f6fd143f57e25a7faf90b3f53f57)
(k 6 9 0xdf13e293835fd5c515ef5b29a4b529a485bce5579b8ed414b7a293917e4fd5c3de92a689fabcc47bade27eb745d196469a06f3)))
(br 142
(k 6 8 0x34459bb4a6ade4deaedf1a22ccabe1dda4e5576fa4453682768df568df628df68a944dd02107574dcae52c5fd056e3b65ee1)
(br 152
(br 102
(k 4 6 0x1457ba7c2c566ed3ecb98c72c6be1feaedf)
(k 6 9 0x2cb7359c3b5ee6fd7c6f81fe5b5131463bf53f5707f958d541d2ca2a9a2fdda40e1a0e53fb04c70e558afdfae1))
(k 6 8 0x4ddeea5a7cfb2aa4366edf13e638adb44eda5858dcd5b7b8aad5c5cdef370ef4fd6dbf451376fa823ec9cb7c7ed04af85898f739b95fad97e8ae1)))))
(br 112
(br 162
(k 6 8 0x5395dfb0d1bec706fbf61a719ac52ede52e5e29aedafa2c6f829c476fa5890dbeb656c69dbe6e63)
(k 6 8 0x21b0327afd52c4bd3786c847e9f615dbf391be7ba060f30d908e31bec79c96f19272c369731286ad8c559d5b9c95b4bea2436971d))
(br 102
(k 4 6 0x10d689db4b0c651b7c29d16f7)
(k 6 9 0xd340ca59a6631459498ea325234daa639c68b18e2062bb54d64bcdf31834da2538a76f98c63a8c698636f8f34f8f397a2d4b1d))))))))))
(br 147
(br 79
(br 133
(br 127
(k 5 8 0x7d8be3bd8c5f8c92fec683106a31c25a9f69318a5f91d26e4de9af93a87720d32c3)
(br 199
(br 130
(k 5 8 0x54e72307675c6825155312db0d0746951ea30d2b9c8f5274c7a0b2c4e7061d2c3ab939586a737)
(k 6 8 0x15758cfb2af371575265a30ced1718ed3e6f83162658a9d0486becabac72da484b7075754e6e992722d6827d8c1d5c76d4e6ee1))
(br 167
(br 78
(k 4 6 0x16365a0c32ec69330c155b3d060ab3)
(k 6 8 0xadb0c598c1396a61da79305873728230d53a288eaa2791d2c13966e8103d673637298524d820fb98d8cf30d))
(k 5 6 0x2b69bb0cad9962b765d3863a1b63a68a30fb65acca096baab0dc32f))))
(br 173
(br 97
(k 5 8 0x5d9c5a23dd8a77023a4dd21ee5968a0c24c4376b2c424e6218179cd26bf)
(br 81
(k 5 7 0x137a9d7c53ea71d153a78cb60c9cd4ebf050cb8c8629ec4b5df150cbbcb02918698f2f)
(br 73
(br 193
(k 5 7 0x1094dc84c64fb2422ec6f1a23ba6ab30509ee2daa425191a3057f94b58e6f1d)
(k 6 10 0x5954d4bc0767f979712325fc2482a9ad13edff430e10ee911f482e4c863b45f856bb4e99b8ec53dda71212ef399d753))
(k 6 8 0x6aa6f1d20a3789cc46ca272fba6bfd2f0d13b45e0c59b9ac462c52b3fcef5329e4de3a3447dd947dd35fe0ee596aeffa1876a9e7f90c7f9cea683))))
(br 123
(br 119
(k 5 6 0xb1cac565674b306a0a2297d0c88a6e167651ee326368353)
(br 191
(k 5 7 0x1f75957c2252a3ce6f6b105a683997c7d9adaa4ae1a292914ac95d066f63)
(br 175
(k 5 6 0x153a48ad3166e6b2a64349a54d2a14182d4e6eb309d434a09ce961ec68d06a683)
(k 6 8 0x2335368cb2919a9af74901adaaa6a543edaa86d26c61cca4a6e6b14168a0c1a337489059591da0acea78f))))
(br 93
(br 119
(k 4 6 0x59bcc2ca75266870d075b19461ade6ff)
(br 164
(k 5 7 0x3b65a18f2d50ba47fb442fa06bf23a50d2f868871f5aab3)
(k 6 11 0x9eb55552071917e689860bf30b542ce5a570d6c7ac8b31d874a0b432cd4658d031872bbf8354ee5fd0c50c77518ec0cf43c7acf4695)))
(br 73
(br 168
(br 101
(k 5 7 0xea2bf63a5852ab4bfa9bb44be96fb2d63b4d1b1863d7e96f3)
(br 155
(k 5 6 0x57c58e43410ed5f9667916a182e98ca9420ae92a6ed8c94d4161ad1)
(k 5 8 0x3c9a36314d98a7b6b0be3494a25763bfa0c3ce5e25a2e8f37138468bce3b49)))
(br 138
(br 58
(k 4 6 0x304b5182cb2fc0ba7d5aacc2d65aad)
(br 179
(k 6 8 0x2927118e8318ecb2c696bbc65852d4c506a6e1778cc1c4e60b584b44793e8c7529246a90d2b8a5344e65f)
(k 5 8 0x16b1da68d8c30e8616a7da98b31c459a0c62bbc79b2c923074b50c52d8cbf7d)))
(br 178
(br 58
(k 6 8 0x7eacc122b396c242fe9a97bec5f87fb055a24566d11d652462cddf2c318a2232d1ff1daa94a475a2b5)
(br 121
(k 5 7 0x2cc9b85f7f94aad31c3d55a35566cb0f94e9fed1)
(br 130
(k 4 6 0xd12577f17e069c1be5673717e4ad66cb)
(k 6 10 0x24567112a11417ca221fe570b584964429ca5f034ad5fe76886aa2b4f504f5fb95fa196e517ef53c862bfd4ae1))))
(br 158
(k 6 10 0xf926f414bc314779bc3b2c8e13ccae3047f8c43060a70d3cbe5347fb8465bcc43550e5508a6cbe1a434ff84bf4418c15687d3bd8a35596a5)
(k 6 8 0x59d5f52c95a064dcc779dac4151d9b8e14161b63142285c2186bf0e18ecdc86903193a8a54dc52b2e0b5329a638a58d179c766f83)))))
(br 63
(br 193
(k 5 8 0x3e5054241d2f340cd641b1c358e62968e9e75759b54a4aae0e641ad69aff)
(br 213
(br 178
(k 5 7 0x16310cd6f30d6344591a262d4c767325a448d11da0c446be3ecef0fb86d8cf3b591d416a6b3)
(k 6 8 0x41b4496b2c399661663b4195f5ac95d8efe54e921e6689f6b365d44b586b1fe8311db5acec679a073d))
(k 5 8 0x1535ad06bf884d2cc94b5df5740c31d523bc3bcf3a5cbd66cb)))
(br 53
(br 193
(k 6 11 0x1090f38e814ac53bd8d033cce73728211dc9d0cc7cad664760623b2d41459b05e6d507abed06a187da84a0ab5e61db4d47606c7119688c52fe9aff)
(br 181
(k 5 7 0x3cc7f8ff41d8ca99e673137a989bdc49bbbde757079bbec6cb2ff03)
(k 5 9 0x55d431de3cc1cc83a6a82fbc787da0c6396550582f37fd8c3999681875e3cdf53)))
(br 142
(k 5 8 0x959465f119a49de52c344d260d5d8f9bacc5692d287197f8a5c54618f368d966e83)
(k 5 8 0x1aafb4b6124dc68bbde61cc4deae4aa32837fd349e859b5612167633bde741)))))))))
(br 127
(br 73
(br 83
(br 132
(k 5 7 0x28c5e8fb4b17e1871d8cd8c9e946466c6394c1e7c476ca3167b87a5c848c97e71)
(br 114
(k 4 6 0x52e435517e52d05a2de46283b5fd04c1b0efb)
(k 6 8 0xd50e148b144158616b2b16b1d628691ea8e98b4118617d7a62c66c6671ea4758a14d8ed4c5e82ba458b4bc38c517a3858b192fec679)))
(br 119
(k 5 8 0x2a650458e5b09a1b14455a2212a0d4d8ad3096caec6bb11db1a86346a6bf)
(br 65
(k 5 9 0x5ad8cf55d8e314ae961a842d576ad0ea233631d6d361869d2d76d110b2f5621f55a3856abf)
(br 56
(k 5 7 0xe32fc2857e2fe930902fecb87a58bf1423032156b4eb6fb1525895ad1)
(br 47
(k 6 9 0xbb2fcfb187a5915b1b442972d58d8a57d87504fb6094b50c0ad1dbe583635f8535f74b58da7372aa5d8bf04357aad75b4da227272b4df75b)
(k 6 9 0x30d4ad12fc699765f9a2ad17a1dc6b6987319c509a277618f947491282ad5f8e34ac688c34ad8a5f9d451a447d97e6087569ab47737))))))
(br 31
(br 65
(br 83
(k 5 8 0x1392d42b59ae107d649021ecc34c8c306374aed4a3b0cd16b5116b0934a240c6577499abd)
(br 95
(k 4 8 0x345091a6bb086a8a435eb6b4c96a3ad870b)
(k 6 8 0xad1f668af41c45ae0d0b74858a135b08e2d4e254d8dc6c31ea0a15abd44c96ae9b1850ba5864f484c65c6bb)))
(br 57
(k 6 8 0xe299424a097c1fc2c5eb0bb1becad85087756c2df6d32c610d5ab26b62b6226c6e32385a85ad6d92e33bb0c2b512bf)
(br 49
(k 6 9 0x2b4568be571fc34da25faece31761c6bb0d2394bebd7990d2e35b52c1caad638695f8e15ed8e8658c6ad0c324bbadb8d86a7)
(br 61
(k 6 8 0x3ecc3186e315a5f8774905db8c8e284ad3b8bb1f70b30d7e7108e1f70b38cee3ecc35fa54335c6618c92a664b8c33992c33784e59261b8c76a7)
(k 4 4 0x14e670b1688adb8d4e5f)))))
(br 59
(br 97
(k 6 8 0x1f2a528d8a74c2c7483b18c6710ea23eca19f6e984a9c538c1d5c4c982338b107d6ce62644254a42d620f0a71d9ec388b523a0ec6e3)
(br 83
(k 6 8 0x38c86a30b12f50618a2d6f363064e3ec709518cc1d85ab8cde5443259b09519ec505457d886d8d922fa491ca5f3357a63)
(k 6 7 0xfb314a11f6ad15a1a2b10f637ab4d60f6ad85b4c2d4633f8fb85864833338c532612b50b5a995337b05c6a3)))
(br 17
(br 83
(br 97
(k 4 6 0x109177512a6a1be40ce64d6c8646576e3)
(br 52
(k 6 7 0xa89ac379ec2c66719866af4ae830f619d120ce6ad8d7a6307a8335ad8cce324bd3c82a63333ad612a3)
(k 6 8 0xc53d99c384f6570569edc6519bc465de370d615a79318795197c0b2675182f5466740841a04ae2f4719e656a8cde28c2d5c6799bcf67d)))
(br 93
(k 5 7 0x893589c9126bb1bcc1f47a504d23a5872b1de28cbe15ad307d46469c3d8d074b)
(br 113
(k 4 6 0xc5292ada18b5a98fb50cbea3)
(br 53
(k 5 8 0x2b6c6fb0a0d8c73a9841e5e86bf26e798a1149b7beec630f494dc8ebbca4dbea634462beeb6d3)
(k 5 7 0x106d330c1f76350cbe32b5312d568ef8cd8d063ecc30f37d8ad41a8f0657)))))
(br 171
(br 65
(k 6 9 0x1a6ad2a6bf1635d97e2ecbf3ed042b856de4ce08ee519d765fad4749c65fc242ed7e2f5a6d10bb42dd256cbb19a8ad8dc6c3)
(k 6 9 0x346b6d3153a08a09874396b8c14244b24bb7191ca1976bf0436990b224608bf9b9de990ad699be822a631afc5256b79949a9b4da234e126b))
(br 177
(br 47
(k 5 8 0xd1085aee5629c53a8e87410a4b4c639cc42a0c20906534eaa32b86b29cc6fb)
(br 119
(k 5 6 0x19c73139aa93952632d112b9ea87090a7a1a5741)
(br 15
(k 6 8 0x254bb11c1763b1f77f4a8c72ee926b06195df630dc62d4fb568bb68a0c1c25e95d063ecd61874150c335c33d082528ecf6a7)
(br 83
(k 6 7 0x4646b0a1bce3230df663143648333cce38c99c848f54a4b5a0894b8e3217a30cc74d0c520ca5f657)
(k 6 9 0x11c6b0e938d865553dc394d7d8a138c949337d28771a0a0c9ca7a11d2a282fb41dfc186e323879aecd6177413ec5de1c5e8c6954650749)))))
(br 169
(k 6 7 0x146e311ca49de2b61671a0c26509149b7b45a66b1c61d86619c2b90d0635857d92758ec64a8cf6a7)
(k 4 6 0x1d6a761d7c106a7758e318a5050533a9d4743))))))))
(br 151
(br 148
(br 173
(k 5 7 0xe93d434cc3a4bac29291aa89321ac334e72fb2be8caab533121776b3eefa3ef0343)
(br 161
(k 6 8 0xf70f3b3aec58d6b7b886acf63b7e8c606ce282eb16aa0aec3f9662fa8edf4917e606822fb6796bbc4f4fd456823dc799ef4954e3243451dbdf6a7)
(br 169
(k 5 7 0x63cb09ac10d7bd35935f034ddf69c38749db8db7d54556925551d149c3dbcb1dee9b19)
(br 177
(k 6 9 0x1ac29ed57ab2c14f5590ace0c9539bd6659d96f3282254a083795d7f63eaaa735853d541dd059703)
(k 5 8 0xf565854545b3a43557d8486ab451614f71aaad06076b)))))
(br 134
(br 112
(k 6 9 0xe75350c53d2c29dead314e0c1ada8c793e8534f2396ab5376c64608245a7555690334cb372bec778797a872d25fac9)
(br 94
(k 5 7 0xb51d4c91debb166166814c5decd0ea5db0c2f85f4a856bedda28cb350c668b33ad4dde91)
(br 166
(br 72
(k 5 9 0x2134b0f73e6a6aaa96c91da7bc647b90372bec9ea165bd79a9979a59615e450e06b6d3)
(k 6 8 0x14b1aac916b1d08a9e6c62d63a52d5f729cc60509648a5d8cada96d32f8fb2634b39bd45d9d24747eb25eec3))
(br 175
(k 6 8 0x69a9293192f70f7648aace430efb49514a24e5451ca64aab493ad4c25af7292f564949594f52f6c0a45cb4b)
(k 6 8 0x58c779eac90a4bd4cdbed2c2c77da597da1cb47294b3d8599d522fb09119ab5a58ad395f60adadd64a4b54f91de2b34b38c465b95)))))
(br 99
(br 95
(k 5 8 0xb7abe1a681bd6f2a70cb3e94340d4f411c2ed2c618e8709)
(br 101
(k 3 4 0x59cf30a758de719)
(k 6 8 0x3b55a62d6c56d5b49286466b6952b6378f396909282849bda66b09328dea2a2f331429a9130ea6e98c94b1ea31d6ca98d5379ada6a7)))
(br 106
(br 121
(k 5 8 0x8c8466c309a68b39f4f524683632aa586fa586f65ee934b15a4256658c909095ddbd4f43)
(br 94
(k 4 6 0xe52825abac59b3453976c318a4455a91)
(br 166
(br 49
(k 4 5 0x16356d4b3023ecc3be8f7226df43)
(br 58
(k 5 7 0x1767d17e7330c749218cc54848bf61b4c32d52255621872d4754291)
(br 40
(k 6 9 0x1535399c539bd864b19621363699ac539861ac810a7649bcfab30f706ba4dbea646448b0cd3ad84252252c56cb56ec673)
(br 76
(k 5 6 0x2932d1d3150c93e8bb395d2325eb091d2569ca3959321)
(k 6 8 0x20634d4a14e671bd864b14a3785ab2cbf409cc54d4e29cce1f56712490a84c229ccb2b853d0cbe93)))))
(k 6 9 0x4b62b5915590a2b7d29290d9496aaa5692d2fd762b4e972e5424cbb394a4b4d63a59110bfaaa8b2181945149b7d56a75f))))
(br 78
(br 169
(k 5 6 0x24cb32fc536be1c31d3f6aac924228b4952c70d563ad3)
(br 183
(k 5 8 0x5ec287a34a9964f496d36b7671f6a08b1a9cb1b2c618ef5baac84554d3ad8e12aa8ebae8749)
(k 6 8 0x4846f79bd42a321aa898c248494b21a695f9eb947d881d5481b951db592da18f323b490a4b94f3b2c869745)))
(br 162
(k 6 7 0x3ec7d92181dac23ab369d4c3cec2486aa476934b206a59f696d0c206cbb58e11ded3a98a9b2c8ed269673)
(k 6 7 0x1151935f22aa4d2c2f63a384a4af6ca3b47ece45eeca2d6f31da6c6423b157791514a5ec75d22c719768a732dcb55)))))))
(br 119
(br 55
(br 105
(k 4 5 0xa9be49583aaf6a71d16bad8eb21c86a46a729)
(br 89
(k 5 7 0x9b90c6aa3a1aa71e0e836310908c6ad05e74b0752f63a46484b265353)
(k 5 7 0x798c658d26c9094d4d267996371c6424ca7a98c126e476335371896a6e4dd09a9c76b6a3)))
(br 43
(br 101
(k 5 6 0x14b2221d4aab863a2b27394d4c1aec6a5963d386b137b1a4ed6f3)
(br 83
(k 5 7 0x1c684d04424a0e3d2a1c74134b2417b533cec7190a5a68a5949e6d3)
(br 105
(k 5 6 0x79a043cd5a59b5486a53091eab1834cdd4595929476a6d1)
(br 89
(k 6 8 0x5952ca998d2ca96037635ade74125a4a46a54c8cdacce12b554641774352f072d38c24a0aa652d09889098e8bb69c0476349dade6b5)
(k 5 7 0x2d6870d068a132da1ca450452852d5d8f1dcb686e3)))))
(br 101
(k 4 7 0x34509399195190d88d4ca5965534b5d06c6f3)
(br 199
(k 5 7 0x14d141b188896f94cb5474307bd3d0922b415985e9ac84acda753)
(br 73
(k 5 7 0x286b1e0c949631e634a06823cdab6b086d548a10a996a96f16a22c34d588937505f353)
(k 5 9 0x14352d6b0854c91568a1226f0d7c82f491aa95b151325ac362353146f3))))))
(br 95
(br 175
(br 136
(k 5 7 0x14b0a7425d2435f2910e5556a6e114ea9953aba06eb)
(br 148
(k 6 7 0x30e555451773db5955127371f2768488edeb3db1c0c7684dceb15c68c31fa2b5dae10fda0a44763ac56bb57b53)
(k 6 8 0x1534546383eb94bb6ac2430e568189bcf495a0709a0814e231dc36a6f918654545122555cb41a98f9282abbac2c27cb0e7aa0a465705)))
(br 67
(br 133
(k 4 7 0x21876c36962ca0c61b2c489635697693)
(k 6 9 0xd50d57cd04728a1ab72d6a8e59bc44ad971a1835beec729252076bb4a90365943ad8b19d743b78c30d3a2a82fbbfdac504d65252630c35a16df53))
(br 91
(k 5 7 0x5bc0e67f1aedf530ff830c30ec7a9947a97d0630d970b)
(br 133
(k 5 6 0x122fb699ec3ad6a1624b61874a049d0c31cc35da83)
(k 6 8 0x212e93b42f9d648aec29ae93b62250e5293176243293d94356c489d7115884312b39a4d8610c50eb6bb8edacc38730f639a4edf53)))))
(br 63
(br 175
(br 130
(k 5 7 0x629669310653d5c689d3110f7629ea2a755a28a6d568321166b1875ce6a70d)
(br 150
(k 5 8 0x8338e13414a4425c6a5a57490f788a5616f411a31179b2c689c638e235b)
(k 6 8 0x79d35111c27a8951c6831e671a9c3b6aa4f49a94b2e134122a84850c2515a090d1099ed0484d35f240c7b9fb539490d0b5a6a2a86cc622c9)))
(br 167
(br 133
(k 5 7 0x38c609765ba845b92a2a655f07413ee92b32921055bd8dea3ee62cb)
(br 169
(k 4 7 0x555ca5263a0ae32d0f4d0df1d64d0432d0f05)
(k 6 8 0x17621d9343414a484ad9e872d1ca39612fb09363893043be5925dacdab4b0cb20ec623af73e56658c72acdf6254a7a1832d6b413ee076b)))
(br 150
(k 6 8 0x1435d8fca1d5c3b7063cc3ed430bb185d85aca54783a1d24858768b77ac2c56692f3b1b2c3ee175b)
(br 125
(k 4 7 0x38ccb04a56a59b2ec6572c66f)
(br 130
(k 4 5 0x196831662cd9687196b714e6f)
(k 6 9 0xa714379ad4a1c248584ed2490983a4bcec61465de0e86a98b3524cb0419094ad5d6658d536595c25566539bd9341))))))
(br 55
(br 175
(br 130
(br 83
(k 5 7 0x3eacd5b1e62a2d59e8b3396834b1927287bb14adb0d23531215089eb4df32b)
(k 5 6 0x186b5076958d5ad97c4dd6e18a4aaa5a66b095e0cd60eb9b9c526b3))
(br 148
(k 6 8 0x17ca74994f3f5c75b0a4b4cd627a86d8dc7030c5359c63a4edaa876c649bb355a2ab0d9c82cb0d71bdd9353)
(br 160
(k 6 8 0x538ec6b4ac1eb2b53895a9e12f90c74ace32f8f52d7199b82858e6b38d2a18e599c7632e23d6436b4ad4ef3)
(k 6 8 0xe114ec90e38483cb8438d4ec9b2a343e9225a9da84b545154e52e1209569cae1a14d1e54f210f729da64e498d2592544f79bc36a6f9))))
(br 133
(k 6 9 0x283291ea556b23f47aca553390fd948d36acc434d67a305c4e994c16735b262476827e88ed06534907eb8d46618e5076bdb0c315c26192d6737)
(br 169
(br 142
(k 6 9 0x13920a24305ce919a6862a84e3a0882ca672a71d28c894e4c466df4da0d24518b1a4c7328d225ecb338d8737)
(k 5 9 0x14d084d36824366ef915a186a71ac86b4c3b6c6aac652264ca46499a0c386a9d2305))
(br 181
(k 5 7 0x1263951d53acc30e6e49a0a0e76306b69966ad94bec08cd154135a9e3b03)
(k 6 8 0x4748e8359c6a7a082b652e37dd8c7da9658ca0d2e0a40c4dee24deb659d2e3a244ad1397dd6e5383)))))
(br 175
(k 4 6 0x11111938623031a611151aed8e234f94461b4b)
(br 67
(k 6 7 0x2827dd8d432824f5199494d4b62383103358ad15c2bd050615c94a6f41196d549dac38d066596334d270b)
(br 91
(k 3 4 0xc1d2d4320a2b5a70b)
(br 43
(k 6 9 0x11d4f447632a09f76312a50449c654f4314647488a3b6381895232a7a191d31e97830bd3eec6a187bd34bd81dac649f70b)
(k 5 7 0xa5aec419628edac3d450beda70b18385885a4c859cce3b1a878f))))))))))))
(br 149
(br 171
(br 175
(br 136
(k 5 8 0x6f9fc274fe4d829e721fe5adfb1b344f6c629d37090932ecea27d9aeb)
(k 6 9 0x4243f9cd051ea759fa50e132901fca79ed4df21ea66de565829092aab6869a9f0e2ecd23fbd653210eb8287f24cbb94829dbe3fca43fc159b15))
(br 79
(k 6 8 0x10b2cc4257ea58b326f632169916396d35be7310b6f976c3077d1477d9496a0b591df4dc7877a4ea6eb)
(br 111
(k 6 8 0x14ebf4b49b9533fab614d96b0e166f1662cd53166a99ccfe12ceb53943163399872d8595c418eb1d6a759986e7)
(br 119
(k 6 9 0xf59494515a738eb4c2131d6989634ce60bd84b4d360d22032da2c743ac448ed4dd6570e634d36e7)
(k 5 7 0xfd07330d26e92ec5d88353bac849a65d8a6d44aaca73ea990930c545d6a712d75aef1e57)))))
(br 177
(br 175
(br 138
(k 5 8 0x1fc1fe52bb0bb54daa3ae6e868e93d43b4f269a12eb949d4539be1fca77587f35576cd)
(br 144
(br 93
(k 5 7 0x394f525e27d2fd3b541ea5f212eb3fca4728697783f9f4a89a45f49986ff)
(br 83
(k 5 7 0x3d45b579978937fd2c98a124a5ead3129c385d3484cb4cfeeb)
(br 73
(k 5 7 0x37986f542430dd230deac71058092f9b9feeb2124bdea759ff4b)
(k 5 6 0x3d47a9ded310d84bac3d58f831416994d43696504749eb09638ff1ea75ca7067f))))
(k 6 8 0xcd3fc949feeb1be37e6e16abb7fcb41db41aa9293fe7a3fe5b0906fd64eb538eb49897834eeb9194cf6121bf370cbcb9fc88a4e5b0d)))
(br 151
(br 148
(k 6 9 0x3d5091cebb07159838b1526eb1ea85a6ef70f53dd4e12b153d4eb6181fe428ad556968a8250612d3)
(br 94
(k 5 7 0x14e29d92424915fa4c62936b30e75d89375b0c56c954ddd6455ded3)
(br 166
(k 5 8 0x30c2e76561e424362b550d3ca9da22ac6dcf3e0a790d9490aa3812425862b73c3d2c3fdcb41)
(k 6 8 0x514759ef370c4d96e62a36524389b6d2c605738a826f6d90d970e223152cb21bcd5414a73a59155f8b6c84b4c55a621b2127aa2c55cf95))))
(br 191
(br 127
(k 5 7 0xa70c362a4d0d1f686ce4a2a8309106498a9282c563841d057721)
(br 169
(k 5 7 0x5159113f051be4153f370405ef454263a21275a7e4341)
(br 181
(k 5 7 0x11d1375063b451117da83090734f9df21145535bf15)
(k 6 9 0x14920b4520a292a2b9ee62533d516d3590ed829153b5f74d0c53a475a031da28a8b7e534114d506c2454a0b7e521ee9f37e6f83))))
(br 179
(br 111
(k 5 8 0x1290734f9acf701cd8b15cb9ef530d54a67a2531da0e0c514738a89b29a7330e5b0b)
(k 5 6 0x30c8ebdc469062cedaadbac85b3e4244246ebb1458ebaf1ebf))
(k 6 8 0xc4c743dd8a15cf7a9866c44a58969d58b1dc1b7c7b915a987bc7706ef08294f11b2893a995123b2d6f8a700cceec549b0dd6ff)))))
(br 165
(br 175
(br 134
(k 5 7 0x2b6212d313665acf2e7f0ff1fe63a19663ada6a70e6415d654dfe93)
(br 138
(k 4 5 0x934243d5dac713629ce724dd6d5)
(br 144
(k 6 8 0x10926284a6c68a12eb21224dd7531eac70adcb53db8853a6c34a5eebbcb5482a9a29a93a98a894d50a9de6ff)
(k 4 6 0xff26224c49b55d660dff2d074b54ff96a7b09))))
(br 151
(br 195
(br 178
(k 6 9 0x126730b3b6b2aeb23a485fe5987b9cc809fe5463a93a98eb69d341d6c549966212eb69af4049d4642a77f9d6f3)
(k 4 5 0x1feba8bd536f361161c49795469b6d))
(k 6 9 0x29a7329a7f9d693137cb96d4749be5de75b0c6498ef69d9f09d395267b8d3cfd34e634f090cfa4d8a77c85ff73))
(k 5 8 0x222ef083a9b7c79ab618afb344629a2bf498a8a4cf354d4eff04dd4dbf67)))
(br 123
(k 6 10 0x4bed637ece3ed0523b37a9858bd51d5ac4dd3e34e5f5b59f3e7305050969d6c698d394dae5e9b1455463abf9de4865eeb)
(br 117
(br 195
(br 175
(k 5 7 0x1434be9aa4c54354ff88a1b2d1a21a7064a4ff39cfe2125071751539414b4c5a1254d452721)
(k 6 7 0x63c4768a54642ff50c23b378a8d329c9bd46425050509682d94476d32fa2d4ca0880d362a3550d9692f43450d5180c768b67))
(br 201
(k 6 7 0x90d54a0a722cab6d06435b14528b09b494528b51a08a8d06a77f25a4e6a66a92d2863cea3458e882d4e1b67)
(br 179
(k 3 5 0x2d2a89bed52870d)
(br 175
(k 5 7 0x26f4d129a6b34a1943210758a941bacb47f90d968a172ce49684c6e74d90888dce1b51)
(k 5 7 0xff50c7fa721fe8ed46825545b6434197951242ff0544bf8f61cbe6f5b)))))
(br 111
(k 6 8 0x15f2124e5ff53306b590bb3abe212a0a8b9742ea673073a6ece1fc56e82475092824ea1345b3d4ce793)
(br 132
(k 4 5 0x15f14e9797ec31de6acfe57d4e9b)
(k 6 8 0x10b3e44dd212ed0b74cbc12194dae5e4e494c5450539b6941252a0ce71721afbd4a28ef0c394cbed626c97b0ea71d))))))))
(br 151
(br 144
(br 117
(br 104
(k 6 10 0x5ea8cbf2cc2cd62528f325abb1495946223a731d32ca426f5b8e8c30adadb4e2aff0c59689b937b2aaa75314a58e97f1dc52a35ea9d)
(br 132
(k 6 7 0x1674d17e808b30e6bfa6b943968269bd440462d6c5997f49a5c74586c6596963de862eb29356b72d)
(br 97
(k 5 9 0x2b6f5137404595282c8a1429ab431475b2fb142b68b85afc5ae160c59bd8c15d4d26b3)
(br 160
(br 69
(k 4 6 0xadb1477adc50cb19cad3ada16bf)
(br 62
(k 5 7 0x163aaa86ef2bea5ad7492861eaf724ec7370e5b696fc0835b4ca31de2f4bb2fa4ec75b)
(k 6 8 0xe93d477490e5428b379cdc5b942ef0e91ad5a3d542146856297c7a9d250949119b1cdd663958a6f)))
(k 4 5 0x15b0bf31d0c4dcc60ecfa42ce6b3)))))
(br 165
(br 127
(br 121
(k 5 7 0xbbb797cb98c131eb6772f20be2b142394be23b9979ad9f6a7)
(br 112
(k 4 6 0x54c0db5b56b4c28d4e230ad2fce629d4773)
(br 94
(k 4 5 0x29c1767d49ba46282fab5a6e5)
(br 166
(k 6 9 0x53d856f30ed32b7630bb266c224cb7a8c5556a730bb498e69914e5f97663208d3548ef1ded142472beceb73)
(k 4 5 0x18b6d2c6a88bf69df429dca0c62fdcd7795)))))
(br 77
(k 6 8 0x202f51093a9fc325a631a9c8590132ede475d25050977d3429e020be809d4ad74af47a8f54355a64a3ae1)
(br 167
(k 6 9 0xb1a03795156d2127a976ad9d44b4a2a1b6d848a366817cd349d94506dab2d6dea992b614e37b291d3954a66af43947a9f6ca1df0d85886a8eb6e1)
(br 177
(br 57
(k 6 10 0xb3126cb1962b621b34f5386f224cb30ae49b2f0eb50b7bd6b741202545962cd010f3b0b2ede5beb709)
(br 47
(k 4 5 0x334f52f2b58bd3cccb371eb0d)
(br 37
(k 5 9 0xadcdc2ce130121a85ab6ef1e629a4c9e7093e86998cb9bcd4a3bd9a3bdc2a7)
(k 5 7 0x2d4a2b9449a7429d26d50a7749df0d15a1967b3eb84658a73f85d98ddea5))))
(br 57
(br 197
(br 173
(k 4 6 0x4348e9ea848fb569414249bbed96f3)
(k 6 7 0x7ddb42ce03611967dd54384be196e15985a952cb798c1202b30b555596f33fdbc8e95f196f37a8266e679b2e1293))
(k 5 5 0x3d49f0f37ad043cd965bd0b59ad4668e57a87ab2de642c869fdc2fb))
(k 4 5 0x334708cd384cb371c30d))))))
(br 129
(br 122
(k 6 9 0x2e60bf4fa3a73b59ac3886b3ecbe08d2f9aec6a1a4c53ee6b5929285411e650cdec6a715aa08a2a84b59b9f6f7)
(k 6 8 0x1d30910184d14749ce424e194864c245667264b0def0d1e64d869d142f94ee7619c31514e949291a2f328a94b9eab1d))
(br 123
(br 97
(k 5 8 0x25a5bd8d4a61ac912986ce44e9aaa9c045e9c31d)
(br 77
(k 3 4 0x2034328a96a3af3)
(k 6 11 0x14354c69a9452ce4386f61bd4642c8ed4da621a7a9f46598aa18a3a78f353a943154ee1b192c8e9c214162d0dea5f11d708c57a8c9d3c79d8e1273)))
(br 105
(br 177
(k 5 9 0x9b9ac1f9297ca9c394f51eaad26e823d5a231d4ef302b5caff2f8e53a6b70b)
(br 189
(k 5 8 0xe118a64a6c7488eba4cec3a9a9c79830deb393cc2fdc27fb95f75b29e0e57dbfeb70b)
(k 5 6 0x2174f1ca85dac2a2ff358e54dc7f9867149870a6c33b0d4f53)))
(br 99
(k 6 8 0xbb53bcd530a751a6cb98cb79aa67312d74b0c729f24dd19a984dbe41b93635586e913661bd68623309109394f5538f565d05e763)
(br 177
(k 6 9 0x1dbfcc31de0bed518ca352886bbd9a0be1dca71dba58743053c254a1de2fcb59a4655b06ad3632506b6a725a4b5158c9adfef3)
(k 3 5 0xcd0c542dd2c32b6ff))))))))
(br 138
(br 129
(br 83
(k 6 9 0x28a61c3452963618a52964f509b1a6c1a739a98c50c6d3b1b0c9234d374a50d2fdf42fc5fb19630671fd4d368b)
(br 93
(k 4 5 0xdceb1d6bf23a5ad736185ad0dd65f)
(k 6 8 0x1415ad43076cc66f5321269d14a9ad6a28d3080d7d3709a59fc5687a9876329672e2cbe17e5fa182faa6733ac69880c2461cbef55fd8cd693)))
(br 169
(br 165
(k 6 8 0x1c331554bc899386da61cb3316aa424eb2129bcb9fc3fc9b1fecd51966a7036d570eaf8b0aab8757c660ed659ccff45876b2cea93)
(br 117
(k 6 9 0x12680d353716745034cd739addec34c5e866b3837c64ef3aacd2763155889a239c8ca7aa1db41ccd75b3885f8d78f39d2a30c59c26036f)
(k 6 8 0x464212ff8cdbc538a76187f0d177a4dfe13961d6c61a9ef630c7386b4a94d384e2ffb78709ac29c7ee908e9ad2653bbec6d3)))
(br 179
(k 6 8 0x26c425225284a662a51e6cd2f82b4efa0bcda7632d62836350d021caad314a19c44f48cd055a62d6c17b41b1bbdaaeb)
(br 134
(br 165
(br 209
(k 5 9 0xa315a488e729ad1258ace1c4c4eb7d28a5657d98de51a2fb0951d8cbeab23d69b391614c612e5)
(k 5 8 0xef7faf4e1109515ff431fed317da6909a29595f66363166345a77b))
(k 4 4 0x1a7452b6b1d343bec743))
(k 5 5 0x34cc7bac59939698ff79d2ca58988b375d2ddae5)))))
(br 136
(br 112
(k 6 8 0x34c619da0eda9d55cb3928a514a29e4515db29a9bdc3ee7b09137a28fe315ee2965f17a8b545091537dcf54f03)
(br 94
(br 150
(k 4 6 0x3fceb14b7f8d175bbc3bdff0d056b55d767)
(k 6 9 0x5fd663b4b08ca52aad4e7a8694b565538ece45be9640e6e40c72bad7e42c30def37212ef6987fab5f745))
(br 148
(k 5 7 0x4f5510953167a86ce44e6a639cd5262346aaed81d1434ece1ef4f334a1bfe1b2d)
(br 175
(k 6 7 0x52ca58a1c3439d4deecd27ab384c6c745a9c249ea8a3549eac345bd8d5516ce354e51a25fbb6a6eb)
(br 202
(k 5 8 0x50c3b68a229636653b0325a9ea8b7b25a4b58ea2d9c16b2d619ff0d)
(k 6 10 0x14512d86b14e525a869d472bb440e7a3ec61a9d01a2d4c86881cf4564cd86cb58a72aaa199b1c0d7b27b67a2df4335a2425ca30e1b65))))))
(br 140
(br 150
(k 6 8 0x2c74d52d4f0ed75b94699431d34d75874d0d8e47653670a1c043572af384a9e2d74b2df438ed24b286adf4585fe84d957a2aab1bfe530d)
(br 156
(k 6 8 0x52d5117ad32ca8e9371da80b1dc2e51651cc7e9c22963a81a991d24e1af71da8e94929b539b9feeb)
(br 132
(br 165
(k 4 6 0x1e6b33fc7ea3a167014769b5311da4a9b0d)
(k 6 8 0xadbacc715b79d2461c2ce028edbe9b53079aec59bae9a5358e0bb749ef4d8683dd7a3037570cf45b6ca6894f3356f52d36a763))
(k 6 9 0xa9b1ca9b4c23b29a48a6bb48123b29a9bdc8e82cab3a4c754d9b8a6c761a0ffa4976bd11da9d35fb4b))))
(br 142
(br 165
(br 164
(k 6 9 0x2cc3f54eff166eb29e84a6c13753b7e6cbb1422de9ba99095545fa12a7bf6ca14e7bd940fd376fb5b84599fef3)
(k 6 9 0x29aa2d94f7109b28a7356a253e03030d3db6a2b7a6ead8acd6cb5b869f7b1da5beaa59476bde6f53))
(br 150
(k 5 7 0x26e526535b2de58e52544b1ca6ce30cb52d6adbae934304a5a355b1af612975d6e92f3)
(br 155
(k 4 6 0x1432b61cad32c6eb14f62bdea739)
(br 115
(k 4 6 0x68d14151b683b53d8e0729)
(k 6 9 0x384a9ad69b27281d3c629d2c30252a7a2d4e9e0a781ab78f9e8a9d1693090c93ccd54a60618aeb40c1c2a781b4e8b55)))))
(br 134
(k 6 7 0x5a4e72ec286f7af9cec907fd26163dc7a97763a1cb496955122c5ac99a7f8d32c30b29aacc0deb39)
(k 5 8 0x9c97b0a0d8da76716faad265af525a1eb2d64a72fd)))))))
(br 155
(br 144
(br 127
(br 165
(k 6 10 0xa716334eb6344bf0f956b15263cc5f926e153d946f95ba7829d4625a7562526c529ed3b28a7b5c745e4de1c38741860e2c2c6a56067a8ee1d2753)
(br 117
(k 5 7 0xd1106c3b1a4c03351deea6314bf115a0c66c6a70a7bd97916dc4d06c75b)
(k 5 9 0xe5c0ad5c7532a67d820ec635bef0654c709e763499413457b1f649d8eb6d317b06753e1ea6df)))
(br 142
(br 162
(k 5 8 0x27cefb2a9ea09572aeace1e878f1637582f4af6fa185f8dfa1dbe963bde76b)
(br 96
(k 5 7 0x384a1b0cbf0f7a9b7c1c2888eb83a587bdeea74f)
(br 52
(k 6 8 0x386c7530e78f0f9a98556876fb5afc25279d55a256c709e763a0bbc25b83a59873dea6df16f152699c383a586fdeea74f)
(br 195
(k 5 8 0x1632ae75ac7430df1bf6fb58556e238475446cb4fc1d2c4f853dfd7e3ddbf53)
(k 5 7 0x2a7411a61ef7ba9d3c968ef698bf3bd4fb19537bdac1a67bbbe8213e3a4df4b54e9f5b)))))
(br 148
(br 167
(k 4 5 0x2d69c95afb19a5edbf53)
(k 6 7 0x1390f59cd056b0ad7a8b1dfcc975afc75858bd5a23ac56bd682ef15a272f5c090d2721cd5af51869c992ebb68315d7050f7a9c3453bd6b2df))
(br 136
(k 6 9 0xbf1532bb7c7b862d8462a1438d8b714c8f782a7c3cd3e6fb349e84f4436b1864f6ca631f755628ef0794fbee1ae1)
(br 130
(br 175
(k 5 7 0x14ecd384505ee30dbf4318e7abcc56d4ea0ad65043f5f9beeb)
(k 6 9 0x1d6bd2de2fc9fb1db4ad83d4df83a58eb5f86f6f98f2965f6ae53c9ea0e0d3f5901fbad7e404759bdbe3dccd3853f53))
(k 5 7 0xa7669c33d27a18ae5708be96fb6d0cb9abe27f07037a8e513ee128a2c73dafbd5e741))))))
(br 142
(br 150
(br 184
(br 111
(k 4 6 0x7f9015b47bc67074b06195f0624c49a8dff43)
(k 6 9 0x50a9450a5250c88d2eab87085d2dff6b0abd5616a18f9404a6c66f23fed6c31115f879de5ded110b5f9deed))
(k 6 9 0xff51d5c316dfa1a9629f652b74d77e143ff0653dca1db0b77decb1afa0c13b69f4b58eb2a682bafc3b7074f10b61bfed749))
(br 138
(br 169
(k 6 10 0x77daec7710c314edf52cf2505ca162ff69e1c41453af5fe22cb1a4dbe691314a4e15fbb452d635f9636f9fec1)
(k 6 8 0x34c34ddf7b2863a877a0b6ba28bd4a5824a5db491de514c57f858dfeebad8c73ac619fed385860ddabf0a7b5bfe9771))
(br 156
(br 111
(k 5 8 0x1632c743062bdee2a1e0c7f8ae0e645e1d6330526415ef53)
(k 6 8 0xaf4b0fd699ef0b10b1ef537e9bc758519bdeeef0a152861a95ee0f7a9a96732974f7ea7c6994b34dca19cd3394b1d05d6ff))
(br 162
(br 117
(k 6 9 0x216c7dc41e6d214d2bdbed656f1e5d2e2df1418585c5d2572ded6ef0b2de56ba4856dc4a5d34a6de6025c682ff)
(k 5 6 0x8cdec216b7dae974914fa59e61c3730c337d3c39bbe16f7))
(k 6 10 0x76d25430ae4f9367fd4c1266fa78b32b38354dbe56531306a68d3536637b1ff531fe2f45ad7b73182146a11839db280fa7560e96d783a7d25fb4b)))))
(br 140
(br 127
(k 6 11 0x3bcf337c4b45ac2eca22a96dc69aa9d2c82856c368a12951906a724c80893b19e430ec68b0bf61b4e2a24c61c2e5aeb)
(br 117
(k 6 8 0x504a98b3b1c1529064ad616ef2c61cb4582896a1ac53265240616bf06f829634b652093b1c1464ca6bedf)
(br 112
(k 5 6 0x27aa6bdc42e9281d14728df3190b27d4b39202778e558ddb15)
(br 152
(k 6 11 0x10b2169f1e6ef0b154dee948a7bde16cd02875f7bd14c0ce43cad72d888fd2a715948f785a6c8588ad4ec63de06c3)
(k 5 7 0x4b5393b49cbdc74886c45057bd1457e0a888fd17185aa6f7a78a2bdc7bd4c54def114a6c6cd)))))
(br 148
(br 138
(br 177
(k 6 8 0x649919cbac0aeafbd60654dd6bf0e1378a9b14e12b9711270354c81d0ebedf1551f63872343868b12a47db4e92ff)
(br 156
(k 4 5 0x37cef286ff18269e043fdf63ff0f6d)
(k 6 10 0xff3047f95798dc42c55a5ed577f9532f76f30f571ea52acb2d2ae60a5a9116255dfeadb69535bd5798d543ad415f9be07b6925a60d5dfec9)))
(br 134
(br 156
(k 5 7 0x1bf4f1beb1953a7b346fbaca18df6194f85bd4ada8634ec6ff)
(k 6 9 0x7a9d6bf2a6df0c5354f564bf457cf75552210b7abdc7ac0d5b5110bb5ab63ae8634c9bb187db4d431ff634883eee26fbd4cd569932d))
(k 6 8 0x2e2829fb510fb7a992077b59f6f5aacb4283577f8f7a7ce41c2df8183bd8b3d9c82b430d8b637fdc65b11)))
(br 150
(br 136
(br 127
(k 5 6 0x50d0b2d67db4cdf0b5b8862dc526131568c572dae174b)
(k 5 9 0xbf1daef37ca68489924fdae1a31cbf37ee2c31f20f3ab9ee3debf71216f94f9713edbecd))
(k 4 5 0x297010a4d8ebf0529b0b))
(k 6 9 0x52c54c708ebafd8ddb4105aee34b608a5bfda70b0e5bd965818b5ac7450d342ed7551de7fd2ee231f695ed571bf633a47fd2ea711))))))
(br 148
(br 167
(br 111
(br 83
(k 5 9 0x5e9458ca2c3de1b630739fe433b8be15a4317d2625879424aea3)
(k 6 10 0x232b33445198ead04dc7415c7f1dd8d661dc7f0ee2b9d5460792432d51b144b546ad2f81fd611c61ab317a59b4425a698e8f590ab5076d146ef))
(br 123
(k 5 8 0x1eb391936315a28d2a0c386b8cadb68ad5397cef)
(br 171
(k 4 5 0x21c28dceef25a2cb2d5c546ff)
(br 177
(k 5 8 0x3e6dae39697c4365aff0f957e5a1d2e707ac352a1ea710e2ad1eac5b6cb4bebb)
(k 5 7 0x4b547832f95c41bfc2436d9692d25ae912d42edaf52f8849099695c84b9ddebb)))))
(br 175
(br 111
(br 83
(k 4 6 0x8b28c9c946c9bfc265069cbac0d564c261b63)
(k 6 10 0x28c2456628d538aa4228eb67118e9eb0660cfe1d27fd8d2628d537b9530613298f2114658d670db68759476f121b892d516ab93ada0c519d6ef))
(br 119
(k 4 6 0x15710ef7083aa85dc254196992eb)
(br 127
(k 5 7 0x255c70911651906ab909b1b1c16a73c46e2212914e61aeb)
(br 95
(k 5 6 0x58cbb16d4f5eb03103b89039e92121b09b7aa6eb)
(k 6 8 0x58c58bd475873a5b63d1b443dd9a2c5d76b20a2edea3d62b4125a0b57aa0eaa0c2db6c72d39d7621af538d9309)))))
(br 183
(br 127
(k 6 9 0x22b41062a8e1aad88edc50d53b7c2b415d7a83292f34583ee5a790792ba0d4621b092da436932db1b1c4163a416724348b8a97143612eb)
(br 119
(k 4 6 0x28dbe870c5709098699232682eb)
(br 111
(br 83
(k 4 6 0x16307741bac1f38fb19197595cb18b320dd6e7)
(br 173
(k 4 6 0x24c4188597d8642c5f51a1c12d46e7)
(k 6 8 0x7593661b9c5f8d6872c63f9633495c15e422b4878585724c25aad2ba8f1e5f17e56b0622b631d7211470dc7aa683)))
(k 6 10 0xb1b1c1a207d9a7acb509b186317c4aacd0ebb28229d41829ceeb2c61f215deb630b57aa1d7627aa9c751521b2110daac25d6bf))))
(br 171
(br 127
(k 6 8 0x5b496c2c15a836f864cb451d561237efb0d115386834905741885bad86504b1cb58e4e4a089b15a836fcb41930d7188ecb4c962c254771)
(br 111
(k 6 8 0xe95398c4d90b14e7775a0cc1992454ef1d6a7a087590bb6a0cef9695c388858aea32a6bf41a1c42d5b388c3186b3418848978f26c41bad4ee7)
(k 5 7 0x19353306570a74d8a77590917b552a654d04ae2ab095050f8f282ef)))
(k 5 7 0x1151097c9eabb1413eec7033bcad8be4d89b30dce0a31dd8d0edf)))))
(br 150
(br 175
(br 136
(br 127
(k 4 6 0x14b099426da2f4c577a8c4c916c7)
(br 117
(k 4 5 0x2cc2cda27f1a2a09aaef1762edde344fe3b)
(k 6 9 0x22cb502749763688e32034558d3e18ef938d4b3de9ecd0c520c51a54a78bb43a7cbfb689bad85bcfb4538d4f21ddf09)))
(k 5 7 0x4fd2682293417f838ec67fd260b1509b849f231c7ab5682354a4c34b78b7daeb680d160b21))
(br 183
(br 142
(k 6 9 0x30c4c4e2424c3b38df0a5b8c260277d9437ee23be8339282485712feb61e63136ba59367fa49633fddeb50a0d9d21c1921809df4f)
(br 160
(k 5 6 0x16752431dfe3bf0a4c509b3c443a4c5849053cdeb21)
(br 166
(k 5 9 0x101525ff1901fde7095156a7b8f9a7c84404fe4257e16e87779ff11)
(k 5 9 0x2e37d6155b080bfe322fc51a16ff31e2650586acf6d29f0103e90eb584bbe2365))))
(br 167
(br 142
(k 5 8 0x52ecf6507f9c705a8acb6d0bdb2bbca6a4238cc1b1ecf01)
(k 6 10 0x48477d0417d86849fea68b9aed570e33fec7851852fac2a8ec6b9c3428eaea5d9eca2aa72d2c2ec9ee8f0a2f36d90d8ed711))
(br 171
(br 160
(k 4 6 0x7fb8d6710930731b3c4427daa7fc7484a3b21)
(br 178
(k 6 11 0xd131509439d61c7716197e0752bbadde3bcc30b5b8c25ff11145b3830cef37e03450e2425de15adf80bfee31d)
(k 4 5 0x1010c34fb54c70df858c52b602ff)))
(br 111
(k 4 6 0xa0d8e1715080a04762da776a98f1d)
(k 6 9 0x1c741186c70ce358b31d91d42caeeb1aaa0a3a638bb85824deb0ba589d43442e8a8695dd6bf11d52ec615b8e8d188e3dd6ef))))))
(br 152
(br 140
(br 83
(k 5 7 0x23adf23aa6aa6b8bfc5d5097fd7c3dd03889038e91d6f86fdbcb8d2dff4f)
(k 6 8 0x2b463a1abf216df2227fd7c3fd5b4f2825f90b6f96360c63aecf7af8ffa787bc450b10ba78f7afa7c4561aa6b7cb7bff4695))
(br 142
(k 6 8 0xff1713adf47f859e9b956f8b6b7c90ae2a4dbed62d49e9c2a74069f4b2065c56740e961c36f55e2b41)
(k 6 7 0x57e7a1cafb28b5fa6be4a5945536df0b22257d59a590b445f6304f3136c713e77b8c396de2fce3abbfe8315)))
(br 144
(br 156
(k 6 8 0x5048730ca0bbcdf29623a7f3be823ac75b7ea76f1ce2178d1c783ac8c723ae3a08f729d01a9d3c5b6820e7b1b362218a334fe9d4360b5f)
(br 175
(k 5 6 0xc939ea6f916f4e8eb3d5ab41155708a775864b161311)
(br 167
(k 5 7 0xa6889a0be4a08c9a597619a99738efaac44778f5a5877d554b649cf1d)
(br 183
(k 6 8 0x1550fe3dde74d1d684815d4f555f8eb77c443ac7795cb8b9c29d125eafeaa1bf831d62b9cf6ba5c74a98f5053bad3a893f9be355df41)
(k 3 6 0x1bea73beea38ec741)))))
(br 167
(k 5 7 0x13d3445a82fad68238cbd73db4ef153b79c237cb8d2e0aa7)
(k 6 9 0xc730c86bacef0b6b0d26df28211626d534ea9dbe7790552c56ee3417fd5c729a239d4e778c3105b8de462d93b8d05fe504ef119459534ea9dbf6f))))))))))))))

private theorem redBits75 : ∀ x : Fin 218, Bit 0x2000000000000000000000800003000000008000000000000000000 x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 75] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blueBits75 : ∀ x : Fin 218, Bit 0xa000000000000000000000800000000000000000 x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159, 71, 157] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 75000000 in
private theorem closed135 : ClosedState 218 (0x2000000000000000000008800003000000000000000000000000000, 0xa000000000000000000008800000000000000000) :=
(br 155
(br 73
(br 99
(br 92
(k 6 8 0x12586bdcf320a41682e918a2a449cf29f82dc44e9159883c982ed868a97494c3cd8a1d3273860aa1)
(br 82
(k 5 7 0x113311faa126230542cb073278ce12f4acf250b04eec5)
(k 6 8 0x1f49b1cc9ea11223f5c6244435fae16581dae19393d7eb119625a4f9388ec6e261facb70986142e331536a9)))
(br 79
(br 82
(k 6 9 0x8193c6186d10a819ee619f4be8b20616a3a4b33cae6c617259b0e36670672c8270c56499cbe2b4f74acee73)
(br 60
(k 6 9 0x17e5c9cc5f8b34883ec8e3b9635999d732706f90c733b8b933a6cc18f9172eda6876c9e0a2e46fad5c2c3)
(br 126
(k 5 6 0x5f17e7329a5960b27060d4e3a9b0a4aa71d5697ee1)
(k 6 9 0x12d1aa76a1a62c9c8aa9e1e66793ae40ed1fc44f9a6b0c868431ccee3b4cee1116093dae9ac322a86888c9d2576b844355))))
(br 95
(br 43
(k 6 8 0x1131c23be4a1f31d3856a61b4cb18a9d8dc20faed89986df09b9888dd344dca63a3074b137531f276cadc273)
(br 67
(k 4 5 0x2623e6268b2b60b570ab47673)
(br 39
(k 6 7 0x2f44d98c49ea62c6d6226edc78fc0e12cad5f22a67376b3cb5aa68999e1df1d0d54886570be6ee27)
(k 5 8 0x3e4b58d5bb86a9d2b5245a61d28540d1633c8ecbce637))))
(br 103
(br 67
(k 4 6 0xad2ceca3ed05a99a4769f6f9)
(br 59
(k 5 7 0x2b4b9111568b55c9cc3f63a37c3e6ee7370d8c54d5a5c94b988a9b7e3a9b2a64763713)
(k 6 8 0x46e261369d1bb7c8b070b2c9b5688eb2c56a6d727303861a4916a2d49e651cd5a105a6a352f475725f)))
(br 111
(br 55
(k 5 9 0x2f63a23ac51de7d18262956a6eb1829b23a60ca8a976370a26cb11b043a9be424e43a9bad66c3)
(k 5 8 0x630dc430737cb2c70a4e8995c3ed6b658b8b2cb18f24c8a53ad7a1f2b51f27913aceee67))
(k 6 9 0x16f0b5a9ce411aad183a6ad4e6cb054dd654d724f5989c9525912959a145f1295c9bd862d4b916333acdde87))))))
(br 103
(br 69
(k 5 8 0x14b4a52f39d8cd33cc0a65fd4ce61daf31725fd4eee16ed11a265a94749e6b9b185fd4d371d)
(br 77
(br 111
(k 5 8 0x58d1329689dac4753e2e49f3996344c769fb1d37810d06474e6ad2e43b6268eaccef53)
(k 6 8 0x25ee12ab131f279cc42fea672834dc32b7b95b19b6379c9463897a3b633cc2fdc35339bb4b19531fa86b4dc229ad352c94d8e62fb))
(br 79
(br 57
(k 6 9 0x17723625fa3a5acc1d37768d6ba59f7630e95691147505525215cbcc2fcb3938e197874ae41f4e941ab4bf2327eace3b53)
(k 5 8 0x2193110d0eb32c61c3632a65c88f276f97b02bc9dbf4b278ad1053cae58e83))
(br 67
(k 5 7 0x2e4b98e13b97249da27316a928e139afc3ecf794905133650f794d4cd212acd44df2b3)
(k 6 8 0x1bd8c2449d6689d1da6fa463a7344c2188c91ce61a6b19ccee1c3252a6735f92510c4cb1c8e9da474f31d54a1f2cd385274c9cd6e83)))))
(br 123
(br 79
(br 142
(k 5 9 0x17c172629bec676a4a73163a5839dac314ae33d8de69b2ae20c62acea6c3)
(k 6 9 0xa90fb54d4488a923bcfdacb349283cc96f27d942121a4a336512fa8a8325b18569737924afb0a53990549536c5b6b8415341b18b1cbe9731))
(br 67
(k 6 8 0x18f1d76b07599b29a98cd50494d4cd226c8db35f2b3011dadf62b238c5c94ed7052d7418d81736d54c151916d828d386ca6a6c3)
(k 5 7 0x34ca998607f1d30e5e3145ae9eb930cde13d36c7)))
(br 113
(br 79
(br 142
(k 5 7 0xc508b4569a56c58ea66770bbc16779a9bf41ceb618a73336c6f3)
(br 151
(k 4 7 0x2c6cd2c731018efd33d8d36484e6e1)
(k 6 9 0x125534619535659a46cfd70c14989c238531268269a2b9068ae5162b4e6a9468cd30cad2c492a2a2a5a2b9418ad40d15334f311)))
(k 6 9 0x28239acc264fb2f833d4c7e1dc50bf65e0bc5f2de508fc178508fcef2f1059ca2a8e986464c55c9bd16c7))
(br 43
(br 193
(k 6 9 0x113129b1a961cb4b799cc7081f3638eb7e963e626bf04c60711227295fa1c8185f99c959cd861cde621c7eb84f3a0839d2c1a36539bce3a9f)
(br 91
(k 6 8 0x1031423356a3b54b8183865f032d6f3b19cc799772d74b12707f1db5bcce6830b930d96152f32982a572529ccc341875d8c476d6f30c5b1c0d368b)
(k 6 7 0x16b26c2c90a19c50b4cc60a25339889dcca5ddca5a276b418d352c506622d4ed75c0c2537b76c4d36bf)))
(br 173
(br 33
(br 121
(k 5 8 0x284a613246b14a13b9cc38532475428305cc746158ae12d229e77b196396b34e69f)
(br 105
(k 5 7 0x1d63f1d6870e623a93a849941adc31c8a932bf1f90e9b)
(br 169
(k 5 9 0x5a45a5d68b2d2e51813af1f510c7bd83b55593dec605833924f51bb84e5371d0bf39b871e83)
(k 5 8 0x1de3a9f2228eddd2f07c9dd834bd3f2b070c753e5b9be95959504aca3aa0e7408dda75c96ee83))))
(k 5 8 0x4e6a71d2a612f58b4dd6059a99ccd3439532ef791d6e941afc698d341869bad16b7))
(k 0 0 0x0)))))))
(br 156
(br 169
(br 89
(br 123
(k 4 6 0x3449eb0c829934f12f619a276bac27d871d)
(br 103
(k 5 7 0xedaadecfd24abb8ed4dc7437dd2525f32704eb7dd2345f313)
(br 113
(k 2 2 0x9f24e43)
(br 73
(k 5 7 0x5cb0493927d590d1b09d46dde7f2364f84097351305ceeb15175a9610232bac3b4ce62b0e36df)
(k 6 10 0x1da474ed77875d2c899d71b6f8f93b45e88693abd10f292285ec7692ef0b7bba4e3b429dbd778dbaf567f)))))
(br 77
(br 137
(k 5 7 0x6737c07ee931516b7086264938195b07ee345b1ccf)
(br 167
(k 0 0 0x0)
(br 142
(k 5 6 0x76d244f87ec959f670e952862c95fb231862d5db2f)
(br 172
(k 5 8 0x719f62749eaaa7176cbca08a192c8c5c860aa29f34c8634caab84c34987db859f2b)
(k 5 8 0x1252aa24d8269cac82856bb6aa56e4b23182282d3958544a0b4eb65049f49cac76cbf02eb)))))
(br 79
(br 65
(k 5 7 0x12b0e652d0e48d875907bd2ce661c754f3565955b60aa327)
(br 41
(k 5 8 0xb93148da84284e6285c238d875920a284b917250ddce63f5871d53c39874a4d823a6a327)
(k 6 8 0x24ce30e33d91649ceb30ce729526471ee819c620621c9c2e582eb49875cac344875115a2d58a9323acf0ad2e6b28ebdce677)))
(br 91
(br 65
(k 5 6 0x2b415da24cc3422c57548cf52ba416aa98ea1a3ddfaa1)
(k 6 8 0xf71a2509ec6999e2b6c53f869d6ccf3d8b95cd1304356a1a62d6d16770a53b9720f7398eb45a644596a9d6287b875b14fe731ee4e9ed4253))
(br 97
(k 5 8 0xf70a163b8c0eac5948b9828676f8a10a145b8d8e9310620cb23ad2614c5ca4ce37392948dee87)
(k 6 8 0x28410e9d4191d44ceead10e3b64e89ae42e6ee294569ce3aa78569d21dc875b0a57eb8e2618a50a441dd8aa51418e9da20ca64151d50ae526c7))))))
(br 165
(br 141
(k 5 10 0x2a31d19e43abe1961be4f94ccb2fc76ef8311d20a53e3b73bbacc4c6de5c49ec86ef23)
(br 134
(k 5 9 0x12575c143de632f0ad8910ea46baea37340eee464b88acae69eb7d47071d)
(br 99
(br 197
(k 5 7 0x1ec734f88edbc659725145bcc0a6734f8468a31d0b92f996e14587bc948ebb53723)
(k 5 8 0x23e2ce8391a6c9892536976499677bddc2db838ed3c4869e4bee65dd4f798476b77726e476f))
(br 92
(br 183
(k 5 7 0x47460c857311d5bbcc828b78ec8c1cc3b54a7f4e83ac758220deeb3)
(br 197
(k 6 8 0x22c8fa6c2953e33c8724a3b51a23b515aa7d76f31253982a6cf1d4f876a9537230fbc189d6782aad4c15d9eeb3)
(br 57
(k 4 5 0x24ca4a747696d8ed44b389a529a2f7)
(br 29
(k 4 4 0x11d14f73a74689ce27d76c1)
(k 6 8 0x651e61fd666f23a26e062ede68d13633cf768845b3cf716e7f529768327a4946e24c97c0c47ecf23529ce18ac15457657)))))
(k 4 5 0x16ee12467ecc414a83525671d)))))
(br 173
(br 113
(k 5 11 0xc70c77081fcc7bbaeca08ef316ee9f0e9a0a4a9b8e8bb89c8c44d216391d4fcbd27)
(br 134
(k 4 9 0x12b00aabb4b4e663c9f06931252ddd6d3)
(br 148
(br 91
(k 4 7 0x24ab975b4cf312bbfa9ec7a5f1312589a4f23)
(br 93
(k 6 9 0x830e649d7225a836397c47d2a3f542459551beaaa4aa10ca31d42c5499dc778e9679ce7f12791a3e87)
(k 5 7 0x74c4c49d9e44d8e930eb958ed4bde61a78f53d2f89a469b)))
(br 183
(k 6 10 0x49ccb11d91a269b08ed0646b719e3cd131db234d8778ef139ce7f11f41a1c62942775d839bcc68c8d6eb908ed3e263b48ed0646c7)
(k 6 10 0x1718e89f97bcc5dc4c27b2724a68c753e0ed8ea95372322606f0433dd425339a7c495c24963a9b2b25063a89a2e46c7)))))
(br 167
(br 141
(k 6 8 0x2cd5544c1db7baa9f34d0f961b27410bb699c61c36dc98b338c5bdbef6546e71d1f20c3a8a960a23e71dee535f)
(br 137
(k 6 8 0x71c742ede7290e79487189b2ec4eacedf1dbbdec96a4a0bbb7b7c37d26c78e81bd26c738e821cf0520a8eba49ebe65383)
(k 4 5 0x4b48689f8e8acb04bbc7ef703)))
(br 171
(br 145
(k 6 10 0x23b1f0b58ea0b491ee76c9498a420fe44da639acc8ea6ece4c48ea0b675cdbc928df49eab29171525863f4989fdce59c7ecc53ee3)
(k 5 7 0x8ea7c4db1686a537b13e252df89c9c1a75f88a1a1d69316689e3c24cebb68c3acd7e532b))
(br 175
(br 145
(br 172
(k 5 8 0x4f555829fb95071bf6aad11059e903656aadf0c74a6cf25)
(k 5 8 0x17d92d2471d541f36f629113e65a534cad55fa4064b311519ea923b490e2c96deeab27))
(br 149
(k 6 8 0xdf5a55125b411a6c72b29793d82c348685cb4c69baeda39c399d77334c6396e6fb0eb3291c275905b99663ada61f25da7c73a4d871b)
(k 4 7 0x159039b3c0e6c386a7df7730a9d5892d658327)))
(k 6 8 0xcf459f773059b459e38d4163c4c172cf1da4db1ede27ce771c8c9e925a8815ccf69a6d8e131b9b074d8683e4e9aac4c3b5c2a8d66532b)))))))
(br 158
(br 141
(br 169
(br 89
(br 148
(br 183
(k 6 9 0x679cc1424f19ca63dce687050ae2ed678cd16ec37b9ec37c3258b09759fa285da7f067679be226cf21287158fd3f9de93)
(k 5 6 0x42702b6d5c44f0e3bcfdbf877a1477b36af750fd67839b1a592327ea15ef63))
(k 6 8 0x2e5252d48caf42a2ed126eb9287bb0e3f051266794a5bc49af4f73a6431d1da8e99e1875914252c75ef23))
(k 6 9 0x6293e5f9cc3d8829cd3e3ad272b0b73d9160ef429bebf49c4c5c8df0f75a9513f5525ca1d8612989a1c89a4d7e16a5f972731da7bb0d3e53))
(br 167
(k 5 8 0x61c141deb32dd7a82c7452c87598768877796e7fb783f7169f718b338d7723)
(br 171
(k 6 10 0x11d18729037942c3aca8230c90e2c59d8e3a1ce7e8bf54d8c77c4c8794e3c13f2b82892acd0d1de5e99f218eddc4a424c9f77c764383)
(k 6 8 0x1590eba6e1c49b0f8f0126efc0a144c4e63faa683770506628ec8ede50424ec6544546c67359c74989518ec8eef4b))))
(br 113
(br 79
(k 6 9 0x2f6554e721a075311da984956a24b0328d3466a64a0bcec72f15f6195f988a8d4d5b8e882846aecf3bacb4335fa4b577691160ab835dd469f23)
(k 5 7 0x15b246b324648d86870b30febb938b391bbc22a8ba992343853ce723598544fda7c8d76e7))
(br 134
(br 145
(br 97
(k 4 6 0x53d6f2917e5ca1ca8c7cbb)
(br 167
(k 6 9 0x39c1363f37cfeb31d26989b23e3f9f4993985cdbd16b70fe47dce1de7f7ea7c5451d33476ae482292912e6f2bb)
(k 6 9 0x3a4ef5cc9c779cf1d1de9389b8ede456ce90b33f95b5da464e27ca9a96918e8938e6ad2e47cacd9adf1366784188356ea2bb0b9a48b9a8a7e4eed)))
(br 151
(k 5 9 0x1770949ca99092135340ec79115bb4a4e33d2b1a44256607f59c252a4657353b1e043eeb331)
(br 142
(k 5 8 0xc08f7a8d4c58e07270c097a76d8eee5342b8df13e4c275be12784d353e41c1949556a74b)
(br 148
(k 6 8 0x4dc26af5313a0fefbb1ab727069d9c6fd7ed22623de12b32623de129b10969baeae10ad3153848b366bf41667f6fd7ec72b)
(k 6 8 0x16342697270a125469b564e57c6fd8d872b0cd0b3aac2657531538fa5612371048e0e96246bf515664f05)))))
(br 106
(br 79
(br 169
(k 5 6 0xc0d4491ab67f0fd2991d41bdc978a58e92b82a4ca8a9e3dce94163b1f)
(br 197
(k 6 11 0xa27310e073a0a3a5510ec15dd2c2eebe17673b3b0c274e6177411215083facd6b1da5bccaf873a5c0c1fe9e1fe4e30d323143fc9de63de0b23)
(br 211
(k 5 8 0x546bf2b0fe24e5e1ee431267b9ce576324e0e213ab339d7e2233493c169a125bbbce3b4b)
(br 204
(br 57
(br 145
(k 5 7 0x186f9444a5a3e3a4fd28d3466a645dbcc3dd8705)
(br 165
(k 5 8 0x283570a5a0d3c2ed661ce4315ec62ede7770509542a90c145723b3b8a54182aa951f2ed675f)
(k 5 8 0x7da5f6316775a4f5b20a0bbafe0d6657c3b69ab3e0d862629792f1fd3499416c72b)))
(br 43
(k 5 8 0x14bc1c752f2c658e9f2312b618838187ed9c1fd076391944a5a1c66976f3)
(br 29
(k 5 8 0x20c33c7c93021c9e4624f2314fc1d54e7a589320c43acec67f05f16a712a923968469fd82bb)
(k 6 11 0x15510659ac658d23cd876c9ef610655d55295674b24f23c1923ad9fc52d06f72621fc299dd8a40d7e1fd66bb))))
(br 57
(br 165
(k 5 8 0x16753c20cb3bdb26cbd7c5469e1dcb314a83afe0c48cbbbdace33b414964377)
(k 5 8 0x58c59de658e4f5b101144993ce8210298ae5d20feb316a5fd6cf723))
(br 29
(k 5 8 0x25f631ce5d99a61c8c166739fcbb5c86fa759a176c1acdd74b)
(k 6 9 0x5c88759887aa9ce1666116667529fc52bdc798a62a34b59aec978a7a0e46203232894b4388319b552ede657)))))))
(br 91
(br 80
(br 63
(k 6 10 0x2cd63106450b33087739889be4658ab213182f226a994c54dcab31728337d0474ad4475cb251252e56641a26ed)
(br 67
(k 3 5 0x49c875b3dc2b4e71f)
(k 6 10 0x47c164de3b50a48c489cf4124630df34d12329288ed13b2530cc658d5b04f2294e0a7b17247d2b698414de252571fd8ce683)))
(br 78
(k 5 9 0x1bcd32268b0bf448ee34cbf3e8ad1d6b337d04414de6997f250bf7c9eec31d23959621d5ab5)
(br 82
(k 6 9 0x1211672f0ee41963484b339d042475f4198c1232b9cd061166108d979014864673288b32c661a0cc74d24248ca492893d05f247e5287)
(k 5 9 0x22c729f3413b43b57221d5a15a5cc7c5c964c33b5220de831ee74ae498b2d16a9))))
(br 95
(k 6 9 0x24c871bf1d0bd4a5261de6fa445d869ba652935684d4a542b904e958874aeae4aea7130552469550845a85da13a45a85f2c3)
(br 89
(br 111
(k 6 8 0x24c8f9266f07cc9e3e5d953499dc918733aea624c27bb8b514b52926830f649a86be0f65ea5466a7475a4cde7f)
(k 6 9 0x13a833e96a1f925504ed16a9d2a69337893439fc254eb8f831a0aeb4994b1d649dbcbb3b85066275d2d0ee7))
(k 5 6 0x3bc3f4b96fb0c52890ae4fe438e729476ae4899233bab5bebb)))))
(br 148
(br 147
(br 177
(k 5 6 0xf359b3c3f4ed5fe46bf1e6106571dacf3987cc8c65bccfeb7)
(k 6 10 0x30c41b042df65c181df093e6cb83ab862be4edafc4cb487cadede1f2b7176dfafc8c5f9a60c584be4aa942ed8986faecb7ade475b))
(br 149
(br 177
(k 6 9 0x1fb314247b99e166b775854def0918aebc0a143f66216e3fc14ed75aa45987f33d36df0733f8df1667f2becf4d8f7172629fd6ecd)
(br 171
(k 6 9 0x30c34d361f36589e3c61849c4f4626c2b6dab3c5d7c167091866f8ef84e06ca0679153649c2513ba8ad181628a959a4edb53)
(k 5 8 0x44d5b2db5f2b244c1d72f69a2709ad8a0c146299a6fc26bf69)))
(br 145
(br 167
(k 5 6 0x595671de2cb2196dbcaf9655c5fb631f20feef2eece41466bf6e369)
(k 5 9 0x30d31076da43bddb6fad8edafc4c2cdee9897f0679eeb3c8bf46796f5b1f20ceb376d7d9b63))
(br 151
(k 6 9 0x2ea44ef75b159bd91359eb7692ce32c5047fb78bf49a6e060731fede4999e9b10a888a9c8884db4849752d5da951dab9c0acea763)
(k 5 7 0x3e4b4bccdf2f63151669b9c4d98a2ec334d3379fd66ef1360f962c2421d86212ed4dd5ea71f)))))
(br 92
(br 169
(br 137
(k 3 4 0x8ec85571da4399f51)
(br 115
(k 5 6 0x92d0462a4b1128218b7188a1c486462cc8f8fe9ba0af4296eb95a3f05)
(br 82
(k 5 8 0x12b46450c94849514269aaccbc4869f231d705142779ee3a4a282874a0d7a424e93b59f1d)
(k 5 9 0x1590b576c244450595a5eeb02d4bd88a0b2b17b2f759114be1237))))
(br 183
(br 145
(k 6 9 0xbd282e50c5295d2226bf093af682b772c742f69e17ae5a0c0453d311f466dd52a62820d76a9274468e743a6d6b1122305)
(k 6 9 0xa7c752f02d59eb3798506a232eb30397d8c34cf397d6c5455956e5f13222282e9444f78e95f60d038f862c4460dd279c76434b))
(br 197
(br 165
(k 6 8 0xe741460eef1d10521d774123a57e830305aa7d768294f09f3edde3a0c55a91abb2de82f316757d812694f1662d4a14fd9d5f5294f2f5cf23)
(br 173
(k 5 8 0x13ef344c29e414be8737ee249ece127749a64323)
(k 6 10 0x1232d32b2462ee5751092cbd23b4913069b9c82aee5769a085ee5f1324a97a2267cac52a2723a8d7c1fd1f39e474f0495a6afc465757)))
(br 29
(br 137
(k 3 5 0xc1acd5757d5b)
(br 115
(k 4 5 0x50453e4711296978ef91af505)
(k 6 7 0x10ebf2cca5a4c59eb691967a5a6c5984aad53e48d1f4d84dd6c759234dd2f2e4d29eaf8768b574c8eb615a4fb041e6b54fc2696bb)))
(br 43
(k 6 7 0x12f29f1329a5a69f2323a798f329a81a6e5e0a593a0c9b91d8cb18bb798f38e8b38bb79ddcabe0e825dd632222ecf6748f3a0d9e474b)
(br 15
(br 143
(k 3 4 0x48cc191d81a474b)
(br 89
(k 5 8 0x3dd6af329e53f07130bba7893a265ddeebe294cf0a952bdec7230bb1da1fc6ea5419cf4b)
(k 5 7 0x79a469f11d91a6c4252593aec5296a52e2b3113e26cfe295ee10ea51e629a7d76c5)))
(br 165
(k 6 8 0x29a55e838314db188d177410fa49c75e7771622ece7889014460b5f13a728769c4b7cc8bf2ecf6748a7a1c5dbce8323)
(k 5 8 0x12f033d4a9319e9b79d8c3ce5f5b0b3e0e9e0f669a94bbaf8b33dc268e952b3ec614facba6b723))))))))
(br 169
(br 64
(br 95
(k 5 7 0x2e9223b49b1d0ba1fc9aeb0ef8ed544587699f5197a5713)
(br 89
(br 63
(k 5 10 0xaa07f4d33ce643d8c7b9df1d0a1668ab8f6cd2897a6790f09212768a152bac219d713)
(k 5 8 0x4bcce931cf1f2c63f4ce84a26cf10520d424a90526895c25fa4043389939a0d4af7))
(k 5 8 0x24cfa2dc5b97b093add29b0cd0ed4fb0df6a1052c753e23a759cc9b5b844d0e5326d86c5)))
(br 137
(k 4 6 0x5bd7b55c1f29933e5e10cb7a2e4751)
(k 6 10 0x4ac8ec8d4b23aafc8462882cad2f759116691f4be12e70b3ac92b4be12fd11d7492116349041946824948390a24e907f41c0566505213bd8aa5)))
(br 145
(k 5 9 0x5448ede43f6c63f69658e4e56e3b41166df0b53f9ce1fd6640498bbc294ff215bd3c2b9eec3)
(br 165
(k 4 6 0x30681c7c849e688a822b6a4c245bd063b21)
(k 6 10 0x28363848425ca633f5417ca0a03facde76356e3b2702cd9f13bd913ad826ccbccc0c4259e5fd9ec72f))))))))))
(br 160
(br 141
(br 149
(br 175
(k 6 10 0x1667361a7c3d93ebb01f363629cc39484be4e6cb5b9761cc8fbad13599fc5d8e11d7054f98e1ddce93)
(k 6 10 0x24eeb7f30387105bc885baddc0e15dd6e732ccfe1d6b37b9054c45f9fc7e9c2424e15dc70dff0285063db6fe60caade6eea949d8c42449b86ef4b))
(br 169
(br 146
(k 5 8 0x899d6b30bf6f9552845fea294b14a652ca910575b7d66931863b5c31f)
(br 148
(k 6 11 0x47d6e730bf49c4c498876185beda875f94c185b7c76921ee549bec9d7c899ee8fe3c2e5ef7f23e1e47ea1c6fa7dbeda58c4769277dbeaab3)
(k 3 4 0x16f23b49084acedf55)))
(br 165
(k 5 8 0x524932cc2deb765823acbb8e0d26475673116f1fb7198a9232cb316f6f2ee9f23)
(br 167
(br 145
(k 4 5 0xb30fdb4b8c1fd661967f5bdbc7eb26bb)
(br 181
(k 5 8 0x3b0c749c4c749a627c18a4b542877bae58653050c1427b1c9f5484fc7576e3)
(k 5 7 0xb3384f924b215c41670596e4c48571a8ad25fd7937ec64b45b6c6b4d241f36d96c87275f)))
(k 6 11 0x4aa9a96811d7eb5454b96f33126232f3126287c1d56e223a89d564218f7e8f74283fde47eca5536310e252875f93e13ec35ddae9357)))))
(br 148
(br 149
(br 177
(k 6 9 0x285fb25424a6820d6295296eb312aa5b5d61fab77083f69b4920b6d0ed70c97028516d0feed7592570aa426eb62ccfedf)
(k 5 8 0xafc141aabacc5fa5b60a3acfd92da41d76d0ef55769fa1d63acbb89bb64b51))
(br 145
(k 6 8 0x98c2474cb525292a6913167b1b864a3855117727aabb40c095363b3b864a2cea69712c767bad5e62fd)
(br 151
(k 5 9 0xa49552265fd9d494ea436b093b383ba4f5581d8c4245a58f13b3a92456435b)
(br 147
(br 169
(k 4 5 0x534a6e144669b4f0b58ea2b492df55)
(k 6 8 0x772dd775f157b392da7e0c37c6f21eaa22755af8639765bbcc3f8c349c4e9f6b292aa8b37d8cb1bc65adde763))
(k 6 9 0x15345aa41ce4130d932195356d16df0c2da6be1de43d5c7c83b76d4706bb1e6ab85fbacf3ad90523b571198ed46a71f)))))
(br 113
(br 145
(br 93
(k 5 7 0x10e26284a1ee2fd2b641b1c4769e4251dad85aba58a59dfa9f)
(k 6 10 0x7e92d54a6c430c78e80d2c3a795798a7d528b0fd39c9f13f93ab8b330d712644fbcc3bd0e4fe0c4fe4e9e1c262dbc1fa6cab91dc0a7eb673))
(br 151
(k 5 8 0xc745d9c1c2734f8e181870b1e276b0e18aa4224ac727e0763027a6d8e4f84552db3b1e275b)
(k 5 9 0xc51772d2dea88f3ab903a9c7c2c75359976103a983f0831795c6f1e673b1a4d8f27)))
(br 106
(br 169
(br 147
(k 4 7 0xed92d9ea2935bcaa839ba5723b64b1f)
(k 6 10 0x1b8ff6759bad274b23b1f2a27b9098f8a8aa475d2d272b24a2df6323ead81fadedf4fa688ebbc61bf57b23))
(br 183
(br 145
(k 5 8 0x425fb5515798cb4f310918b1d4891d5c986bd2060c545b1cb1a4ebc986bfb395b1ca74d56434d)
(k 5 8 0x15faa849bcd03a783cd9755b1c9c2cec63ccebadcbcad83e6be97b06b358e634b))
(br 197
(br 63
(k 6 8 0x9792593c0c0a7274fbcc79d6c59976afa5f1324a24a9f799312cf2559d2c17b854869e13f21ad89f2f6cf23)
(br 93
(k 5 7 0x1ec2cf1397a968b23e3b4f344e4e1ceb3a5a1c8183c91ab97995f11d8c98a7ed2d669f)
(k 5 6 0x14ce69f29ea5a1c48d164bc4fc8c875b1a630d0e30c3ade67b206918b9799cd3f1f)))
(br 204
(br 43
(br 167
(k 5 7 0xed3bc7f231135d91361a1c8e9cebd1762458e2e555172792ed3ef3)
(br 179
(k 6 9 0x14b58cc90916391d58c1ce4e9d4fbcc2fc8a4eaf477865a4d8e24ca5ac67f5f892a744bec61ccc349e463f18a9393af34fd342ee9687)
(k 5 7 0x2c6125bbbae9652d3147eaf79032e4f6bab9274aec755)))
(br 57
(br 173
(k 4 6 0x1252561729f799a6eb23309)
(br 149
(k 5 7 0x15f2be53663792beb1d544169a969ee1dc5fa0c3e65a7ea7d762a32d5352767)
(br 165
(k 5 7 0xf90bbc953175de42e64a8ed3c496fa49448e3f31a6860577a8c963b67)
(k 6 8 0x834fa07570534f8cb8184fc7c937dc9d2f2061969393d8c1651f8b34c85da7de74fc18b7264b33dec723))))
(br 99
(k 4 7 0x1972744c8088ebdd1f98a443157649a94c3)
(br 29
(br 73
(k 5 7 0x22640ec72f0bb40ed640ec7270b93fa9e2e64e4c52743d2c2fd772b)
(br 93
(k 5 7 0x2e52a4c9fc24f03b5ab6a5a1c2fcb33c8fe0795cbccee9f)
(k 5 7 0x1d6b727c5f96e52d66166674fc7c2e462a756e48c7b20d3e05cc9ec61bc79a5a7d667f)))
(br 93
(k 6 8 0x21c16522770e78f8f398ae4769f2bf1160a589a1cf2296533f9233bb14918b9958af925a7e0c4969f771d643d9e96b3)
(br 143
(k 4 4 0x43afca5adc958afe0e96b3)
(k 6 9 0x2e4872dc8a891a7dbe43226b188317252ace9624b6529779cd881c8c2cece98c9c92a634bc1892d2eb67f1315b93e2de96f7)))))))
(br 184
(k 4 6 0x1312aa58d8629f630a54a91d5cdad5327)
(br 179
(k 6 10 0x4b6af4f0bb5a69eab893d5f0723127abdacb4aaf5b2b656e5e4564f631e61e6c51d6ef9288abce4e49c629cc42527a6a9458d27a6ae6474b)
(k 6 8 0x556076356c2f56bb4ab62d6c1d3c4c52579dde9785163297799291f25a2e63ae9ad849ed691d5cb2d8c44d1d56d6eab21)))))))
(br 99
(br 183
(br 145
(k 6 8 0x32c384ae3b4fd5d8e50fd429ca6f5ba0c5d9634b51d98aaa2f27bd36b68b072ade3e2aa98a9f4d065bf662aab84ae9b)
(k 6 8 0x2cea4c76c64751581d2c24ec61fb6381879a2c9b20731a5cbc15a455725fd4d0658c58d07030769d2b941d4d2727))
(br 169
(br 143
(k 5 7 0x29e2f5ba0c14d5094ce6554414c090e4e7941a7c496a20ed92c7462d7e969b)
(k 5 7 0x12b48c24b7791d446289f95bdc2bebbb86962b70514b5cbb6560a6b90b976c5424b4db3d464e93))
(br 197
(k 5 8 0x27c1ccdf9188eaf26fc8c875b1030b3c7697234d9034fc7c1e6734f8f344d16bb)
(br 204
(br 173
(k 6 10 0x125022e46df2a6a248e963026f9532505dd6722c96469bb1b8448d2f37ec7090fda88933e470bf6d313)
(br 165
(k 6 12 0x3cc92a2b31131a68bb24d4a16749bb40e52764b6b1e5265dbcd73271ee8f9195252b4c4315e72549b84a4879b169e17792d4426c9f91c7ecf1d)
(br 177
(k 5 6 0x72a0c8eaca9f206196f3938e5172ed95a4c3f6564ad52f7)
(k 6 8 0x93d37365a551c1cac9398669d7c3ce5a3151f16e5453f8391d3caa95124e619a75f958a8c0c496a3270f349c4e9e3850344e5f6b))))
(br 165
(k 6 8 0xb69fb3107ebdcf998a9459e4e247255e849dac3163a3164a792ede6b924a456621fa952a49f5f892a3a5d37d720de4fd9d8ae1)
(k 6 8 0x79a4c21281a4ec72f25ab191f23e5d9635452727b589f106bb47e474f0a4acf13978bbd4444ecea7da4c78a9b3d8e475b))))))
(br 92
(br 169
(br 146
(k 6 9 0x2fddb792be3ae9a2ddc351070a85da385f61daa5142794f887415ce932be17edfa8d6ca79c24741be9b70a4eedab95f24f67a594d386a31f)
(br 145
(k 4 6 0x42484bb4779d2528ef5e8b7525c31d)
(k 6 9 0x20a14c8ca0ddb4d119b3a93151494994f29b49b78833b441ba63f1d18d2b656ce1bbac693d3427dc25e55b75db60b2b)))
(br 183
(br 145
(k 6 8 0x1061290b94b38ed2947e234ed1bd5943880b4ca7bbd275ecb47482969ae9ad86887f62d3c2dd8b5bbc8ef5c4749debd1753cb86631d)
(k 5 6 0x262a78932067fb1c9c4c6c634cf3adcbc59e2a444f78e890c565f4b))
(br 197
(br 173
(k 4 7 0x4b41769fa5a5ef344ca5a4a5465b23)
(br 143
(k 4 8 0x243254fbcc27ce7032a3232bf2b092d9e474b)
(k 6 8 0x29661a1c23b5139a7c24aedbc88724ae1a892b22a3b64ae1089b862abdcb84eadc9f17a3b50eb3c19fc24a76a7de627e0a1e689c9c79d2d0ebb)))
(br 43
(br 165
(k 5 6 0x18a9f79c742eb6798c54908e1a490348c4fbcecf25)
(k 6 9 0x49e9a60e9e1034dc7c8ea4b9317653d3f83abc8c978f340c79a072744e9f6b29e5365e60c81a4e4f63))
(br 29
(br 173
(k 5 7 0x11f23f250935e9e72f212425ca27ca910ebb9682ed3ef38e870d9e4b23)
(br 143
(k 4 6 0x476e2b3d5cabdac81870d9e474b)
(k 6 8 0x9292576de5512d659d27a5e5c2ceed4e9234fe0c3cc60a5a874a8abacf231e74b4faec29f6b58e4e9792f0ee9f39e9693)))
(br 15
(br 173
(k 5 7 0x4bc92c8c97bec1e72f17723b3ae2c51775c4a5d9e471f)
(k 6 8 0x495db7954455e4ea5a9f830c1c8e9e2ccf3a5aec293579191d49696f709b60eae55ed65aca7e0e971f))
(br 121
(k 4 5 0x8714b7ba3eb71a214d769f)
(k 6 8 0x63c58e4eed2c72f1024954a205db23125b38b1c9dda2b767978ed395259194458e4e1db25a5837cb52591a1c455254764e4943cc7646e1))))))))
(br 169
(br 64
(br 147
(k 5 8 0x92d441dabf1de75ace2a1db25a8a4c474bfa49df6f1d2534a6e142fddb914a8eda4a4b1f)
(k 6 9 0x105b39d74b0ed8ec7c0eda697b25166405267bab70575876bf6132b2b224b5b898fd1fae9848bf1dec50ef628fc77af63b23))
(br 146
(k 6 8 0x17e80de45f94d41567510eb18649d7eedbc875d2c0a5d62fddb27a8a4c75a26226dfa8d6c93a3b1f)
(k 6 8 0x3b4849db4d2aafd0f73f4a22b6fd5e9c31d29a769fa2a54b82cac49a3e5552a24e261c217f6fa6c769327)))
(k 6 7 0x56c81ac63aeb72f2061fb035b83fb2c1fe06bfb1c9c3f4a4c76634b2b64b70a32c7ec060655496a3b5b90859986e70fe2b839c252743afecf23))))))))
(br 164
(br 151
(br 165
(br 134
(k 5 8 0x1c28b1c2e50b3af8bf27cbe3350905bdbe06e139ddc849235e93124709af90370a6c27eb727)
(k 5 7 0x20659c745be3ab911d769554c4799ca555db9992b1c4dae624f25af8b31fa3b5098ea6edf53))
(br 169
(br 147
(k 5 7 0x2e4bf299ec0e65367873ada7c7184f9cd9eb329a38d8e2cd9e1cc769fd7e93)
(br 168
(k 5 7 0x3f440e27250ed5f96f59942324569f469965494f6a1708932cc7c92576a6d9f1d)
(k 6 9 0xacb85094951d0f786a3ac324a09f26dee3aeb0b3535da4261a5941664ee55db13928b31fac31c230ce289a14385db550e176b946796260c963b69)))
(br 173
(br 113
(k 3 4 0x8690d92b1c5463a9f)
(br 134
(k 4 6 0x1698eaee21369335360edc0a7e4f23)
(br 148
(k 4 6 0x75b4c47536f30aac7525a88babb65b13)
(br 99
(k 5 8 0x9db3964769e6899f439612e912d848e127c798fb6717f551fa4fa864b992276f)
(k 5 7 0x8eb4c5fc4c3ee4a3ec3e475212463034d84ac4e64b424d7e5bb96deb9)))))
(br 181
(br 144
(k 4 6 0x424e61c6734f869c3536fb070aee7330e1b03)
(br 168
(k 5 7 0x4a41c69f6189b69bec7191db78ed47553130fd94889bb64a09d294623fca63b03)
(k 5 7 0x2f3592aa4d95256555b7c4c1137ca3b6faa8958e189b1c70b8c81c36cb69)))
(br 175
(k 5 8 0x4fb2c9b2520cf4ed96df130b796dcc5a536b983dd36c7436f7232532b)
(k 5 9 0x26c0fe3bacc3b4fe9b678bb26d8f130c789977b4dcc25ab5496f2b2aa323))))))
(br 149
(br 148
(br 177
(k 6 10 0x1f6e14c41f6fd7085b60a76bac24a9b7db870285092b85fa16670975daa92622ddd71515a989554c53616ef733d66cd)
(k 5 7 0xc08b76684dc564353113555da7ed443b6b298986126e731ebf7583fb9c768ed2bafe2757))
(k 6 7 0x5dc61d7c729db230c3989632af59125b2a3f5f82c6c2c689bb64a7c8e11c36556c709d7211d6638d15cc560b53))
(br 150
(br 145
(br 147
(k 5 6 0x1510c3768bb7cca44a5da435f21637ba68bf27eaf5b)
(br 84
(k 6 9 0x8ea369488dc76a220b1d1db291ef1b226e3bdd5cac90198a275f0fe3b576544c74a63e1054fd7dc74f)
(br 102
(k 5 6 0x27cb7adbbc5f4acdee3e415719490549484deeb75f)
(k 6 8 0x5dee75710d38eaf5b23a89913ada9e7f0add469eb70b3ab929436b6d3262899a631ce3468f93a56f5f))))
(br 147
(k 4 6 0x55d5f08eb8cb78b3b8ca5e7632bf5b)
(br 167
(k 6 8 0x1290f947652f356caf90517263ddcb7dae3a3a454c1653130b71865cd360a1fd515be3a61471c7ce994831d8666c1482ca6bf1b)
(k 5 7 0x152416deb1e3c186cb82d7c22c9f5a85fc75295884993e5337dac09f61dae363ceb71f))))
(br 145
(k 5 7 0x4069e1c72784d342ec63c7ce3a7c74a689b708cd536132517633dca594b517ebb7c8a7b8ddf0d)
(br 142
(k 6 9 0xc78b7e0579b5c6c4fad65cc5c94c4fb8e374f14fb88b7b947090da8c96ee17d5dd2679d451f0bd3870a3f4e181dbed74b)
(k 4 7 0x2c7270aabf4e5abc6cf30fd8da4e3f69f29))))))
(br 152
(br 166
(br 151
(k 6 9 0x1234ac5eea367092df6021e681aef6da88b9c24fbb7d2c3356f91a964850d3ccebbf94bb6875dbece21b651aa71d4486ca64b63)
(br 145
(br 129
(k 4 7 0x4756ae5186fd06fb0dfb29163a7b1c495cb0d)
(br 63
(br 167
(k 4 6 0x167485830fd4fd5c3a56e77dbc2ccb8adedf63)
(k 6 9 0x1d22c76f7eb7cb389f296bda6c5f93f27ab865adc9f21c5893ea5a6ebe1aab30b36ac0414ad5749eeb91e6cbb1c2455d3e55d4b4d90d59ec725))
(br 74
(k 6 10 0xcb14f3f63686a7c4a5ee3bccf3dede9b09f0c34ddbcae679097ba741fb090d539a7c6397e61dbcae4959e5d8abc95097ba0c494b79d27bc26cf1f)
(br 184
(br 19
(k 5 6 0x21cc3abde45a8fd49d3f0913e8f877a86deaa8e35bdfb4f)
(k 5 8 0xb3d2c1c6c5396f23f52721a7984d5c4743c9fb9bb7d3c3f4b7c9e1258c26d8e43dbe9e3d))
(k 4 5 0x3bc26ddf4f11d30ede49ecb57)))))
(br 165
(br 121
(k 3 4 0x2a2d512784a4b7d)
(br 142
(k 4 5 0x8dbe4b6bac3ae065beeedf0869fdef25)
(k 6 9 0xb1ad62d4fb0b586c270632c35706b321a485276adab633f861612425cb1b07dacd9a84b545cea22136db7c352a31e06f9)))
(br 149
(k 6 9 0x668c3a89831f66fa56c61755463ec3cc8256c6bad942d4fe2344dad52b5186859b342af9530b0e36f90c51bf0d3f8669365a9876b0fdb1bed2b29)
(br 147
(k 5 7 0x39425357818a8b54a8df52979dac3f83fc365218ef90fdb5ca6061ab0921325167654a5e763)
(k 6 8 0x4a44a6076b0ef32c61ad77110d929fe3a0e76b073b78b366c2414d6d30b0df31b20655ed62df7b0e377dad290b3b7ae647c7faf8efb5be6374f))))))
(br 165
(br 142
(br 146
(k 4 6 0x183103b5ab31f063b96f62db77b39773861b51)
(k 6 7 0xe117eb6bacb6c0c4350646cf365972d10cfbb89b8f841937771d2b9b7b7c1c31f1e61cac770d459617a70dbc728f35bd647b9c22d6e579d45734f))
(br 145
(br 146
(k 5 6 0xd5b4c44b3911b4df43f50dc28436ef8347ef759)
(k 6 8 0x1595c48b2dedf424b7a3e849775f4b8a13011be23771a78d584dbdfb550d5be8a7dd6b21fb5915f1968dbabe6a30d))
(k 6 9 0x16b0c7166d5bd96d57ecf252b23ed8e5ad596ac547e8ac921bec957224325638599272b08aa035992aab216a859d7d691258ad661b2f)))
(br 145
(br 168
(br 193
(k 5 7 0x349ccae49cfeb70733f90d93a069f0794f886a5486ae73a2d4869f6ea4364abb)
(k 6 9 0x17d5971a1655d57767487224947eb84436fa2eecb290fd5dd7f0b73090d7d3e59e3e24aa9718bad6494d96df8b))
(br 180
(k 6 7 0x3bc9f10db28fd94aec5f6f24365207359c3493dc6cae31a386965c2877d557db3862c756507ed54e9cee2ee36f)
(br 178
(k 5 7 0x94893acf067f55c295de38ca50c9d9e5abbafdd410e7f0e694adc96a6ddf6f)
(k 6 9 0x4b5252028fdd41df7586a3a3bc3bf2b674865b6f2b231ce31c6bbc1a528f9770b1a4f997edf43be435911d236fdc5dc6df55))))
(k 5 9 0x96d956b40d1f1f68dca45453e2d679d46062e471bbc599c624c2cc9377dbd7a2d69370dde371d))))
(br 151
(br 166
(br 146
(br 177
(br 123
(k 3 3 0x4843cacd0d)
(k 6 10 0x8b0f6b7121b296da8893bb57e0a8d9d96f33b58e93065e65aa868eb5b8eb5f83857eed12149bcd8f5b1217983865254656a176b3ce3))
(br 165
(k 5 7 0x2f24acf3cbd7c67c4fbceb77b15b5f6423ae0777084c86ef73)
(k 6 8 0x17648def7b4ac9588098769b98bbbdd9c1e721bd8eb31c79ca4e3a8d6c49eb62c501b49030edbcc9ea353)))
(br 173
(br 132
(k 6 9 0x21acb2e52614ab12eab94db3c1967349d262eab94db1c869d25a97648c90bcc93d4d729f1f68ca022e449b55d23e6f2bf)
(k 5 8 0x7cc74136a686c643863216e2fa45d209386ca4798e186c65722a6eb2528cb857eed09f70a4efb))
(br 170
(k 6 10 0x71d9465b336fb1c841c495b1ca4a9de42029f719d6c3070ca6c615ae1b69191c3294abb41375321b4b70a4efb)
(br 149
(k 4 5 0x7dc84869695446190d76d8edb29)
(br 140
(k 6 10 0x14b1f68097b332546fec4dbeca38cf71d62fd376fc7d4c7589b0b976a4c49afc0eb59c9cf258dc69f21293b3ea7670476d35361aee3cec773)
(k 4 6 0x93ca44a722b105a6a6b1a6e52e1))))))
(br 170
(k 5 6 0xa8c74565c30d086b864b2b23a4958e1d7256a87db861b211260e6cfc5ae6406df53)
(br 168
(k 5 7 0xb59533d96395c9423b533ce321c2c71e6d53175392db44964225725919e75b)
(k 6 9 0x395f70d10d84c743862a3f4e1b2859c5459909be8bd384f23859365b69212137d1c30d54ef2284f33ed2b2c679c84386c691c36b725))))
(k 0 0 0x0))))))))

private theorem redBits135 : ∀ x : Fin 218, Bit 0x2000000000000000000008800003000000000000000000000000000 x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 135] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blueBits135 : ∀ x : Fin 218, Bit 0xa000000000000000000008800000000000000000 x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159, 71, 157, 75] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 75000000 in
private theorem closed67 : ClosedState 218 (0x2000000000000000000000800003000000000080000000000000000, 0xa000008000000000000008800000000000000000) :=
(br 155
(br 123
(br 79
(br 65
(br 33
(k 5 9 0xb51665ae0459982fd1361c8b5a089893c27bb427870b06af255074615acd539e42d4a923572d1)
(k 5 6 0x1031f74b1f6778c12c8d1142b9799cc13b055c9e6a3))
(br 125
(br 199
(k 4 6 0x1519887393c8c709237ad6c5ee4353)
(k 6 8 0x5a88ca9ac62c96b58d0a54c518388b2b339d8c477f1252fa86adb2182870c86221364f29c28cb242a46475f))
(br 145
(br 60
(k 4 6 0xee599cd03073a28b976a4acd0e61cd6727)
(br 80
(k 5 7 0x1363f4d64317230cb92f8e230cd68b0a968892b3492c0492aa4025647a73)
(k 5 7 0xa6d04938ed5c8b9c08b9528a32cda2b524e18b413b54a7e839b140bd1661965a28d)))
(br 15
(br 90
(k 5 7 0x1e66b0d6b31364f03cc0d36598d53590c10ceea3)
(br 80
(k 6 8 0x3b82b9e4488939650a775982ea44d643153a08acace16159608b342d071e1db410c38d927a9c16be73)
(k 5 7 0x4345286766acc8698a0eed129c1dc86c38ca34a094e315415ac599e586c9)))
(br 90
(k 5 8 0x44485a831b354a5a740bea3334864da962e31949459c85e6b9)
(k 5 7 0xa6a1a3eae433572b306a90d862428da2d7230c57216b9ae6328d16661ad626293be682c9))))))
(br 103
(br 89
(br 124
(k 4 6 0x12715a2d4d3a78a5ad64ae116acd)
(br 133
(k 4 5 0x86dc49290d5089128d0739119495c2e5)
(k 6 9 0xa18db5f1637da865c6971116ba19e72919a358eb23039a54a388876cc5270e6cd9195c8c89cc652134886a84cd948d13ee4753)))
(br 81
(k 5 8 0x2464e7a927bcb4449c4e45750ca6a64e465ab6174f1f325)
(k 5 7 0x12714f9cca45a90d1f729568f5416a6691c2f9021ab5825e8d33ec509a6572468d42d729b)))
(br 119
(br 89
(k 5 8 0xed0cd32ad4386227c92363142495a7390fda08f992c04a09323e56ac9)
(k 6 9 0x142ad2d438d5a2e45cce5a69b21a2d4d1032ad62249647635688d3e60214191a3448d8ad31f2a0a8672a3))
(br 55
(br 175
(br 97
(k 6 9 0x11943454841ae5430518f1738b828c7c14c63e5a221aa12c6fb94ce4868c57c8a9146a782b244851b828a93064701)
(k 6 9 0xb926c649d68d8c906320daab931486a71398289c91972c16821f7291830509cd3e0b5315382d04d2395391f72346860c9c62b85f2a3))
(br 81
(k 5 6 0x8d8bdc9ea7050fd9cc2c4e4b8af727a98c1ce61729)
(k 6 8 0xf35a9169b060a84a93989112280aa486c30f34d835736c93cd2640d4b418833145490546522c312641ad486a7)))
(k 6 8 0x232f30b8b15e61ac3e24af369a9c4296b14c9b159161530121b0c464818c368c4529c18fb1c71b1a2a0c4529af856571ad8a12de77c1ce616a3)))))
(br 147
(br 81
(br 79
(br 133
(k 5 7 0x15b52c56fb1722ccb27da0c3ecf565a3460df246d0ab5)
(k 6 7 0x40df34d17f7cd04234b5a790d1d43b7dc8c414bbc8c5a234c92c8ef21d6c2ccfa1f2c99288d688d13cd231df1515a59d5d6acf))
(br 103
(br 146
(k 3 5 0x571e6889a50b1eaf9)
(br 167
(k 6 8 0x91bbcf31ea7995c8297131f7b94d4c54cf382890dbd830c1545078f32e468d08288dd22b4569f5eb0b)
(k 5 8 0xf307cbf515488e93cc82be54e2a691a22ef3e491bcd6b79)))
(br 119
(k 5 6 0x2b47cb454f0776890c3f542e31f256da61a2ad3cd6a93)
(br 127
(k 6 8 0xa5d347c90d2b6a6932970b19a52d53a8919b1a9c8a85454e71d7ea650ccb1fa8aa9c8ab8ec74114da583161af914e719a6c6fb)
(br 55
(k 6 9 0x3bd6ce3043aa9053e44a673531f27dc8ea20d2f9b18f95e5418da9c8590620ae93d5227988295ae912321bd4b1bcd4f4f)
(k 4 5 0x38c7a869ce4470b0f334923a090308d1aa7))))))
(br 57
(br 79
(br 133
(k 5 6 0x2d4c597b41d4c1534dbd97b5aefec309cdeefe1538b60e9f23)
(br 103
(k 5 7 0x183a7c8c91d4c5c8b55988c566463052d418531f21c485a687c918bd7f57)
(k 6 8 0x2ccac94c91a0c30ec6b58ffa985fc0cf30b53069f23c19ac4b4a92fc5a284bf2c8a55dc305425f964d61de829ff530e9619da3bd4f68c8c875b)))
(br 95
(k 6 9 0x6b46aa43056a9d069235a2414e9618c31d27cb46c6910f992986c90cf1ac6f5aa4a274a176b9424e825042562269234a0be56a40ca0c8ddaad)
(br 91
(k 5 7 0x1fa7cb8c418a120c238587ea85c74f0f9a984eae4b31183b20d96cf)
(k 6 8 0x2d4fb3bc82879ad45aab4d22b5f2cf30c2d69e9292354c65d8e82075a7a4aef3a42d64a48be59eb3))))
(br 105
(br 95
(k 6 9 0x14f0d088d2e5a1b405d6a3719ec2274861c2a0bd4619a30d48d545ae2207588dad6a13a5a9ac355f2a7a0a4ae5)
(k 6 9 0x2b62a479ad4c535a9c54f1eef3fc2536b63dea5c85c9a45abe5263a4495ca5abe5663945ae52f51eaf316a928e559be54ecf))
(br 117
(k 6 9 0x1064a430d2272c1486a73bc4990621bfc549134e83598c7fdc55a648ff728569ad0b338a1a0c64b0c0e582a754f5740c86bf)
(k 5 7 0x17b41d3c9f12359848eaf0b4f8b7c2c50646599ad7e16f35afe0667)))))
(br 171
(br 95
(br 105
(k 6 9 0x123246446d63d4fda083053a7325aa931f0341d54888a0bd6460a94cbd422606d57cc042a4864d91153890c46d63e64a2a491c0c92a1682e5)
(br 117
(k 5 6 0xa9c9446e8246c8aca4af6f56c8da4a22661c6e0a24652a7)
(br 129
(k 6 8 0x30c89872a6e6235e0c4d8832469b548d76f1520ed35aa5861ac6d10dea731867a8a1d06de3d41798d4e3f5268b)
(k 5 8 0x1876f1ac89844e82a97c8c30e5afc4e0a21467886a991a2c30e0a1f32591862b0c7cb868273))))
(br 79
(br 81
(br 90
(k 5 7 0x40d4129f232464848650cf318a3857243c7d6c56966cf0f58a8ffa5859c6d0b0b)
(k 5 7 0x314c130c22582216b93c87194f85ae507050a919aa7c2d7260b9c628a62cd3231586c9))
(br 129
(k 5 6 0xd7830b9a0b8c20c9ea71863d4c3c192571d7c719231cf074f)
(k 6 8 0x6b0b361c2c2a6825071ee305a973232998639c4159a8d06ba2a85c68b10b59861be5c673959405810a635aa64673)))
(br 103
(br 81
(k 5 8 0xcd3854e2aa70be465bfd6b790d39089b2b8596432346a174f1537a8908638db85f325)
(k 5 7 0x5aacc48d4e8b0b32e54e2ccb5252a7b594b2468d166f92530ba7885b94f51667abe64ad3))
(br 127
(k 5 10 0x948aa5e890d6c3ed30306ca49a17119682b6a69390921a792913da9c8682a3)
(k 5 7 0x1054a47c8f9138231064334923a2a8c24d0b518c1d05230c339ca221a8d4f4f)))))
(br 51
(br 129
(k 6 8 0x1c6186c92828d35856b2461b2e8dafa7c30c546e6a9854b0ebf9735876a6c7689b61aa4a09aedebf)
(br 141
(br 95
(k 5 6 0xc30e154b066b24630e8235dbc8a99f5fd520a980b0edf0b)
(k 6 9 0x85c9442d1a73c5c6598a5cd05461639eb24d359bbc91923359232fec7d05c611b731861c341b9dfe169f))
(br 117
(k 5 7 0x146ff05aa4d0b5189312d5ac2d66ef2422cc85ab62abf)
(k 6 11 0x3ed5b4dbfc5988aa0d522a52572afc0a9c94d54d9ac8a9e6939887ec8d7e7fd8c516462172d4557f6f))))
(br 39
(br 129
(k 6 9 0x44d42e3056a2ca313613172f309d648e55a8835e9bd4f4f05ad3d36324b971842d4421a2c21a0c335062e4b54dd3d4e9f)
(br 117
(k 4 7 0x8d9caa72728b8305425ace616ef0a0c2d46ff)
(br 141
(br 105
(k 3 4 0x10b45c77b242cd9ee5)
(br 81
(k 5 8 0xcd33c41523b98a8c16bf252e6296623bdc3411df171ea3254a38c2df0dc5c8dfb4f)
(k 5 7 0xcf2dc9f06f265923bc9f50acc0cf3ba356e226c533d4e0a72318a29f055cb8d3e8b)))
(br 105
(br 165
(k 5 8 0x2196616f98c4536ef1257c872ace16384b988b3c106485cab50eec512685ae54629ab5a0d36ff)
(k 6 9 0x1151661df5b0b97fc2ccf518cf41ce426eb63ed9e33d4ec90e58594e77891a9c42e2a42cf396dad9f6f))
(k 6 8 0x3451721892cb496ce616ef0e1bc8a6be5211c27ad4e4acf111b288bbf43d62f2d20b21acd3ca69f68b885d969eff)))))
(br 27
(br 183
(br 117
(k 5 8 0x60a0d66ef08b8a919768a094f1b4860a4061632652bf)
(k 6 8 0xbf1637783956ab3678b530d7f1b19e30d135f8a18ad538d6bf81a2c5ca0611796c2c738b539e171b778a6de488d3c5a90ba7c6d9ea3))
(k 6 8 0x12d18396c2d474b11742d471b09339861a628b819030fd265c34b0c381a976369afc1cb4d34517117c1a8e96ff))
(br 103
(k 5 6 0x10b3e566730f568a9e1cb4f8da8c234f95385f15ed629c1fab38592e9ed3)
(br 95
(k 6 7 0x2a4a11ac61c6c2b4b7a0a52eb18630c7375830e462b4e5a09ae068b115759297a8eb3f47e9d763488f523696be6021c4a75ac91d05cad3)
(k 5 7 0x2228ba360ae06a3035be6367e88b1ae06d3050c6ca3718606736346d4e02b2fa8e9e6f)))))))))
(br 161
(br 145
(br 141
(br 128
(br 80
(k 4 6 0xc14fd5caba8ca0bdc31662849ea7f)
(k 6 8 0x14f0cf5189f33d7633cef3392d42445d66f53fb243d44154f573f884d5c61d7c7a9215c6af4f4f8519346777877d3d9e8d))
(br 156
(br 175
(k 4 5 0x4b4aca8b050c36fbd43e4c3b885ddc51aed)
(k 6 9 0x2e6c22ec6185f5dae47692782a9dbe3e4aac85df770bb6f9511c2284bf6148437e7b535c83b67b31538ed3d5df6f))
(br 170
(k 6 9 0x10d0ed2d2abb0e0b7154c29f29668798485c6aee92e2ed93a9c13ca337e9e5dd210c9a7ca5ea4a64eef0cfababf49)
(br 184
(br 93
(k 6 9 0x2fc863d567a31865bf4705082d5f1e25af92caf5afd24bca4e8497e1fb31af8f9234b5a78636fa9c768d217ef524ea2bb60ab9)
(br 79
(k 5 7 0x1ea4c61af91ea5392ac92be3deef532be5393c53893d44bbcf54a49cf305)
(k 6 9 0x22d6e598bd33546ef37c2b8ed5a853a8d1acf08b21afc1fd663e4f55f8cfa48b37790d3f493c154ec9)))
(k 6 9 0x5161a90a9c2fdeb49169a78accf482d96ee5d4c794f65ab827c5dafdeba31faa71eb4907f8687f7abbf1ac9)))))
(br 93
(br 183
(br 134
(k 5 7 0x17d5955b212a72ee49d0953d545696642527ad8ad28d720f90aaed93d443cc254f71)
(br 92
(k 5 8 0x4e445982809e72113176845bd505908ed3064e106ed8485fbd41ed522947651bb65b71)
(br 113
(k 3 5 0x40421371484fea7)
(br 148
(k 6 8 0x1550ed68e14899e767484a0a166190973dc45f8bf898426e2ed212fd5395c79939c2ace5048594b13212a79085f24ead21293d6c52c4c84a9ee265)
(k 4 5 0xfd53e147c8c19c9e7211d2899514254f71)))))
(br 147
(br 113
(k 0 0 0x0)
(br 43
(k 6 8 0x172c190d076b9c7a7c2a49fb3967c783d4ed5cd96aecf0f9b292d546e24a41a241dc4eb0dc183448386dc6eedf)
(br 29
(k 5 8 0xb8acb8f1be2e2df32ca433ece1be84bd44fbb6e233de6b919e56dbe1f3712d4b3c153f0d)
(k 5 7 0x17f770f9b384cb036732ca4212126a25576884aa237ccb717cc34769e6b9))))
(br 171
(br 113
(k 4 5 0x47c669fa2bf310f638d3e5a9f)
(br 43
(k 4 6 0x129bea1b210a794bf444e524047ace5732d)
(k 6 8 0x828cda2a1b2125286bf433e8aa79130d1b8d150214f30ecf01131515da7adc5725c4b2cc45cd3e1b2d)))
(k 5 7 0x1867cca42e6ee570fe848739fc2ef7176b7d722e38359c37c4614edf0fdde1b4b))))
(br 81
(br 171
(br 134
(k 5 7 0xdfa8c9c6fcb43e65a3b4d11e64e9f1497ab248482cdf309292f59683b54f8f5be4f55)
(br 92
(k 5 6 0xed5a92d82a7c25ab54f92d6fce482896c153f01)
(br 78
(k 5 7 0x28a486b65169253ce4ad94e0edafd16935525b01)
(k 6 10 0x4b6922923e5072daa8ed3de73450f59c8ad94f711eb21526aa2b47a8b8d547649edf5b19f491daa73292d3b4af29))))
(br 147
(k 6 9 0x27c29e9e56ca7bbb7c10d823dd6aef10d2e53eb78848c91f3652ef71a8b7cef538a9d956f0eda8a14182efb28c1a9d859f8f)
(br 165
(k 5 8 0x18af527bbc1df854ea1a4e572df1452e2f59694184c7c4e896b35098693940572e7)
(br 123
(k 5 7 0x9ce4c3090a6fdbc516be09dc696485b7dcc4e5ea8485cdc68b1f)
(k 5 8 0x29c15ab9bbabf71090b850953d549699214f51070a9ea3214b6aa2a69d0b998d4498cb6736f)))))
(br 69
(br 123
(k 6 8 0x172df5cc29ea62e55367d5c719532e4abb8d3e4260217261a848d9cd7c203315145aaddde2dd9f6f)
(k 6 8 0x8697210ea6bf21a0a68d5ca7c29e122263d61a1fb134eafd5a1c4ef29d3f550a72e51a2e4c327d4339))
(br 165
(br 111
(k 5 8 0x11f21ab413a4356992a7242b8a1a43555053c36ee13aabddcae435f8b913d3e83)
(k 5 7 0x5f8c659d5c526722ee9fb889f3bca2d253a2734913e318b513e794ddc40af57b89fd72f7))
(k 6 10 0x17e4fd5c631534f98609f29c5396e83a9a0427d064dae44db8c86f719223e835c8bd2d44eae2ad252c95389d13a5ca0d3edf))))))
(br 95
(br 170
(br 147
(k 6 9 0x8197d90e7c8190d275d6225776f1515c475c860a43454486a75d7210ed6adc623770eb60a375306310d4ea0dd6ff)
(br 148
(br 171
(k 4 6 0x10d5243a916bd2e253a9270a1b73)
(k 6 9 0x46d0315381e3c33e3646e8ab1d7ca0ac24d98f8487d5b48dbd47ac24361d6831ea84a16bb5a90937cbb17645522eb868b2a2c45badc36f))
(k 5 7 0xf91d7111f24d88199c7cb7d062ec84b7c54622eb53c7c7f8b2ddcb2dbe1622a5dbae232d)))
(br 177
(br 147
(k 5 7 0x1194b65265e836f0bb55e0a2ee8217741b7ddcff)
(br 148
(k 6 9 0x40c459c2df0ba70a062b653d5d6f75835b0c2bea79ea4c358ae1ba0dbe91109818849c2fd3edbe27b6f75b24768e93b68a5bdd6264afa9e12bb)
(br 150
(k 5 7 0x1212325c6df0b242213611d7498aa374d1fea4a423fd6f57e3741)
(k 5 8 0x42481ae4569ab151cf1ba091517777090aed076f858bb1155cb7c6f87c73c6e2f31))))
(br 184
(br 93
(br 147
(k 5 7 0xa0be454ca496c446aa82889054a6ce4a488b5541b7dac4b62254447e9b2d82a8377)
(br 148
(k 5 8 0x1fc424c5ae67f37ebf1b12dc7ab2b99178dd5cb095786aca5ad09d385691342a3f51586176f)
(k 6 9 0x3d4eb34e31513210a982a222227cdbf4e5dd5746ee64148dd0475c44aa297771ea89dbe172d222089b7c25aa25aed5c90b2168b9a4abdb63731)))
(br 79
(k 4 5 0x88cb4434932722c46e4e2e60667)
(br 86
(k 6 8 0x3f567411730321a25a837fbac5bcb79f3311ab2981a2c0964340d161ac9ea4e1349898c5c45ca4c60ae0aeb54346f1f1825490d06df)
(k 5 7 0x24e7f10540bac159093fa9c4a835886df429273acf53fa8413d82c6da72e882c6dc2a9))))
(br 100
(br 198
(k 5 8 0x1671b1ea8d8f5939fc485318ba0a21289c0e52df10515e36425fe4153aeb1d645deabb)
(k 5 7 0x2af1b2369ea2b3115f5a6362127ac0cbbabca41eb41be8b5d07021f341416d23fe9727))
(br 134
(k 5 6 0xb0927a8c4449e236520b59053e2eae14f6155edf29)
(k 6 8 0x17c3d6de8b1d41d6de1d6ae572522ce0a2b8fd3d4931b2127a94993b5409f90b55d2415ea2631725a94d25dab9))))))
(br 115
(br 150
(br 93
(k 6 9 0x5cc851f0b96fc2c1ad5f3f95753c0fb715c9c75f4fc442e6423ae3e8dd043b5095bcfe264ad0a2b96f884dbe3f29)
(br 81
(br 148
(k 5 6 0xd11635cc6c16aad16ab97fd5c5697215b5b2e4a2df)
(k 6 8 0x4641ff39172cdab9670ad7fdc697112c69c85cd5c7787f5cd2e235f2428d8ff828a4934ef13e56ae56b41))
(k 5 7 0x5330c598b34fbac5486732494aa58a5c94120d3edf)))
(br 148
(br 93
(k 5 9 0x2fae40bb09318b93a546a7af9fc8d94f426df1f1525694e10976a8d72df)
(br 81
(k 6 9 0x3fd6b1b1be46cdf56d8c8695a2f5075508dd95fa55e1ac928a6182e53a29c3b21b7c77c6d9a1da86b45d63f4a886f9a47fb1c35ff39)
(k 6 10 0x6289eeb064ad58a5cb7c64a067583f50d21a5562a4455e065bd5f8dab44261ac96fa9c3249c93edeb3)))
(br 152
(k 6 9 0xd50849f371a0c6c8891121371405aa17717445db451038c90929f038ba42465098dcf4176891769f8dbf485a2290884d8e2e42c77c5e370d)
(br 156
(k 6 8 0x5bc7fa1aeb13a20b790ff6f0b93159b3db185cc15832123242cafc5e1a0a76fddc2e2b9526cb5f0a76f8a77fdbe0b1b)
(k 5 9 0x109282416a71b0d53262e0b9819d69f3245bed6356bebb888bb17274b568321)))))
(br 125
(br 147
(k 6 9 0x2eec7d8c930ffa5a0dbea70a706960e52576f814e69c7d8c50573677fa8c1d8f953c51e3c51bfe9a314c310651ae6829f)
(br 129
(k 5 7 0xafc545ecf437c45622cfbb886ae69f310cfb38df145a9b3ebf29)
(br 123
(k 5 7 0x1314b498a42df10d889059085198671d8e535f18606fca7377105fb1c85474f)
(k 6 8 0xfe9f25aff09f2985714c486be3b51885cb443457bbabf21a583fe52a70ce8322a2e2b3c2e5a42c53a167714f8f94a8ec6df))))
(br 65
(br 140
(br 165
(br 127
(k 4 6 0xdd4eb514f59d3e5c54edf12d56972a3)
(k 6 8 0x13eb33444f851a7d662ef11262759ef0b56c346fb544f90d5bd4625adf5d9e60f22b90c869e6b893deeb9))
(br 175
(br 123
(k 5 7 0x4144da3e82a5265052ce4a9599a2812065186f87ec6b9)
(k 6 10 0x5bd03109b793e2d5feeb0a7b18c9894dc44ddf6c6490a3949d4762820ddab29b784e6e2a728dfedf))
(br 185
(k 5 8 0x2ce8fbac7f9ee28ca775896a12ed3ad776f1be3fcdf2c9173fe136325303)
(br 129
(k 3 4 0x5351716767a3f29)
(br 123
(k 3 3 0xbba8c37e9f63)
(k 6 10 0x1da33cff1dd47271295d845ece3b3ff264a494c35170bbc7821ae5da1f22e05d90d738f769672ce75748eca094e14e4351bfec6df))))))
(br 130
(br 147
(br 165
(k 4 5 0xa76fdac2eed637eee1f146ff)
(k 6 8 0x5dd6f0ed5d95351b3c34476bb8a3a9b7c51bfc33ca75184a476df5d9e655e3e176e918d1d81f54d027fb443fd465dae4879b))
(br 150
(k 5 8 0x1eb6f13c3fdd2272b57ad5c172ed3459ebb3ac52ee652eee28edef7136435d22eda2df)
(k 5 8 0x52bdc5c8dfaa8c15dc847aa2a0b36f47d767589c99acf47dee30c9b186538c14dba45db45bf29)))
(br 100
(k 6 9 0xd522b31136f50df53bbc3dc66a5229c96a6dfedf218ce4547fa1ab50ca818ff34b7d46ad08ba8cbb869aa30cd51dec11d65da5652b3)
(br 90
(br 165
(br 127
(k 4 5 0x29cdf1f2b897a14daacb59aa3)
(br 183
(k 4 5 0x50451a3e90c2c28e5a33cef988eb3de3f11)
(k 6 9 0x8f9761f29f33d475714727053bbd1f7594d5049cd7d17519764f2168bb7c3dc53b7c8647cf723f0314edf27842e8acf5185cb7d7657)))
(br 150
(br 93
(k 5 8 0x47c2e5da7cb3c0f554ca45cd8c859292bd5c863e63edf)
(br 81
(k 5 8 0xb934437eae4da3ead10b6897726d5b63043688af90c9b47e533916588a9a33c66bfc7cb7e5355)
(k 5 7 0x42d3e4326ec6df1de618df111b89118693d3eeb)))
(k 5 7 0x12112188cf4938df47e52ed139219e661976f50ff3390328d821fe779e7672de1315)))
(k 4 6 0x48952430c14f986df18627d66eb0b72e5eaa3)))))
(br 35
(br 165
(br 90
(br 93
(k 5 6 0x1beed5ca8c3cd725f04abb4f9a78f912d76ae59eb3)
(k 6 9 0xb72cc3dd26598c58ee85bbccf51ab43bccf59bcc9392d859711463b16705af91f25a989fcdf14727a6828d722e45cab4f2c11727f8ff34b46829f))
(k 6 7 0x5b8bb3b8c14dab45b93e5dae427cbb5c8d12cc76ae43cd73273cc14869aa49dda1e727066a96373982880d7c2796e5cd346890560d065aa1))
(br 175
(br 100
(k 5 8 0x518e35d9ff5705aacdea719fc3bc7f5987199e3f9c45697d46f709b28d5adf)
(br 90
(br 93
(k 5 6 0x3451950494a824c4931b35488a0a415ea2a43894643425dab9)
(k 6 9 0x37d051d72d2223ac96be4296c28dbb68211b669bf2d06fb3e5b634e60a9f163989119c876c6e5222ac1356821469b0f7888df9490e5aad))
(br 130
(k 6 9 0x5c8b9b18eb3dcdf808b95dcb45cce4173630d1669bf0109f5caee5a791862731b4f828acd8dce4485ee6fcb602a1)
(k 5 7 0x4e5171ef113fc949aa45d29869da3e430dbe9cd043dcdf56ca65aa1))))
(br 150
(k 6 8 0xbba8cbbbac0b967aecfe6fd8c5d9be7f876a9f4d0b9a7d06ee29eb0d063f1b1712e3010ff37ee2b95268357)
(br 148
(k 5 6 0x9e7b8ffa0ad4798cf5dc14ab9ee284a7accfec9)
(k 6 8 0x1570aac14b240cf742d3c8c915a0c7c08582a9555a78c92171919f05bbc6c8a95a1db1b5d856c5592176ad2cc7b89fb0a1279ae63331)))))
(br 100
(k 5 8 0x7fab5bea307c9fedf5197c28d322b5be9b0c227d32b31c20f6b37b8b32ede6a7)
(br 80
(k 6 9 0x29637391672710550672062dc54e5cd066237c59d064f1905cbfcdf518769bea32f82e60256a8d363b50b0ba4fd346ad05672d)
(k 6 8 0x51ae45197228d8a770b980a6c4f8ee8f932b3031bb5722cd4f2707713703218bb3187fab49b0c57fa9d462e4bb24ec518c7f93653a8e0a8d)))))))))
(br 147
(br 156
(br 105
(br 127
(k 4 6 0x835a8a5504fb5ca8c419a2bb)
(br 103
(k 6 9 0x2050d7aacc2cdeab92222360aa70b37a8205eaa12e4859f23d4f942acd6a23494be54f4f0f93cd5f54e0a55e1725)
(br 119
(k 4 6 0x2a6f724c68d6c7bacc629537a894d4e1aa7)
(br 167
(k 5 7 0x62c46dea5c886c2d8b68adc4f50d7c91aa7086b45462cc7ab456e226f94141453a86ca54e6f)
(k 6 7 0x18a4a47dc1572a30a97a95b20d7259adcada7a4682798c20d52432627d9453a54ca9c145aadeacbe61aa7)))))
(br 125
(br 177
(k 6 8 0x94acc38cde2a69e5346f13a7bd85be196b52e5fea31616f8b0b7efe0cb3fa146fafa9c7994d2b285868853cdfe5045cd66c29f)
(k 5 8 0x17b0f71f261aa4729ef5991d7c28ab0a7c4fb0ce6434e31269d19c6fcb462e1691bdd475b))
(br 145
(br 175
(br 111
(k 4 7 0xb0aa21eab99ea8b711457bc8414e7ba0d5353)
(br 118
(k 5 7 0x13db8ace8ca0c29cd627dd2b513a556361bd728d)
(br 188
(k 6 9 0x5aae51b2aab8986195636b74d1963d54f55a9dbc5c67a3f69a2a6a70f737b0e0aa90b94696a3f5872d)
(k 5 7 0x5547bbf43ddfa9f11a10b455853e25af9378730f739a7f46d1))))
(br 171
(k 6 9 0x9d12db094e5157613b6118272d16fe9f1ea0e54b5eab529ef22d45ca8a8d76b3c3a545adaaa1454eaa47acb6c2df)
(br 169
(br 183
(k 5 7 0x3d45a94f7914e08d689647ba1546ef1ea538fd3d6827f)
(k 6 7 0x54de68a2e2add14306b7556fddc545be2cca72c29f08398b7dee105b0b7c416a217a67b2de59f8f))
(br 173
(k 5 8 0x16129a76949cad156f0d127ce65d8a365b3c3994e2f2a132d46ef28a586fe54561516eedf)
(k 5 7 0x3f5050fe29ddf6f0ed9e93db7905b0ae4679bf2913e53979505663b5971b)))))
(br 65
(br 175
(k 6 10 0x2c8df631860a386b251971d6c304495323dd4e6f90c9490d3f5f26f648a8bfe32132539be4314e618c16f96429d52b7963499be0b53)
(br 205
(k 6 8 0x42d4f20a7fa175b21a71882d3541105a6a83772c82aedf96c2cdf632ca7b83dd46c6c14b21255096b41464df53)
(k 5 7 0x10358c94d4c2cea61eb5312537d8d6b410ff1466fa86c72d21637ec612567a8c53b7ea705)))
(br 55
(br 175
(k 6 8 0x46cff094d6d1b96a8496892d4e82b5146948a7282b321b813f5f2c91865c43e5677b8d8c32b6a31294987bd6d46a70e553acea705)
(k 6 9 0xa9ac7411c228231adcc32c6ada8e5aa114d14661ca65a29cc30a6a3a0ad4538ff234f95190d3e586c9))
(br 100
(k 5 7 0x16315a7187ca156665c6c1fd66a4a4a65d4ca99c75b)
(k 6 8 0x13f113fc30e36a9c142531b968b8af71b13a86d4e0aa10a34f894c6cad9298d893a98b6c224c2cd521f126c14291b40e3eb5)))))))
(br 158
(br 145
(br 167
(br 165
(k 4 6 0x1715f4bb171c5d150d0678f553dc7171b)
(br 55
(k 6 8 0x8d846a8d5a72bf47c834a8d5a5045b94ef979ca429f1624393b7ac658c53dbcb1ade69a083f906a728d1a146a720d8755)
(br 121
(k 5 7 0xe58ca0ab938c2a305b8931b2d143d5a69692db187ce4c3bccfb3906d25968b29)
(br 66
(br 168
(k 4 6 0xe3b89418ca1b9d2828ca0b93)
(br 177
(k 4 5 0x12930466e377123637e534113a94a1b21)
(k 6 11 0x57d655c42eda60bb284e3b8e6cb8a838b8d85d9f55960da40cb518b75de6c5db4c61a8ac1396e2396422365f3be836f)))
(br 44
(k 6 8 0x2e3512fa2b42faeee36f0c1bf882b04c5c6cd3b8da4afae23e41f6ff0d1671bb18fd38cb8c343e70b29b48c90a38da34c32e281a9edf8d)
(k 4 6 0x5db4c5a5638d9c68d186244e52b56ea1))))))
(br 175
(br 97
(k 5 8 0x948a7aaa441a6e958d2264afc7b976df14e29eaa2e5769f)
(br 124
(k 4 6 0x5447f039a0d7eed17efb1295d97edf)
(br 178
(k 4 5 0x2e47ba9c7eb7c72ac6fb04fdc63251662ed)
(k 6 9 0x21b510a55c9245c8ed28c765f0734f8a114e5d925be58c31669bc8737dd841a6f21cdf676e74461da7f37d9777))))
(br 165
(k 6 9 0xbb10d5d88c21b65506c6236ed506ee2755bb3bbcb1961b39da28d96cf2fa436aa2cb85b192d1f46254e20d76230a7b8b2eeedf)
(br 177
(br 78
(k 5 7 0xf91fa7cb0c1fd4e37d0341882a14f365de4728c57c85fdbd8f197677ed0440d7e2c2a6c35befb)
(br 141
(k 4 7 0x10d0ed2f99b5521b512dc3b61a32ee305)
(br 134
(k 6 10 0xb8d444b48d326f237df7590edaaab37f0a730d224fd847d89f20af2176df1d29f61c1437d82142732eca32c882b7c861867328cde83)
(k 5 7 0x5040de8376adf19414a087caa469b0d7e679bf29))))
(k 6 9 0xe6bf196778e518771b7894b04f7bfbb4fb04eafb0db4969aa874906b9436e224286d5427cc386dc6ee0f9bdb045cbdefedf)))))
(br 148
(br 175
(br 177
(k 5 7 0x191615551427c86f419915f57115b85c9890ae39140ed6fb)
(br 173
(k 5 7 0x1712125ed69b8aec21b696a8eb2f6fb61b249098530ede1c6d51be1c2910e68337b0ef755)
(k 5 8 0xbb197550e669869aec2fd975581dac828bfad3411764b592d57a9557684257e69aedf313)))
(br 177
(k 5 6 0xc91a4831e6d30e98dafc31ea36f8a6a8dfe1976b37e9efb)
(br 173
(k 4 7 0x48434dab7189828592bf61dac4b4b4b4ee383)
(k 6 8 0x6ab4c65bec2ed062d76f69c4c0f5b8dada71b0b5bcd6a6490608ddfe83830a0aa49250dad7e46c55642b3dada757))))
(br 160
(br 165
(k 6 10 0x59c58d8b7696b1a6ef79ae4b18166bbafdc60a0c952c95f279b5476c6cb5a9201a72791083646d779b19a771af91f0bf3194a9307641aeeceff)
(br 177
(k 5 6 0x6aafc6abb43fd7f1b0435196e2dda6f317e6a9c632c28d4ec52fdfefb)
(k 5 8 0x1572fe3b45dbe7175f2af1b05c9aaf3699f659eae1ab71109819aaed3febf6b)))
(br 166
(br 130
(k 6 8 0x56c8695bb095b58ee23ec69c6dc3591c2296d346c27dee61d8ee319177624a5e15aa2c69f3551bb89711a6e5181a58917dd8e1b512b649696f9)
(br 121
(k 4 5 0xb78d3abdac34cfb4ed8c5c89d779ff4b)
(k 6 9 0xb186f97f6331bec495aa58e1b4b296519c6165a5ad6b50e5a5c24fb6987dd443e6a3090fbadc84a589f7da0ec6ff)))
(br 130
(br 172
(k 6 9 0x1f6b391b86e047dace46e1b612b6b1a377110d7da262fe36e111b236d5b895b1f76386d445f976b1ab6f9)
(k 6 9 0x21b5b1c2226d5436e216672977131ab4bb0be470b22226e529763b8c6486847ee261dadf616bb8b550da5a2751))
(k 0 0 0x0))))))
(br 160
(br 177
(br 170
(br 169
(k 5 8 0x1971de2cf8131f7d7fc55290ff8a8c971de45f9fe2fcff658e553841c5491bf5df6f)
(br 164
(k 5 7 0x7fc5577216719651c7157f848c56537f1ff79037bf4ee395153f5236f)
(k 6 11 0x2f35f17e3f54f6f0de4fe3c3ff0204ad36fecbbfe2aa89152123ee2b7f9497d181cadfedf6707f729aa1e77f948fb718e53cc62bedff21)))
(br 146
(k 6 8 0x7cb243b57e355f69f1f66487f37d761674b3eca9a0d3ea52922f2bfa98c971b847d8e57b94917960efb6776837d3de6b9)
(br 150
(k 6 9 0x2365c882dbd1552c5cafa509c757b0dc484af238d7d9882e62afb48c7e9c63fdcb0bb0d9c425aa29a4d3f5ca0ffb39c6831dad12de2b49)
(br 166
(br 164
(br 74
(k 5 7 0x2fd191f30916f84b9442519b7a52ed17e2fdcafd1f6176ff2fecf15)
(k 6 8 0xe545494bb4768a9afcd33edaa052e2483678a9f41a65fdbc56ca5aa48417ea1b7c25ca0b92a6321daa90fa2fdf641c48a9b8d9e2a4d))
(br 176
(br 74
(k 5 9 0x63c4550682dc41151ffabc6dc72ec7aef530fd1cb09b78fd85837b14b94445faa62b67)
(k 6 9 0x5f5770414459767115b3c647290b5be0a3462b711cb03098905196aa0a173678a9f42a62ad598348e2220b7154e32c5))
(k 6 8 0xd53f45cb1f1530c2e70661dc47e98f2a62b7d32241494bf43cda6d58cd3c356fa3f5091cb8db8afe1c7831aa7edf6cf31)))
(br 178
(k 5 8 0xa1c7c6ee290c6440ddab8cc42636f768a11427d2b5fb49)
(k 5 9 0xa5bf47ed4ec23b446e627d97c7db8cb7a48ab85bb145eae6ce2fce5a9d84b38fda9cc6fb15))))))
(br 165
(br 121
(k 5 8 0x18306ad97074918bb2a8b7159c354fe34d4eef2c2286ae2eeceff)
(br 114
(br 105
(k 3 4 0xbf4f0e6afafcff)
(br 57
(k 6 8 0x4f8835fc8c47d6e4f9151677f9f31f5fd4c0eef717685d3d3e5f96b24b7d197b5abeb3d347ccb63eb3)
(k 5 6 0x4facca7953af93c59bac08e9f2fd661728dafe46bb)))
(br 184
(br 93
(k 4 7 0x59e463b28a3d5fe831ea1614c52aa4afdf2b3)
(br 79
(k 5 8 0x7ea0a831f2515da46c817ec8c7588fcb465bf4fe2e48f9541f32d8f8ed0b39acc2e6163b63ea3)
(k 5 6 0x46c1deb36abe48f94eff08324dbe126bf216b339876ae447e5aff29298c6d46ad)))
(k 5 8 0x54c0d3b3df62ab2bfd23125a99253f515a489549469c84494afcb5f276d25778d))))
(br 169
(br 170
(br 183
(k 6 9 0x2fbab65c5f58d5096f6b17e2fd9620a1fdcb8d0837fa477d53e4c7f9232fd961cae91ea74adc0fe55358f5394dea138d4e32416ad384a0ddf4d)
(br 192
(k 4 6 0x5fc551f2ef7123ebcd7c3f62a5f63f67)
(k 6 9 0x2169f1975fab41cc5fab62a9496bbc9bcb3abf1f2ee4957a4556b5c6fa42dfb9322282abe17f9753ed78d)))
(br 114
(br 166
(br 183
(k 4 4 0x5e4bcd3c7b985b3cc42fcba425f349)
(k 6 10 0x92de43cc7c24282d3d77b8ad78d24a222bf496cf511711038fdf6ce27c819033fafef35703e57ec5c7c29ebf79988bbd7e9381))
(k 5 8 0x5152503799692de68afd0bca0b4f4c68a5ae4b8d2cea7a2a59c5fd5e4b7d))
(k 6 9 0x1253025e6d259d495e6df4d22a3e64b8d0bf1316a9eaf948e9a28a1262afd0b3d457e91d353e05fcc5fb454555b71)))
(br 171
(br 145
(br 201
(k 5 7 0x90dbc276de7f155b8b7c3f479ae32db092107398dc68a9f0fe28a6b399675844ed56debf)
(br 193
(k 5 8 0xfd0fa5fbd47aaf217f6798884b9494bd6934d176050bd6e2b946d3e5c57f2d)
(k 5 7 0x2e391252c8bd463ee22caf9bfacf315249085fbd6524a6ce4a4b8c6c1fd7f6f509c755)))
(br 181
(k 6 8 0xd3021b96f24a6aabf29e5e46997f7daac845f6aa53cc98d3226bfbed54924c54f3121eb21bed5543711552077d419a64a494c7d7f67)
(k 5 8 0x2febb07d7e28aaaa42bfc5c4c81903524d3292494e55c44ea3f497caff071b)))
(br 175
(br 181
(k 6 8 0x29a7328ad344c47cc3399a689d9c5397e619a61867334df6236a789dc42fdca534535eb55948396ceaaafddb03)
(br 141
(br 197
(k 5 7 0x12514d98a4ae51ca496ff8f2530313e2dc64a9cde1f3135f9a771)
(k 6 9 0x17f39444c59c971e556065bc1936992a5af9a4894a3f4517a76a5b850eb8a98596d2472a8b611652fdfa76d56e393))
(k 4 7 0x1612c2bb5fc34f02a89032fd5a29d922fd778b)))
(br 145
(k 6 8 0x1f6caed4b464eca2e290a5b65c5d140830930b29bf83d6937fc9967c5da4398398fd7246d964254d1558191bb8bb4b8bf54e28ddf6f)
(k 6 9 0x69e2c4b6ce49513b28d3b7e0c3f9062fa4969aa71e6b70a15b879d354e5f1e6ef698df206216b939a7df76b)))))))
(br 162
(br 114
(br 167
(br 145
(k 5 6 0x34c7315abb14a2ec7f3e88332d32b7176244bba585dd95e69f)
(k 5 8 0xfb4b5f34d10d6991b44ca8b4ebe1a719a9c1452da67d85cc860b0b11f418f73ce9711))
(br 125
(k 4 5 0x7334c3fda74b24a7f94b34e0a27c3fafe475f)
(br 146
(k 5 6 0x296a9be4296b50f959b4d9f0b14b5a9a654c7c9d75b47d7f11)
(br 118
(k 4 7 0x2275588afd2d4142e53e5554909dabcc57f23)
(br 181
(k 6 9 0x69a321522a7554eafc93110bf5095b5bc141be0a24288b3cff69a6442da60b0d955b88afc5a4150b379e6b5)
(k 5 7 0x15b96a974d07ccc6ae52eb7230cfa5859b3c7cafcde233058fd4ca6850c16a6a7))))))
(br 121
(br 165
(k 5 9 0x53c48ddb790b3d35a71501f6436b2f3570d3a6d9ec2a48b8c469f65)
(k 5 7 0x15567b4c1837f4f979292ed67c8c34ed65c57f5bcb7949b2e4c7c8a781989304d3b8e2e474f))
(br 170
(br 145
(br 118
(k 5 7 0x5bcaba97710749826f61d7c29c546e2cbab951af911526b777)
(br 125
(k 3 4 0x64ea35f0bf399475b)
(k 6 8 0xdf384a9bbc296a656c94d4dbe16b0d3f4bd61ba49090dac85389d4195b0d708e982de418269dbea6af83d59b2954454d8269dbee34f)))
(br 148
(br 55
(k 5 7 0xd328c51dece11da7318685a0c3ee163ec39afdaaad)
(k 6 8 0x76dec384735f89d2f5a76b2a635553af83ee9f2117e69d4ed65915357d065f95b7dc7c5d85fd4d5a85))
(br 136
(k 6 9 0xa9c14a8a5ab52a68316b418c1a9d2c58589b5925a98b7a4b5360913968bfdaea2bf0eb09d4357ee93bed6d3)
(k 6 10 0xd50bf609a6e12b6187511261a6c37dd6c546e31b44ebe22ae91d270c643d50721a9c14969a65de96236b5236bf0e941b4ea70b))))
(br 93
(br 198
(br 105
(k 5 8 0x733fcd54152915b5fba424731314d1468d196a1af9)
(k 6 9 0x15f0edbbc8c48d4b98846c8c539bebf48c6cada961ea7ca342b8f53b4cab591867c4d6b56d4b0ed678d16fc8d0657d132ae3d696adc8d7f2d))
(br 184
(k 6 8 0x4b4a49612c2a4b06f7232522de34efe8591d3c4c56189896c4ef634d03b596191d7c236b5859615dcbbde48696765919053e5a74b)
(k 5 7 0x4a42a35f89a370534c2bf7b1bf5b608adafda723)))
(br 86
(br 191
(k 5 6 0x11315b94becb7a921db49af8b2c6e9e27c4fb0490bdeb723)
(br 145
(k 5 7 0x1532a62df93afe2c3d6a6236edabde48695776d2421a6fc48a360862cf30d4a6374f)
(k 5 7 0x88acc7b9fe88d4c3b4e66fa36bf059d2e162d6f594a232d296fb)))
(br 145
(k 5 8 0x54cbcd5cbcd2c15739be65a3b61b492caab8b2d7e97610599e47c9db318daa34f)
(k 5 8 0x15f29e57e362fc436a36753ea7050839696b16b85e8d661fe4c622b5416a74b296fb)))))))
(br 152
(br 165
(br 166
(br 133
(k 5 7 0x2e2ff1715ac34b8ace25afdaa84696abbd1a5420cfbb1c94869710836fd8ddab9)
(k 6 8 0x1f6f31f26ae0cc1985b195911bc6d8eee1dae55e6bef72d61f2953b5ca0934abe6c62ceff79d44b88c1be566316ff039ad5ca2cca364be6a71f))
(br 145
(k 5 8 0x41c2d1b1115c9491be76dc6372d16ac29611be2c383a7dc5638597d3e6a30d)
(br 169
(k 5 7 0x2be5c57db3c54bcaaa9285ebbcc6afaff8ac44a8a4af92ee8a85fa0ec63acf51bebf34eab0b)
(k 5 9 0xe5b08bcc34455aa85d84bdd56d711166698f906fd8d0659afc58d72fb1225db4e1759))))
(br 167
(br 145
(br 150
(k 5 6 0x71de45f5f35114db39867cdbc0b7c9be70a3becf65)
(br 134
(br 194
(k 5 7 0x21256977691095d9cb6f1de29cef2cd8a1f3095a9cb63)
(k 5 7 0x163183b8ac2426f36f2c61ea79568835ddf4848ef1768d212c91d8c6e0eb2324d11e47aaecfb65))
(br 166
(k 5 7 0x1831297e81de148d9f5db632367e8e55848d9cb8d2c87ea44ad394de1eb6516e53d4e136f)
(k 6 8 0x2528d929b49f42b6536f18b5bd725c484e1636ed2de2de334adb4ca5ea0e30df59469c36f7e862ee31b4a5db55))))
(k 6 9 0x464499fc85a8ca9a5a467368307ab26520a6dee525edf2c9a9d7c57df23d464c36523d55585b4c3cec6061c35ef639497b1614fd8e16fb))
(br 166
(br 175
(br 118
(k 4 5 0x37ca5f76321a55437d8d8723)
(br 140
(k 4 6 0x54eab6f1654a6ab7b07d9fa6f94a4763)
(br 74
(k 5 8 0x21b5121b29b1bec47df31b155395a642484e0593532c2234c3378c32df531ea7dd961323)
(k 5 7 0x7cc6c32ea62ccdec91291f2c9a9afcb1bec54592212f5b2955396a723))))
(br 177
(br 145
(k 6 7 0x10dbf97e6fbec868a5555fa10d5fd94a9dbdcb090c35a90d688bf2cecb17efb4e92907161c24619bd06ed)
(k 5 8 0x20cd30ed85afc79892be45fbb6172d1e71902e4b30b3cefe2eebfa757e0a386c2c5fbe5befb))
(br 171
(k 6 9 0x832fd1b1e65f96f69dac17ef98dcb4bc9532a6cf27ece424c32f353b78c6867accbf84bd48da1aed3cecb23)
(k 5 7 0x5c47a8bca136fb88678b7b7c25cb232ca10691d9577bd890dac419a691c26df55))))
(br 169
(k 4 6 0x72979495935f12585a53550b495b657aa1b23)
(k 6 10 0x9f67aab230cf968fbb2a524252905fe757fb2c364763037bee525c4654e558ef2a8cb5551c61da8d3e4de21a9984d96475f)))))
(br 165
(br 145
(k 5 7 0x1490eda4951c5ac2b92931b04453f5b77864949b8d5df30d)
(br 166
(k 6 10 0x3e435566585e77b2b6aa8646aa42ec36b011bbcb9b0ab783cf8d5556ef71077b5472aaaff699613fec767)
(br 172
(k 5 6 0x10dadbe48f99f4918d869257cc14586e258cbf34e1b11)
(br 136
(k 6 7 0x5c4bb584b390daa8afdc475d9c48c36c36b2c2265ca554b33cef61bf0d1ff5514628e1361b883fb543fee2a32aa72b4ecf65)
(k 4 5 0x166495a6b1d449283a8ffc9d9ea30b)))))
(br 145
(br 177
(k 4 5 0x11b1f3290a31f2734193b0d)
(br 171
(k 5 6 0x3e4ed57c2eefb4f0835da163d4ed4fb3c7a9dabf)
(k 5 7 0x167169c687cd47263b4f916aaab0ef75f1717cac25f561b490d252730c3afb8d4d0f5b8d86f75b)))
(br 148
(k 6 9 0x14f2be2feaf831065fa9e18713afdecaa8ed1575fe0d0bb8d6c3b6de2fca31fc624dec110ba6b447dd86f6344ed3eee363)
(k 6 8 0x76dc6deab8cfb1d642fdf2afa163e50bbd834edf0bad87fc2c769f7711e685d84b08f971b46c74d)))))))))
(br 145
(br 156
(br 175
(br 122
(br 141
(k 5 8 0xbb16598aaa4c490d5762df25a52503a6de44c56a4c55546bb4a9a9325)
(br 78
(k 5 8 0x469f36f25b5713e67c0c818a1166f65bea6df13d90a9218705a9bdc67a925e5c2d3)
(br 92
(k 5 7 0x37d033944967ad32d219afb828cd508536b629e7aa546bdc62d86344ed416ef2d)
(k 6 9 0x394acbdcd327a34d52b790114b3d1057bb3456d3d7b9a6fda9a0430dee9681a6a922d4c96be4142f7379bec3408df4b4d32a62849561bdce729))))
(br 152
(br 92
(k 5 7 0x496ef5920274af4406a6e127a96c44b29f65a91aed)
(br 113
(k 4 5 0x46caba8aa4861a2ea6f7)
(br 78
(k 6 8 0xa9dbc7c9db5707f3bcd649536d30a714ef9bda2e14ea8aa47edbea6df242a48e529afda9bdcc0aaa0d6c51a6a71654b1b)
(k 6 8 0x45c335df6f0ef1d89134d61358b5244d3598728e1235daa50edc1b34925cc3b6aa5925a76d8459d2caa9bccb1b))))
(br 162
(br 97
(k 4 5 0x76bdc565ee6f11a55d529f18a2edd2df)
(br 92
(k 5 9 0x415592b213ea52ee7a3de3e56c82d86df77105b0d949eadf53)
(k 6 10 0x1fb171ec8ba349eadf531665098af90dfb18730c52850239d8d1617a6293d556c6df4ea365c553565eecd)))
(br 112
(br 187
(k 5 7 0x3b49b7d1491bc941eefa37e7a3e64aa5050c167a38e4afd1de6f8a9de4ed4e9c755)
(k 5 7 0x11b2ab29094bdcaadbcdec32fe2037f27a92e56f226eab5324a49492aab052024abf58759))
(k 6 8 0x54c92dcc1bf53c8cf48dd24a9a523b6375508bc04fdbb9f240466be44965271bf46994e5c5ee2ed3e46c9d6fc158759)))))
(br 171
(br 111
(br 148
(k 5 7 0x3151f0a11d2a337a3f5b16fbda43550e98992dac92d556c761)
(k 6 8 0x62c94459ee6096545cf7304e7451f25848fa62f9bd8c38b8cb314596b3611ea7ecc6a69d1da25ac5385eab9))
(br 103
(k 5 7 0x3d454dea54cb99887ed4c7eaa68b7916a1fb4546bb4b2a92596ce396a725)
(k 6 9 0x28c294d6bb1a6a718a858e35d8b0aa70b2a6fd7b8596625cd84585317bd4c56d5345c7a7c514bb40d3e24ae10e1a2dc5ef1f)))
(br 165
(br 183
(br 92
(k 5 8 0xb0acf630ed8286fd4d779eb848291f5853d8cd14628a55092db08df166ed9ea3ef5202465db31)
(br 141
(k 4 5 0x1779eb84bc971b0aaaf5179769bf31)
(k 6 8 0x2435b146ef1c23033d7a919284c533416781829faf5a2a045b8f7105a9b7d4e4c43b8e165a84c52627ac7d469d)))
(k 6 9 0xa9876cc5035c9fc51485c6c9e051ae4a64db9cfe0b37adc4e17b91b09d514b951a8427ca63f596c50a9566a614ccb8d8ed5ccc5bf77))
(br 169
(br 183
(br 111
(k 6 8 0xbd94c2e422d6ca6a31513bf02a720acb19a8285095d861062985165ddd465908312c2e53a7b94d466f)
(k 5 7 0x50468986fd029cfef5bca831b28228b5b0b3316899ef7))
(br 191
(br 111
(k 6 9 0x32c6694e6187a94d978d1ea82e04276b60538daa429946538490bd66c2514c337dec13dc0d846f419053f59763)
(k 6 9 0xcecf58c3bd4e6783be4acf338a750439e7a5ec94ff1b282688a51614f5ea98e4c7ea9a82d8d3e3ed9ef7))
(k 6 9 0x40c0f53fc6ca09a2f77783dd06a330c928bdac92554a9c9ea0a1ee83519861655920aa953e043f4b2338a1acb2dbf77)))
(br 123
(k 6 9 0x58ec27185370b4119c509f290d668b7f09ed8cb1ae6c24848fe148f99c7ca4359a28ef71ddca29412f2a6a824dbbf0a284c59084f5428fae6e36f)
(br 111
(k 6 9 0x18528b7728a5841be7aa6ca41be9a47c6facd16fe13d4ed840f95939d16ef7b11651859196a147df222cc1908314cb3d0e99e8f596ae6e36f)
(k 5 7 0x2826792d8fdbc2ee33b45deb187ebbc538e7a09feded3)))))))
(br 158
(br 165
(br 122
(br 123
(k 3 3 0x282e528301)
(br 111
(k 3 4 0xb996a36bb)
(br 63
(k 5 6 0x34d211462cd772d12154ede404a7b25971b196798afafe0303)
(k 5 9 0x14e6f47c59b3c5d979a09dabf079d6cbb10d46cbea7a7a3e3cc29da6c9778486a676dbd9e4f))))
(br 152
(br 92
(k 5 8 0xe72c672bb45da0228375535ca371763b6c6809fc76883b1b7c3b501445123b4def7)
(br 141
(k 5 6 0x141196df2eeb1d3c464a0bf501528c9196e5405c36f)
(k 5 7 0x16a76bbc8894e57cbbdbe9e1f27edbe823f5be9d1be12a72bf5c2192a71de3254f6f1fd370d)))
(br 112
(br 187
(k 4 6 0x14edf034ae54e49566f70ad6f8809fe36cb)
(k 6 10 0x1ee7ea4b97a9d7c7c834d44222df29f3b79a992127459c6e836f12111a7cdc446521bcd4ede494f9afd141730346d4a1f371505fb4f))
(br 102
(k 6 8 0x1ee8dbb441aee28ededf044596dfbb888d8c969ef71af89129c88c5c88bb6df4505f519362237d1b8bb16b033f8c920c86a8c34a7dbf4f)
(k 5 7 0x76888dc5bf771da3b6e272d7c18af388dbc28c6e3f9be106ed5d8d33bd1f37dcf4f)))))
(br 167
(br 111
(k 6 8 0x16321b51175b28c1b7c84aa9292ec94d5726b1cb451452d453e088a171745aa945222276a285b1c0c2b4c95387a884544a6a54f9771b)
(br 183
(br 141
(br 55
(k 4 5 0x569ca234e980bf4468fd7a853a458755)
(k 6 8 0x4f2dc7f10146992ef14e235de1deee22ccf1fc34d762eecb9b1de3fd4f46591a62796e3d4fe678cd3d5de85))
(k 6 7 0x72d143fcb45c68a0eecf9682f8fe590b7a8a1642bb0c130d0d1ceb9a88e72ca69d8bb88ada9a9e8b03))
(k 6 9 0x53c355115fc98436e2a7c5d14398cd1d27ae2c54d65ba8a9b4dfd4e5dc6c1e6b534d7616a64aa4bb32e3624aaaad4b92ee067f)))
(br 175
(br 150
(k 6 8 0x1452ee45cb28fdbcb187aac6735d8c345eded31863982e6eef54c55266bdc0adaddc44ed56de5145cdc49493b55c9955262a8e145cdc6c6df)
(br 144
(k 5 6 0x22f6f176d328a515eb03153bc8a97dbdc2ee8a0f7453987adc57219229d5b7b15a64dbe1adf)
(br 162
(br 129
(k 5 8 0x1932a36f5d597550eda89c2e52523e6a2888c370d8cb19a6baa1a32c74ae62371)
(br 123
(k 5 7 0x5c4c2aa616667564e7630fbb1b7c2e2ed33b85b19cb6f)
(k 5 7 0x74bb51758cb78811cd76d32aa1ccaaa77262b4a8dc4544e64ed56f6186850cf489bec6df)))
(k 5 7 0xc3b7b4c7c8e186b7cb1861d6531718e518ca55cbdc296a630dc21cab9436b303))))
(br 169
(br 141
(k 6 8 0x2c6a0a4aef13e3d596df053bd6ea59468dbe20b93bcdc68a1ac338feb3b1dfc30ef20efbbb84808a12ddfb31a08779925332dbf6f)
(br 144
(k 5 7 0xbf17bb8b7c549417b8459827bdedbf7f0adbc9ee1d2ad325bf6f)
(br 162
(k 5 7 0xe52fe2b6dedf0b1b7eee5e563bf8569cb79b7bdc3f4830cbaab0c538f965de6df03)
(k 5 7 0xcf5bc58ededf072ae31fbb872c7cdfb7bdc17e7fb3963396df03))))
(br 123
(k 5 7 0x5c8b94f986df0a2a953e515bf8f0b2deca11bec5a2dfc172df5087eb7d8b6f)
(k 6 8 0x13a86ddea22ca60dfc86dde42df0bf1fd762ef450e72d6fd8c208df619515845edbe8bd668a1ce6797ebb15a44d9254576df9685d99241b7e436f))))))
(br 160
(br 167
(br 111
(k 6 10 0xbd18a9110622ddead1297eb245e95548896ca49d25ab9568fd64a8c64b0c58cfd2e345409534e8ed8d9715ca7c424fdb8a42bb)
(br 171
(k 6 8 0x72b4c85a8c54606136a31f23160279b4cde212a6bd4ed0e98b86491a69b8bf4fea72ce9084b57649606b9a892185846aec98c0dfa9f)
(br 63
(br 129
(k 2 3 0x769faa7)
(br 141
(k 5 7 0xfd52c5bb84809dab90fdbf841b7c2472a527e87edbd0a3b4fda5b2c728a5548e93b57773)
(k 5 5 0x3147ea9c5a8b9b9d8c4248bcb6ded30cb518f32ee8a4b5734b)))
(br 39
(br 141
(k 5 8 0x42d3e778b43f53e77964649763153ec33847293f09)
(k 5 9 0xa70bebb16f518b7dc4d32ee8b4b03cd4e7d1553cd4f6f1ce8a0b5798384fdb7d1551aaa9d3b03))
(k 5 8 0x10311ba5bbc5d835b4cde0fd699bc46d465d8fd6997d4e40c2de5abb1466f0a3172738dbbc6f6f)))))
(br 171
(br 111
(k 6 8 0x10325284dc45f94270bd481c94cb85c68b79a8a172d05f841dc57673a2898c0c5fc5c98d4d3a284b8cc4629d35b0c5b1d8652fd)
(br 95
(k 6 8 0x1511f2e1109b0aaa5bd7154e62fd109768f51ea1ca9d4dcc5fb030adba513a89137eaec7a85cbd5761c2fd13af580884c6cb9275cad3)
(br 143
(k 5 6 0xa5aa30917271aec3d5c30312db8945426a242545495c2f7)
(k 6 8 0xb928cbb0d3485097a85d93134dc5faa71094872e859532e31b2edfa12d5de5c486b6aa95584d44495ea848bb0e6a11768d98bf71e9f))))
(br 165
(br 183
(br 152
(k 5 7 0xbbb885cdc65b6103bd7367969677edd440c8d97371b08e5616a60ef96ae6cf4d)
(k 6 8 0x5141731984d9c909211cb852049d2327a8fe42602b9a6d6c314ed167c4bf612514c5971a2cb5eb61))
(k 6 8 0x584a29456bcfe514969eeb90f724b0198c6dde58cc53175b0b8d8cf7bccc5bf7723e47c929fb532123b501424f596ae4ff67))
(br 169
(br 126
(k 5 7 0x2fc8dbbca8b7c81d9c38509b18f72c72956e8b7f01def7bfd16622eb4546eab6f)
(k 6 9 0x16f84c6c42531c697f5bc466071fbed149891f27e134d1032425bc2b6df7fb8df4b7d368af50386eaa2dfe3725))
(br 123
(k 5 7 0xdf2c2a2dfd1f163b0a8a7338c6494577896a8aef6292d5163f6f)
(br 177
(k 5 7 0x2a42a57e731457ea5b6f28a27c45c83a2afe12bb03158717a28c3968315fb175c612df)
(k 5 7 0x14528a5c6c32d0a747cbf849174851f2fe8abb242109bfaed55a28f55865adf)))))))
(br 152
(br 165
(br 134
(br 183
(k 6 10 0x3145c54dc2d145f865e15be1be5707946d4640d16a7b8ab4598ed41aec1becb7c9ea46cdf77b245f976e5)
(k 5 7 0xb1a9cbb2be5d872d7e3681e0c13e7f2eedfb19cb511be4b6ce3077158e9f0b))
(br 92
(k 6 8 0x23285bb4535ca2063176fb8c45db45202ac97a4042d5de42def718889f2e31176cb4769e63b5ca54e0325)
(br 141
(br 183
(k 5 7 0x7094e84dc47e866be5ea1d5db550ef85909614405ea72de6a74d29a7c901908df3b6e32d)
(k 6 8 0x1712d2546b25e6e38b55c2b385929717685332dbe48442e8aaadc69f770a711892a03513163e72e496ef79598a354c769fc76a9c31a75975f))
(br 78
(br 169
(k 4 5 0xdf42437dfb4d179b19cb451f26f9fa47e0725)
(k 6 8 0x1fa768edcda7caac2c3264af92faaf8f742eef45121ac909a69852ab7b486ee2aaef40616405f36f))
(k 5 7 0x77ddddb79177a7c2caf895526e31f076a45df6f)))))
(br 167
(br 111
(br 93
(k 4 5 0xab90c1cc77731925a9ac909fa83)
(br 79
(k 5 6 0x1f52d232236a777d9457d4e5959f510ed2d6370b)
(k 5 8 0x50a44c92425e8bd213634884190d7747d5a3ed92a30c5488a30fd21a0c5ad7d5a46c77c3592a7)))
(br 129
(br 168
(k 5 7 0x1252aaa2be42defd7c94508d8dd55db7d24a86d64929ca8684351b6f1f5db65)
(k 5 7 0x324515ca1cf6f86c640f3a2a750d53b848090d14f4506b53c6edefd))
(br 141
(br 183
(k 6 9 0x1ad7332cff010c5dc6ee1faa52c8d33787cbf4fea72e23a4edb2a163a6a6cf20264963326c20ff01324b2ef)
(k 6 9 0x27ccf064bd652585c68593c4696a15152cb5927f09dab832546a713f0b27b345989fab85caee2ca12692e6b73f8c988db9a9c9ebb))
(br 105
(k 5 7 0x4b43f8b339aec404e6436ae2ee8a58c1fcd6bb0b9599ce122750d2e65b6f)
(k 6 10 0x548ed66d44468b316584dccfe21a7ad847c964b0cb4be8ed437068cc2446bf6de43421b83b290daccb446bf6aebb)))))
(br 169
(br 162
(br 114
(k 3 6 0xa9084b3eae8fadf03)
(k 6 7 0x3dd794247e96f818fd48d54b897f58d323de229f0a9496362227db35ee2fc37b3d6f47e0629422ccabd1fb2917e53b85bead))
(br 166
(br 171
(k 6 8 0xb28fd2d47bb27029517fb285a99309c08f739446cfd54c06f27f2f23f6137131e16f72ae379bd951386e703)
(k 5 8 0x1bcb7c841bf7f1bf5f0a5555fa72dbe136307bded6f59ec6496025bcf72de86c0dcb51))
(k 4 5 0xb2bd440ecb0d236544cf47e0725)))
(br 171
(br 162
(br 178
(k 5 8 0x7918ac98f3713cc4684696a7d23684afd8a2eda77f07cafda779)
(br 184
(k 6 8 0xfd76de46f8fd7c9cf290e73f97e2b5be30c3cbe6f61e44261a425737f1c755cddbc17397628f7af9c31f)
(k 5 9 0x94b0c5fc37a1373ba8bdadf55b0be48b95fa4823555b0d44af9e7a17c91f88ddc66d3e58d874d)))
(br 166
(k 6 7 0x47ccaa2e84dbc3de36325c632ec53f7369f07f46871cb58a20783a882fe069d345a7652023b5723f45f9bf039489f2fe3627dc6c3)
(k 5 7 0x46c30703949598dc94566372d0755e6ea40e4b0d)))
(br 162
(br 177
(k 6 9 0xed03def6c3c2d3429efaf91225d87ea44bb7cca41db095d90910d84af77f6fd942138fb982e4a309212f9342ceddf0b6f)
(k 6 10 0x46cf7252bd9298daec37eca1ee6fd953e073bfac37b096c26ca17361b7a3f935ddc4073bdaeda61f36f6f87cca63755084aee367b85caeedee5))
(k 6 9 0x1f2b18e6d325271bdc619f284c6c71a3647d19288e314f1b648df46426d3a5b9fc38dee13e369f21266872c24f55da36ca1be7ba54b1bb5874d))))))
(br 150
(br 165
(br 92
(k 6 9 0x3d41db49a2a129f145768ed7aaec29f117787b24420cfa59aeddb632a290b947aa121ce77d969f01)
(br 132
(k 6 8 0xf3080e0d474f58d6f2aa315e61f2b73f44ab4d0223f4958cf316facae35539d142f5be7a9631a3551fa25491badc5f30d)
(br 122
(k 5 7 0x1a28d2ef0b237010f34060b211715d61a5245dd6fb8d5636133215c68af9)
(k 5 8 0x46c779f30d0fe28dbf6303aa236f518ef86877dbe374f0ef86a3e908d17c8b8d862345))))
(br 162
(br 171
(br 93
(k 5 9 0x37c6292a9f0b35a8954699e315cecd15b9090d1f27368bd45fc4c749dab08edb885947dcab9)
(k 6 8 0x8b28cad972730e3618e55c8bf6984fb0c20d3eb951aa442d3e3d441a7ce7518a4dc5eecd0a95f9463047aa8d5a2c6aadc53edf))
(br 167
(k 5 7 0x2cd7323433d1a73dbc45cbea9b85b7b4c334bb278b92ecff1b18a2f55faa884e16c6df)
(br 175
(k 6 10 0x24ad1485ea7338c47c7ba7ec37124ae503a57751a4d8c548cd8d8a49cc39a536346c2fdf289dbd763e52956c7c8bb61dbdbf55)
(k 6 9 0x47c37c6f9cec637def77082aecf3b09750f9bc82aaeda6445d39dbe868d77170df3dc8434d0dcaac37bac90b0df5db0e9b6f))))
(k 6 8 0x94d8ca7b0d131576995757dee8dbd494abe33c76d3ea258d4f8d95757deecd2be2e74f8d95f1727fb1861d64334b9a8d3cbba9ef544eaebb)))
(br 121
(k 4 5 0x23f5753ca7d946899af9)
(br 93
(k 6 8 0x17b23f7319e8fd245460690ae35529237d86315557cd7c42a42556135b1ea12142ad6361a6857e8d339e134f)
(br 86
(k 5 9 0x2850b4f1c2b1d6dfadf07ad4ebe33c3d552bfab8df1bea1a7c6c1eb53aac0c496e63b692f7)
(k 5 7 0xfd74d3c7ec65491da3b442b3636334ed8194f42466a12df070df6ae334f9afc0d0755)))))))))
(br 143
(br 165
(br 129
(k 6 8 0x988bf92b953905fcc6deaf8f53842fdeb5fa085557f3d2e61925fb953b31a9be46a9ca9c91505bc246ac65cb3d1525bc968317)
(br 89
(br 123
(k 5 5 0x4b482a843d9f2c91415caa6fb21a3e6be09a52cf6a683)
(br 117
(k 5 7 0x405392828ba16730e74b6170d10620d6a4f84568222b419edbc316828593dced5)
(br 93
(k 4 7 0x2fc8da5a3562e85bd42fe16f91055ca12e7)
(k 6 10 0x1bc15b31a9afc859da0b7d3663537c9fc9e885bd466a127a9ce8a3d61a5cc6f8d81cf2d76ce5011710b798a8b5f7685ed06164b54f82b9572a3))))
(br 81
(br 169
(k 5 8 0x39c2e53662b95fe394c97acf42d5fe192ff7a86fab441ad5f23fdcf31)
(br 193
(k 6 7 0xa7ce53d13939e235f21646e720b924c2e5b591394b6163ecc9041bfe62b57cd344262ea48f5b78cb2bf098d884bb5211eb170f576dc57341)
(br 185
(k 5 6 0x5ccb4544809672fb165b410e79c8849eab93fe8317)
(br 175
(k 5 9 0x3e541272073b8d068a504e75c8396436d5c4f939dfe4f0ff6492d2ec5ca7ee228a7fd06727f)
(k 5 9 0x12d55c14ce621227296d3d7361096dc6ceabd162e0296e32d3fd9c85d5dff41)))))
(br 169
(k 5 7 0x14e4f04f5a9f331084d567a1f2bf98b7c1f331494495f27fd057e27dee73)
(k 5 7 0x2ae2794e55c375fbac4c436cb57edf222545190a9a0cb5fe0b523ab616bb)))))
(br 169
(br 158
(br 141
(k 5 7 0x1551c272d05fe30caa9ca7382afc51862a7ca330ca62fcd6e7)
(k 6 9 0x41482872aa5935f182304ad3264232612df10510d0611c518e68320aa54a6be39439d457b7dbdc7d8a2d565303))
(br 152
(br 141
(k 5 8 0x28c39d7c0f959d7d92396326f2325156faa8e963c33d7c2e74d7cd5d6fa0afc3a68ae7)
(k 5 8 0x14d2bf4122a0c9b6a6cc584b7c2327dc468af713a544aad165303))
(k 5 8 0x1f75f46484a3681d54a2a0a29ac90e181ab5ea4542b55790b7c5d5f31b40e4b41)))
(br 173
(br 156
(k 6 9 0x5d92953bac222f77d941326e7056c362294dcdd6a30aadcdbe445f62230d1cf2975b0c418ab92996a321f0a7519076fb99f6f3)
(br 150
(k 5 7 0x3dc42c73bbab2eb1ee7590babadf410bb7594157d7351894d54a0a0b01618f73ade745)
(k 5 8 0x6fc84aa9e6eb1aaab8b385fd9f26eb1e6f7a285c5d7091be75c865341)))
(br 171
(br 95
(k 4 6 0x2e227ce6c309eca6aa4944a6e6b5d468303)
(br 65
(k 5 7 0xe1b9d0593030bbb9a0a09f2cdd6282b55ddce5b0b)
(br 55
(k 5 9 0xf30b330dc2c9b5d0461cb440cc38dd7c598a31463cd4f415a83e69a2ce831b64851d060b73)
(k 5 7 0x71871e2ca0e0d4662d871b12d40d862831b518505471b40d3f73))))
(br 141
(k 6 8 0x40cc31766b0f96492d82b8c2edc6283054a547730c328dee3953938d033f832476b94feb311a3fe82a3b982d4c9599ff366f)
(k 5 7 0x1cf0b073af73985b7c30ca32f6a8a5b6b7dbdc4e6e68b8929459cdce8303))))))
(br 141
(br 165
(br 152
(br 160
(br 184
(k 6 8 0x2f3631aa76b7c7fd5c34e8a9ed3c4b6f35f19fc292d1cefdd187fd87167b92daf83f5cb8d1fb3d0b569cb432d16394ad5bc56f36f)
(k 6 8 0x2dea7b9481872dbd4f1675f7ce147f8ff42e9e307753072d456de4941fdf32d2cebf49073b7eee2cebe2fb151cf3d0c0be5aa7e8ff72d36df53))
(br 133
(k 5 10 0x2d692acc59bbcdf2aa6f9da0bf485277314c76ace9a4042cd5ab537ea76f1eb4f)
(br 127
(k 5 7 0xb8d5c698d37cdbcaf839946cb147a319629e6edf53)
(k 5 7 0x2136f1575a90969ddc698a3659675f092b3cdfbb8a314a92acebe53449b7c324d359c26df53))))
(br 156
(br 183
(br 105
(k 5 6 0x5f29c709eb7318a1ce7f5c8f55394c7090b53deab3)
(k 6 8 0x539963b632a319633d66c91731ca7cb2d461fd66a10f95990d07f59c1482a167ca8702216f52a6ffaa9bc285fee7))
(br 175
(k 6 8 0x10d146818bb29da623146284468ff50eb4c632439a854acb1615254f7c8b8aa76119bbcd24a8d3e0a5062eb3)
(k 5 7 0xa9c94ed0f76685ac2dea605c2ef0e749b7c555170d3b9c2eb225a6283b5727f59a96834f)))
(br 150
(br 127
(k 6 8 0x51dcc28cbfb98612fca6d317e1ccbb6994d45c32ec741499172f25098b4151dbc32c69e2ca1316834f14618a6953da62c6a324d975f)
(k 6 8 0x1df77161b2d7c1eee582a2f4f03b43f6f19f575185abe451bbc3b4e6f759b34aa85dd655f82859bbd6f8583face2ef5))
(k 6 10 0x1ca62cb5e0eae50553b7bfc8087fb4dcb170166d5a7dae2e2db5f1db4f1be2d4732cd3e649172bf538087bd7c7ba7b4f72b868325))))
(br 167
(br 105
(br 63
(br 93
(k 4 4 0x44c629ac23acc3e4d6a7)
(k 6 10 0x64ca450592395011ce5a29ca322e2de82e50e5599ce636f40c5384a6a685bd4ef59a0614cb30b37aadc4e8a6c151aa7b992739))
(k 6 9 0x1f21ea6b2f85f679ff6f1314a55242c74ca59e2edff571268584146aca5ea77a9d922e4b70b937a9dca086a73fd764f))
(br 55
(br 175
(k 6 8 0xef16ee3139829fa414c994a9c3956a252a925339828a7649fc25a797c85c99b2d4e60a19254d719cb16a14c652f7)
(br 205
(k 6 9 0x1529cb94146a9568a0aa5ca3344a5df390f9a6a2e4e652a950cb4618598dc61a164693d46172a330def191261f2b33f87f94d46c9)
(k 6 7 0x1052a242d298ccc442e5253466c2c29e0b53aace4aa90594a0649464ca55244e734119e1cd6e33c7f5982cc2669235472d)))
(br 175
(br 150
(k 5 7 0x2e543390b55d894a8672431733f8a57bddc6487bb259a9c8bb252f720ae3c589cc1461ca72761)
(br 156
(k 5 7 0x10119aa54a54305092d06a21774194ad41de359c62db087aa643fad50ac9)
(k 5 8 0xc93dc5cf1ab4aeb651db5117682876aecc9a0ca47c8e5b0a124a632129b4aeaa8d8471c259331)))
(br 66
(k 4 6 0xb90bba0ca41270b8c867a860a13c7f3dd9339)
(br 132
(k 2 3 0x8ccc541)
(k 6 9 0x2eca0cb48ccc463ef2696a242ca0a0a7f3df1b3914618262d05291795969a94cb5424a480cb437d4150ce60a1c3410cd598fa6fcc59259))))))
(br 171
(br 152
(br 160
(br 175
(k 5 7 0xb9dc5532a69f22e456e2a9d844f85f9cede3b62b09050b94809cede8a8a1494598675fbe5526f)
(k 6 7 0x455615fd4c7f8de4557ee10ff1769f73881aa68b15a5d903b7be57efd08229df2292b8aa6f95f8809cabf1535fbe5fed3))
(br 139
(k 5 7 0x5667b691fe2ed7f2d0d537929a29770e5649a6d530e9b5f)
(k 6 9 0x28b5f25a34c5fc245f873b79795499a6fafd34b4abe0732a4deb54269aff2d2326be34c679f37b1a77112537d26ab29)))
(br 150
(br 55
(k 5 7 0x42c85b342cd9e34c7f33d7ea91fe4847fc5e7a0c33d59272d66936f)
(br 44
(k 5 7 0x15f3b434dfe3d57f172c2758bf898caac6d1d2445d85ff41)
(br 176
(br 33
(k 5 6 0x1415244f9ce69929307415faa4699ce3fd8b60d7ebb)
(k 6 7 0x5fc5c739595490545d77450c98bd2434dfe58e922e4b3286e3411ce45d7e39cacaa4acaee8a2c717a485fd8d4917238d6650dc68217))
(k 5 8 0x141afa7ccf13e67856b9c62afc3fda6738f512669bfd135faef1a43))))
(br 148
(br 160
(k 5 7 0x15a64a9caa8c9226bbaf9fc32d465dbfc4f58aaa8c53f4e1568fd424e13ad921a6ff44d76bf)
(k 5 9 0x15a3a57749092ad6855d90912a7332d235501d6a164d4d555f850d55a6152bf3fdcf3d))
(k 6 9 0x117554748e172d0418a16354b26f2bf828e73851320244d4e6f0e1af9ce9f0a9be5863e626758809fc9370afe8325))))
(br 175
(br 156
(k 6 9 0x7fa52c919e2ccfe37def051922324d82864be4ca91a2cd5305aa925949bc24d4e0fea73587cc34a0af566d30a309e93538d6e7)
(br 152
(k 6 8 0x14d37c5352651c2492a123dc649fe9a1a701a2be43264a32613290b6dfd819485ec5525b48df1fa56ca515a2adf41)
(k 5 8 0xe144c39d5a197550bf7082d5ce9389ab4a4955b1b268329)))
(br 183
(br 156
(k 5 8 0x10b795043beaa1bea730cb23bd0ae70aa9ce44ee705bca8230dbe6f)
(br 152
(k 6 7 0x37c9ed04a093d2c8aa9ff3d84b4c2533d27a39d04b219272a9e12e717d7390b426aa555299e9214669a1f2e51aa72bf422ce79ec56826f)
(k 5 8 0x5f9ceff163a4909aa83ae82bf17e69d545f9cead19a2fce750b267b29)))
(br 191
(br 156
(k 5 8 0x67b24829fc9293f4137c3e5de456828c87cb3d4137ee66f14a1acb3aab4c498fe30c62a9dbee7)
(br 152
(k 5 7 0x145129a2dccb18f918d5fca68b55129a2c644571a11715c086fafec741)
(br 158
(k 5 7 0x5d4406a3051d60d34999cdf7fc84738193255499caab7d7f29)
(k 6 9 0x7397f550f539eaa8cab42cd7eaa9921556fd155a0d38abbc85afc4f93c2fd52514fd8a9fc514a124b7e4b41))))
(k 5 7 0x20b259cb3c9886fc16726f2723e66277b4c0cd9ca8ca09fdde29dbee7)))))))
(br 139
(br 165
(br 150
(br 111
(k 5 6 0xb3a1abb086a0d7693086a0d7643486b14cb648acbaca0bfe72a3)
(k 6 9 0x7f77acc122649fdde1fd6e1fee55fb4caf8e7a78278e7b7c2c799fdde0b932d261fc3f5426295edf417fa8c2b5fe1ea7fd5d7ebb))
(br 146
(br 160
(k 5 7 0x75b545f9aa17efd7085db7dd74528a699013f91540d7e48453c0e9e3d5beb9)
(k 5 7 0x514afb9c53ed61cb45334f5afb5414286dddbe04173ae69e2e466b9ebf39))
(br 158
(k 6 10 0x5aae479d14beae2a683ced69d3ff122e6ee8d222e70f33f87ae2d6f5c8d32def37fd04395a67990334f16628f31bd4234d66d5)
(k 4 6 0x2df4f72d147394f858c52cedf052c315))))
(br 129
(k 4 5 0xa0a0c469fa3964ad30ab88327a9cdee7)
(k 6 10 0x969bd5b2430b2ec799761cf39859733f83cd763ed0b9c9fec603950b3989a9c899fc79bfeae4c42ccbb89cb6ded3)))
(br 129
(k 3 4 0x4f4888a8d568325)
(k 6 9 0x8ca5aaba0c7f8f939cff278b329c4a50b392527f176ffab967524ff1671934996ca6ded32e64f44dce4c990cb3aed062f73913d90a9dcedf)))))))))

private theorem redBits67 : ∀ x : Fin 218, Bit 0x2000000000000000000000800003000000000080000000000000000 x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 67] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blueBits67 : ∀ x : Fin 218, Bit 0xa000008000000000000008800000000000000000 x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159, 71, 157, 75, 135] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

end OMA.Endpoint109H3

open OMA.Endpoint109H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro r h108 h109 hmid h131 h159 h71 h157 pick h3 h15
  by_cases h75 : r (Fin.ofNat 217 75) = true
  · exact closed_to 109 (by decide) [131, 75] [159, 71, 157] (by decide) redBits75 blueBits75
      closed75 r h108 h109 hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact h131
        · exact h75)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact h159
        · exact h71
        · exact h157) h3 h15
  have h75 := Bool.eq_false_iff.mpr h75
  by_cases h135 : r (Fin.ofNat 217 135) = true
  · exact closed_to 109 (by decide) [131, 135] [159, 71, 157, 75] (by decide) redBits135 blueBits135
      closed135 r h108 h109 hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact h131
        · exact h135)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact h159
        · exact h71
        · exact h157
        · exact h75) h3 h15
  have h135 := Bool.eq_false_iff.mpr h135
  have h67 := pick.resolve_left (Bool.eq_false_iff.mp h75)
  have h67 := h67.resolve_left (Bool.eq_false_iff.mp h135)
  exact closed_to 109 (by decide) [131, 67] [159, 71, 157, 75, 135] (by decide) redBits67 blueBits67
    closed67 r h108 h109 hmid
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact h131
      · exact h67)
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact h159
      · exact h71
      · exact h157
      · exact h75
      · exact h135) h3 h15
