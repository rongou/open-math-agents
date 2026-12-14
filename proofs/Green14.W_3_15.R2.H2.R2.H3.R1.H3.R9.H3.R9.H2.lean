import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H3.R1.H3.R9.H3.R9.H2` -/

namespace OMA.W315R2H2R2H3R1H3R9H3R9H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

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

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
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


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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

private lemma tiles_one_shl218_lt (n : Nat) :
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

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR1 : Nat := 0x2000001800000000000000000000000000
def initB1 : Nat := 0x830a81c2082000000000000000000000
def initR2 : Nat := 0x8001802000000000000000000000000
def initB2 : Nat := 0x3028140002000000000000000000000

def palCh1 : Nat := 0x20b02a1fabaa2d62a6ae26a8212b34a3355f65afa18f9d27582e5c64a4a05da7a569702f9a593aa28e2980a93036339c5a3b634f578995373850484d54779b4939323172819647467e747d7a94444345983f848b60834e6e8d913c7c8c75529956418a87933e7640907b424b88823d4c97864a92
def palNc1 : Nat := 0xa32034a828ab2a2b2135a662aaaf5d2d659d2927a4a52e3358a0a92fa75fa2a1705c305936503a633837329c4d8f69724f31893b9a49485a8e8043573995759477749941608b5491564244969b4547847a7d816e3c403f7e7c879346988c8d3e3d524e76979083884c7b8a924b82864a
def palCh2 : Nat := 0xaea02036c5bb84b5218da4aca3292d3130afadab262b34b7b02728a22e3c9943373549a8a783a551a63a33a9a12f7c399e96489c599f60874c3b7e697074814b5e3d633276589d7a7267643e8f38467f544e91804152855f5089629b5392908e7d4f4440933f45865c98979a5a948242888c4a4d
def palNc2 : Nat := 0xb7b6342130ac29aaa8b0282e27ad35af3c842b8db5a2362da32fa6a49c319933a5a137a051a9a73a9f72607c3d439e76327483493e385f593970588f5e69489d913f97639687647e868153419b9a7a899844406254933b904667424e7f7d45504c5c8e94805a4b8592824f88524a4d8c

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k1 (d g height code : Nat) {st : State}
    (h : reject4 palCh1 palNc1 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private theorem k2 (d g height code : Nat) {st : State}
    (h : reject4 palCh2 palNc2 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case
    (hclosed : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9.H2 := by
  refine ⟨?_, ?_⟩
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127 h133 noRed noBlue
    apply hclosed.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR1.testBit i.val = true →
          i.val = 107 ∨ i.val = 108 ∨ i.val = 133 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
      · exact h107
      · exact h108
      · exact h133
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB1.testBit i.val = true →
          i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨
          i.val = 111 ∨ i.val = 113 ∨ i.val = 115 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 127 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h85
      · exact h91
      · exact h97
      · exact h102
      · exact h103
      · exact h104
      · exact h111
      · exact h113
      · exact h115
      · exact h120
      · exact h121
      · exact h127
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 noRed noBlue
    apply hclosed.2 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR2.testBit i.val = true →
          i.val = 97 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 123 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h97
      · exact h107
      · exact h108
      · exact h123
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB2.testBit i.val = true →
          i.val = 85 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h85
      · exact h102
      · exact h104
      · exact h111
      · exact h113
      · exact h120
      · exact h121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) :=
  ⟨(s 94 (s 79 (s 105 (s 71 (k1 6 9 23 0x1cdeab0d0c1592fe6d54dca943821e121cb2a1031a0094d0e002e940d20396256b42a807db0a9c10f2519320d622ba9a70005442c497323401510bcae1440350f45c5c0ab81b4372ed50f351c660170226fcc1a1eafcb3f9283964048d4a880d3426e378292efe22e1302893545c20232c967cd428bc1eccc5a6e015158d494156d368962656b23714cb84107a9b282aed035b90f58251897a9924d385e5760a151668b2c8dcaa2a112c6258fb25934816fd1d474b26e49554533db45431ad5458cc2144b50c267043d55aa88a70a1030174c5e0f72544c2e57349542a2f0c844d087c489545e08cf6ad582a68960960b0caa413f0988414359a38add90aafe6e55d20a853715b83a5b22a61b56aca06873ac720dd60401c3acdb1c551add3d8e788c89296639f057444e025ed71b4a8e9aa6ae859a184debb11072bcc0905407854e174876dae08855b5b16c3 (by decide +kernel)) (s 141 (k1 6 7 15 0x48d1ae1740394b82444e00a3cce13642ae2d6428409e58427135b204a1c3690f608700d3444423c1504a5ae15b28a70069dd033d5a1344b67b900f2e610140629523f146b179d04182d2e6950b0e00701aea836f01a2e5559f45404b06809412a8d6b7b2683e66849999416b01dd783 (by decide +kernel)) (s 151 (k1 6 8 20 0x28ef864d44e7b242920d46605115393065e58bd02abcf8d0fa48a62439dad7bf4da264c54410e94ece70aa898b0ef0d7681f00601771d9a411145383ad9a30a11244722014c59d5b5814ab95302b8777180f86a1049f2e701b5c350875b42c42d89b264b6f1a80058580460caacb2e0097875ea6d31440125e732cf5ce1278c283b64b45c65490152a85ac39be44a1902808f0eea82009150264a182361c25736df1a8e1aa16b2880982e9199036a1989073aa04d0ce516b21823e0e5a20ceeb (by decide +kernel)) (k1 6 9 27 0x2ad764d1d19360f089a0dcf03464cecc064d88735b82db884c0a0e68a167ce141fda53a85186064c40399670928399c99301395ca6a2a860e622da03f0dee2593b915d930d1296908c4d798a9322bb261dc344225180a16419341e32642501a100e605aad1af0c4018e528842a7e50e0d439a270c3756dbfcb262f83f0445004234c4ec9ef2541c6a80e26a81ae2505af860e192ee71019b520dcaee3b353658785cae153081859f66a4ee0732cd108df9c072fce004d8683baf92d434740c62190d68300967b24d512d5eea410942ac3913f0684caa62604726a8a7f34e98b9138b380c10046a72a1aa950f2b72f79cd10770cb13c2065d734022221c12052c224d096bb56b996a5cbffb95509432cba5a2554e4a4f188d870335fe2ad0a50019abf3eae019a23ad283c2e351015eaaa5240ba920670344bbfe93626105af1058500a9549b70225a35a025d5c1cbbac10ee2029a2684420037039f3db2ab61ed72994e921078fc5ae53a1f84c8a6403367deaf55c441478c180f93a5b4e464d00b834e468b047a4158a31352e41e773c9b5e179dd10fa481c1b245d45cdbe4acb3902ebaa61a87ba7811b0d0b (by decide +kernel))))) (s 117 (s 92 (k1 6 7 15 0x1098ae95d949bc5c50d48a7982c132737441a4431a4cf8264535e72349a0338b5c0cbd862cbb12a9843662f114c807c90d1730a098b84c5322f2eb6c11703bf801a837cd54911002e6d2790545b519cd70f045ca2b49714200e6d24b62f7314eeb (by decide +kernel)) (s 78 (k1 6 7 17 0x7d84c82b0e423951934d0c792ad2a6139401530964bcf288a8898c98c9cacd3689834e00423f54e784d069c7f85a226c98148bca5592e4619c1c7c1626395fa78e3faac357d1d326c148baada6d502c95964c3ce1010e8871ebcda86fb05742134e3c8b6925e5c53 (by decide +kernel)) (s 134 (k1 6 8 18 0x1694a28a13caa5bc1648148aaa4a848e8b33e93aa5068085c410745b2ba5539d99a5e5ca4889b49218e72a7336b9235a11cc06bd59552dfe427abc1d95c4f8f2a48d8b0a61aa4e2c17444ad012e887c125d4e56590370b0ae06e72797199254c2b001246433c98aa4972b300acb536bbd48d14840682b61690082d7012cfb031261e479878d39da408c194083c520d40cc99ad9056d1ae7149b5d5c910a9a152583948433994b1dc4f8f961ab930248c8988d8e2532b982372b98ec1a9248f525c201580aa73e12c7bc7a0164924e34252e5316b8f1605765dd22b0a5a8308eb926c998402f1c935453 (by decide +kernel)) (k1 6 9 22 0xd6d481d704eecc6a92dac26f16915251abcb048f454b4a904ca96317236591b473d841b546af2e29d2fd20f7da5887ae28d2359e7932973947852151133007226cc1774cf06a8b92c1b4ca5ca5590280e498326cd307e9490f1811775be49b772c8896a4b69815190a3a9ca1d45c51630289ae3b884bbd39c46116efa18120d8be9b3ce2e571d860479b4942e494f18b5ccd10f73aa6deefe5843dc6c3e4ae717207e0a889f9640d548491e6d642948907a83aaaec31da6a21a0cf6901e79604c39d50d19593fe4a982e43a275cef4575955cec2f295541be4227b454d9027914845f6849756088c8555474d39be4a846ff7fab11cb0c4069929730330418375873c2d56927c98ccfa7260c8a3952f15335e89791c226a206dd3f965045c8210e06d128ca42691521e05ce3db6ba694434fea7894ada9dc69295bae749697961cf8be51bd04b4a073a3476f00c845c7d9774d3493714c2b (by decide +kernel))))) (s 89 (k1 6 9 22 0x1292cc349102dbb87828084f2f681653b4f49004e1e5e8d4024c19d1e70f2a105463ed693d006e8023d2c379685c16b21dd5b1d9799059e2fa0730bc1fbc49b5102a952a25415de4c12aa10c364d82dda1ae3902825b2abd8fae1c188d820e4d08db67117387720592660987cd091365ab7c35dce0d205ce76136e2c0800398568c8824e38f049849c6609a004dfe3298434e26afcb3505b0543cb4c9d0c825d952ed0aa6f11ef18644f9608897534140eef42bd552800d12e2a224dfc420690286ad016bd8e2d7c5a5e58777a357801c16370490e80590115616d925d8138543c9ac081dd869511046aa95398cc4ac154ca83f743c08de8c362e06b11e5544f05a2c9b0e29ba5db91048b47b6c9c76c4da4466101a3f3b805a294cc86ee9326d7b35af5a123049082d7700b1ccf285defcc9365991aecf0110684cb648d02e069929bc131e8449bb8dc5aba027187355927112edbd0868a809362084e74a2582c01cdfa1136679659da1837e68de863 (by decide +kernel)) (s 73 (s 116 (k1 6 8 17 0x74d508021208d2a02763d1af32485cb7049d53278602be0aaa2a5314f482c26ad6b219476a9d907c002080290249222e12c395021548d3f72e936bd32cb72cb46fd0862405d518f96e11110022cb30880aa8c68af5e0b4106e5549714d96b70401212f4022ae50f361b6423da95b0586d6e5958fc788361e942463e4594bcfa5d333f6ad6f5d9283084b12600b4e0736e7286d8e617b67948a012f22b6ad8b (by decide +kernel)) (k1 6 9 28 0x44897161dca09a87284fe892c98c30c26cf168cfc5146c873827186e5e344bad8fd0e206855d434c5f4727aac0d50d11492ceb4c8080a0999494cc7a3170aa766f353bc5ad08c5f92c56344a58a49a2cb31eab174a967134493a840429106d24be9adc923334293801430c093c1bad802402150096504e711cb9c9891b544544045e501e08ee6f0322518ca9ce8d066912682dae59100dd39573499679165313021862c7bab4cc22a03c4a62ca7a6c391cad74f17341a2aa1e0b13e2a8b861e9aa8d36a8a64256870c8a38252de45c4246a01e910b0dbf4e105cc5e211b967a659257d3512647091a25b40eef4bdbc3b231cadc284c12f369a51708b61bad421a5094c9a800e79b99e00b2454a9e0022b2821e2061b1669425074d53c72e6613697b4c984ede783bb00896a82b1e08bb04c0c601e9f11b914eeb91ad924ccc920920e0c74abae9954353c5ae2d009b00413c139f8441031d45100c686b7d59862aa08b8816986c5ed7234920178c5c825eb73284b35f86601754f18be0fe89759b5e103d3816702f008c9418b90c3559e007a12ef0b4aab5a36a62eab34c38a6eb468abe1e8b48940f40e60594c372f8a2b (by decide +kernel))) (s 77 (s 65 (k1 6 7 19 0x2d217a14af5514d47188ea4b24af70024f922405dcfade70f63317367db3d8bc8280e2abcb0bcea69f3aca167ed6f70be6a28c4756c6aed2a02f3a62ea729a92f89b7092c5b44da73f5d0b485989b753b87443223c9667678ddac078b7b804e79e6ccc1a3c0221106ef09daf03862f2c39f8 (by decide +kernel)) (k1 6 9 22 0x94b72136425d6e3af5da6d616c755d23863884221bad020ef54038490c2f2c26a50931a16ae5c85e6ea3c2a1a6134063b46bfd279ec70438ca56dee405856bac08c76d109004d70c1a2897326d012b6fe1e0d70b61d6d7da4585c8f2501372032e7b7c0c00435d2a6661723c9464e1f891d360ad759e200461a64b3c042ac3ba4d0094e328046af830c2fcb2279b7a9b45cf0ba0cd972595949c89332a9bc8be09b0fc11e4ac255bb4e5d505b4664951c58444c70ab87cd45112892aa10c55d325ddc0904056cf7959cad86018984d1a796240286679136e60e6fc0242c7d4101408c96787855e186736c3013a9f9616d966651328b0bf80292c1b2d473805e0ebda1a3949797d40c39da54431089509824d3709760447bc1ed01b7a5332d488831a23c34a047d82797e0b99d127e86a6aff2130b35b350335e645f75e386d5b174b872e691c70aa1a3175f3585e212e7f51f8244a76607014d5294a0e38220d1ab69d0e53241c516b5525d48231684d443fa953ade01077e5a75046ac06c9b25ec08beffb3475179100f276783a7137397f808024f949a62eaf0a523c660d069f89b4280b509b5ce1485a41a3f145533156f8db9b2c1576503472965b72ae2133c2115e708d44882131ec781a1d351658062689a2b6f05c684bb7889ead5204819476225b9222f2213d04d8615e5259a443100ca31d2989b6166828bc2808bc2ef85e5a84264cd5c53 (by decide +kernel))) (k1 6 9 23 0xb4d6d370dae259d8915f34091523629aeaef6813148ca30f454d9e04b0e09821e99515b0f331ce4912f0eac72b68708a0248f698a6baf048b3560bf545362799aad6e6b61a09402804965563e918260808c98c316c3b679904d0eef42cc9881b8d31eb648e171e9d5d6eb1a259330c3982d8e0901553d284adeaccfa5850ede85a049bad13a10b3d995c0ce847a75e417395c108009391c51a573a3e0349a7a171097224c39c48a2af8b3dbea27b1205ace99321101014a1031240b3032b42f1732cea1818c44dc81a1796cc4faddc5aaef32b0b81711172115c24178341a8aaaee9e9ca23481025e3d3aaf58135c5c3e58ad8bf2e1adc14f2ba7a114ade04ce20f18bca1861a65e814db7289424dec5a5e3d7d6109cb85ae2d21cc4b88457a3cb3a425114dab (by decide +kernel))))))) (s 73 (s 95 (s 116 (k1 6 8 21 0xaa028e8812ce7327984d49c89c718af96e4f772411e8235c821c733f272b4a9b837de211641aa916aecdc9efc44e01644e1862bac2a9ee9c709362b82d2b5ab54bfaad629c611872b4aa29abd1daf646136859aaae9980b3219db655ba7a6c7221bdb99bcc9e313acf064baee3d382d52adcaac3316b555afdb64410868acc8999a30231aa91ffb8b5391e481a56620c889922b7826629192a8c74a21dbd2f842b210cb5d9237a75575aad20a494ccdccb0c8bcc76b31e9e8e4b8798bc93dd9c58136af24857f295e38a5baf0e0c6ecadd04ace19e94314dc9cb0116b35f1452b32e6242a9c022142e8d7822290779028272488a9a21893 (by decide +kernel)) (s 123 (k1 6 9 22 0x2b22481ae463c77483e813e1264a9cbda9835b42e85569a8b443179ad22d2ad7a24a68acd0688320131006e389b6dc7f6f057412d10d054e5f8965c281005ad659151811e341aa896f44daa53c1bcb4950ce23118b44e11c80946850ab698509700475b112509b69d653e984836272026acc49b365808e44c4187bed30d59c40c5a13d315ee11c8084883409f83c4234fd106e4acfc6b352a3977f2a155238026b315a75b90ad4188eeb35b6c410432166ab6ad16a97812d01e6a68d44342f0b33dc4934419d6c5159a648ab4295910a0bb648c1338924d14080104b565d025c96cfe5092f592739ba60a0a4b5eaea924031e08c16e804f78a624959316fb602115133896c5ad06a24cc2a3a257ea2b92ad925cd0c429b2cf5d309892a05963c7a765d52f0cb3d34b1ea93f9a2d76bada5b1c924b3d85b0db1fd9e9a5d33489495767259f69ad3a200987b38a4cc75777db7dfce23921455d3d1068f229cad33d0d698b7c9cb4d7daff6b0796cc4754ca90723 (by decide +kernel)) (k1 6 9 21 0xf4f109942048a556e8ce29885b60a084cbbcc9462c15df851c2ab5fe270b6d76e22d75e548391c5396d364752a62bc23315322a3a26486e4118eef4e310488a2069cc265522d52d3d31db340a596a18925a16fcf42ad0027e19c00343035509197e3540237909b48b285224cb565847e2aad45687fdb642c5023e5b0464d02c01b1375ba0b3194118e79daa002364b016240d09140fae733d2b4032cd0f210bda824855cd08dc7a016e47204b00f1dd0ab403aa8ac49da994125e5c86a9694e5c400bb1698bc969411710bc624f164b4661e9d2cb308e8c25028932ac709291bbaf926849835c9a2ac466940a0aa47ad8154230824a07b09315ec8166f3af89a5cf22b0cb92dd681e5c31bd351a3daaac8c98b34c48c4ae2bbaf066b5ab (by decide +kernel)))) (s 71 (k1 6 9 22 0x72dcee0d34901e9e434b9f213ccaa9e9a2d9c1f2179f912ec490c750278d08128e6d6097f2c0b25423d2412a1319cf76e28aaf2f48d003a4233e44a90f4837940935af2b822ac9124f14c22424f785a83cf03c7b650d511d3f142106d50278f6906c0c90f061913feb127c5fa70ee384d4090a04bfe5b995877e69382f04bed3d55af6928caa84316a9052a25ad2f1722312ec300c9b51b3c320d2ed1a0d7d07333fd7811332a978b971f31ab0cd529651130e0a578e19438d05995b80105b4c4d724acc2cc831db45e03864646637306b96a02e0b19f11250e1cce6b2c4050436908b5b164a7358f61ae46868fc4084404280120735ac0e0ac912b72b1a9a5014d26d300f560d077908b6e8d81c1acaf892cd46f10db9734b5864c3eb127f9e2b25232415371202162b70dac5ed0022d50155b5216b75a2c3a11f855055cb5b0c3195bad20cef120250b364945cc7efb5c82cab2420424918b9e68951053dc6843c66e592fa816b5a328d6f802215574d5c5c169890b993e80069c7f9a62b02bbf2a93425ce8e5fcd5a6243d54052a3a14a44bd9652f16b45d58c16221e0d13c710f48261a33 (by decide +kernel)) (s 87 (s 116 (k1 6 8 17 0x367e8548ae826c1213e1a28863840f822e691165557163b713545a2ac15c520a76bc2f1065901a714be173db01482bdfc138a9824198296eadf40716f9e714110735a3c5749c22026ea14014c02402a84f89e99976a6504344daf4d13ce2aa1a19f85a6d39393615204e7169730470dad06d5fc218226bc688ade395c4e0840535dbd7106960cc1648147db6792f4a4643 (by decide +kernel)) (k1 6 9 22 0x1234c3f10e2209a40a39090d1f223eb55a7420ab009391b384c30d56914f10b884ccf248041a7a69e0cd4490926718a2e7b8423863d2492500c60c96a738903ed96784042a72dc6851889c406186ca2750847a725e8c1c90c4182edc57576a0c7422928c6090d00b7db601b8d11b9b236cb01bc10878c12d2e4a1929669576ca848dfd6aa98d156314396bce463b548a59c92a6390d8413844f93059a03d7f3e0c43f06fa1b5937892f84d1c98208c30d0b2cc031e01840a9095b89e09083455a843a1a2625373ea789cf8230b20c31f42956327d87a678dc90c45afd28c0aff40678fa72370c683e48d302e1c0c4fa6084aad53c094e908e8e40e085ac690a0c1fc94340a23301b8d36c97254412738a782405be5888555d2a739ba0639b2881955ca4350231a5e68941064d8a239e0c32b0c428942d70bf41a02e2c6803dac56c0c383382872050e844a449e9009987061d08da604acbd039c008bcee3727274e14ccea87ab54bce57d391558724ed41098dcf0293a2b2cf5491b4e1fa6635e39251b3951dc140221237361d00ca6d11083845d2dae75490ce3f852098d47d3520022faff23fb88a9129628d1dc04ac0e62099291084f4febc18d29b6d083d872fca178208ea44ab9483a9208d936491dfd56d27249c90e1d404212d80c2fcc921482678363972b498ec82d7845b0eeb (by decide +kernel))) (s 119 (k1 6 9 24 0x6267bf119370b024c018a402c2711b0d6b1e4504658ccc071c8522318c4013dd4844c9aa9cb28d69b3e09c35a2049cac78b047a19ff85c82ea57672e1ce26100113264e3930ecb8408025631893dc6955a442512258b9b30e6a5875992411ad30c53cc390b5c8d9a2549a0c39071868335a6b4698bd129850835a1c998c38e58cb1b8e33c18e027894c99c8d951dc3a803c9e1308f31e24a432c678e31ca98449405c31163012ca027a345954fc9e2538accb1f9031988c38637a5d63b68bd9e94ec01558c72e64eda058dfc6906db26ce8ccbe2c38d91a02206a5ae097836bac9b8945c1a0201704e60b40a785c9673328f96aec609c80662d5d701a9aaa0e51796193ab3282c66f462c16eb82d55025c6e3320126ba025561605dac39dbe4e06d8612aa5afe9e940e305b55ac661714f82d09a1b6d32c8421008f4dc998c8bcb (by decide +kernel)) (s 135 (k1 6 9 27 0xa7287954243483b0e4b96d68459300445e5e91d68d35710b8c380f3494bccc608d1ae1e54d15ba5072388c060b14cf3203c6ca1c790258c371aad3ad20d216248a501373186052347564fcaa18954084a49a03303232c6243c79a3cc64f335127e30d59dd62376b2c80aae2a6397ca025db058382edbdfd300b80d27835048e633566441cf2e6b5ce531ea4e4a31ca09cea1f9aa610bc9ae5056db6b418a58fe60f1cefc42da1ad12c99188ac3c4eb1bd6ef1b48c72eeb69ac750d425f2a284522b312258e3170e781cba9daa4e40e18c8bcb026d922f3c05a76868247356b72725a4f4cf073e59a4bb33079e344a5a31e8f952f92193c60ea92d6293cfb1336095bd50de5a1a59e240463463d3e1ac43400f4f0348931a43a0dac78d345855634e3da0cd11c0ed419d6d0d06b4885b13 (by decide +kernel)) (k1 6 9 22 0x8ac53dd930d1080cca44930d20908c2c9b82c4e6a5a01468019319138bc95a494238e11cc0934c5a304b1304e0c91cca4e30e070b41807a334710025ac1889cf6b84917f34900b1181b58fd06c523f068aa18e675a844e52728fb6cfc520d32662f3b568472c91a6c2af06e34d88268342391433c360d28b9ca718b7a2324819e26690464cc4c5caa570bc49393366560d1e084e72a01d89c718446655d24a3985187231db9464606c7001383b7680e6032ec7a64342e5582b1c07053b537810324c40c390e18b25b40498833b449a40105381c980cc326e95088b44cf781876a0248426003888cdd7a884f4eebc1b20469147769cb812e5cb867b89de98e4d27a653e2c86c2c6b31d85521cbf03187273c00a8f340c73b8144e0107386530e97f9c2eb89aba5b2e0a5446e38c19a02e2ee38ca416d9d2d564998bc7a6c59179697b4dc20373621211cb120cb6ed5032098b20e4b663365b2046d29f44dc05767d7de2b342680272e1c318ad323142d50118f430de8b5594270a5ea635af00cd02cda0123311a62a989e987360d108f367b8526b0b2993553130de6d52710bda62629c225a84b9dd5856f98b7a68852059be8543bf92327a83342167469a37a0118e176841d13382e50975c3792474dcb4954675e652e6aa08368733a148d5ce82026392e20510028426b0db5504e5ea5cbd50d69147332846c5e33bcc15d6d52d136aa9967834cc11d534b3c74e4c0c1832eb31f8d246729048d08bac088b92763 (by decide +kernel))))))) (s 89 (s 75 (s 78 (l0 0 (by decide +kernel)) (s 67 (k1 6 9 22 0xbcf9006e49111669d22d4a6e3308f116da9aeab49a49aaf5a40e325eb17d036ce66fd38e48149360eeb6536750ebab01d2282ba54e82ba6f025320a736329a7415d34b5c041e40c0aa9c6fc09ac25bd829ad902b1f5a52954875f506818fc81e2a44a1b01907f650127e213c175ee6df21d8e6c3aa259a4b8e9c415d186871286c5258a281fd66a6cb035ed6f9c177d32a90bedad54c4be292c351e1b20beb9cf561290486bebd9144221636c81308cbc1e58a7c8788523567ea440124ccaa02fa14d4661752528a06fcb7ea536b42c1aa44216c1caadab6f6fbcb35a1b48495ee9798e7d5d4e52343426607e21329ed71c510b0330d3e5815e55b936c04c66790d2a80ad36ecee99606897563503b1826df7504bc9d96920943a7e7f3c224b012a281dd212fc1ac1c8c47fb41859a558b45a031a2edc479b981b1605554a4d869b8df8391041c0f00aa8d929106c1202faf6b957e0d2470c9401a217ab756c507b926f620db9f4ecab7915561c6cc0183d26c914c92e2690121ca10f08209ae586505f96a5c2d31b884048eea6490e9b4114205e659843c106c20c342253e86824055364765d5513d3 (by decide +kernel)) (k1 6 9 19 0xb6dd7d0d0b2240601e8793706835907291a6dedc3209128b4648964c07424f16b084aebf282f1aabbc8794a48314336e093078b57913658655ee346c553716af3e55582d99aed215316fc154e3b49d432c389ef3b5c7712bea06491aa610420fedacaacb90acd73f4c58f9251096b7e1309b5a408fc24fdd22b932d249ce31774b1c8d2e7d6ab7a9f40c1223e5dcdc291b2691b14da1910aeb41bb3d5ac0821cb9e435aa90b1c2ea7d25048acee6d00621302a1a513a84cb2dc6ab6079f43164c244a619137515bdcaab24a0950bacb6b8c8304558e08965632da4c0034941fff52472966235520b9fcb6ffb3f2f06239503b175ff4dc1e091106839465d0d8341e2d0de91fcdc6583c63fd155118b12c345db0555b8df8a9263f2b83c4e554904ad95b5596cfaf6b45b542068858e719d4da4e052c7d5b743fd0b6d12abe8a87bc871b30062d660021832586e55678a257d19417e5a966971a956cedfa802894942a1a096141639eafeacfa2123d3 (by decide +kernel)))) (s 95 (k1 6 9 23 0x1e4e85527329a8ca1634a1a24c07406724d4c421dcee742af085d90a55496f04986d565a7774890e95425cc1f875a454b5825654aa89a16d4d9c0d579f48ae1fd2cf630d68e9815969b5a95b88f659136264974a89b292e36bf20ac889a960f180cd7025e246a25cb4ec92bcb0e2f84d44ceeb15b3ec3515054f0085b599fc320229725e596db05427554e090094b41b1c401463cf212a4aa461300800d14b3a349508ed6c9de6db15406da40a8083c40645e29e344415d03f964f2c2bf1b57a6cf5532497bc879962a84cb26c8076e42c87864aa352962b799e5640b7c95496291599b12820b9ef154d8b44c10d503fe03384eb4204c035a1e4a5c8de089db00cbc18b385694a53820291916a088983705b871a5ed262f0e868682019d50c9e02849bed26011b21843f8b4eb545ce6017166406e24f1ea8306848cca6e03a210bec02418879a8414e00acd202700293d4b269a31103a804ce6986f3429821357c4dc68b41586a434e5a21052f2c18d5a3 (by decide +kernel)) (s 67 (k1 6 9 23 0x5a68a992783289a459aa92804290a14993364d212ce9471c2da5d9a8381b9efb550954dfa21415b932b9c339ae74a0e79ea584d60ecaa027a665c24ebd94ce21276eb52959e25e64b354b4e63dd5efec6e40bbe0897b8dce96cb2495978990f14bd48120f3a76f8317cf0a3af6497b98180d59ad2afd740eab4ac023b3260d08fa956781297c3a9bd4b2e0adeeb0494034ef2a924340ac56936ba5e0521c782b4466c34813a2926191f4b8c2a8178ad11dd0f3ef25829a0d0d0e929a71abe4f97a83279b582b9c16e7092962bb40cea8956a874adf78641acd60b0aeac0131a196e309be7b0020d5842510160763d362d739c02f06790ecab78631e85bce60d2a8cb184c327938d13e3884ce1c8127a71629654a1905735f5e93ae4ba49ab6b45b8a4200d2086b6ad967f338815f9639d204bab804e1443541e4a0b190a1cfbe8572161ed7e301b080d2868525305e106a32dbf1955fb077b44324dbc58c86f05ec567b9821b0196128c88557e5da68753f1848c06b5336df0d495579607ea20550218216c93eda2c6e15e4c1a094ab3001189098308f4355430acbb0ec66ac7d50d58f23c8d352c0659a821cc688370a0a521cda82b054b6580231e1b3eb71cae3149208501a011cf647932032595d8084068a4b2f2f8644d52c0ebcf0a4c3a1ab2c928480d8497e281adbf388482c6f41a4ad19d84a474de011112f9180c339c6aaedd4a4418607cc733da40041172cbe86c0a0246e7482084b2664a573d2e01084036712cb993176371a33 (by decide +kernel)) (s 43 (k1 6 9 27 0x59d56552f34e038014242845b2d419e321579e5a1289e243538d29aa80eaefe38d303529071169076351550e175f49ce52347992db84c5e0edaa2054791a70019c0d13f0a24861fd38c8fb812f9201f864da2d2641e3b6ef4a08265160c0e64da0162ddbdaac9637c95d9a90702a0279697f50151139cad2aca25e640a5d2058f191f78eecda01e7a83225e940ca10e9b81cbadd3e3ea92d5688360d55723c65e89344de4bc9c6c5a2d3a22d02cc8b96a122d494aa5e04b0b525edfcbd1ba64807095bc6859aab868b48f751cd06f41f6eb3ab38847620ca0881429804f2d59f93260c2824e12c3c67d3538c46966c60726680ec78c89ee4d889aa3a68220334ae99124235704ad12cc96f422d0583b8bc761677d9dc763d1798329f96ab5051745aec70440e0f1028dd2c6097e5fd7c5c2830e88307a58bcdd3d24bc4a985de49b3901264cd534414222a7298914d202494fa8aac093068e46812029170292c367a81169a90a6a53354c02522a5e58e89aad20799a2210c1831496849b071a33 (by decide +kernel)) (s 61 (k1 6 9 25 0x4264bc72c6ed156925694121ad1570294ac8e76ca092f0a95a8b200d9284aadd24b848bcd18e666f9ff495891e9997b960144c1a49e55c702116471a041bfc1e34f5562506a8b06d59415bcc4be4bb20100f1409c28baa8b6f67052260700156512b4e67932025175e07249c6f462f7264c10c80a0930ccb822340294812909212524133e04982ba1a40c8b46c525e55249258ad522cc2bdae1500eaa4604af1603ce10404fa1a509436151d0d04a586487e969790281530aa1a39c9985a108d26101a1a19624d9370b594aa89d9da99681252a442b8841a70d56a5040d6d07067352adda1a82f2f46ca3401a570963b5630395434340cc0520d013cba63e7d6a56045403b20660bcf1a0d3568ccb2ce990550d43850a844930c68b9ee402ccec4c8d1d83465af3cb12644cd324124aff5e5b91232caa8bd910693278fc40442a0bc72d5d17d1bd095e900a909544dfca833088ebe4bcd1bb049f166b94c22a87e834943660d2425a0e68963e056e04f4b2212ab8899c33a1a5e54888043490940a29a8097110994435837a00cc8cad56497c92c152255634b7cb710ff6294f280812b183d19add0ffcaac8c24550d148f6c90127284346593149819371f24a89b910932d590e839a3d2ec022099c1a92d38c49a33 (by decide +kernel)) (k1 6 7 19 0xaa0449aebf2f4266f3705d7a76993102a7a41f8009168ee46050fe22695aa91656fc58a5590c4390c0c9a025fe447baa467b705d58c070a5c1a167c84b83276d01ff952d7f093aac5a127678e98233bcd14f169592c2e251498208c1005e65993f48ee9164e2dc67b593309049d0275c0fcfa3230661cdf2c89827281dfe893326e89b29908bb310aebc849a73 (by decide +kernel))))))) (s 77 (s 67 (s 129 (k1 6 7 17 0x12faaf3c41316e106dd009e78d20227d36d2206845f1094121578e38a8670e8869992e1c5e78d0567156df6a0837e1134a78962255972de1c5b504c5a660bcf5452319a78979742e29128e0934d113fad0a7234825e589c72f275a323ee13a978e14b32e727452b21105e7a89a3a426245349b943504c7e8c549b9584c89c522b (by decide +kernel)) (k1 6 9 23 0xb7e916f922a96f392ea42d91708894e68cb0663244248ba2719e52119e35fc9015a8d8a2265914d00cdb3344575a3c9f915814624eb32dc816a170da56f5c55827252cc6aa4461d8a4c34575a6229b1354a8f2061ad42c0402acba53c2395a583f2eb005e84e4a474a312c4e14c665ced5e6f2ab299489c56abccd23178a674e09aad0db663f9668d2a98845e5033790b59704d6b268fce3ed281a32c18cacbe435c351a02d70d2396fb80d4d7f36b0c8d2c68aa5034bcf2067f5913bcdd606034f2a561a23cb0651136bada1dea9510ce26d65e4b6258d332c110bb5b9064975d7f598f1509b8747296495e49b18e52fc62714fab1dec096477148d05597b3fd8dd2e514d28f906e9425b2256108a858520d05e04f2ee9f874ab95a426cfc3ad1e032d87ad16d617e0e91e38cdb45b56b893617a8c447a089eaf8bab2d045b96ad564ad968d48c7f582b70086905b5645ccd40c269b76f210431913945189e16793ab2e1b68be32d80c0da15d0d3a290c8740b8ccc39784256673578dc52d7340e9f8241b54a59b919346658a4154917cbafba4d1d40ea8443bb2481213876294b38a6937c68500dc53e7caf9e0cd1d13350ce528f60a6c8b13602665aff7863faf8b (by decide +kernel))) (s 43 (s 95 (k1 6 8 19 0x7b6b8fc03dcac908d6a8c7bae4346641288ae958b9ad52eac1844b67e113eb6b99c9a373c8fcead4a54b8a465f9030526b7faa84a6878fcead860b6736504a019da60bb0c89be4061d803216c30882f2c36cd451d63412674d940869092b94a8c074a46a143c2e59fc080cf06a83a1acd2cfe94d034020337e113e2c530028d744770625388cbcb42a9a64040668513444dab (by decide +kernel)) (k1 6 9 23 0xfcd13825416d31fe108444495310cb4077916a74dcb3da87f16554bc0a1a0318b087b7ea885439b28aa259309f521669d387d39759a26118beaec7b4e6a1364745cd7069547467c822d2a5549f7a51c4948954af81334326c16ed19f0c1ff9e7eb924abbc4317d96ce1fea8631c6ea1352944f6b4af1208980cb6fac9030ea4116959419123ced614ccd12ff052cf612464b409c1d80c914362f9a026d69504c89aed1184040a4a8bc3028642607209c6799a321e4324809c2ebdaa120768f2089975436a2b6cb1733ea90c4af566373849f617915c1362d8709b2e04c52c662a508b911314b5429e0498a64394b33a7aa748494da601cd88868b57914e3c08c50e625e468cc9cd923af44f024d28e68101944f01ccf38cebc396f92a896cfae16a93595da06f743a5100271c06032c89aa628294492b642ed490d2ef40851e0d259d80a010cbebf160991e65425b7bfd220bf9944ad8bf2d3364c47e05216502d64c656959a402bda4578e1933698b8223c45c91ab1be1286419027e590b490826126b6915a8061136ac52c4ab418ecf100682f0219654a521cba855d2d444f400f738b5a9d859898bc624ad48524cda5075a46232c8679329a4b26a8bd51ab829133478fae7255748489354165325421105fc0e6d05ed40c4a7d539b2d55ecff6f82fb60314897d13c7d67378ebc351e10524d38e0c1aae6d056737c166e38131552ccbf2f8b (by decide +kernel))) (s 49 (s 95 (k1 6 8 19 0x4ed2a56ea50a54d48373b29541797e34a90bd4af00927b0c22acbe47e2cbb0d9642914111069e39aaab24231a4d421a49aa4ec5e6a0e8c58f57864a789283a42de02a10889808c69e3127697134a10b2ac983548db7cc1cbce49b02a265b72aa9996444ca02d305988bcf1f2ccfef2dc49e0ec6b97d79d62a465a2f9314d2686955644496e558340aa690878a481d7ff7c7cc3656ae2b05421a4a58fe5aec03d4bd8fc3100455332cb06846bcc4272daa17e5d0788b6c998ec5e20c76c0d098795b13 (by decide +kernel)) (s 71 (k1 6 8 18 0x76b10ed84b1684ebd9305354a99dc07028cb1fa54e5b5593a1914d1e6686bd9130f6d5191317983d23110fea17c070ea889843065124f6b8baae2b306a4c5c8f5423f2083844446618ed6eb683bfe6460527e18dcb9e6b90e432ca688926e50f2409f5b95bc26c741693aab231867059e81340a32ea4d02d862ab330698dc1920e09913bbe87209250c20e7cd48adb246389ae081d4970cc87904c5a2b56c32dadce02fac496530bc8c1b2dc08d95659f6c7f610722a84b9da450c6e6529550f2449317b92198c1215e2c32aaa0e8b943584b015c3848159038158332fcb (by decide +kernel)) (k1 6 9 20 0x25548c975f0a12a1b5524672250cd68d3c904d474434285b2a2415c5c289ff1548be01ff98fcbacb64803028885591e820fff08c036d92a98f9214e1fd4340ef34140230226ca1ddcbe144c12cb95e3039e36acbdd41113139ca1555929654e6c94a0ad9e58306934c45565dae8bc2ae5313a259331d8c568332987802f8451b79aa210bb5f90fecc64ac279e4744a4425722258d84d744e76c12ebc638342e0c036f8820da091a58c39f15130ad97a9c86b8e4574c4ccb59b4433b26e245a0b42ae9e4b181d16d9f5dadf30f89a8899a43bd17c0140b42808a4c1637175fab8225171524dab14853755c1a9ac76bc4d132218e79c2db1d452f1c0d387829749625328c2bb750c88bf0c67151345b77ad9d5391a821a58cc7e5fd7ea14441a28112386c12e99360df95931d625236c86401b805c5834254e52c11219a410a0c03742bcb7140960c87834888b83b12facf3024998ecd21538110913ca87cfd525f5346361e257324bc41c7d80e6264869f43190dc0ae5388449051133c8d6d197e5893 (by decide +kernel)))) (k1 6 9 20 0x78dfe4512ff551a65fce1ba34a20f32c58d0c6c4f4c534265489865c19ed48d19e80e29834467b7448ea210aac9a365143db64e5985246fd695865f825f474856a0e6f70289411fd132c9a1ca89fa4e90e350bbdc9805ec018313363b88701e5e92eb520c72119ed72828a0d37da649943e0bbcc372facc629df526f8d0c989e3c99510d2aaebebd027d2aa15bb56b85e150314b25a233a1a7d4ae8f7989306cb89202f2e80112a5cbfa41b6cb2619a855506914d89e162fda209e63a5113cc1bce1c88806bc056239326d168d09295b3b80c5e09f70f81ccc0dc5262d10209267d8a40107dcf55660cc6b36df11e0af6472e79b2ced0ae6335c2a2116c9ac88a33ac8bcf2c498d392228887f31c1a8d066a352928143b88fabc0a7f3f2e46bf078954069913c1a1523489c80b0b127d61ccf365edf214b0533dc7fe84659e468276e3f1783bf22e8514c954154032ca2155076f30c80845bd8ecf2ee6c082a2a0355587da3ad084937997453f455653cb664b3127e374793304bdbf54513b498e8acbebe2f974364c6c40cf16882a2e8b110f05a069e463fe7d723742104d31f712b9dae9f5006764c0c41813626832ed2dcfce53d1f4c36834cda1cb619715fa6a9937032d097e2c5644dab (by decide +kernel))))) (s 93 (s 71 (k1 6 8 22 0xb48b27824662d6d71e591a0d193cf954414aab67de842cf21dbe40389598332f86890d2a888e8879b7684b9b72aa177c8e2cda028942efca90a346a8997c9158038b166e5aad6ae481fe5ee78bd9915bf48b89a838342ce9797c6d5d4035a82b536fbcf292b483e56cfb925e316466865417e499f560eeb62c170ed59794da04c705c1210892e537523f044b306857590753261eefb24b069c4d5e3000a1c39b24b2c1b50b3467b916ee2090b9079a27329a62663704b060993c122d0e3832aac5bb6de273f8d99e5fd3f089e29062227000480919e5b2c38fafc816401090dbc71146665832ceab04472c790d3b4b8e222663 (by decide +kernel)) (s 86 (k1 6 8 19 0x392fc063e4e8dc127e6d073c4fd0978fcaa8920c6a148720012b9079e641b30674072cc029b833a91c5ce93c6a0613362c40aa2df00370d485452119924401df88c4222d2b0c9923742a290d44400e8b26ce3813288bb9fc3bde69aa032e41b306c5f65cb9c8718f11e5c96b37728ce19707f19610a7c9a92be84847e34c928856de0be16002626ea345424e56240f10bcac6f73e924e46424b135da49967a57c96ac75120b1fd3908e57ab09c8d284721aa29e6399a32c2c125634262674cc629d251283a02623bf56190e7c01354118998d57aa461e152465a42445864769332839258adf66518c1b16a37a867889184e58b3 (by decide +kernel)) (k1 6 9 25 0xc5b542a27f2f26a324ed5f406397d04d09a878e61495238bc59a427b2489725424c959e5b97d556e3b4871c69d3c71614f499316682b9c88b08212064fcb627d391ed22fa922b0f6f33c614e26c70eb04938feade5840e48c6248c0624a972851944064ac8fe874e89895b419228988d5f4466d78c26c7316c71d82c71b7e08ce082f2eb2273a426091ab3b482608ebfd6e44452f8b31cf31dac53dd0ac628445c4f13548529d2190498b8b1676352b870cbaac7105927f9795c0d4a35250aa96d79727ee54b0211888c319aa957068d5b40c9cfd7da30414bcb5ca3246aae58b3c58c972590c2cdd54cf3ceb49d8c5a10aa52d29ec431c28ee9231233bcc9772c060a5992e15e59e519e33623e5795a01f415b10f6973cfae4b00031c23109f964c43afa3a695ccd71e7a1390b3aae5367c2857d78d17e928b203aaf2cc9a2b85a9679ee400ab2937853f0c8e3448a903f0886459ae0cbfaca20d12c2412352dd285f400a9090119a422395928824c5e980804a59e5c832713a526c8018c5cc42222b08f2573cb7308e424658ae320b3a5c0392269192a8e69971ce25933cd118816abcbfafc62b5f859acbe2f864ae41c848ad892322308b72f255a0c0a58f231816b90ee15bc14e05c90c890a138308c68c3a603e4ede64e1247414858294183464a20948ca5e796f374884fca6472f3f4821a3f3ea78634da45ad79064088b112b35e78dc839c5967889955893 (by decide +kernel)))) (s 105 (s 87 (k1 6 9 17 0xf5120ee40184b54326a3820d5194391a5908881099029a80c8a0aaeb064951abc15884f2b1b1d24c1ed38af338540d235cb861c7c2ea7885c68405113269979e112d0d4d2b0c58a526587079a105d76baee6af3e206629520c673930b33b3894708daa4448bc2807e91a2608f66d7281b06b58258977819cb9946bf4ca0235518d4564c15a94ecfdab5a801dd7833a66b62b36742c2948a0e868449e6102a093f0ba024006e848084472d2367336b87445c088e4256324e72b9853493b851c0873c4270b39427a4746a2320b46af5c4294f0c7ebc322689c9b2a8a5a1c60ce10e700a622646838a2c8871ca8367148af4856980e471c60b5c8a6955685eb56a2fd27ca1c3901c6291ad2b3e1192584cc56bb136d9ef7664aa691b3baf07e3 (by decide +kernel)) (s 95 (k1 6 9 25 0x1d995a5c2cccc7260243c50c4f18ab1246d5cac401cf765115425841486250aa6ac6055ae5591236051859655a47584c4919806c8c9b8443af544488ae49cebb0f8943ad62ee131782c43d57f722811c3add6badb2d988621cb9838ac97656a9c1a35495110179069c53c4a004c2105e20126c7128132b9a402e0554ab7986c764d11752f425033ec8f0b844c29e6861cedd1c4aa72d122f95a1145bf165496841e0dc7ab020b8bbd059602b4245a0770c46e59f5459d03d79064420238c5a4b8a8c97472d89b344b06e70ec82429226db466095afd2aaac28c198ed608caa90ab934fdd13ecb256004a7e330c60e2bf5b2b5d9a8b20477016109c494317f0183c0b392c10e5bc427a6c405b2ae2866095802118331dacb3396c83d72a8c7625083738952c81f42a32c5a8312c1c57e3656251d9da0ee5a70818959e307c4da82aeb (by decide +kernel)) (k1 6 9 23 0xc7062654442c49c9855e000b6b8e1c5e62a004d61f688a462c372badd6b09205b8a349b484d44048966b064ae5ae58a420726a61f0d609344b7a2a4e9947be3bb026a7a20e52c36a0397e30500f45502f56c80b799456195072c59f0c38a91a31ed43c5264c5c12800a1902b13574908361851ab8ae1cd8620f0789aa0a39b84c18b3cae95a9c572b708ba114b2431d41560dba282a43894810e58d59f40b98a29821c84a86d3060b55b4b21ac3ed351d3bac2915cf23249b7dc71f2ca3bf6a41e070c4bbd4b400f1c672bc73f9c56c70a523021a25e88ffe54192434ea77991ced93dd1ab68b8fc75a5c42c80952a56d2ef126e68e2c18d3c694e54ebfbb0f500a4352365c07543691cc9394c69ab5c1a7e49750f148245c0ce0c6905fdcdb83590a4d387fdc44130d52dc56166da21fab508008a5332ef52e1837a10ca674e2bbdba1884db49c7ca7127871f2fc2cdb455662110ab8fce1c145eb40c9e6a76f857670c1803557a72b55965d885fa842268754cd42e14a05423aa2b72d4613ab300051582196e722f10acc2eadc78d22c209b00665737660ef6cf1286c228183aa4497067759d3e1b47d71f917a12523944063b166c5ec476390175901cf0a6a07e0072bdaeca5ae7830630bafc6b9e536cf5ae93e7019bd3f1d8cc644 (by decide +kernel)))) (s 99 (k1 6 5 14 0x8ceaf1cc1d31aa3b082fe00070a6906075d79a22b5550bc00c344537cc526a4093 (by decide +kernel)) (k1 6 9 23 0x5a6c948addcecc00ab44d48ebaf02916d531730688b78b8b378234dbcc52e40539ed3043afb41a48f639d980564632264c857a797aa91b341ae350308085c0acc65679c120994445a442ccab46a360f428bc85c826601003a6080133e804bce638ca691ee658f44e146c32e6f05642c719add238a4e29027825231913840978cbfde4155d077f948e011a9b20f22027a663bafc60de161488c9bcc49361a1904615ccc560bc1a397198a6adc6f985100dd2a8944e58189c60508373a1a48d09868f14fce0861a94422e0d35783cb7e2cda21cc39db8d65809345cc00dec9984a7a6a986229928f28343a1a73e2b6da4410c78d0894885006af6c9348045164a79908868f36423066e4fc3a16795c8debc9762af306c143642a451131d8a2078c4af2489441a5ca12c22b25e7936d81e70e9853d36db8129351c0a1183345a25143c42841800782449942113178742cd835775ca9d291334725fa99057a58497da0508c3ed7682e442258152336110e9aa6ebc1051922ad49179810382270dc0a229dd190541391a35010691e984ba51a41287434110b8e29e8bdbf464f570346608f292221d3d063366f910e726701a58bad256d0ad43a799bcaa7d50860641e9e8c2fc74a45b52594bc262290c123c286783545145e3d0b9544ddb244f232c23ae0463d24ad22f478f8b650ee2bf5c81db9a452ee010777a1b2c6cb158ed6117f72c9c49262a0d9f8f2a40eda05344b204c51e9daf484464aad49169f846008552329b03b532ea4725885f16e5893 (by decide +kernel))))))))) (s 100 (s 89 (s 118 (k1 6 9 23 0x30d5283f29499c7a29aa4603423a1e98da24e4a2b9b06bafa285f0f4037ce160a470464a8b55eeb000623029446cec472860b499e40a78ea32d07d946193c6d10e5c5e591b78e22cf334e520bbd0f0c30ec3a518837c90c92c86d96cab4b2b1a2b665b85006c0486c8db630e735a0d51d7a506a6a4f3e4f3c253aa521355c4527611982469f934a44e5558ce09360233215d2608a1c1bdd9940d8a1b8e793b6cb49292940c806c4eeb64cd2b8243e106a051162bb17f2fc47c64a89a111a84ce2127d5c4d01d55dd162675889f599c0f046c306bb80200cd146b01c782b5eb12a2cd923850e532c945e952106dd28f8a370a86ea1dc69ce60f9c44ceac49909e42d9751cdaa527a210dc28949a719300181cd03e6e90399098234665455eab12405ae32a13000ad0023361861df30db7342964e24b2f02d4689241b74a20a9e210aef6187146a6ca242ae8c7e271c638a09ac39c262b870789461e1397462775a163372849d2bc76272d6fd133ca666c44492a14af926c8287256181090d5d3965ced4ef4c60eb25d55d6836eaa6b11731e3ad6608f146781aed3aa5d06f992b2c541d0dc60bc5eb3a35348e653718964b4fd5f8a421a9df8a49062284906b6038504d2821094a52978a2797580c669e0410a044d5334a049d98a32a9c68439218322c5020f5a5d967cc2b (by decide +kernel)) (s 126 (k1 6 9 23 0x2127c4a9c9e4aabb96641ab1a9b5326498bf11f3a929a8699cd5ca53732896d724b3e188a71b42902687904a49a70366d575a964db1bc32a47029f9a505a90bcc151c60aa404fd7c08ed4130cee7a54aa9215bc24b2809d9573ce2902864ab728dcdad22a18b8d6504a5b35a9e531319b9494f21f0cb3815a3114a89c5acaaee8c3e01f6d8465cb1c4d509cb1218bc2b1b6ad7ba1a78f5ae61598a56aefcca6267c41b5cb6c5c11c537af530a0ab336133ca01a7cd26a255d78a9443861b64a2994d8a65515d3294c32d2c592ecbc25189fad2e209226ec4119d70b09ca310d914ae7c156c6d9153d49b3867c0a0daa42ab194aa1f240538cc5d6c368aeb8452096016698d80faee04cca06d524960f9698a92abb8560372989bd64b5c2e7558e1142bf16c750b8f594e2a2154d39fd2b4a40454cc024b8a7bdf95fade2aa170f986d2aeab0b5c47ce181381b61ef4a9a0566c62d96d5372b3653d490abddec5eb557ca2490c6743e1ab8c46c3 (by decide +kernel)) (s 110 (k1 6 9 21 0xb21ddefc66f3e0333ab502ef79d357d18f26f88a6900626437c3537254a9ac5f89830c41392f26870ca4f920ae119452ca0bb0543c3e1861aed7aca3e4e4f96505d41ab532826a2e3d7f54534ca6208418d1b2f414fa62089c973c847ca25a2361d8dc6cb669035596ea41f3943802a1b0f939b190c68d90057f6deaed6a984942e10b0090aa58921fc1ce19b510d00d46da4345b1e3a4d42a6c4debedb0dcc9d506eb604b5a9dae2c3d7f598d4a30034846d9ea585a2e62f91aba8b462c3d7b921b6d11c0d3262082e0f3a4956c3daf18a5df64c5e382303aac1e50a670b2eae0b4cb9e4325049a8270d5fd60c5103259beea035e942532f80cf70b8a08afd2b540d5993d78b652c3a009ae26c97079e04842574b64a798d877cd36f0a3972c75144f32ae81438a49c00897008c34b80471a7086ecea21b24b8da4d44a4f311ac962255c6025d0d511716982c178e29b674ac6f588f56a4f098a46bd4f47401d8ca1ca0a1007965ea4b82100f1c7f58a9d078d432b0555dec86a6bc8e79a30c2b (by decide +kernel)) (s 86 (k1 6 9 23 0x9da05da941c517f1f9620fcab2c29a6e4b941ce7cc512695c481a1e768f3152e39d28f9b58a732a0a8de3e15248d4745aa095b98180d19237348a93ccc08e13c5c8b973818db2c7b9839b44ca65a64861b24b2ae1c5a225500307c9252872880016d5068a99adf19f0c38c46c3d4e9054f2e358631b73928a980941028491c4a4f22865742a40f857019a8dca4a8104c5f48a80c3e191a8aa76c06054233adb371ac4df202a828cb695377be51226d3119b412e44ca719646944969c41aa16806cac92cfad6c99e65c6a5ad821d3ca057e58aa2bf4a487f2500d158e9cd1ab5a56e6a9a5e18589e709a2ea7154522d00c0987332d5b7c9220f62d112093859411471aaa5450f9cf0e8cb72ac8c8934516817049b89142ad400f482b154a92521d348551925dce389caa652e290e9b5bf0f2a00b6968f86229b2d4af049d526d68a94fcfb6ad24b01a267f13cc469b69944a24f2a6a65271d3943f8c674adab7880a19252c5919c2b4bc4f3154a704e49690aad7d24ac06c4deb (by decide +kernel)) (k1 6 9 22 0x81b203ba92ad0ad590a6099b4152504c37e0ad1a11e059425c11d86a1f8791a69013ebe1aa5440b0a90ef45d760a3cd813d56a0f810c1f61b2094c51203beaf102b30a4ac01a27c0a99a1460d9458f3ebf079aa566509e00c30c89aedaa665cd06753b288cb5db4649017f5b7a0deabeedb62bfa907a52304b02a2d5f3016b54ce0d080f692b0ab7aab80a7c125841890736495092aac3ed1fd04125803f6bce3279841a9943403dc74597219f00506d1e351b6d3356e34512113c81dd488ca3e94886085169282a520f3be65c0265b598c099145ad4811405106dc5da41859633748a9543dd29f4c2c0234664169091d1a814613c02f569674a8b5230834b2b4a2c0b4a01ed6c4d73f5d5a57ce1259c2e654ed3e1134948196a10d85977354bd66020d3e4aa99d4025d2b9fd69171c73b499d949bd40351b5f824e90be70f044d192f28b203c62b5718a88800087b51922e3452c002ae275ccb9a4e3a2c2b7ad9789d7a556621e1395449a96b55f0c587c9bf6d6a1e2d3f324ead1861b8e48069d450b3b47649182a58f091814123a3011a1c9e7b58f766a8897f6086970990cc9a947e506bc9767c3a6d695b981e94b3b3b7a8d2e671c7a559b282bec98dd37cfef8db75faf0e4909317128d6a5696436f9cf8f72942e656101198e3927acc6c9016812d58e5ca528a71c3e38cc4930c0649d1a761289183a1f36b75122e5675485c1e1871df0c6e133206793571df2c66cfadf68526b89ce60f8c322623 (by decide +kernel)))))) (s 95 (k1 6 9 25 0x6dd089dbf465732984580f9b519292140460e325712381cbcc5a49b04b577c5e75f66e8f983622f127e306e791e28daa3b1110289a19d0e80a9995c0bad1cb4c5e1d1178b040e87cdd4068025beba550d929bbd871c0a655e6b740a080680348043ae65d8127518d225e21352c94a88f50146e5d0d8137d529080a3065bcc1306103a403e60b14042e25a689ba3e3df340adab92eb3aacc43e5fc55402460d1285e224662151187ae57c6444b66b0962d9a4724aca01b41500688525a188478c1028a7e5688a4292358a5619490cd7bf6b423a675a2600d0068b205dad0c48591425418dab25a5c917018aa8e99a4410404c5015541a78d898cd06494084855d203872cdad4fc597a4da225a007ccd4eb4225c6d1d216235598030a08882b6ad39ce50a92b4071a3b0ea00f140110a1609087804a18405b4d5e540e3c82423abaca3a84dc71a38055a567cecb125e8916d700c8b9121a263d0f1a992409994962039d257758f77b824a4c46356898cc52c26e34749ba7165b0e149b05b4a56434d268dc18e17e4b3c61eab6988ea17e3b186f577a9497ab87d00bb5a06823bc852e88681a69201d70a6c9650803430c0ebd5ef803bd56287e473c634402392c498aedeac8a108444f7c08480c68e2f3348268f120a84c80e4f3cea90b060993e1d53b43044f59b2028b2d8989a221efdbda9a4eca87abafd58b4216d5953 (by decide +kernel)) (s 87 (s 86 (k1 6 8 20 0xcc84d322730eedcb5ad48aca7bf017189992e05268eb0eeeb53be176331a1dd6f4ef5524fcdf3c381380664ad6b8c20ef15c16bfae86698ad23e03314fe786f2ab43f0fba1033c1722b3283697b6ab07345c80c4ec7ab502862f94d4be1f30edce00c0a012868cf5528f95218e4846fd6dce0752036a322f90b4a0199d305a80eb4b061751cf80eb5c829c009432a6c9a1e0a927e8463cd8a5045a520465649a21fcf368949a58330a0105395840913e0822a7f5b10d9fe7e82ae935c0e8156b9d05713df46472ee077d195830f90a11f329cf3a301525e1266e85c814301f7667a6021656b911c54a972080a2b81d66b047423eb2a6098a626c3 (by decide +kernel)) (s 101 (k1 6 8 27 0x95423623341edace902881f9a56197ab462150226891e112dc2406c4211af4b4c68637ca8d521d0afbbc1cca71169d48cd2503583a2d5d2ea46291eb1a217e6784c72b1d5c4c332623e1d913bf3086881412d5af048a3a31d198435d5184bc9e69c7af2b0ca0b5aeea41381fc1eb6a326aa801ea30684447ce1c1c64c99a790cac6a42154337887c10c19599e0db68d0863a841a4c56cd2986148b88c7be02910a55867c22f574ba980d1a9546c42e19d619021d3d08a4e561924cb4d45e27097613abec980e78d2ee0d2a43044e94c203af1833498f023a1d2498bcd240220dea5b475c328c30feb (by decide +kernel)) (k1 6 9 23 0x1b64895eb1a03187d64dd2d93f44dd68b31532826a71ab951969deb440c2b0a805e0f520dfe8a9a4d172b0f0425a4201b419853470a91135da5c18e97329eb9e68722200dfadf9c3418edd2230d9040211c1bb1180d0d34c465100dda59f29a83c60749e00d21b9313e2252aee5594055e2bd2deb89b6d88bab49939cf2290e894ea7551614c26075be7a8f34423672cc2a6745ee7cead48f5e64c6e54922828c43a153d230d96c529505223089a01186d5081f9d420c42af4c22765f361bf9841408558238d2933a08eebb554cb0cc0eb6a1b3c783918a7e8d9098bc2a40d2c23008fc0a3928a1c33a09a8cea0a2aca60a349c0ca69d01b853c487e3022ee433538fc604314a9e8c3029a18d7a7ea4a4353c1ca70eecca9280bc2ae14452992c3915127311b29702b29539455c88e815a5fd00db38242b11bd6e36522e4068eaa430dca617184f148d9f59d624ebf113ba91812aad22e1b181011a831aa50ca61856785dae182b3eac917e11365a49bc5f0c11a095c74a9848920a1d37129526153029c497d5163cac8569605e2553ceaca27730c308140b2e08debdacc6ed2683ba77e1a48ae046d2e3171ef2a6635c3df045cd2c02ad4e02333a20335586cf325c9213b10281b789c12d365565269c6d405608ca9b0d0b (by decide +kernel)))) (s 79 (s 86 (k1 6 9 25 0xa5ba4fc41543a4ccf09301dd805c0a9a14aa1351d6a960eb070e7407422a74c0e657cae88221784cb73eacb84f77e15331d66ce8ab5d326bafd2f125bad01092e734a0e9c22df956c9e7d74910a3065213f2f9e9056ab8702513d2de49d0ee59ae9ecb201a779e3130588b854a3cf382650f6445c005f201d6a1540969a8746188f5a13568376a4b698534814437fd0f0490695af64ab2a4a19e17ea388ad29219202e854740b05848391a364ff1295bae7470ab0bdaf510617602b067f9fcf00605750c1258b835725f6d908474604053af01e016d86ea005c02f94fa814043969b76aa8d5637386283555340b6c780505ba80fa7e780a9b0c1b0c9404ad184a4f7aaa50143edb040cbe6536db54d4ca9a30e305b3de8634c9a62495b0b9638286b1219b559e419e9783e1dcba01296c50109e690d76fc20700a8eac28270b595019945c3ce66c6df2cf6943a60470037ad09abf39caad0613355840aeaa023e0d4fcec6dd34311b6ed11382f219059c1e7a92e586ba50df2e404c48130ca212023940d1e5bec8afaa8808c492eba0dea49009e70471b50b61a33 (by decide +kernel)) (k1 6 9 23 0x14972a61544d0a1d5536bb971666498ba1a32f215218609ee7d18f17b2bd2337019da2f139b13063291213f16be9432ad57311a5910271898ad1ed64e44704fd30d4456f5f29d16be1753de0424df547984e1100f46d76a6189274e35232bb411d5f3688ff4354af35cf2618038530d6b48468bc106a2978812e3788e86bb33401a864a811986a1530648d5215a711809d1550056742b4a9a8b56425a119c55f3c1b8d3a2a2d313c01e63852b9412800b54ce28afe68d15e63ab8b4818a24e5c820ab2da88ba4ce0942b528468398d43c762d5918dacb2a7c55f37aed5818d2a60324e135ca06d5592601d04527168c6d7496a8abe6c5cf3b5c1b41048f0287ad209b01f8e5d48270c00565e2931352bebc01ce96f86ad39aad92038076f7bc8b46914406afc5bf6c8e5b015b2301202e4b868613801a43201701a20040906c5fb78d58c00422020a7f922320100846f5a33653184d6adad0041bc6974206b1c32e3cd4a7341aadb004dbf18185096b9220a02b3ee52c032cca69715f8463d72019913 (by decide +kernel))) (s 99 (k1 6 9 20 0x19a0b6b804f7808af4a54786c603471493a717b52012ecaf893c19ac1efd4a9073287bc063421abc76071183b706f5b5d12d410bc7ac0e18717aab12d725c49998e326f324ebcfa3262a18301e564aaa3df5481621f6957307894a2c88b30f5d8d002a64003b56bc57852330658380197a8bfeb9e654c9401d1ef22a184e3ea9642a6e76f3e82a058e6b6b80d81c00661c90b2b4e688d2370a9a6a4134915054d396c1e103a3df43ea4baac9b5595d981df80ceda2f03f5b05f453af0805c0105d8f04e8418852717fcd10078c977d69433738c7a8105cea3a64943b0522e44625f79b3bdab5ece670ac543f53572ac8b955ec0a091158e2b15c24a6900e6ad7b62d80279a394942b88b6864ba234c8af1924971b76944b3973126433b900fc7c46a1d1eb0cad7925fe4a75c1054435204936ed09390091e38115e14d30db26cd1984d7adab2039248f21dcb05d11693618faf158479c7491ac062e803da0178cd2690afaf89fc4a291445483a69ceeb (by decide +kernel)) (s 77 (k1 6 9 24 0x752293fc58a55a00fe912a009204589a5e666898b44943c0ae0b90ee39b48e179c047f25990a969a28f39805fcfbcab48a20864e0e242b0e8e9ad75b46ac26686fc11881114132588debc50a3a497649b18f078ba0ebc58f104d8b31d7b0e8fcda0ef65c21c09426d410614025c63fac76c91d1c6d0339c9906f493f040512787b343f169ead23ce36ac0775b2d21248200d04f39a5bd5b79d128231a3de5cd10e0e000e5262f823680e64d5a2cd20033ccd9665d984de3525715f28774ebd785354b300f0b3e64bae25a6793a6e9f25b673e8a1ad5b5fe559a019990c596f007f5913ccad0a8047e125e8298a569f5ef0c5643944956a418d1892bea574593a1c257bb54d28337306a14b4df977d26ef022213343f2f9d93a41be07e38f800dd69842f2b4c98be297994aba4d0b9e4ba2bccb96d890940461a0434b30b9e56bb78a6af85cc2ebc2846f5e6dea32c2b1840ae51d2bfa8e9d98a0ac4799c24a2a733465783955a6650e35e4a0a4a293c1617670aebc76b80559a972c96333a06a1903829099b4b5cc654be7575920a35ebc0a450659d64b80d481d66b81445f9591019e2df780bb54880334a62ed18c5badeb0a10d5b2d227000c475f0b8baf4a0c91345f741bb59966981ce76fba40520270f43a92e95bbf9548e75188548803d6d62322356bb5480cdb3007915d4a40488f06e52889e5057f5cf3 (by decide +kernel)) (k1 6 9 25 0x4247885a1569d085da838195e06cc8a3851f98b59844fc5e0165e9565e1b6a801e0c083b6c22fc5e657e1eb4a214256b9d12934547bcd88db0b8856bb6a01b26986eb649a520349706a4a68a888129304a8a163c188d96025109abbac95060e13ce72f7c0408cc01de72f7b0c175f05a25b3dfd8fcd2d1f6512c2e908d8ecb08940f5d502e968d8841cf49359d7a96074a00e97bb116bac300f447495cf311bcdc292e02ca384932db3f46e592b2d83c3a313b12b52f178a58f78d18b41252b36211ae8c429dcd0233aa5ae029d4271e49ec90a68c9d58b921d5d6c3cad333dd68cf7c8f20011eb85d3861d57d6c97bd401c29a83412fa22d03c427503e2a83272c6cd102b29d4b4b203892960f15d3845a195915965b5f8226203bd78ab4259a196d6c565000ec3e1cb4464c2417020c7d5dee1cb0d94b2290cb4075d258e15a594321e0ad7bf87f5cf3d250d32461512d9e6f7c0b22203ede34aaa1a75d6b8ac39f459097d6b92064a365b1c32273b68bf1c8699207251dae9ee494c5bde748c36210e672a4122a3d6e5438e8549b2692c9098b3a61bf32b8ada855aae8fc4cb303833ace278e191d251939ccb1b99c10e1f81dc8acb7864c4eae9e32a70fadd6e03afda2984b3377e600ee645e7b169f024c03bbca6a30143bd92d8c32a6829b40ebe81fa0580c77e4d3e941d77039ad3baf8b2b59a047a766116ba964216a4a0d31608831d03d0d196c75ff5b2a86ad6991331df3 (by decide +kernel)))))))) (s 88 (s 101 (s 110 (s 79 (k1 6 7 27 0x14a4a04f56ce56d204c2385e331eb47c5851c92a74f53874074b424e3cab24765bc00013cb99ec7269e39d328898645a1e400a1d2ea68abca508ce2a92416a80f22929735c702359a9425c30908911f728834af2e868dab (by decide +kernel)) (s 71 (k1 6 8 19 0x21a65d45404a873ee944767170862b30a05a17dd2886cd1d594fc9d7ea5d2c752d630abc3d1226461b6da296593a94197e29a72c4773d32f342587c572f4bd5fe7505fa31241d86595293d6998e63641a2a120aa22051bfc0bcab4bd0f5fa47964e204a012c721535042241a2c92c7ad86236b86432f2f2b51ba547e37c6e90420f545758cbbaea0b265fc4c33ace6cb3f91cbfc55e3ab546f02ea328e7f9f510155bee3994329a85866b0c8c3abf2c3699002335e68abb8ed76327916b9968acecd60d92984d9983c5a0a718d651d56324058e0a5a76f8b9b6d129a301e756f5e8d3adab (by decide +kernel)) (k1 6 9 25 0xa4d17e3eabd19133a0a34c82bc94f6a7440038209244c140443873a723ae034aec7a60751847148861c09e8c8a92fb0075a92192d58331425f60ca1f1f5133359a8e253a9aa933501b823c969e071a2dc26a4a2562db08dc3983d1b9324b51d732e67cb307563428b8a88dc3be684055a4cbe50db94ea1e5150e2b207361c2dfe42d0a4d2d50046b81d63c5040047324c032dab5a6a37b8d5f9e224a9190700356b4cc895a73d5327aab7e22201371389410e547b0d03a0e094a188d6e6d2978cd92236cfc38a392129a583c5cbbd615e29415c52c72ec3fccde2358503a5a260aeb60d07239925f22202d674701c4ad28d5e8166eb0079fc9a0d7001ea24640e795e4a26836f9103a6e2d2b75225255a63f846031992776a00a4b32945a8f295ca56687e4a119a57e971753400f435c2df0f0569b3a901df6fd018f1e83982d0e2d745eb2ba5795b0c9235a544a1f2c36a8ae894e59286d722d372bbec712b9ac36d012725134665953 (by decide +kernel)))) (s 118 (s 105 (k1 6 8 22 0x38d9a108814904ac6895625423121cd94974a52cd3e354433c12e418f2063002989190a9899534a14d9a3a1a55eaee051900ffa3b1783574e30a7a9d050c84cc4257ada652210356ba512959e345850062aa5678feba0a728b12b6a673746e4d32190c9d35203e870aced2a40a45d7280708111414d2a01e83266b44b126aa148735a74019d291e54797b3618bc1eca4dc25b0dd495c7610c6968464b4a94474025a6a6195081a825a66c9c69700ca85ada9759f3 (by decide +kernel)) (k1 6 9 28 0xa3719044437c9704b221b04f35c312a413e686f7a2b13264220117bd139c3863ac5fa38e2089fd674c7ccef02bb958cca873d384b6c927366108623ddb2ce2d2f8157844b8427e10bc346f3eb71aa515856a9a014978cee1bce203f8d12f1599a4ac462b948ae49aad4c2d282a23af562a0b954fa5aa15acb2a1c35212d9275f29ac528a226e3554b49cb753afc7d78cf55cb942f2a7a2d5b6124a5724e47adce594b0e3489d59b26943acd271028ea46c320ea5005e1623accb736131a80b559c8a25104121cf57a5f2cdee128a445fc503ccb77a690978475fabeb8551e2851451b3839fa49cfca8a06cc26a675893d541c791ee949a839bab27a90159d20d4187c85047d5129aa2e14349cb3ad591f5f8fc23a1d50aece04938d4c49c51f3e51c8733e2aa5209ace212ce486ae95933405e7956ef4e3c214e1496bc8b7f90eeba95b6c7541ee9a2c29a9e3301a37db7c74160738bf0c37271b78f0b659af03999b2e39532e56d165d5d7ec28c5709c32855d403198f8b22a2a7742c4a6178950531254ea550c2a7c3b512d29185252694611b255ec967d4c108862d1f31c80aec2140934a15616430ca8125a8bf41a7c5d22849db35364bdcb78934003e6e58e6c816c8380145bec42f029c9b13 (by decide +kernel))) (s 122 (k1 6 9 22 0x18df10445a1786c9b6e1c8a12393470a20ea09a6e31ce7c52627e6193b920989cd451d2915302e97c1f148927c1261c4db6487d20a72611d010168100f6ad6980f66d90542d85a048e4d091698f33a2e34d3e3128be186459f92a69c82528a87497384d2e07de29ab0e717a3219256ab3672e807d106732a5c5f67c945d5c7924b835b4d5ad34478a4559454e6bc2d48965fcba7d83a61c0ad1727f9760509352e5ec452f3c6d411d157525ac694313fc957cad199699bacd68700699784b62568165af1612c848ca8b5be8f1cd42d010b558b45984b85ab49c32c73d57584986db6517a387137af4acadcf1f346446e35866a62665a8df383929c102e4df75894b8c4d48cf3ad92151c052ae46090a2aa2b124153a1024ccb461645b29932934a3aac09d0410eb495384642bee8a3a84fa5047499e06595364cd324c8ef5ab1d242ada8ac46330dbc38f9a0d415beee6b07738c487396fa465e20824ed6df6812fa564a38f3a15228f9c2d90a0c96beaf0110455179d3eaba1668b60adb7c74a2d000591524ca78ba6941308547cd89b9669b24ac66acd7519688ce2f8f4bd5d20ab1d45423c201ccd323af1443c01246852c122ce182d916b873425192676b08c8078a04e10c52dab8448cab3a64a374b81259196b30b2252c4990682fc658561d71670f47d7ab5db4a192cf230dc8d3945fc352e2cca900225a795913 (by decide +kernel)) (k1 6 9 23 0xe4cb2b0b5999763571a19b8ca2ec4125b08b4db6db0daf4fe58d611e2412febb6e852c77de75d116d3e0b1cb916dd4e65311594af4fa3e40f41a42fd1e28b89058f35c8c352151f3cb1e7c76572e9cf044f43e68e1f7a364c47a0b1c916a81b1cf8335c80150f9a3ebac9f2851306a3ad06d9860f1c8d45dadcc2391685935d8e7a1f313ac00802b6228eeb24b100681211f69b6095d59c487c467d7da536b2b932a122b3c61f2880f749441c2d71c512769d360598cd98b4c43e7a4abd9308487c2e68f13f41668566d4559308e849cadc521f3c65100d439623f4914d5aff268478c35b5de4357a08041d6142378b696ac9cea4599b82712078939156412171190c13c7209a9a9a34cf1432cb52871075b0ddaed6591c0a25f44b7ed947169957b26a449c8c0789d1248e091e99ad4627079a10ef4ac896d5c374e2c11a92a58142a4d68c969d7d38a4006ae1b93619a538b4da8624d467c35432b4f5759bd3409329b042c2a116b63b29769b9a0581403d2d33147cf18797a4571c14093845ce780678b0a41456d128fbe8dab79a2564c26a0ad3b9341be4411534e00857b563106817850c11f964335158bdabcacc82d140124e48ea1276118236c857bec65d41559a990159c42c1ac249b94d09df178ea0cbf1456d5e53cd125d33973b6ab361652811f9799d2850ae3b81a321d316611e60879b2d321945e95b34c8684b583972324e45760e98b146e94efb789148e6d0f27565049630b11e248f0ae7252ee255b347f5913 (by decide +kernel))))) (s 99 (s 105 (k1 6 8 21 0x1734487c1a70d4a5b5403e8864d088795911e34443f539248e5239ca1da6e8c89c701a8e3405140c20282ea70d4ee70dcd9292a821c9915d6c355162ac9f8686a6647c552a6a72d49a04ba28d067dc8baaef0a0b0c8243a9064e5a510985464f9845a9a0f00f560e55bb970e2951099947ce1031257236d66566550550e29339619587585054c81472607a1dc7f94af38510e14ca87ae79c28e4e839d418e00304d826e1450c91af380ee6d00a38e69b35cc28ae4344a0ba9a8d5b3d15c425169e3b9ee5046d178b5c03e40166e17384a09408f1d8cc74b24f38d682015de99d45992170724dacb3a615a4e0f9dd783 (by decide +kernel)) (s 125 (k1 6 6 18 0x6af5450c84151d7366119f483803b688364d0b3bbcd2941c1610d1ae8aefb292350800027194d0245762d4d10e4485c87a8773004f5ad38ac1409eb2be92831d523 (by decide +kernel)) (s 89 (k1 6 9 26 0x1eaf40232686cddff785289e83c42674b92a41071eb05da42410701938905194161da9571924320e62f04a0200e09eb7a2d321a23c21b4564a43221b6199948219417d63575bd0482920b24d8e9654c760865a956420eb805a5aebae43d71b4293467ddf0d0b4d64e32144a5aa94a291e0cc6b3528354c7a1e6948826ca9381922c10b30119f4c91a008877adb297b6459d33ebe4b0eeb2a7ab707920015028410bb8da9aad5288092a59041ace01e683cf39b26ba8e8c701a600680c9b46428c8395a765ce48f2501d98b5e37498164168b738b55d8089447bce2c10b4d037d3164ec01dd6f5e2d12f1bbdb6acdcc8650b23aca4381eec8034e7510462ea9234a209b842a9442dd534495b089b058b9dbbad28050c8976cb0503d2f19801e8c1c53 (by decide +kernel)) (k1 6 9 23 0x1bb715466cb65de840023ef9c9551293ab85df87d862085cc86847d1d722297348f70bc01f4152b7148f4124bac00244a298b3c4909115f67b344847e10b6669f1238a31e0c66877adb456dfb232f094420b16867158ae41a8843115a0f1274acd9c53a50b9e30195508700ae43d608d190ad8e0e7f22fa243dceda7a1102fa618b5f79446425cec01b507245c8c8f041a3602c9cb9842cc45b5bb48b6806745c966a26100e44431211b0c17eb860901070367d28823a304943b7773a891c1a9e92130c8290ce940d182db63806506858b5a2ca13144998a1bc644a5a03ec9d89b4482c8aa600d06e344e84a0714e100dc321d611163b4736218b4d4111d01e0910e7687450bce2998b9a59e1004968accc87c61a14a2f0544750845e6caec8275288afc109c95a715bd334893d6cd0b6871b8e0aba250b4ec88eeb6c7790a882f77164b4d5825be9612e85adcc47b185978e2980e478324f00cd96b73a218268f5eec079a9d250c10620045765f24b10e3cd221c8cb23b54784a3a3b16a298adb115c39e028200b4da2b17c53e0a08f00cc6d6f5953 (by decide +kernel))))) (s 93 (s 71 (s 114 (k1 6 8 20 0x2995040eb4642a72a0c362d39a9500b431d162cfcf16538f5e25a22504356bd8804771f9b5d27d9cc0af54d291953166364cc396d5e44bde264a93939700904fc9a5a054b078d5b4a91e3d029a93823f221acde2311c4e5a6c03305ebcb972864a161078e4644dd205dcf21ca08ded2b7984a269655d168fec212eb205357940167f9813586d52109cf566182e3d2726bebf51ddc73d6b8b4444b9382c10e41464e6688e2163564196ff10e6cea9a11a5ad386841233a404825072419b2446d360558905c027962b220644d8b (by decide +kernel)) (k1 6 9 24 0x2cd325af592a6035f98aa702c92458d433072b4bc7996045a151ebc4d13d8bcd6331e80b98c5f29138449446dc28ca084114b84414f79e6df452b8a411906aca81cb9a2cca196910365872c5a4c66756050d5081530e512898b4591c6d23cabb51cfd5806590db0a4562f304076516d44286cb0ca010257a860d79376512e7a5cce5719945b16243acc9aa7c4326859d46c062d34f308b4c2d11050a42886233ac3ed3533355968b2bb43045302b8906652079e79b3d300280938ccfacf227d2c1c664590aac1704fccd282531cb15a65e4021d629d26a0a21b164452f1274e34187521c8970a56b8500b227add5028321a25c445c9635030a6f9770c8b31135031698d6227f9a2927b1e8e8a8548b544d3de6544e58395a8385c267b0599d1506b20d932a5c7af16694013eb5ae15aeda207298042c2a796c5e56c911e5751c40892e49076a8324908846f5f6d36e8053038bea9260f158ba8eb649b28fb1dd5248272c52750f97b328ac62ee9abc4c0de79208a711809ac5c21495cb419c1229caf591385c752d2825b99f638d92039fd4cd2271783f1828dea6fb405753348b7bd5315fd894359c68fe96717e0389b48b063528983548504b992c510b1cf6af1b5e40ca208c168325984f2da02b4b520926d1d3929395b083c8464309a05ece2de1d0b0851116990ca8b06b9e2c2491cbb9ae52732acd136bd2d8b2a603 (by decide +kernel))) (s 92 (k1 6 8 22 0x8f281d4390d974f0b0f042cb283b4de28a61c48cc2db458e9f1c9a310918c24446e4c1b3119e3b255621239e642dbc4e34cebcf063c427232526206a11145484d22c3c03dc9c07f15309aa159ac721330498c58c5c22445527d714c1f96d9062d0f101a639d4ea32d6694d0b04050700ec4b5837e392d232a1cf061901c3ee85c82b7d356cf1836a3387254e804ea8232231a886b970c86d9654f52e42c01a1344c9d334643c63ca9b7016cb208001864d5d50463faeeb (by decide +kernel)) (s 134 (k1 6 9 20 0x52578809721089c93490e294cce7d00cf684d1fce4032265a84160959725000c89e381d116d1fc0472220b38f223392e068ba889a51415eaa2e2dc85519890068a8c72629a18106e00a6048e5d308a92f8cf72a8e430b5634512c24610418049d240232ca2995391d244b016d72dc8444e629b1247e117509012b59e3498ffae290b00486bf69661a4e71472ce9e8522c7a1259016497a024a6952758144c21d841f48ca4c5148135eb4a2874dcbf003daf93c9462d35da4196f8523a13363c29076a4028942acbd660c96c5be86552e3bf7c8a26b116b330e116ead8f45b837a4e624e5539520ae433e9eb680813568644ef3554a62e7581cb004fa2a7e18b95065910c0bddaa45590a148242678702026c576da0a81f4049a02de8800ee681e6116ad31658909dd186a8c2e0ad10287432712574b63fa01913f2f5209d4c5772e3c08545e657e36a94801289c9cd3d64b4b549030470885854e2ed283e8e44e76006893426b9b0dc5654db0240a35616478abe48b06d415bb48bc576b27ac0a29ba62902c091cbf201bae72b3130480463eb14ef24584ee63c08da2225a0e126de787a42fc5a4d93ab1e85b85286f178d2807f444dc78e1e2a6c925a911506a878b1fa5a84ba231a6d667d0ebf655bbd0b70271930899281c0b1448525802c054c15b845e40cf18af4dc180e29b27c1b0cbcd3931385ac01b5332451233056e5b746550048a053629b2639cd14d9a021adda832e332c6e580d327831d92a171cbfaeeb (by decide +kernel)) (s 64 (k1 6 8 17 0xd578a1c904279d1ed4e153eb11ae5b4010e4109a23981a7241ed20d5eb9e0e94c88c2e11109fc0a5a5802126548824450cc928446437f18548c95680dc28237ebf4d72404db24d0a8caa805fa8a37521b97b5b16bb4c8245ae0046e50b00b91c7a604d411c1ef4c900109c501233602326b04b5f8581006c67c3571cd96b529987240001a1c914416016c5b8db0a11bd51cbf84e01003219a038b590585091868ffcc93504a314e9a9314c7f5e0fcb (by decide +kernel)) (s 141 (k1 6 8 18 0x2a7aa0a39943361840031faac781082b370d58387b11a50e41296920e382b9b77d30010e5700039d73726440cb1064cf8a0900689d61032130b915db6996e4f4b05ac56ddda9a00c4acdab7ae852438a34c8396232c736372703619345a621221c8839b6d64a2120d743900b786af0ca41d81a22a4c11cb892d994e390c48916009175e9783a4f070444368958b900c1512928404a623488c5b4b5e39b0d023df0358b5e8609104c2ec213e5a4d87eb9348225c3cde53248b4c017055c6b8d789c2e3dfb4736eb32c16d5200d47105b13994c5f2b8227eb80cfa4a02e65096840c91315e175aa934f43ca035cab5fa89747322316acfeb (by decide +kernel)) (k1 6 9 23 0x7239dbe885482b0a31e413ef46515de0c218c70b984e7c93eaef1e21389ba402a9c0c88b9275d1611a5cbe5f001ca3bd16110166d794c5911e8540f943c4014ea1512e2270c27bee84b53e48e7530da0bdfc8c5dd1d6a491a24483c8e224038fac954844c2ba426f5e5a4d8a2705963488391a809156805855b4496109c3306875570644b859aa4b806550c5ac3b71cb1419614765f94c82feb04b85ae5c165137109dd623788b9f783086135652282449a5cde09388859512d316387a8cbd58704109ed6936980369e80ac8ccca121edfa660932801312b256eed7f17ead7bd1911059f2f565049d933f31ea999567f12d34491238f5644aea465173a0b3427e5cd7199045878c99113d6c45425c582caf2c940bb97ebb4c445a925d844416032a85523ea1271193d65b528584bb8b060344ad113e5bf066f10b09845b9919bbd8b21452207292e16409af07eac4334b9b44da9802e846ad3065713518b86664f5b935ca0acad2b8f7a92c195d68c21a838a8193167344944d5de946d2e4872a83898b86700eb95aca7009ac1e2d11389076c5a625eb2023529018b01af4d4cc80922cbc327729387e94d291b874d4f129416007bd8b69b348cf1c29a72eeb81b4c51d424b0dcba46317963353854c1534d8428f5219300f201172ad5e000d216232eb06c95988b25078444138c5f148d09873 (by decide +kernel))))))) (s 105 (s 92 (k1 6 8 22 0x3ad510110e40e134a2c54a684ce0d480e4e4e0cc7864c0e85049c81c4a665c613bf2b3791b967f080c3826a550a293f9e4b38b2a91c01a00a849f532668a472702ab6070c0331e49cc884d66bb1b9c4029820290c1192b0c9659331044583286053088e34b4fab468f8e0842e354118c09148bac5b3169a1a914d32a40450d47641217400049f960dd3685c729a3f00f6c6ced12a3854f20619109b519eeb (by decide +kernel)) (s 114 (k1 6 5 11 0x43e70a2093c03ce70395c7219b85b8e7006291f3 (by decide +kernel)) (s 95 (k1 6 9 26 0x12cb3480fe4d59475a9a1d43c220314794062f94a858cc260a40794d40350f60c8aac8c7b3329480368eb9ad154403a63dcb4b0350568120251863da9041b4a8c5cc22d6016960fcb52cf695fa4a01894c2149105894b185a4072202b2e4f1c9a6aa5065280d94876349ca032b501f0ac2d40da0139113dae96cf2cc44cac1a6dc2d2d653200126928a96058a10f7fd90a3ab862e5280b63ec896cf22c192dc29ab07dc0889f96594a51e2451373e8cc723ae676a0254cd582a6591ffdaffc99984a1696cda06164183bb023e77588da698bdaa4659564c1ae5a8646c3ac596a0cc56a92d12968d8e42c065672b89a8e8196bbb665931ae32252c3892327cda3adcac663458b4223534d0610d933582958b220b0c08da6954d08200b74bb676bf25060d1102963f2c53c7950c0b348e9ca47a344c67a847028654d2eda65b624dc78b3099cf0e450d469b84120b32ab3533477429e3cc91c7228c21658f175d534236491c086b4f345cba3e7e5bf02b (by decide +kernel)) (k1 6 8 23 0x85896b866dff42b32872e0a880ed9f24a5669a3f355cba2bad86ab70637029e44c1a60279a016e40ee18b818bf1983c50ec25c6169457592d1a120269f59a1883abcf023a7e2d7d1b9325a24471a2e635cacc343c02289a4a860318753170209d8e21b6ee544e0b8471acc344a9959adbc71280ca21a71018b8251c169d9c592f06a0a82404aa1d8214a0b8053a201b64b2234310041a8a245fbb12872f85d67cf56479e49b0a8818077e5041c1c94a00ed12cac206706ace201cd82e40c280b1400eed4c1c7a0b342d3268297bb109fc1a802881b5b0d020770670c5a0413ff3468d68344fd4c2dc106d1a14e8f8097c5a66b7530f2a26b8be005eab1010ed76372e7e2301b640ff902c6b8053f2cf9913 (by decide +kernel))))) (s 95 (s 89 (k1 6 9 20 0x14aaae766182625016a5cea4944cce0130df9634846fb546df9561d904d46008a7d2c1692501cf815f93e5ce0567aab9c995db5804034ad211bd62b7c31fc976b09ae9200ced404b4e991e288c3a54a0662314810b75a0de3e380aeeb45ab473f15d6f02148ef8526f950b96b9284940d35f2cd20279663446dfe5014515d0331515a200a041a94f3e6cd866b2b8610e23dae7264f0036184c7662ae3f2ee98783699a41b558a5d4f5831d371a830e0056c5e2b9f948483393269ccadb22c6a56378a9d1186e94e12eb2ca52b5d2c5cd949372043e7852cd28277b4f8b4d291ce5c1f0992460159958e5b144debf5abc840803642bb023618d45e2548d6983315a54b12c1daac6e19c769f3e638e884abc6274d825c230a19046990977109356b4c06951911e0bd2f2f460964c3141940b2c069909b59e7cca35a25051044b8c604a5c0d9a06f6f8c945fc1cd3659f949ce24a25b6f80a89f861d811d12291ede58e66d1d254d6944ada0cccb4b4783 (by decide +kernel)) (s 73 (k1 6 9 20 0x526001c7804355210c075cae8f2d727782d71a1ebf21e69e2cf53be0a6878f464909ac2ca371186295524783249165087ce4d5ceadd852008f5c28d4d4148f2cab4acf84ad476772e804727a7e1d3d3a75af0a30e2aa05987023d744aaa4ac324072d1241c62332756a2914416d3655ba87abae93a33acc6b9cdadcf2f175b5008988ac5e66cf2618de311d1ebdda2b152307b59993a5f3584da21b13d00cb3e79a0a1d22a93c4b401e169c10028ad668a020b4e36ba5b4a7cdad6914e003170a57966c829b97f0480889f107454b7ab712311ae4995d8a93259abb182211c045c192f300a290f8462db20469f19c024d4520eeb3ad8645dda354184dcda02f414d6e2f172bc22f46969340f0a38d07582e4c793deec269576da15ee949c4761727483084013d7135b983074f36672037028a301893cca91477582405ee837a290e4118aba6504699dbd2ae9e8e98ad8b61a845b5d6fb2865f4f6445802921d323c966d6888c89eb25d66d0840c94bcc3160b4a47863d08b48c834f5ac02765a355ea71a0aa2bf2dab (by decide +kernel)) (k1 6 9 23 0x15a0a40140a98cc2659492e923091cb208d68140381a277a6a28ba3ae56b8d82027a1d3523e72b8376f916451d53475c4607f235549d7024730848238ce0f2bd04b1c760d41380a5182924359915a821449470ec6e5a90d1e02e679a2b1ca42e11754e53ab81851cb1ed90d09404a1730b0640469b56998f4cf9d24d90141d64bd4a42a3a9a5da044c01ac56613d6634789415b54b3c2c4a6b31182916510d4a56511b953447044347e5c0d52173c8982c13bd20a06d5f16ca2c064050f494e9d0995161bc1f67b22706624a2406b1414b482d8a62ce9b0df80a2750f5c2990928b141875d68444a3115c674783cac5499599280948582793c136dadd053489a38a8108ecf7a186fce5660900bc2539c4ef5d6db7c75c298aa813a96132b460c070bac8a7bcd2e741616a28c08e0028b32ac09e8944560e7363f9aaa610b10f60ca06118b8cc568ceb4436926c98278a02523c80e3c284cf0e0e80443708b515b0cf9d2601d0311489694411a216683f8f85c06674a21121a9a410883c3e687af6b14a9131294860e88a018d10a08887220a80c5e88add3b50c5252d36889d1089f25ce5a7dc8a2b62f4796d5a73b5126532b710133081450ac4a11e8224275db867c213342d12848033e39664d2 (by decide +kernel)))) (s 92 (k1 6 9 27 0x325cad2a91222d6b69a7e0e050664ac9e01968c27911070ab988bf68dcc25600d3255febac85308392be0c1531e49d099935709482413bb3490874f1278a25420734e459d8a37c8a4763ad82290b33b29814d2c181013c7bc3a49f09f4d48a4c122f343246a0186bd48b8a18bf2ed23790864639738715b1abea2b2a6149b40608a12750e116e6411168b4582602640ccc33c88b28d8bfce678b8218ccc138b06439183322ead1431f04ece159b61166ce06242e3c50bcfc86b7031800244d119c8b772e9d514040cc2999759f3b2e48370e69d48e9e099270c850b854c1cc014c10d44c250a6e5b7e25a21d40648171460f498b4bc5716684db890bf3248a4023533e31024a9a423906348699650a85495b66c0336a21e8fcb21ba726ca42c7611650a920a99532b043d1c203f2cc69939a140e155507bb5032c670b8cb19acc80cb0ae421310c9851e674105cf3f56802e08a0b5e0865a706604c08765b93 (by decide +kernel)) (s 89 (k1 6 9 20 0x1330a541e2d6679abb34309074542a438f2efb480d02423a2704bdee0b1c092d293a54999a36a21a4d87835ac71e411993d7e97022cfa14823debc9a3601045166484cc68ac04e80cb73631429c304485afe5da4c7d243f218e01261811d100c56971c30d2e5866651031a97685624b5c06d133158d46332f5be1492bd1bed00242c2a252d770237ad68d254f242643f4ade1c5226dd40c9a42b043a8857ac0ba5c50276e8425d64167e286813d07169c06a01930f3600933409870c13d124d26031a968431e3d36df095c78cc9224d021e33169d32007371acdf24afae53ca55d00a899864f5fd12d661a26fb800ccb0d4049ab5a7a32ca9ee169a1aa0210a9b2616e9780388ab801dcb295813e8868337dbcb0c71d0ba122a0052619f34c901e7e52a00b0a8ecc26d71ebe8b4d96df5b6acd34361d0a9690ca27a56e3cd0547198d8b (by decide +kernel)) (s 77 (s 79 (k1 6 7 18 0x2140ff952855a6bc0390fb9cc1e092d708a75a400ef41dfe849d58352034830a946b3020f16f150e25010070047e5c0d4e9cc1edc3ca2b227995a3a5d68b72d24cee7420077522bf9506115094e90c00e2296839b0ff2f43ce67b229c4d09841682540a8a40ccb245e2f2629006ad8b (by decide +kernel)) (s 119 (k1 6 8 20 0x74d2d8b1a64248bc0f16173892b7bb84198226841cef26f8a33b73b315541fc01b8e58312aebd07b62f12788222c00e80f1a2e291ed7e68dc3d62b4eac1823d2b06891b879525d3b11cf240d60968a17b094a0c680212960e6c284af6611733cf90c2928588190d066111644dd3842472c4679aed9432fe566d0d79e419d2669c76269d90a00d7a85a74362bd5d14bac22125027accf5348a0a6800d5d1359aa40c16ee38bb9149596741100506bf88f69d7eaec18d8b (by decide +kernel)) (k1 6 9 21 0x3a4596463b1f8441c848f429ae0d284a3648b811c9529f9c1cb01ac444f16054cbe094f5fab1113ac82a52121110d8614c96a845641631e8897c804a494547adf901d31cb3c940665b5030ba2d72054521d1cb1180dd294a28e0538065a440b0d3e5230e517647824709421eb226542c813d9395203771a91504e4301a0ce204853a4199875ea800451746074d69a2cb78211181d78e0b0a915b160b4828a2ea01bc22fe2522e18c20a7ae0865ea4c02d96257c032402bd9259548afe681085d2682b893859aea226e5520865b9684ea6a0b0c1dc0ea5146485fb2672a7710e040857b6c2c5e28db975e875bc087caac164543081714b53e42e432e8fc1645573b9a37af568690d1c514242bea92c73fa928f58320205230119d6bb5e84770cf740424d902225d090b3e4d050740004124045e182bfc241941bd290510e15250449a7f0c1d341e6126d8506859dc5dbd5c2868096b8e6018b3a5a6db50011ea947984ea52f4111c196eb478f440383422944be5bfc30bc3ae643ca52a0b14b1a62f13e5c089e88adab (by decide +kernel)))) (k1 6 9 22 0x8503af0886940908a49010dc221af1d28d6801514137cf7aa23a81402b86cc7642a93a8140c8e980f8f0661461a27a203931c11cb32d0a760881690b041e614d00be3fb8b4f5da5c20b481fb84588f0a6f484f8182a79b5d8845aa2f2adead77104e0437cac9981de029113067f4091e99f4cc6db9588f4404d6429d3084b2b6b04669acca29944e5913f9a04fa614d203a8617289994c426bdec7b040211c481b8d2841e5f0fca90292b978444a2119a68ab32102b41699a6910d6ac16490425042e11f08e819d92d58397a37af8b4cad7526caa549c22b8ba00cdd247849a954c53010f5f8e2dcb34b090043a787c9a5eb905c020330a113868816a93d7c0c603a4ed14a45021aa1a8e9d42a66096b342d32181c5a7812e7304b0d34d040499940e92306ea076e85a5280e582cb1cb4ea1ebe2c9578b44452ea2bc79044c9365a6ad6667422e25bed52a1a523729a59ab454e2b62d9786e40849981d17bed249c0c7b98a1e3160c2af759f3 (by decide +kernel)))))))))) (s 112 (s 95 (s 73 (k1 6 9 23 0x193d524e460e24ef7d1632940e4903c6a68a9e2410c8e3516c6262ab3589b892d0b3179a1abab15e1501181cd696764bc9cca621f028412862ea44096c9299244284d08c06e4cf9b5ea8f3c4549e93554040f213a542aa1223503c91c50933e2225e06e00b49b4da23e21e44918c1d918d1ac627359bc98c5a626ac43e148ff3f5097c4c9f343d8f9981183a09b4f967b89a554425a0de31bbce4f400af2814097a0cc02dae48c6f8c0764f4d1636cd04b4fd6670c507af5db4925b66482bd52861ea9b9b5295c8f682aaf16414db88580de915e507556661c9b2db55a576b1c83727a4bc17a267a4126a5ea934464dde2bc67892cde0c8e5a4906354d149675e8d86331c3709281e9030a8bdab224eb056eb23985b4877a4d4b3b2c662a7c7a5918d17a4d0933573de90baba6d5571998541b9234662a02df026472588eeb (by decide +kernel)) (s 89 (k1 6 8 19 0x369e5498105a6a1d4d0c38cf86b6126058a0874008ac8db84759543383411c089b0420d4ce657862fc4804bdaa0ded62d10525ab13462d78da4bd2a1265642b37e992cbe06e33e21603d481e2430854248039e68a2a818253c00b3292a49a99f3060b50e34e74a9231a040526ffd0b3530f800c69664a9252c095ccc3d700d54f1ac1829f0c166010c1a644e57cf5594024855295ba8f6a007bfd285c14d20500ae68c1cd81e9eac4f49a1340ac59a22cf07ceeb (by decide +kernel)) (k1 6 9 20 0x18d16215268a2a5b99f60e99b1680bbc05c1437aeae3327b11caacbd531c36585a5d7d788c497962e946169e35508ebc0d5e8710024996129351818a488e252ee18aa6a60c699b789482a92e18765ab3b2624a934204d3038c0795ba5690b962ac9540a1024e445ed739c263a8c05b62f0a66068f444d39aad363d2ab045294d69f840a5b68815bc15b9cf0f4aa8a0a92e6aeb4e08cb6c909c88343cd52882934d29223dc216a40a9351e90a8f060bc7cd05e94c00b75a5a91ebcac66987a69416f30053d693c31321a246ae87a96d3d11f99f9ae70a5d0c8878e6b047759d78cd53255d943131814f90a3d42d3af841218f1b2c8aaa7290cc1668c55539691f30afe685c67c2960c1928bcc12e8571bdf55033364877a9201dc92166aa6a60f2bbcd0c2610149e990dacc9f71ca97940b50486a8a8407a30f0b0281a3d051137c852992caa1b2c3554d45e14f52a036a574b0a308a5710c84364f1245591938885cd6160118a81e49eb22e13b7d560020dadca1c5f5900cc118522f5983e775a33 (by decide +kernel)))) (s 90 (k1 6 9 23 0x149b25a251c52409a4ae05286d77503b267d20a166da3d387aed7d34081de47142a27bd6de648182d4b3695ae7af95747ab2fe400248f8b3eee5a399166e10bb28d268f9a844850d71e850d5a678510644b439e35843ca18668ffc9a450e000a3d644fb689855d92a8180a4530c821351ea01466459b8ccf0d944f1a6e0022f47d7e9d02dd85d0f8790a2506b7be09450750a2520900083cefba14c2accf7a12810dabdaf2b0273360ac9f724297ef6aea101a31ea900192d2a90d574343cd09921fad16a0f9b80549ae7a3d4090f0b35d1f02b34892b128068c09f68918d004a5bd7b5b930cb510b8d280a7a028134397100c32143265607cc0a21e484034d04a6461442cb081ab11e0930056f5b8d1364d30badc9d94a8f00a3284c03cf2513d617b00a724783517900a418d011a6861aa43c60f5b93a550941a40da6c943233ecd1a93dfa44589500381b5b4d9a4a046b000c4aeb3e68ccd73294427816659a0f40bcd81452b3d59c3dcb537204daed9c2286450d0f0d9c1a8586920e46a36290f069e93c60e4e1430c107206708cb065393e82b7adc64b748a6bd05b966fa6930dae650b7824b1c9e0d28790e2f06bc41228c8c3d7f4d575e33 (by decide +kernel)) (s 93 (s 86 (k1 6 7 17 0x2130d34eb6b08a9cabd76a012bb7d1d70e56f5414535079479972748999555143413639ac2211b51cb01a4583d4f0d8ac4191d6d4f54cc4b170e6c82da42a4a8da125c10c8c703629d34554321d03869b1d545213d2c74a4846e5d6dea5121492c5be328a51a9442d28a119d72aaddc9b50b3 (by decide +kernel)) (s 82 (k1 6 9 21 0x921544d40b7c59da9c85481c46b6866cfbd466ab79b366ed6e4a4163509faca6387db34e1a86c72d21a6390a5f792da50d4f4d09d4d4e317124121814aa3bce6cb0a87472cc8935d9a8c9c649dad93041ae25b41590da6ab139848c2279a8249c8c9aa6089391c126d582cf72949a2185e143aaedb912ea4b16f0a5211efbd912be92954d4aa313023d6a3528aaca3863e8d8b48cb56a70c438d3d634218a7bd04da10c82210a943131abe777d72233290f0c1ad3d396049098fd6695bd6967f87035430ae04678b947304c2c054444346480a42cca698cabeaf9e5253d3c18ef7a9021238e4f49a95a47a490aaceaaa960cfbe510e908e446390b35c98b6653d7a3ebb4040a069e6db248640a7348cd5128c4ce8d9d4d52c0e4156a058b6cb0c5fc055dec4689029620875cd1aba336907a9925b358a2c410c82929db42ad977f825832da41b53d321a28ee7235b54dc8ac7ad0b (by decide +kernel)) (k1 6 9 28 0x2b6b934d25219410d01140f26a28ea020fa56215e46968ead6852120693fa22dc86cc0b96a8250802449949796cfa03fb3f46a84ac2a624de980d5a40f54a41c98d691c765593a724a45bab2c390f154e9c1169c42426d345bfd1101ef4c1d0bc991d311998ba49c4a05f2581c996a0ce9c959b7af2bc44905441464121e3650f0ca5b1b9c28a04892446cc7884c96c139c29e89c3259c4b336434a08afbdad920cc86cf06d42a80a844a348e8dba174b81c8c9acfb771e0d056e75004623d7b9d2b25141532d6b1359bd397299251889c4aa9a85951d785995165aafd10bf134981c9886b4781585bd2065b61959c50c7a3ce0d49c9e96ed2a4a20c2a27a3adc60af408d1c8c8246b64b4943519169bd653824abd19609ded51595321b53 (by decide +kernel)))) (s 89 (s 105 (k1 6 8 25 0x96b5472484a46b0f83cf0853374868492cc1811e98357a0236881ad0e5f79281b336b7754720b0b1b1d9cb00a69490f11090e16e1f3dac6995336b3fd51c9a526a21f430107180f523c11a4041a12a1791ab1454306b356bfd04b6b60536f835e38146180c6a514976df37ae838f468a2b8d9614501224c15d525e00faa15ec93c490121ec068038194f4c868551252c9241238d4a2b34aa90fa212802b605109107e359b60d8b4ae3b2880b45537108f4c66bd249a0990af44a1521303b1492426013250898478d94c5ad1f8f72ec564ada0d4058ae9a5bd49444c1677ccb6e02655688cdf37919b0c1454a4d194b5e8ac6d44a4012313718aadf6c2668007cf86735b945043c6a130d9c2a825352430947c10c24aeb (by decide +kernel)) (k1 6 9 24 0x2b40428805b569b58b386e443d2f9c900d5bec332b329103015a0401ac0081c02d098d3ab7149e980b32b3e04d71b4209f5a9be1b07360902ccf884079d32909bd31cc32483cfa5aef43e5adf36a61b4caf5dad7a217a38cd03e09c73a37542081a6a42567794aaa0e132524bfa10109e859b55f3bac76ab30415d00cc74b20a6c80a0925e7cca3054d5e038241e5f7f9a80280f926e0090c0781462ed4e34272b7a828b5ed4a894f4e2eabe70cc681d382415b546024e1a2142a38e6b42d1124cd70a52c0bc48286cbe79583b5ad5f5a329ba108a9aaeb7a6a65b4f85442f82d7c70c442a561f5215e14aa12c20a1cab04884d0b0353465366a8884d46ab6157e4b050992a092f9daa702aa88751a10b92c04ce1aad3a9a50f4ad69c263549253f3bb549e90d032cca2c287854d45401a636a7a25684d051a846e3627795a3ef4ce18417a5f6076e80e3131da24cb25b4288588e292e121a1c5212472f998e8325ab0429271230de9c4d31a0128a86189a37bd0824f4606c42828c95028f443e80841ed643 (by decide +kernel))) (s 92 (s 105 (k1 6 8 21 0x2289d483c6014624d2121e128cca1760cc35b85418355119e86d150f0676a92f47950059a3e24f5dee9341443caa07531774ddee95a2148ccee79905750518884f2943570c100b46e5d0295c365171ff82c1a6968a40a845d2aa88669109296508beee5850786b48ec36a80a066b0aef54a3a9cb32d4167b2a8c83fb45931792753500c968d3ab3881d95484d48421779813584243ca22a92190c0522aeb2a69910342024e79d07885030946add2ea8b4f8a1a4d0d1825a272e6845893 (by decide +kernel)) (k1 6 9 29 0x1ea622b29f68d20d2a127a2aa5a332df2d5e5081ded8436b65bacb274f1c55af6cbad0b24fa4aab5ec842228009b7d4423dae2af225c099903c7c59f38528478174d59b30ac988535a87220ab0e045b6855048410d23002e0836a8af4564090078342bc586c4c80d2412425d59432db1cd61835ba3220203041296395523915b0d9748d6a13161b3ab519523047955c8842890c5c481435a80b6f12d488e456c32daa5c7954b415c1685751964fbc72082441b510cd885e2582073ce884ec51c35411eec3e789e1c25952766909766789272e690922c06cad5a4c401a3dcc56802f6b451509157b5cfd28aa19d2dbaac9a11e031262c36355d78b049a2cdf48a22c2aabccd68f2beacb2a619e2a11cca72e5e065d64e6dd110f08197236b01cd02281e6d1644614a04a65a562ce0337ab2be8ca83132a7ca23570ffcaa522aeb8471650fa59bb4125055c288f84aacaa0c4cf9dad3003b178a555148494960730f65a4503431bc41c9a4a101a312c82c1231ba2cb8bc9bc1a153ab11c70cb3320d9945a4720699510882391b32ae8a99f3f2041e08360b34278b643e4b2874b4abb73d845867610972959128241c0067cd1f10bc0eac70baf1180debe88428c73d7e0cc68f3facc7a9f03cea2168e3d4500a11ec42a30ad5486289c8f995638468258460ca08a0861484c7d64589389a7c203c1a095d5010d5df3 (by decide +kernel))) (s 96 (s 86 (k1 6 7 20 0x59a054ce4c0ecfd77924dc1abbe0b33e308c953c5a7c24c9df4a2838d42dd2a982400541e3022ed6f64c6c0aacad44e07b6308a22f412744d45112668208a01c9153cc913734415082783007c4b0cf9b966c65a2a0804878f45433f11b94940087794e12b32510f22d49d4dcd0c2800e484a88f9a33 (by decide +kernel)) (k1 6 9 22 0x567e98934598e84db88872b122958045237301a75f5409b0715915a4c96f118e35624a021e036a8b7d310846e7f2a1ea92541d5792555acdbba114806cd249c90b01b470a11a821ab0c00f1faf4d67499d2130c06c521742e2f96ab0942b07959ba28be69096148545a93bc7824142321d66b8ac821a4235ba4433ca1281180c8bd9aeb2106b0d3ba13d2362321669f4141490650950c5f893854a95a31731d765202216e48303cf834c93a0a22f84a1b26858c5f882b13159f14919b921eea84dd4e93814acc668a904724e0510b2180c269b06a427101f1b8eb255df326a50143bd5843d15c12a2c9a5412e74256054f12c4e68d83a166609c761f372f49ee6c591d21289425277122cd16792c8e909a54454cb6a914210ea8a26ab3f90463dd0f89def94424d29212cab8bd5522ab0843a854227703c4ba2c22a6e4a8f8ac1252d198f9773d412612d7b104e292aedb775608d92aefdf6d1dad126905168291589e151643c52a3bf5884142a681ad2ccad49583e6e5ea95352d2cb4771484a2f4ce12d5f00350d092118d2919ae71253a802d1f30ab56ee4c3165ac43a9344d317a948876a3a5169a8a405028aa13c40a58d2805da75494c215d8a942b006c4d19bd7c3 (by decide +kernel))) (s 99 (k1 6 7 17 0x5456c5695938e74f69d5bcbee85248c08ad2fa109c153b5a1cd18a121e2170d20a16939e86a6734a9b48a94b8df6e1c2934543a42abfab49c02966a055faac5f0f803e1871a88ce921cbee9c002c557a910bd481e5f33e0b08bc4ad005e54153c290d4ed69f059193215106947be038062f4a571c4a4c3d00f068cf2b (by decide +kernel)) (k1 6 9 27 0x18bc0d8b496223c920959116d4c59a6e61156884aacf7c31687244662c2af49c084e90e4e50b9d0d33054463c7aa6664e5894e019a105a00688f3eb95a023383cfbc4859bac10925383566347af33b5029a9187cff3e95222022130a1a2cab0c1f149eb2ae4ef0c671a87515047c51c6d23e28f8a50434858cd8104a24183e60c16b247e5614261d292d2811e8c5d22ac20a3de4946e1c825a656576a24a48c28241004868d4426090e3df0584a30a1c99208b4c25256205145aad4ff244a5d521e8c9048ad2f0673559841430790191e9cacad6a0476321b556400b41b70968202802714969c664a216b99cd1ab57988a12eeb8743e480ace90d04942708bb53e615c9121a55503253d4513cde26a2b0a90824a0295540c9159f236a928090d02be1fe6f265e30a21782a12af414823e69c01a3a9a013814d21190c4998dc273f8054518da278e01515639a11b544a19c981514ea658b385d8e25855e0cfc0e8154cda926f03a21ad5ee66b787cd3bb0cd863444911e00d5395c2047cd55077da6f3470e22a00e5e902412ecc9682d3d009a222b25a9f372d330582439df3e4a9493ab9e741e69105e6a24ff575351454c49e93 (by decide +kernel))))))))) (s 118 (s 92 (s 82 (k1 6 8 24 0x42d6e0cd5237066900a966333e49662c7a62a9e40a525ac8b471238495a494622cde41e0d200a0b19214c51ce2c6759a262647dc25a25e7c4a58e26239331a94dc763572a2d79059598690b69a3c0a524a0d797f48a44b4c6f54e47c22390580ce281f8d06f131c184454d000584a84fa22e585313f2364568a4455c284bb9a350abba93ca026df25d64216691502888078cc186352804d74277592a8b23918bb51a6f11ad325d112b28a0290b3f2007356f2aff5e3331a2c76317d114c11de51fa187d694361290d367ea2561948ec36782a684cc6a538b31df3 (by decide +kernel)) (s 73 (k1 6 9 25 0x25339f7325669631082b4d9038b133e8fe82c7279554d34d6950d5f6aa28a2ae18dc969fb544929085a6231392562c4c8520984e5c8838b423a84c2a21c9393a14ae33308945a93142d10cf9c6d81e452753b2e37314b08cc3efa31914e47c9c446345584c43025d89a86b5c9fe4b33b342f16f3e7a912e143e290d914f5698d5f40d290068a25dc8d472acec961209608ed45a3e65b6298cd53c063485fd62e40103f1eac169f34c25adc7e2bd893f5653a934a369f4aa626e341843c93401a13e826e375260d4d1d1b34c5016b3e789662f71231228c5f401a9a319bbc5a01f2b8af125989b9a4b8479a224ac6a290b130cfbe8d8221a748a0ae64b0acfaf0b19e50cd007c5253106b0f439354d7047d229943424f12d34c8865c5618fcb69ab5d9b9100918dc26802e0f666ea44454958b1a6b0dabe3f5a4149ac27268eb244143e72960e4626e980230baa496149cbf92d1669bf908523508fb4ea3e7f4e35c9e369e4206858c432753e7eb3e68c88c77cd326018a2b3556f900902c5990307260b8a0182392e698c1e2464c059f596d4a505b5281874f55d914667692a4ad2cf9c4d12f8c517b58117ac0579a3d894646063b4e37d0c18b16656cb6eb19556b149ec5024ae088ae440cd003f9b4c9a00d5423201619598ad7028a3d827cd0c8c684eeb (by decide +kernel)) (k1 6 8 19 0x76608a146884054a4438a7e6c6304e29e306c077f163709c272a0994e2e2915e132d50c451888b4aeb34b140e526311aea1611097489768342548d986a14b7d63c6cb54948d45a61b61410f4a2b048b7d51269614b0c2ebcc9a4a84823d293b2449543485c0e2dcbf28da038ad9ca4cf0c403d872fcb116051a992deade624392e5129107822ae081cb575a112d08126146268218cd03f1fa048289921910b3a8c77cc9456d224c950a26c8acd442434a30bd2b0a35380a92017853a889b120d123a49d89369173a293cb61c35982834247493ed2a98af88a12882f2f40edf617048e82426009a5f08663e521a3a8a019b93 (by decide +kernel)))) (s 99 (s 86 (k1 6 9 24 0xb5a2421a9c0aa3c89a1a4a584a75422605155811b442a261964461293431bbe550916b457da94c4945aea859c662806c253472620aa78e2251140729166c04985b2d7318b4002c7271b503a4112d6586e878ad329ac9a125ad17c94240524b64d18d6bcce16708a684898c37cad79c88068ce32b50c666559d2803092222cddb842c3ac66b7997556abc52195570420db8ce103445985a4359d1d210c92d1af23664b7d0dcb85ae469c6e1c33d6b3487248c859a50c7d36aab8ec660d39304d5481014008ba4b48a1be8961078902028009683e3c2f19f644731d9a10a0854078b85d5043c802a03ca119cdc9c536db9dd8571b6e570418650eb7d5647e8673448ac811414c2a9c85cccab06b554531afd244b4592e112578f28068ced4330c418f20a0650062dc60cd2893fa83bb9f24b61801bc5501842216411446489c11ef074da7e7082caa2f12b68b5a84e60aa98134a1cb4a4d24bca62dd4ea07d2696c0a453449704b580d5329d41e732c654531e0424e28689a024c36dbf440e00a81d705b6f25ef212255c227155a262b551a803c71e38a7c310a708483e902f0d21af1aa4d04bc8cc0ad5bcc7620e86b5fe6bb311728ea3a9099bba649341c522120d2dc00d199f3 (by decide +kernel)) (k1 6 9 21 0x5a2112100fa2ae8bd445f1d45ee85df18bea8133d690f2e74bdc40f20acbe9552992594571ac988b15c8130c82a0af8d95a592c6c5d071b9316035c620a45e3b778145115c2939984254a8dd2760edccb0e462c62dc86109e680ca9f4d5e08d8a6703915f416371a6af7267d3396991b984e01683b22221a1ca3e0082276150062b6cf22761700316e3cae9401330fea927c893d4a62b2615331b54a9da7d2cb70018fbcbd7d058e0c153266560340f26781afa5a59e4a8a33969d9feaf9a100dbbfd1f2a438e86910b349ebcf2449aec438d2dff4a4b0c2c71a100f19d24992c00870a45ee20024766132b70d0e6fba09a3aadc74ca917e92d214070fb74a68a884e2aba4df0f803127248ce9688a7a128909c00c274d94955f4b4597deaf0212de8164f9a2134aa4a926529130489401a3351a4280f06929a4f963a50838c002a526b29d4ea94ba5970304ad2ce94617cd8b727c3 (by decide +kernel))) (s 95 (s 79 (k1 6 8 21 0x6a64cab1c800aa928a285d39016c1c8b971488328a8c3f55a31d8b6e8526882062f2f0037c0eee4b046f76f9cbbfd48bc0d199edebfc69270534c2045a534020bc716e45aa5523d591112f66f320508a84b0a9a9f9e431765573148e3f001199514b4244c8055a7b14999d5f85a2a1d4b38912bc755194902ce2c8904d4a2ba0666ac4e1d5dbaf18948968d40c89aa8b17884d4ce815894b88b875293a81aaaf18a18836a0a7aad82cf2b46659df27a22f9b4e984badd486abf5e47825c74d4e4bd28afd4eb4ad66854ea96b79c43b404d2496ca0e357940c7bc726ebb48a5e2d610337cd043ad551ed1bf80b27a5ef416aeb84af92a1542cb221e58ed525510165b22b59b64e5d0b467a3 (by decide +kernel)) (k1 6 9 24 0x156e843cf3255004b90b125072ec95a188264a32a855ecc588b61423093e26849bacb752671db8b24b153a05100de258523398cc47e91ac22d00fe08bb8edeaaca2b448f66159f1fd84e60b3d9dc8062c8a8e9799cd4501941211d1514768412b3462f3d1dd6c9c62893d064e11694fd055e5b2408eb082c2a462a4ea819d688c2ad1dd659f1c6709195a01a9551d22b6a70b486d9f44cc2a35706315d177726a4f1adc5ab22ae0c4e7100caa00f740888a969178944761100822d2c88b25dc66a7c49c3ac06a3318cdeeb89889354a42e62e73bbed2646ca3c09a227c4c5259edba4dbec5a4964b7c6c5a4543db03aa88936c37340c918cf880769d754175a6d81408803f2627acae2b64a1de8a9055c467916d439dfd44339e4f272371e8c59118ccc0465189cb2e33e1c89bef52592de27901f65dc7a559262e86578c0a044d4bf5a20b2d84406126ef300c90a4c56492f8ac9e6f94251b83179d042cad16ad72a424a887210561b2db61180c1aec91305548cf252c95196286650b40c6e4f46aaf461cbb2dacbb24baf36437b0dbd65771968880159e2c29e0340e740649e6bd5066c06c36b239a5d7b036053c39314952736239b631ac36f92ebe11b1532440b58dea800306ac2299049c9576b6dd588d9aaecc325a6c02cee3524b29ac6e55b2953c5aec4ab0c5c0f101bacf2853e74cd8f2aa992d1ab1859ed21d0c46e3 (by decide +kernel))) (s 93 (s 82 (k1 6 8 19 0x41a4cbe01eb2075a391a86c1e5b2ef627a12be696f930c4075a32d4abbd61a18a3cbfad1633256cf0acc46990586086ebe0856d921965487b5425f3322864a7108751c42da99a896236e86cf0628f0de68aafbb16136019311809a8cf192d4e185afa322a3623108a20314d603d1a42698455243a80a44248cb6f129004927245aa3308cac19168c05384f109316f904b51266cfe4b3a1835cd675e6cb0a287d7e5a96f36e90f208113d50ea4d14bc4959f1aec3130d81a8cecb8bbca4b0d4465a0ec1ed20a4c2e2b3c49757ca212cf6b10cd717f90008e745a435d0f113f4a04d21335620539b7474fa9e138b4a3c0b0b5829c1acdb1cef844a25d770649af2c66b8e57a26193c1112e8e6a2f803fac2b (by decide +kernel)) (s 76 (k1 6 9 27 0x531407fd2ca41109608a819ac3a553bc8841c80c14cd7f5889139aca00c30f352a89f45c4e59644027521a977924ddc9253178ec1e072493844dc064575ccb2acb0e93a764e49234b914b86e41268f08494573483acc9670880c7259caa3894935695b95252726b05a8c92927d22b1acd34779b64c2b1916706f201580dc2527212d3074c84370a91b53048829ca224569c6db944482f2f71a6b05a872e3574e586c2a064dadb73b08a854a82b72158ad59d6429ea70b29544a158a0be87002844c6bd4e157329c8892301b6d3612d2164e272e95f492454d7618a6a0866c364a09654311a4049c415baf127028899572e562b0dcc9b96411b658072fc495f9001504e24a322265405cb95e168fd4d3ac0b6c15950d723cb15c290a403d53c9c90c15d2b9c242e5960be43923308a828379d01ebb43080f3c9a9e5131eb8cad20a4863e8cbc869c6af3eac3531ca6ab3a435914892cf6f266fe4d7398499e87844d18b4e4fb4f8ca86ab5cc859930c393bc931e886a0fea84932ba4910d0937935152248e403453aeeb045874ebf4828540287240553c898e4c2f134f5fa414acc5401e9cbd6031c9e5432b85de7d02feaea592abb9150324052018f27cad74a72aa1b3c209b67a39ac2a1bc28a5648a3675572c62a62c92c2addb6336557c2a19132023 (by decide +kernel)) (k1 6 8 22 0x24d16f4cc290bddea69e5f9f3e98bb7d8599d915bd4cd0e428d68ae4acb62c8b94c84403d49b0021012182d751246216929644548474956128b1dd421be47f5801df309aa7bb21bbd06d66fa35b8800b7a9aca885266fa03f807e592d0292b3a51a588094b91ccd6eec5046429a75c8b633722423d10b4b16f168b348bcd83bfa8640c20c5e521d980d4a2b6a6e34492128881997da759d4a0818f5240faeb3dc4262c09ba4344cbe031c6b3348183464031658df28218aa29298a0cac20120b1cbfd5a912f77cb11719bbb301ab39ace866890129316a91e9d845a31082c1ac4c80672d3280edd8bf1ac1600e2b1aeab7a626da618c893681d1988eeb (by decide +kernel)))) (s 101 (s 90 (k1 6 8 20 0x39217e85215728ce42102a63b157118a22b35a2f6140ae0bc5bf8b26832307270b03330141d2865484b4bb1a9893cca10818f36a5764cbf80e679aa6221e1e83bf0e5f10ef36261a26ce03c80f4c48ce2b09bc464a9af4146a5926919e860e4ff6ad08f1d2e8d94c9184d5d4802bbaa619bc72781acd68273cb69bf4525648c211bd093048b38bef85819108941268726897a52cc6e3 (by decide +kernel)) (k1 6 9 28 0x45624625003a04d162132ed168942c326c49962c222019d34816825f600ed446654de6f0c28f27424634adfa634bc95cea825bcb9aae16845c188c00cf3436a2333e693493296810f44cbac9ab4e1d87017f2d9e3f9482389a106a57e18633798cc006c25de3e9681cfb2d5d490c4a3d10014916ea5850d8c3c5d191581cfc933a1c4108853aa820b04c3eed4ee073463354858ea434ad19bcd138009a4b8ab8050e95a14d4a91f4599690cd294400cb2cc8296d4f109a85341496757406f22a54103d5875eacf9e8c38637271559308c84e32d5a01208393082a08a5b53263a5e8c88de46d309c8c502294c108b98d350b12da2d7d2810f47e9c4c9158b5e394a37da1f3a57a562119860413248e4c54f88340576c2f4bd244347c5a008ceeb05b848c5a18724a48f6703bb97c2eca969c2a3e7d33309bc476502a5662adc028a4aaa4e3b08a810eb30434954836642168684d52036a6e3bcf9232b9634917887c71d5b93099508a4c92acadc944104349086743e4bd4d156a7f6594eba8071663926c5679092338ad76c32a969029ee4d3fe8c4d1581346a8b084a87dc4268de6c88219083d69e94818540a82be1893 (by decide +kernel))) (k1 6 8 20 0x8d9c6b3903c9cea1e896d934655979ef55c44bd0533967c483d7119672898b46a401d9bb6ce6545c5358f1d46a06ea2cb1006f20f415b8dc9882526d428866bed4a6705835f4d7cc5f40471cdd729c9c04b7a0ad121de4bc22686f5ec2286869614d0180b42b5ad32222bc5001bae530eebacea90a858b50c20392cd34b194f97014d897915e87c904a0569912d2df2e4e286eec00f90ae86ea458402eae33d172c3b047e5c644a09c0e61835e58e689c2862c76f12698aeb819f3 (by decide +kernel))))))) (s 82 (s 99 (k1 6 9 25 0x189b0a86426d210bbad119452170228face66a654342d38609cd27293639e839188adab28085c69b4df4a31c847ca8230ca906354b4b88c322a9a3e4b6df168d5fc45690d88c41916530d0bd264d900daa9246e634ac694939942a371a0d18b3b5395f3a9bd403d01d22a8f7619e32a42af14d4f16d54203e352c6b48cdcb6bc5a25a6a0cd5a31649c76157ea231a929b5e31c8836968b72b0d7cc86f5f24b88434546c6a05876b538435cba71692963b082ce80d3075b1d78d18e8b753602509b06a2a1ae49b1a8a869c9e330ba4e9609c2a282f6bb68b452012f8336c7a56b46b426065f25abd57531835022973e29bdb7f9915ecbed6505f38b544843e0d2934a8655c9fe15692d0f954c26e9150d5f0d9b977590d8c9950a6166ba596e5c46d4d2a46511320430c854c99c8ca30b3e3b0daa951728b2b889cec6e4ea9c6f366b2961f710443f92886a01b129550b51963059a204af1549cd0b01a4c4a638480d854eac67230dbd554d4704c90c197ab4a16aa7c9855434a1cd1b11488996541a9234aabab60b4ec6234c630800d21a5d07232d297cc1a38d208f49cbee95542a1a22262130161f364d1173a86808e1eba9197630709cc1aa908cc16e88c1655591538af73d45540d3410592d755b31bf87219352d38aa5bd5547c2aa3d50d914e5b031bd4b7d551e45e62888c2b068631d26a41b329a4cd8496fb6a8f86cea2ae4d0daa2b4b11b557c8a3124e3bad8b (by decide +kernel)) (k1 6 9 24 0x3d2c798a1a0416352772a72952a828a47ad08ccca2b51fb50e640463cf885c0353292e28bd0849fa508a8d5e4ff055846169c5d7ea440de1884149054ecc945f4c42e2c53ca244a23b5142d007aee913a5d3506914e59f3567245294845a8a6e576d5768b5758d156e908ba5b61d4c251545604c2a2dd7463350b31b6443ee90fc564d5e6f5201a0cbe90844c32cf12921ed64792c7551eb4a391a4f804a2c969863a1644935a8c9efd1c3312e434c869cc16952b3a74ca6a02a30c66805a7bd4211f3d2467b583455cb08a133610bcc3013f404833630f26c8ca21d19ecd259bd469516f5ee469a6d41c4011bcd270a8341a32351931e840b94661880c3cad66b12d35611471195a944c4d404f48e8adec8f97582d13d6523392e3c1d1a88c4a50815df03f66b022d950b52c17bdc35282374231f4642272328e12ee2d2ea8aee849df3ecab726e7c421ad01a360518f500554b7e4dcad199012329931f65b9319a141a7a41c9b6d9ca0556069382c73d73428b32bae42138d6a587e182cbee54f98e497910baa2011a445416792eb62d53b482dfa6574f1e4ea58a2bac574a691c8651c69031684acd7322c88f1621020404c37008bd7d86c93e0904c330220ccaf9955ad308c86792419580211d380239a364859a1719924e233abea1b995974b51947002c81b16a5e33 (by decide +kernel))) (k1 6 9 20 0x2d6c12a8984522b3400939b1ea312c78b208d47ae0467890915a113d7f51982204974b3350372fbd0e6858c7bd40466d46b61f0a29089aaa46f04e5a09cda92013c4d442d87a4ef29dd18d5f286843d28804ac10918334e8848c81e3d2609d2e9c6a59e80cd21a12d5f31260370b4466683bd9681101cb758047d5a9124e18f6542371a9a8dcb022d39b1300337b2dc167b45a2262ed454be60cbaf7294b4f9710a829ec7b578164208476131c9ce549ea982374995168442b80655138b539a2d0ab20c1180e11a416913bdf153a505c59164a0411a14263d00ec852c0460cd303ed44df61340c2611f46e4e2a32457c624962e402411515184df41a9a66f9442188b5c1985c2f52780be152d8e5dd60ba782163ded45a762811a534850119ed68b04a951b4f7b531cee1011aa4949a844345c5195c0155e577dbbee5ebd9a3d9a9210e21eb2b51a4ed5abc0e2319485c24c8fb683779a494cd02c088de2b43912142646e462c86e95815d0b618f14f12d0d412c6cd10ed5bd754e3452a220544b459aa89854c342e44cd1ad6df782c662d24fa1ca04bc8ad0e85232bd1a36c507433b64cf00a9c3e22819916510d906348ccd5b6331b80474d20a35f15882292dc98975c53 (by decide +kernel)))))))),
   (s 101 (s 124 (k2 6 8 26 0xb350ba925a35864f160c5e7c352deca63165839b27320d3d11eeb84c065ba25c85235bcc317a58a4f6e1f89a7b71c6169970ccd12404074407135a1314dd086981a6e2f2e35169346ef4291ad1a526f62cc80b34973447201b10bad48dc2ec4a6184b8b98cce4d514020c4403c7a5bd28c0d025b9b9250d8c5b2cd4f129176883962de35548047d089b1296f62f0aebcac86c0b25a4ae842222518d1464b36b45a5c735d52c30d0a7005c895423dd6c3 (by decide +kernel)) (s 89 (s 130 (k2 6 8 21 0x2545ba211160745c015e2283de818d5a8535c088be490e1b5269968291694aa419582ef7971348a669f0a9e169741e3289748c49c7272438213852c52cce1248ad2da6d9ed231accd731c1dc149504311423c64d4e172453f7eae6ac9ecdd27a1f1cfb364b44564ba2c803a502ea6619209bc03ed173c18d29aeb31cce754d12a418d42321f3c775c0e17ef2b5c90652305843cfaa30a5c93c12bf118e43164127591610f3e0955e0090189aecb (by decide +kernel)) (k2 6 9 25 0x859e773d8549286fa4949c424a5d084159785a7cdaddf74b27e4578ec8f4314302ac9835b2ea9047e5592f68b004978e1892c1c574909b35e3854a3905240c9a31ad354e9f0495946c4a6168a453ca38b1147abcaeeb8189296c86c463ad62e2472c26a9c8b249a8aa7960c70dc06941cead7564a4f845e248f03b91d268f8d5e2768e961c929a855e34a709190dc035f52b635270a8c59017537846dea1f08b02725cc116f4e4925406a4d2912f9647dea93c1288ab5926a02538a356298a0274c8b1f8e56f8ee391f1ab480849345463a194d86695d72778e4a5026a479e87842b4ab160118caf475923b50015ad4126511eeae9accca46755f1393555a5b8b231fa69361eb68e8e4544aa25bc2b24f92d10d29f35ca0a996424b24d2734bc6bb5ca1f29a253a59638ba7a356db4488c7a523621493978e474341acd6a8db9c5e4f0190dccb4e11e1931a52183cd8d3405762a6a5930b800582d308f5b1a93407a539795d554552dd470d900879591f60f3601e420795d1a533d49c82c9b4cd1a421ac6645753f3ce645d0c56b881a336793440bcc18033672648b37b3498a45c00e81c87854cb841170904e2980791257032202185cd4335520e26b6bf88585050391a13 (by decide +kernel))) (s 114 (k2 6 9 25 0x84ef562510a2af945194a6a5de84a4f472593f1eac9246971647e3d119b54403a1d260818743180d5bf80e5599900db4d1663ea03d93c629de8c715cf0cb0401c9843c91ade0ab7f0d56d81972593c26f307031e978a6991c2b5373f4b94135ec43e0022c66c524a9980a9b5056456392178dd30b131370437c79c4211b2caf0d094b57a80663a1e8c93c1c9b7c70e92772b299af49380d6fa6452f89442560ed8209b2cb25202697560e8a9681f478723a497278a2eda66d79255d113842ce7811d0ce6d9208e80c39a54440bd28a6a460c3200cc70386c95894abd2828ca8894432e96024e64b5da66a78ccde390b36d2a89cc18464aa0601cb94c906364d971060e96b9c91b5e900de6e61c8f8ca604735c66c76d1eac9ec0192633b5d4f49c01cb2eba1a0e166908e9592ce0940249dc8c4504bc5061517bb51380710e93241344a0a0398f92fcee4138065333827a55d3b21403b01923e1c21424c249396ab5417a2d5c906e439ae49a81c9d3364723023c572086e7434276b84c1d5a59cc2010a421446100c155d12b30aa5a5c23f020d065b37a8932b1b9e105d603489c9a00743d524dd4ac3aaa870a05911780818e561407b7b1a41523323b35744d59091b914b205696118f86c3 (by decide +kernel)) (s 129 (k2 6 9 23 0x3134700a462c80c02a59be8e59300cbfdc007437a94c4220e14bc5d7950312565efb2e6b54b477be5aa811603428be084939564d4ed10c4010a6a86c34817202d18d21e08a03d795dd60435d82593c93b0453219344946387605084c85005271e218225644d743bac92a5645a72316c0a11425b8666840578f8564b9641ad8b4192b11c49331caa894e080cad3a54ccabd2b8250c8296902b0eb0249abdd00df5d94a19719a9c048ec4e601fd54391180aa46046369ae005ac9249e84bf91958d04522a06ae749c7662197c38324175baab0a9247eef4050148060ec869f02429a27e0cc827e604535b8200635d0e06c979377761719281ea46028f8993ad62c451631292b2aba49f1c8a858458178d4e17208d9608849552008c795e8cf68082701bdc804dc7025e57479852015b70cb25a048dc96b97c0a8c52a596e1118e439794960049d25cae77f048f698fe090f2c94cd280552968d9103aa0918b2124781c1598a54a0590c78004d6c3 (by decide +kernel)) (s 134 (k2 6 9 22 0x7b5d3ac8cd1511584761e500a5f2171488f0d40a552a221c2689d89599384a68022f5947f50cd3ae083423166c539c2da65e2092244a79590067b4060f21e4520ac9a58d5aa0116b40bd9187a43443aac66970452d23c8d886c9a190d373dc83069b815fa768e248d80be4259df19e3220104acb01aea40047e154d173094c766b0e82b5255a5c53e6854c4147dc68e8e8dce5696cf673d25e6e5398d08d1515e8eb2e5820d49cae96e061a0f0bb5d89c627a4ab623a8cf978d2b25bdc3bfc932ecd2f2cacf80c07649030077684c863b7cb59a5344b9c5a957804b8b9e58382a5c381782f0e18a95060139b5723a18cd22cbc0201a12806a6a831a5ef4cd132e24ce65e2564758e31233499564d2cd992808e1d10a59350c01cc643a59a643aea927aec211d3463b76ba87df835258743ac2a5f38f0492c10018bac812992ca2105421a0e460a3b5aa4e3409624b083150682ba1ba604b0e840eb160832d6b (by decide +kernel)) (k2 6 9 18 0x350e44d4734e94b64fc79a73ed590420c6806e0e8715a98a32103503701948a1c26440166560484c95586269d769d86430e5887db641154c095d291e9564c0622b51b1411d7d91b9a42436634c3553619e948040d16728b2d59567b75980b93449ba463e28c80586ad28448f13b5b9c20158554a36092430ce8231576255f18bfdb0c6a019a89ef894032b6a086b31d295117b068000d3600338d30f863c0ad15e826af1086b80b9f2a62f7e3a1d8962c8e3f9a84bc008dd1612f543ca012cd76db32868cfe45469be52079e3dad0ec5c26c8e328019786500e3c50d76e9fb5e3286ac8c5e2c8927003858c92bc112c3a655a304b9011d09693822e3324e109eb068f71e928a90b449276592091b9545c3ad94c954200bcad1fa9a6185401b93290639626e2083daa59806ba9a45b447b035953b70109a232d8419a80b3a49785ecdf2d229b35ba64b7924c203a3216e256042666532ac98d6243364f038ad6b (by decide +kernel))))))) (s 141 (s 95 (s 89 (k2 6 8 15 0xa741a04d4143061a9d10fac466850345a688fe060295045233d06a32aeb95a145e43fd2a156a4c423812861ca81e79a220216bc2f16c4f252345241d2fd69df36a0b0158ad406b7b9a4c4a62731bee1202ae54a9ab11a52cd003dd83915f40b900428c39acdd3dd354501008da042c6230caf64c54a629c92580ba2e0802c2c8b0dea81094d424e9733980a847ad80c4e6d4092ab2c0748a64873c2ba6015c29530a083f8374a669c9c96180576ce6117e3 (by decide +kernel)) (s 79 (k2 6 8 23 0x7a8a7eb721b01fbdc8fcd1b662f1270f4007472401a604085c65ab39e288080ab7d338e45ea4e412257e0108a98f58306925b93a902e1966be2c3108fbe8b83918d366c3049d0d000adf2ca6bfac570c0c1c682e0912bb4b81e6dce986be40608fbdc80191d35a7ea42c30c5a230188afd8002ae407bf70aff1c047d7bb48b47d1092581261c1cb1a02e919274b2527666cc39b0de2f24c5a7612ae421a8cf06311d3510794fc95f1bd5d6e921e1d46f121a4d3b50ef943c366135c081a30b04326b02ad0e4b0210073baf52cd7481c84040d14a4b32c0b0b (by decide +kernel)) (k2 6 9 26 0x10ad4d24165204e4f068af3a23806a821d05b95189cbc612ad1dfe5311112ec14ded854bcf172bf6b07d66ae4c2c034366e493609a86cf1ad6591a3a3b309c3d5d2de057c7482d0d7305d6b026abc9d28889f0b9e5c5115574098b25800e3151615edf6107abad02d16bbe0167372b3dea8111129107049e5b25c5d3b336596238cdd59311f6956e4b1c7ca1a69036b963aba0eb46b90f9882e073857a2ae1b0821ae101a4f1c4b3896169a32ea15c84100d24bc2c5324430665c2a16d471ea0b0b4e0300d0d9e52d6196ad2302cd9760682b4d9744ac92185915d196b5f8f76a731da9c321dac31a610161586d3a20c43c8ac2b4dad321a8a7afee2b1cc861b741d358e4c43c84c56e16b6a2242c12c79115e75e96afc841962346001a82b6cda5068c104bf404124d5800c4c53607894240229ab46c09258e475ad6b4d178ba54ad06a4b73241ca8861dd71365b8f04bc21c8b4391839fe4936d9340410a5f5824d9e3ec2a2e60220104b5ee80aa6e8526199765b73 (by decide +kernel)))) (s 89 (s 100 (k2 6 7 23 0x16a856419523676b6300c7e4c902cd4918e0b46cb7e9891cdaee410780435cc400a5154b98014b5f2c979601174f3cb2ee75400055c570bd411b3415fc4aa4272b04f2a55ac540f010c2be49e264bc2d9458f981a443c419a130aeb (by decide +kernel)) (k2 6 9 26 0x8516211270a8030b74908aec5502507e44b568192afc4d02ab12934f15cd2a13e3915384d556f348386c70f432b6597e55bb4daa6d102a6c48a9a7810a3f2fac2a10e6d0b382120e19a708514e5c0d865aa642c4e4555156a0c6c3a9aac1a22dd6d6e5aaef35312609baf1146c69be7c7db555311294b347e497042f61591575e2ef6ca098e6d6f1e909159881e964b6f9ece100a9488f048556f24b0e4545206173c6142b4a8a5740ae2690909eac50092c8bb5f20cc5128d9941ffa903077157346361b8d812441eaaaaf3e509b51caa8acc273ebc648a8e8631ff1374beb3d8adfc151861a8d14c3308f6d1d02b025139345a9e745c6dabcfc665c7f01cd818906917a2f911bed11ed3f78569068458ff689093857992831b0f164ba93d5dec2eb1e2b469e21aa4bc2c93a799092a8a3aa46cd30cafc0d96134d4aad3de8af9e1d147504d2bf03d351963492cd884c0bc5d3e892b49b4f39d116e8386544c668108a2e60e8841bcd4f232e50e5d311396008e9b5e0c197737e6802972f514610b49968aef9a36186a6939092fc01a1365a9ca225394d3c84187270d19e509751449f822310b87930c86807a41b2a8a275197d655a8d124f229e781197d752e457e20c35150275c68d544cb8a3f0a5b6d404140886eac089e493f39a1522560ee1a784e7d765829505e17a9a9000b067b3268150934c489434a25cdb30af1509e5b64445288e9ad743 (by decide +kernel))) (s 84 (k2 6 9 30 0x2adda6242725d60a3d1817e928150f695ec5b454c005ae5887c2acaea8e8021416a334dac50006836e092532d0a03a523356897d59e70f161d0e6c5f85e394f8626dc1acf28c3aa07caa1a4a128bee8729423c64be010292d8aeb4f6a28d1a09785a29d3a671b4e9e8846d3e2d03855b5370698b776a3a9e097a4e5ca687970062508b2c7c821039a8cd160d7c9a0d69971b51f159253701c020e442145ee0f26a8544051c8acf8e423470340e2515a4e09be0442634f571c5d88a835a41ccab45c082c9110e48893d0a2b71b5c44db5a78d26d6408a3103b6684df1adc37305a8c7e550de049e350490906938f3bb03983fac77b0499e03c528a333284834c3dc0df104cbc0517f972026571e30b4e41e884020ac3223e2d2c49b9f9dcc5573daa17f94ff59b3a495ec5c2136254d3ab49a0ebe50cd59b459d3507328b8558578de68b6a2bc46439237c0364d73a20da333c98947a504d3e495328ed4404847c5e3062a8e09d11efac838c212ca6e66321b2cd0b5de8d88c425d59370aa49c853756c4a0bfc905e5cc5057ed5e64ae8a802d9f5f41a828211e6e72b35e3a18ed2124e4a0c1f04b108b881a3571a68747e4d05331a855e0506c6e21702ccb (by decide +kernel)) (s 129 (k2 6 9 23 0x6d4428c06c125138187ff0cb2ca5f1d4ae3375134d1cf06b041090c817a9e10c0241a76904dd753160160f21a496fcc96b268604e310e5882413118f955b997098a723d29092cf606e66c01b4d1a82d3801210d4d5106e4574adc121b2ebcacd444e648635f98d1c995f28839629bbc07b9173ca294a23e063148d0e948cb2bf94581c86ab20a9208c54bf3723c988a251d233a988d59c1115439ee88493c6db468c80253736192d8dbc3c18dd588a85c53a0c69472c987265605550c53315bc90151c15b813618926b158a70055cbe189215705c5a50ca080439dfef46f12cb609645e7420f7ef3b698a003e1b40e3902688c0dc466358a68bc90f187331729cf2c3998b9b9997f58342ef007abbfa6cd30d86b82e29f066c658a70799a38117fbfae49b28c7a717ce245301b2c0002cdb24a332c4b (by decide +kernel)) (s 94 (k2 6 8 20 0x1a7c796d6870c5f557854357a50a66bc82b521ccd00e0e414a325a6c0ae184a716184e32548776100aad96cd6a4c1036212b311bb361c24b58f3449018d5316840e8232a16e8cb0e569fa0ac2056201828d081b351c23594ee671929c02697d7559d70a84fa92406109cac7912904e22a13a0d01d7c91c295564b44710e4ab203962395515b8cd2184559b1d9864a8a447e0e57cd4625b4df03400454915cedc881744b06b12364abcb11aa448831b306982acb81b4d8432251c260803f129d8543a1a3505743 (by decide +kernel)) (s 134 (k2 6 8 19 0xeac55464144b78b8b7a2da69938d5049f464d1d8479262324189604d25dbd4b3c6cd4c92b07875990568e86ed413cb8170c8d802d3698e734fc5608c5bb95291691ca5bf0062245240159b15566b5c882b7ea170eb72fce1b17851965499877b51437361a15b0c96e2c92d33d29602af62210d888f149abc94311b9b161400acadd2ab74bc8fcf211da7d4ab19a6cb3ca5b51b9fad524803f3c6d2c7511769e36ac753e99d1b8f52c60814693605128327605743 (by decide +kernel)) (s 114 (k2 6 8 18 0x46619241ac2d124e07bee74f51618006294eb289e4034f52510b0c4959d56150ab753ed55210e9ca2789340d373e19922a94066197d0a88d01d0241e9a7e012da6e456741664b4cbe9ca49b9a3d5b8c3449cb7ac1523a22c26e58f73a1e849cbeb69b9c3808bde5ceafadab1a7c0c025159d019a562301924f43aaa6e31ccb0296380e9b44b4e89c6a64b0359a4557beba2c0663c1b6b6694a0bf93c8478a4b8ca88134b9a462760258a89bf38afe28c89b81543 (by decide +kernel)) (k2 6 9 20 0x332218b420c68bc674c215a746a100159b7286b73284a97c8c4000c1dd5445ab5480011156dc61c25068d8826c5617b46365e22031b589d31274e92ffe65b403a1bab70c4b79a02756e116c761a5c63c57134af3a65186e19213da39a0186b906a000706c3222c431d89098a0009295be64b8e2595439f27144c39a409b7f825e5156dcda6231a8cf36920818a08d9c2c69e94fb5148a88ab619d172b973f082ea9a2ac06c9cafd3344269102540e0ecdacc61582ddcc411382960412adbb560d621135e4c494e03841133d53464158345c48cb4a89a6bd2112a28688cada5ca651316202b14c530621251ff32ac8a8685ea586d8d18d301b20092a966b3c83485b893a95e07207425f5851b0443a22957a50b3a842ab31b9ab361b280a251e54c7632c5018741a12167832aaf3630d7e70d099cd93eaf4a620515616c37c688205b8f442217aa05a107892df6cd67906090093dc908fcdb354ecf2d19487d3308bbc120c4a12a8492a084396c3786a34735b18e17fd552532d12fa1a4a118165598f8b (by decide +kernel))))))))) (s 81 (s 125 (k2 6 9 20 0x225c836b1720784b1561e6b33c879f5c792c13421874ac45ee4788b34b87a4270f0021cdee17293232a4a45629a1e6c33541fd36403d21351a178edee5f46da4c4a43b1675158b11c92585ca6a90a0a487840abbac7398c65021c32a426b5babaf5635d9889c094e48a4a955471b921382e58ea63af104ca510942c923a5ee3cb0a3ebc255da7d309980361ad30cd86629495d06bf28374e6d2abef009449fbf071dd86eaacfe42897387d6a34a71924564a787583e0d4f483b2c736c1629f34e0922cde1d085662952de01040b1986ccb29788d8a5892aa4d3455188eadd57969b2954f4e2d53983808742c10cc36619cad615503a5bc58d42387568bbcc0a505a1347800aac5f09c60417bf97db5e80bc9304abdd5c5eecc2666b7f934e4015814a0a3466b87d0033111e6a40711c92b9a68b4146d5d5a0eeb1dab474f5c1cb6a6a4a1aa6d3d2e9f5c10a668d883159275008371841451b338b (by decide +kernel)) (s 157 (k2 6 9 22 0x1b9ca62228ab0ea4c91f4c3bdbac461d1c512c651519c09d5889999500aeb274e4a35cb8589074873a50f578012524316f37280a4084271584ea4de4311b35ac469e6b354e48c050a6e0f6909ea9530c55ab2b0bb54a3172a642a17d12d967b43d6d7d010f66a526213322d49b6548840a6c93383fa893f40a3ef6c2a24b5eb79330562d07858b0d69a2d5a47368d428d7ed20cd80b24260298be38cd847b0f0a96c774a0d308a98b94c8ec68d10ffa062318f846ce1a8ea6b32498462fa7022462d7b4e0c251d8be8440421984b84fa3108a8e04c44cdc795599a7115dcd8a1034a1b5799954410595c640a0a88579524b2b0085231133fad1ba704ed9a49193c732427300b3cffe367813354df2428dc6c3b2dd51cac2c0969142912fd457ed1f7428e18d8add69728ba731847baa086cd98c3157145d4f65ad08e2d2697387862287c851d0b044d7050876261286a4422af0052e29152cad8c411e46421a90289688e2d430dab5508cc065519372742f82b20a4b52149cc112be5cab578b54a4797314614cd42989cfc5848625aaad26fa4d8e53491cd052d5ac8f2d8843cacc69b0b9a70638d429a12586188d526dedfc030b9c29486534d840eb321a9968309ab444f5c109964c80c22526b360a4296566b781b73274a936acb23bf239b77a9a414e579b84e64ceeb (by decide +kernel)) (s 77 (k2 6 8 22 0xb5ae7522d1aceb0b89297354944bbcd4752116f9fd98083130888c05725a059d4d228228740524d4983a6a0fc04bcc4923aa1acd8798ae94220ab6152d0cb91a4584c5c63d58063cd0a821d20eebc1a3593386769055aeb404a41cd100bd84494822d0eed79d8f2355a0062c0de95aa6c31168e804379b38bfadd2a4cae7409b1c9174d5e584d928e233931351cce9b462317d6a424b2ed081d3cad9f5deec6b360a91e135060eeb1d0c4402aaf292f70d64cecb (by decide +kernel)) (k2 6 9 22 0x126e9b6c9593882418d10893528d6a1100f369468b4c116176a6109723df94d6576b5cbbd0c13c14cc976b11c78063111295d2494e5584bc991d34d7a32d1d258fbbce4527659331cf86a0afd598d065df24e2e04c125de44dd711938d868b60b8d18315510c51e45495d208e8c3831551013d95357f245ac46ad7f03a133aa603432b2d53d42b1c1a05109c34ac76ab086d210d4c1d3575b4c20d62f097c2ca96458aa1386a3fad12c56cabc450a3068c4591e470a899f97d68ac3c912c43cf27186d616352fbc56892c2d149c133c988c88a0b52769705989b9115052ebbc81292789434b9ae2af4178c49ac49413568c435fd765c65e9f7d9632eb8b4491250cbca2979faea326aef24dcc1b30ba92bc4a0cbd18e1874d6025d28a434fad2acb39b3c329cb1c89e9c35597d575a6d5a1d1eb0ba1046a907f785d53c662f38bca69cea6adfc4a4423015bac425718a38c006410b038f24a7ca571093eca53b33594ce8296b709855c522d2ed43c9293c5d77367935e09a7aa6cc18ce0a3548575a50023ac66a8013d24b892421602bdeec6b8c8110c232f736049a0d99449428e2d0caa925dcc26241bcd8a0cd061d413083bab9dd7c346b3520e22ae94422c1933866e9f11c9a49ad405c595c4988dc0a422f2f86ad06b363e4aa69951cc22262caf35755c1a84dd21386a14973225260b34520d3c04ce0b64a08a19d2804344e1942d71c12928b84d5a5820c44497033c0115077432c0d1973952675044ccb234caba8cb52a9bc1a20618a4e9147535e53b2c2b (by decide +kernel))))) (s 131 (s 134 (s 133 (k2 6 8 23 0x81a3cea514a7af024f02bdac501b483719675ef580777b4948601087452719a948219359a94fe115143046fb609c58b3c6fb2170ebf796aab8325dad0833340e625cb3f275b5f9c1a00a7a15679a1e98b680733799452742cad6b1520e1e8282a802b876b02b1a8e814cac278b578d4f876632b32c608495937daaf7780542beae8619c2751c4b185536a39272531b24ea4570c1b5cb186549c799cc89c2d021cd61a14a8665ba5d84386e5880983d5ac803c41cc4bfce06201fe40855e159bc61e21cd0c19619a0ab56013c3550eabb4772cace8a371a0c1635050f9c0e954c2e5b540548c1b595e2198a911d1f7e0642bdebc43057c057b404ed3a84b3419f4aed4cee6d60b1cdeb0a79933 (by decide +kernel)) (k2 6 9 24 0xdad4e0b0c820299332bc14d16702085e0c9184c1083c13c7a9cb806577b2e95492381c2ae644ca203bd5a611a17620a6519598bc62aa02ac01a278351551c5814d06db589a92751a14cc94942935db95c3360f9323e54864061f322d5b14f44349e1896fe00870885855fc9c15987f0c4f543d2dc6adea5d8ba9d64f442cbd704a2d50d07bb6428f8b6be553d0e4547e0b921c0f8acd1c24d098ac51e379bad53e69a4434c894f22ada2708302f019e43eec49188f8710b361d268a4ea0f947e299a7c2611351d2d78595813fcc12521cda424a50b5a722a86b30975950cd6b86211b404f045cbc3de2e4b8946a00da5da02b9f12a88021931670e5741860e11461ea8cbd4a5d1f88791cccd71e94fd2702388599ad3079e416716938e18a51a187161529385054d6b427295be8031e9c551d68352a8a310897af0e08227a9e83814a182db1c23e275e251f2b1104a6f1c6f8ce8a96b5e6e35ca69540e1538ea627a32b1e99452ca88ab9d15387a262d7c4a009a0c4b (by decide +kernel))) (s 99 (k2 6 8 22 0x7a598bc22d2a2d53a0e18b014e0943bd4e0b00b85079a5d92abaad0130014020531a02bb432c71f0c21202a8aeae0704eccc9cd328eb5890b509c6a900a609818401a558754005d87b463bda421b085941243008c368c6058f088158adf004421d51364c030396cc84640a1ba527289a181e74f027995a0e59e7a210eaaf7d74502cb3988c8689619dab144432fe0741a207009b2c201f80e18d0615328a80bd8f0c3150e41ec78a211f5def7c752b883697bbb33933768a809a6479d96670974b211f5896a3 (by decide +kernel)) (s 92 (k2 6 8 18 0x1b92ae34c52855ea830e8c914621042fd4308189c825a25a89456280a4118ff5b4d9f229d8e74da81a3026e8c0c02b42f16f71abc80c2bce854fa055a13e0193d49842ba09f00b88c2bce8e52335ae452c2daa200d42c28959ad35a82899d24105186d420a300db9de0190eb589951ad153201b50403a2106d80840321740c8e6222a131d874c32ac2b0e729c2ba15437b61a6b9e1183676a8f7c0e15611cdfa0e156861b658e60e885c0c89e64a8a02f29af4e41e6f10e259d2cb (by decide +kernel)) (s 78 (k2 6 9 20 0x95ba340b164af3000b04153461411bd4a4a1cb0090d33cc5f2cb0a4e11254326904fc614d11b91864b7486481ca4c9c8e202d6996180838b03c51824040b0e18056858aed71621680cb50b3438df27c2a35a238c4655d181b553040342b1a2d00dcb15ba0d18b2cab1180c63dd053ecdac63b2e8d412616144344b102864fe69f4b6812840028d5ff8c371630e7694e09d7904634a849621b856eb47f48c78c28940a4031c133cc82bd2ad13c523213341aa344cf3695508018152d36a523927032272981b4f494c007fa5185407e16a028b41cb4dd6b4cb5a58176b92b84cc2ea814a1a536196580854d2864a16b6b422198b1cb6a04c49b7c31f2549381273ebd4832f8e4c2300414dc65b7289dd1254941208d47de15491601130a834027993014e781b0fd21cb0e440a878946ce77d2b17c2608ca8791a300ac54c0f0ab2946c5a9331a247aaec4432fbd98a008bc8bc00d73129be7de618949e52a4eb52646ae681c72324ee4434e179e4e57bd882ae684f46415a245854fa0279b4097b804a6cb4f0c493eb11e8ecb (by decide +kernel)) (k2 6 9 21 0x1552726710829384c12052280f4019838b3b20074c42459761f0e8ab9508a5430e6118dce141130692732b114447da1cb3f4e84c2a2526534e66360f1269e8baa1809c2ff2616a1ba13dcc5615e2a2ca0a2b12e5e43ac22e05eb79d026e5610162c306451a302789ba61096d9925f602b05c2a02390332c26c35c58e48115e26c51c098b526642f902482402a09a002bc0ea025831c9255440ea0da04e87a335164906864d389108a323af08a68d0c50c212117061d09213951240c203fa86da1832f8e36c895d309841421fafd751042d6614062c39d536ac1691e0856a13c4c1d18a4d44e6882b203f495844d11668344808ebcce344e7da2055b2848a9a170a211d5906d1e0571378ec4221f43a42408ad6b4dab4f4235c763f80a5ce8098242cd2434889be44814222fb2f14e8014663f4ff1a94a4b98c4b548d10485ee74065ab7a3e1575ac1214e4da02674098020242d2ee0743c538c06851320808ac11a33a3a597434dbf4276a48502b56b310502c953148e405278600c165905285a2ee0b638140c11a64162006505adf68909730a24720677c21914654dc65b4298b6090a19f41480ac6a7174a1c72f68f66a4a050198ad4efb4a247c906057644335306991d91d30e783 (by decide +kernel)))))) (s 116 (s 133 (k2 6 9 20 0x224aa08ab108ac1414b08b6d51f27c9da44de80884f08b688d90a346a584632573d0e4b55a3b51892511332837a17c085ba88d49803b822010f24982e632260e2b42b2d3688b2c0e3d6c1391172e1d2d1811ccd003c293f2619047282ba213eba9083202e9279706b9250e120472291f016cd78309d685085a4250e301aa56485c32661cdd50ac7b2421486a6839d9f548441108ca79a3c779d475a337fd28105caec8756491968551107a1f1c685c287aa2bbe80cd21519e82e4886018b580d69f2d14538d7251c37049eff783a105c1665b4ab39e296be144140406211337ce02a560b0166f72226228807aa227925e36195de0a4e21448deac820d0809e1f8ab94f055042ce11dc742c9381299c3182088a159d150eeb (by decide +kernel)) (k2 6 9 26 0xf48e4c292d213b13b4075f82ef02c2d4ad68f878b061f9dcdd0a56cbe191822e954434241db2495e8e4c1e0d2a446ab0c68c69f9e3385d3c299e44926a13791d4940a1d3d1041ca5569332035ade0bc7c16c438664eb35cbc2f1ea296b2035d0d5429c0afc2576b1a7c075c40588dc0878a32c2002431857db60863080be88403e1e4961690a5489e282575f758938b56905bef819dbd0e5515c4c174fca1d5012b0c7e4abc093e21ac470cc94c93814b519e2f005edf6376a56789476570c96b5638c12be9aa1a5a9187329ab4c06a1742f8807e9c0f527025a300108933c0083bc973a842eb0be0404af5e30e05e35d0d1c177e17105382c33cbcc1143aa029501aa22b460704554100fd36c7611128a1c231e9c9c26a8e09330679e28e14d0765de438236c7d42389f3c1384bdcf04148989c54b96742286535ca8e0adea07f5518c589c0a7c4838a7ce0da51c099aa85c304d08d0aaedb7c10fede49785ee24964d28e083a1ab3d265dd649b4d47265559604df280043241bc89b515c656f560b0190b79113863d1a4d505504b619f1d0d49a8a1664cc4b8da000410b5a32c89686a9c1649dd198c5a44a31aaf9e34e84231af82d3e225008783208923c2262ce00484904a8a2200a18dc42d60a1dcaf95492c044625d38b427d96a501e39f24c57942c919a5603bd06d0539931b93335ecbd285133003555501de518f4e46892250b1c5649ccb682d91e050b562cfb745e712c90b0001af88461cfeb (by decide +kernel))) (s 96 (s 134 (k2 6 9 22 0x86a91c110c9d372a09c79696151315ba41412d4ad768e14e448180d925265090f22895e0c86aa3165ac530e5f28a19029873f25403c4b812eab15be4fdeb3426f82819138491fe148e9294190d33544f094949321a7487224cca6945130262a646a0a6919017e21191292077104640bad2200f0291c3326b25063b1482289c4c305f84450149e2970319aeb8300e4eac1294bd212f99d73d488dc23e39556654b336cb272979013320a6331a99b65c41432112065b66f01a502d0e38abe831d2b0904012c556b871c94864122276e55e1794bc51402e14808385aa4d24a0a0d74a940a712511219eba598d86e35d7311c13b511b6183ed20da33151232396e12a130149233e4510e136424d0802bad1869097963896620c3d29e10d920962305a038ac405262807948d17c69cf8404a72831a11d0d102fe28b123595b8b547f8547222c23852026c3a49f168540312aaf183c41134e66a1cc6f23b2235109aa0a4a5c513d3bf7328a20e5c406c97e28a1a508e19d662a6bd2479090645014f9687195141d6eb1198089dbaf3c30c92f483321181375002b47923c06450eb5a8b93401152735ae595913e56a22a62538847034cf0cccd1878a38b349c6148dd6e908f2ab21432708a1e351468041d560b9457000a312fab (by decide +kernel)) (s 122 (k2 6 8 19 0x5490b3c580213246584e091805009084996d7342d0055f358f33daf4d233c868d3c205afc8e192a9a444c281f28ad0a5030a32934d4f46d5b6796af3b0641e3cd0124a3027e3ad0af2268c868090211926061b6a8490cd003d50024a3b2f08163b914357df0cf0aa34f08d5839c0b4008191322e9357bd129a7d7088e30a980d9d2804a0790dc59444e08d72a2abd89141094026a90a310084597a3ba22e95004226acba2d23db34c402d3aaa812694f242026c31254b9082281b3420058504856e851c0f8ba57a49350117168435882c6a022e7d724c2ac85185015a00427ae597a3d4e171491e843aa07db759252dd8957a6a482cb3d46100ef33465698662742c6b (by decide +kernel)) (s 126 (k2 6 7 22 0x72d48c5e7e60b41612a1282070d36a522805c68c112195c81d44751a20c403a02ff307cee9c5e26d023123324638ef30cea3a46111070ec6965b72b523dbc399d402e941c2210dea3c9168812f3a9a494a2e2e76a92530844f82538d87d94a6a4120b1ca4475c30212fd60889214a19eac0e969c4d2af8c12f7762d2cb0f2787cc69a8c43a0e603 (by decide +kernel)) (s 114 (k2 6 8 20 0x1a9109c30d41ab0993e70d96e81aabcc70326284e591196b8822981a9c490d0590b4c68c38239db03d2fd3c44ada4d0893a8e592ea1a809c7211e3467cc57241f2904670b1d0cd5c8d320787cb1c0c1a0eb25b2abd4381510900d491d628422e7b5c7e7111288788c52e0043e7d76380c3fcc1cc303ab025a6444df80fbb50a9a24e0b0a199388ebb35798855d0393528d5415aff2a20f147568d820aaf144e542520bb831418d06d1573391b48954a188628983152f4ea81c104b8603 (by decide +kernel)) (s 130 (k2 6 9 22 0x232a4395083796e09a4821d5e0e7c5e5440b4ea8929410023c88e25202624d19c04259a95c7bd0f80c52914449b3e00d239a5fc12faf4952071ea41e0d08864d49e94dc86840a9491f136e0bae0c19a23c9e8632187355acc0e107a50f86d11448ea763d04be8c88c4205a2e213da872c8c9831892089a3408a32a65b789288c32016608b71eac5100f106a167c1cc893c490b4190c0823c1fbd9882295c1af2fb73b4573ef4ac39aa745510840111e94a4c10a689aa24a28fbc4bab8b95b5da6bc2168f64810c423ef9bce222763748f1c94fc9f242554e6b2690acb455f00c82c22d2875c58e74934e56147dfac4280479136c98b09474149039723a3134fcd54d6bd1490acb576aa15730c9e23a3e6e5f5c654509081c8a8c59623ec9573e1d390f0978aab9025ea9d68e231030e6039ce9517308f1a1d25030084804e40596449cd8c2e956ca221c03daf4d1aaecd9410890068c0022d2b4217c3 (by decide +kernel)) (k2 6 9 23 0x1e5898ca251e52129a88b28694bbd02a73ab2e2b180809910e993caa008519f3f68092f08722b044d148294096352710f65b25c80a28549494f1a482440100d9ca8e9a86882000518a400d008cc827ab08014c353948e18d4360c7d2011d97a3a1e3a0c2911bf2884a0aea5e4ba9b6cdf5db0177e241c8dc14722fa325d325926244827a211732a4708b4b718d22dd1f83c8e1d1f72272a528f22089b050c69d89b47a103e6911694aa7524d52a4504f258d7c5631c912c32506cd7c5a72dae059c555258d3cd2251247c7a60cc3f3ec991d710b962b6c50b9c5a33154c0ab52a1bbb1064346b45500cda470a918e2cb11eac11508b82d4211f128310301a66848c164196a2e68752926d2920c01912654654b025873 (by decide +kernel))))))) (s 126 (s 61 (k2 6 7 17 0xacd640bd65065c8a7a00fcbacd2d51475957544017b9163c45ae1e84ac510801c58d228504ba90d414260949eb238aa9706256d3162ae38aec89fa029a90424a2060d00fb3633193046e1d289839f1078d694221e0170a648346203f226113 (by decide +kernel)) (s 89 (k2 6 8 23 0x45d25285cae5507a0c996a9570c8068b5c9e1c5d230180585c2f5223e28659434404ce52845211f748039c080ed02c2f325063188b50352e9f9822b4b854a1e5a8f3a4656ce1e9ea969a23183ba5ca0c2b01c282c1852415d6572aa374e0c22e1cad2411504c1dd13344995f0c25207ab62ad15c418b8701960699c3045a8125d3508e19f2444911e80384393c30282324dae432ea45018e0f59e74714b3b915e960b0575959adf9b24e49cfa014abbd7140447fe4851655d64ce068af5fa9724c7a011822f88689b786c3 (by decide +kernel)) (s 82 (k2 6 8 16 0x31429eac5c045c6f5958b15d8040b554a125a23e51a6dbbd7eace250fe12aa02ec717eb72a170e5cb983038a495f255086a512a80c0b4109909300281c32afb281c26d40b4e005def70d4b1a5b05cb8763a871a8b476573110dec012900d96c49016511107dabb362480b28f9a563c4035282c1b571b44a101ce8969c5624a28084b14a979297ea34f90812e2d681c81c13 (by decide +kernel)) (s 124 (k2 6 7 19 0x12c1e19d476050900823439f89c434833375c256840698049a3e80c9101e40c4682f321f74a715d730440a2f4b8514dd40c79c42660963f2b5ad9648c89420f4e24005f4fca42b85047a01e772080c0a6a53961e55560ba7891493305b81dac4e20f04241e133e5aac0b (by decide +kernel)) (k2 6 9 23 0xb375a2286aaf1a16705d62469a31be56f47059ba8a12c369335ac2bd5d2d5d494c98349414a0870fb2278d080a02f73e4a04834b5e484205d11e31d1a2cc0083252e88f628a103278aad2988fb507318864bac1c4094103810c075802a12dd05fe5009986d7241c1758ecabc54e1b4418026096b5a27c28ea0255e120549e8402fd61703cd8040eb2a7ad2a49e34d255029dea08b6b10625825790434266b585226eb0211681494a0870fd482274834f07842016c54cdeb1da75d4f4f4466660b01942229890626086bdc8fe21a8db1a7a320a041704d82a647e01a418d88a82e22508725adec1f68907f10625cd5e078478d12e5258d7c51004e000458f09418820a0634b5b2831a8f827d165029d2f4a427c14134a8a10552054e34fa1a24dafcc5e01782c98a1291834f3307893284cead1b01a25de2503181571a81f0d698ed0a410eda2e1bc20541481b100e4e0921109535bfd6ab9cc91578d078adf95dd7cac06a0b17c28d22282aabac042d578516355ba09fb47a20017434c31ba12190688a284c605583129470e1282e94702187391faddf7c01b5611bdcf440d4b104c910436b939542e2e0be1469a0b90382b04cd94c9241c2a808b541682c029912875623243625d62592992e901f25855c6806b5d142f248a1409a0a9a539d1234a48c4a2ac82d7450b44043a51f0ccb (by decide +kernel)))))) (s 136 (s 61 (k2 6 9 27 0x1b778d413d08e6964c8f323cd2d92e5c5642580df12cb1ccc52d175a0d01873a2ccf12104aca4aabab47a4b08ecca22ac5cc3de418bc0a716e35c9032bdd0567a4ed455e5c587ad6cf1337a02e3c29be0c8206bcacb45c213d59fc4ccea1e097097a4a75652944614eeba48324077ba1aa2e2018b30ab1bb55df28d4f0e41a07700a5f4209bf57165516911315f127f651724ab00aa0b7eb7a290066513560b5983cc698b2c8d093d602da5412eab2baf7685157af53b0ab5d6352ac4ec1ab2c8600f691c0773c4a58fd16172036ad73e34130558bf201758ed4200c507f551690d723a5f526052ca8ad9f5212a852c3d090176da05e7965dd60b46b11d0cb284be5070ccb1f912e721dc0779aa59d89544b0a0cdc61f2f844d20a5100da99a7e87b387a5a6d1d596511d49b6bd14bab48181504030a60ef3b4c2c330075690d68d8b200144da219825f1663 (by decide +kernel)) (s 66 (k2 6 9 31 0x1cb6c20c14be02758c0c7459599102df3e2d72b7d8b47dd0a86f34482af81de9354a1ad10f73408093d623459b972356f545eb2b788145ae923cb1b541e41ec7293d28844d48ec5e0902d1a3d3584b87773078a42255620280342bb62d280e6998a05532cb688c6c853d058bde89d9ec0259783e7439af5214f9225f087c598719d2e64ba87f356a982e69e87542503489c7c82e0d109a0de23e0b186b405b679a839162f351a44fe9aa63ecdf04aa978a37eb1648ecb8fa12f2aa90d463bfd87301cad320800f98c6be8ef4b45243eae47c650ac44d6b58ed5ad6793d9d4ec25c0a5003563cc5a2a20f04baad76e3046955001ad8b21acc0101d885a9c65b099fedfab2d20a18010286f36ff16d5bdca87190bc086349b3cae136760d2580385a047a81a168cd6d53166b5e9a44c1e5f2d8ec0eef545c54081812d130e48caa520ee343ae20094a9421a19100ac88c3e1ce579d41df328c8e21091a8bc0a10744099d564f4c81cae651b6b5246414864a2948702a4d168198c322528a0ed4b1c3ff1e51089af1169062205622abaa6b06d78ad945c45770a6dbe26bab5004e898608b289c6cdf63a7945c4ea81d500cd5569374aaa11c17bc09e4d38da88c8e00661a9324406242c848d3a46576e2596e124bdc014d7adf334238330791c32fab12eeb (by decide +kernel)) (k2 6 9 20 0x117580532bd4c62a435aec8854873ec9109834c3b1c044f9c5557df924029413316e89caba91707814e725de461de26d129480a18dc6f40b4e91ba938d5a7a1a40522180d33d524f7ab22230b1dada810292180907082f3c50ad165ed2138e87e36a8751c525120883cb2e261134e8f9436beb4483257d08daa3d552543920f6505f4bcaa91f138d69ce444d179f547f5072c96fb1bd47494b20ae56adfe5cba09709247c94272b2aa280ac66d1092893d8b272a1b560adfe5640c55918d639f2120d1561ec40b87515d98e43cd8bb485f271aaaa2e60b0d20c7a1afa1105927a281f1084cbd753c998bc8201a04da86a0c2262e20c1590266893781b15e982421e464a088d565435e4e49944e415ea992f2aac847c535dadfeae4829b228859c404d863992a2726aaa284293f1082ac654cfc9d7949e9821c90a860b5425793d7aa43353a625bc18392e530e859252350ca3cfab12eeb (by decide +kernel)))) (s 146 (k2 6 9 20 0x1f934871c884bca1d51845ab40e18faf136138a2a808c590978983b11387c6629581249f1214cc8f2c47c3283e33eb121e7ea6415a5022a4f069842a8b8bc5a68439c63d0473149de4483942cb4c871697460a4120815ba29417fcc8c89fa870af5a90a4fc0a2f3bcc011a04a4d8056ab4c2978aaa44c2502aab180c61ad04a85967cc5796bd6d45190098a07934c84b55b54cc1291658f39adf3549c2eef517c1690f61582d20618fd3c9c5d1d968d76d6a86835c92a442ae240ca0c33122e8d41cc86892d3c19a5fb8b2e8a50c0a300e10dfa12aaf9697138a4a17bbc552f42896914b4bcd32c152f56038b414c48ca859713682642864a4a2f26ad63351b2448bcba2106586a48262a3d3815be644522d3ee61a8ca83d10daa603216ed515c0c89e2f24aaf81c91a2d61459917264839132da4d9081374d4960f6832c30c2b26645b244ec7827a0d011e5f2e8403bbd209e828c053a24c885a6335f9e7a863ad04bccb318e6442b2120fe33c10928a2aa0a3d39805f16e913e1815018aa889a199b4a42db5b48356db0458318a46c371a8c0ec313064e8cb6a72c8474305cdad445ae4c9547a6a061f383813928561ebc81927320960ad543cabbd908f32242018c5e642b2069bdcfca39701814444e64ceeb (by decide +kernel)) (k2 6 8 18 0x76440174ad4d0c0d200b8a4bfd64463966e9ad1edc04a4460f82186b45a12c36b1ef5bcdca65a14e16ed107a7d085bc09b2859134bcca521e443a107c6192913f0eae9de569f82586d022a5e7eb39a2cee2d0430120a1d0d1802c1c0e2b51afdee72148d3e48d69a56b1450b421a919a0eb2809e8098cd1a307ccae891139be46f2208feb54c52e864027e082094d5a4b425f158d925484a524a38f0c9559419d3ed60919af13d0678980332bea013fcb1393096490d3549f29e8c8460d602c2143d4f11725935c0cd6a705864c521bd39564ea28f4e4a30542063508ec466292422ab12eeb (by decide +kernel)))))))))))⟩

end OMA.W315R2H2R2H3R1H3R9H3R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9.H2 :=
  OMA.W315R2H2R2H3R1H3R9H3R9H2.closed_to_case OMA.W315R2H2R2H3R1H3R9H3R9H2.closed_root
