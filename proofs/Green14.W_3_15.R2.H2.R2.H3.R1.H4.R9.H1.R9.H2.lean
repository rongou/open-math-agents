import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H3.R1.H4.R9.H1.R9.H2` -/

namespace OMA.W315R2H2R2H3R1H4R9H1R9H2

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



def initR1 : Nat := 0x1040800000000000000000000000000
def initB1 : Nat := 0x42c544044440000000000000000000
def initR2 : Nat := 0x3000804000000000000000000000000
def initB2 : Nat := 0x428540000000000000000000000000

def palCh1 : Nat := 0x28b416225c2c36a5ad9fa827a2ae2429392aab2098b62630a390aca7a6b0319ca038a46935a19b342d2f424f9d609340555f3e65323a57507a77828f4896457c633c5b4d3774953b7b996747437097543d845d412e8c884a80599e8961866d9a91738a948387497d7f8d8e8b53444b81924c513f
def palNc1 : Nat := 0x36302733b6b224a228a72aa35c2920ab39a598a8909b9fb09ca12fac2d31383aa035484042a4603c32343e45954f934aa626842e9d9e6996479a6550615f637a5537703b99675b77748e547b7c3d974157948c8a8f73805d4d4388898283914b8d593f496d927d867f5387448b814c51
def palCh2 : Nat := 0x252830b0a1aa31b627632220b124ad293970b7a8323aae2da97f81a6aba29a3380377358989c2e8243472f346ea75ba5756594a0384e8b619dac36a3643c423b5a7e8a409b7b5489699e8d865097a47d5c51528c6c678f3d569f5f964d453e35934888463f84839953449160414a5595574f4992
def palNc2 : Nat := 0xb4b62427b970a130ae293932afadb7b1a9a83a317fab8180332f34aca2692e35a0736537a3756ea52da7589a385b8661366482a69d9e963c9c5a458d3b7d7b546c948ba47e40939f9843475167913e895f8a9b42504e97993f4a4d8c488f3d5560834f84465c57524195568853449249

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9.H2 := by
  refine ⟨?_, ?_⟩
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h110 h78 h114 noRed noBlue
    apply hclosed.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR1.testBit i.val = true →
          i.val = 107 ∨ i.val = 114 ∨ i.val = 120 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
      · exact h107
      · exact h114
      · exact h120
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB1.testBit i.val = true →
          i.val = 78 ∨ i.val = 82 ∨ i.val = 86 ∨ i.val = 90 ∨ i.val = 98 ∨ i.val = 102 ∨
          i.val = 104 ∨ i.val = 106 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h78
      · exact h82
      · exact h86
      · exact h90
      · exact h98
      · exact h102
      · exact h104
      · exact h106
      · exact h110
      · exact h111
      · exact h113
      · exact h118
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h121 noRed noBlue
    apply hclosed.2 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR2.testBit i.val = true →
          i.val = 98 ∨ i.val = 107 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h98
      · exact h107
      · exact h120
      · exact h121
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB2.testBit i.val = true →
          i.val = 102 ∨ i.val = 104 ∨ i.val = 106 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h106
      · exact h111
      · exact h113
      · exact h118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) :=
  ⟨(s 88 (s 70 (s 122 (s 103 (k1 6 8 22 0x1cb10788472d1a1dc490561c96462a4877124158366e4b4035c8e4b360773c4839943703699c0b45be2261289550f0145b4e34622554c884301534e2021e413b2f969bccc9167cb9f472c8688710804a311fae12d62ad590868cb06ce86e9b2622259d861225c60d48024a25814d921387108db81b68efcd240006168d990f2b05c679187a1e68a4fde17fa4e989420119514f4e58033cc168c24d18b6908c90bd6a4938c4118df6088708a4918a1c2807b3100685896e9f218b1a0e8c219a05eb5540e30b003a502deaeb (by decide +kernel)) (k1 6 9 23 0x373d51493d00933377e3049046cc00148b3b95aad0d107d30ea00e4e73670dd79ba1fe9246c0204c149e74a4e980956107c00847691a064d9a535245a568689c6a38c06e91ef645c118253e7d9312c010cd7003e2c1c3a1a5cd2596154dbddc4afda4cdabcb4da48211830b680dc66c92fe6e2e92e9042301c40c31d0d96a8a7b81e213e869d084cdbacf2ef44188c1379ac9a47231b6da9cd4f2a632984200e238e4b2ac55e9e2050e0b427e2a1a05c0288909a1a24e905a6c60b5a11b8c4b864225e97ce2f292c065685aad8154cac5d195cc81bcd09668f3654e451cb0aafa242c094642cdf574c4e9aa2affa00c4966c5e260a398c4570a2403386e98854e00725fa54ee4e3d97475de5e8e45c4e10ca5da5c62453d314d1f8e18059b29469b57857dd201b30819f0f33c473a51b01914c15628b945024641f2b3606d185525082e68e137c963704310b803f19aa73dbe0aa1b14605d2b50fbc72487f1e48864dc0679bb573661271c590c593954fe2b7a01f76c73e9c6281e59b0514a1544378b9858cd4e3d1c7d30f228aacab828ca8806cbe251139bb803f002e211829122826f93faabc17a471c00c0aeb41873 (by decide +kernel))) (s 116 (s 97 (k1 6 8 20 0x48d4e550f3c43ce984abc6670c06b82480b4dbe23bcf3489c356e7438b068ec68376502c79d24b91c01916741b5c93814295e5063dc819cad0e24e0f347b4f93ad33b4a09501b815b5743a01e17a5c960446b40e8a80649c208827b3cb8a2b335b803072c1992f9333c8152b04d48208d20ad1e50f0d5a940a806ec3adae93046a3c823a77d8e9d23c826055b55b868dcee78bb5650543f1b8df38982f430f000b8d34696462e2808817d391578106aa2a55c119934705b529db9120590171780eba2d1769ca48176e6402f2e2ca92c1d9afddc71f0c564879e24f9e563d92f83b732603c007902ceb07bba7319b9c2709c806cdc9063443 (by decide +kernel)) (k1 6 9 22 0x1544868348318038f2b5346886b400eb738ac8d22710970c78c246881abca77b9ddca24f10353192586d5ee599000ed2146cc4b8ec1c60cc56ca9d38283e092511204110c526c0a12614369644cf2b45c637209a9dc1a1d18090abd0c8c7924804178d1a1d10624c1c7f586d6082c846b4d43e32bb5cedf9b44e7a8f3ca2918bc9a0822e81b3d5b2760128c9365b5e45af2e28200e3c1ab59441e8e80202582c67800746366763352e3b0e976c91b1c9fc8a09350ab669c4a108242582e2420902bfaed629a7caba51082e2aee66965c5a051d28d17343b342307cb9d2a05109288a3772cd0480e8b821c807cb60849445049f0f3284be50f39d410240eb5d533284ba552b75f16a0acb11a24068772f85c40ec823a0198c36c00004742440a3b186d3a4bd396503288c2268f285aa37af4b (by decide +kernel))) (s 128 (k1 6 9 26 0x7c8d1110823039d4ab7106122d5eb8868458c91aa3947384539de8170b4e4a5991b309a243639deb88d2a5e5722c655543c7086523f285227872c63d2f80248c8eaabcb2bc4f9fdfcb8012053df3400a29e474f5f8e5a35c04988d0b74c73ef5e209e010f3b315fc7488d0b6daeafc315d9a8dcda5d359b84f286ddea698544a0885b5f8f4804603ecf1f1c76371b2b53c81a10834c3862474b0aa49068b820c6224c07e3e22e549c8455ec104936d1385f635c8c6b48592893286dc944617cd1839026485cadc630190d16a84481ab3411a4288849e700cea32b6db7c808a8c7944445a8ad12bc106c4103c77371989da2556ebe16a28d9d0ec7a5cad578a26d188c189d234e4bdd882ba5247580f56f9ac360f3053a11258f49e5f38669023296116d29f8b743b726017162a3c53c578b5e6238cb97527bb138f06dc0e8c2e3a446830e6c922c2b78e5cd6f24e2c4b160181a8a1d7b9224f0411664c8aad79e6de608624274b5188422cc5abdcefb48d6e4441b33 (by decide +kernel)) (s 134 (k1 6 9 24 0x566092184293279c0de1d47e637367cb54b33a5f005de29115843ed419a4dca960338744c468a90109750f0d5e839a5d2568848220094bf366655f9b1c3c9b84c92f635b8b4f4c30512cbde4f31c9d0929213d2abf399a581333aa36955650acb35925afcf0ce9ea4885cdc0bab1cf93d091d3b3a2623b5e1e2795d95499b47cdf86cd79b10d5a95f82988eca2263d1d40d3aa1a1dc680b521e75579607584a0b807ed2d417a4a8ebf92c927a5aca0578b1603c4c14edf5aaa043520e64b40993d5a1623f5f211210ff5266a1eaaa5995e222a9a887bb21067b5d5204b94e80e1052420843d40e6ab0ce900bea39551460f592db4f5f6543cae1c11543356abf55285e08526180f4b2cd8e4732c1cb577a8ae780374984270224812e26a73696ac5e61ab20c9b785da30c2c616eaeca89686a2bb24aed51482159f1659913380d1127981d66a10998018449025f33f5b0a5c41912067f9b0f588e192000ae4a2501ce78237af3a18de5e79637a9129be0708825c5e47831ead3183f49d2a8f52319e0c114f751ccb2d998cd46797c01df83d2d7d57eb3c931567adf5f6a6797c01debf59f8c1252faa9a632227279e26aa6a15683 (by decide +kernel)) (k1 6 9 28 0x24cd0911755a25f5c0206124558d7e6690216b096891969793ab9b91643e54d373e874cd9d650b9ba0eeec5b28d21fc4c3caab4bf285224b74e0905c7a1a13d4157165729fa6df8a44a3c0920ea91b33426ab80a8c59d094aa85746974a5462cff5c0481bcd2149675437c824bcfe6f3c9e92580cae69d705c04681737f834c71e9adce98c1e79e645555b9199fe49982f09024a0aa73f5e490fb57af7325208133e2e135b8d8e79ee3048e22a42aacd9959a66944cc05b24cac8c6cad4156812a2643b00368bde6223a51e3e94bea0608df0a268abf2a5a0aa89f17d94205d2c49eb3608c06b9e410360950dca0dfe3800113f11ed00c5d37484cbe31657c457bfe7993a1f26f6a31627ab364960c160e2e1de76c9e4e662d3e7c209c93c04e2d3e66cc4b42d4666886b141380c1fce938004d68a13082c2f2d0a3070e9203ca43704b0660b1c75ac48b35c2d421f065b14a4b525c3486cc4a2885e6429f3643afe38d4691884978e4452025359b007a58936250dd81c (by decide +kernel)))))) (s 54 (s 116 (k1 6 9 22 0x55c0915616839b94245c74890698496021a7ca0a38cd4ab75cad2f87f984b89992181261fe382d2f38db72b019ae8d3f889468cb884790900b86e9022a219d7b9aa2d6131592a95001024a3c90ef8a21a344e61705b594c912f4b223ce730ff3e509593b304f4ce7900f5f025f4e75c3398249e80444239db43227c9c2727276707e57190050012ef1e9c0e908bcc1257411ce579a4f2aa05029cbc272864565b8d96e10d685a29cdfcd96d348154c224e210400406361e0e866d921635d0266ca935d99c00c087c0d3e4c3890467089a4c0140b39bb4f0418028d2cb87802e29a334a22d6618c004a11429c20cce18607cd68c9a1b42a3d2688c1a185181981464b0c8b689b00828c387a3448911220ab6848c3410f8226c8481451bd2142f2b440a0981d7636ca055ca266335a8542144ec7009961f89323187c732620c07e5637c8c898edc438d2a10d271848361bae121f48ca4a0bacf9ee73ada245a3ba4a82738770ab8e1165435924ace10dc016ea14d93a098e34f9a20f9600e2c2d09398b64f442ca12ec3ec3841de5c053c1a284ca05841420afb2a2ec20dc0bb586eb4af366d616144a21e2d3087831c3040061568411c91ce09c675873 (by decide +kernel)) (s 92 (s 91 (k1 6 7 18 0x1160981083d9e42297115470f0e0a96c6391107d22d2978d956f2e650396931438043055a090e93c928105232c88f3c90960374d956e739031e54c60134d26504ec70c45a2ae4330c5a4a1c03e6ed94f2a130023c625a25888e518824dd82181091933 (by decide +kernel)) (k1 6 9 21 0x4ad226d7d570c280a0281e09100f2af5c32da9a050514b3144a039b6de2fbf4183226ee3bce10d087d2949387a285a03fabb1f95eee106824e1268d8a43420a12996b8c0b0ee09a25042c3ad5603d2944979093c7c335a24a3cc51ebb052c0f127d619e0152cf2249896630321d590db1e4b4d3728079852b1e4147c4a81e3d1f2984a8a0e61685a2a969f0a995c5a0a4a04902ae6c2c8519596e361a242211e95b474fd7852c82d3e609c5f589d255691b432dc7434593e10d1564183675c9c95e71ad4564cc47cb24da4870079374a42942239f862a2430e086b7762714b00899c17d67b5a698d3f0fa52e5695209b5ebb5e0abad0eed1cb1c7004fc485897194a29103cf85ac4b12bc622d03bfed1060cab8c471c075afc544e32687e14182102c6236bf18ddb542ae61c50fc097ac0d4bd1dabd104e488c45c3205188af8a6fb5b530655fb4614a5ad5a9d2a8b4095a13953b2aaeb1286e32674b4af114f02938f432304149c15146b8752a58824a50f55c109e09250c794cb2a46248481447cb2c0a8af8ba4b028af1537190e5fae5fa924b0c8a9a5081812d47ab6487802ec28310311c2f127925ecda4e0660654521a6666b2009a0a4a30e7d58e48f67c050c5d7985a9dab50a802f81081a15a970adcfae24e0728beaea8f6ca9f51871e1603 (by decide +kernel))) (s 80 (k1 6 9 22 0x127e86b8212534bc912d443d2855b0f4f1ea8949425fe28912e892b0beb904b83894692ea3e8ec60de557965e50a154128f2448412f478ad54e204bf8a69e4beb02ad77aa5f340944cdf2f92bfd0fab259045d565859e44a6b4ebc4079b2c2ceb42c476bf522c42de185349b98ad9c4b83924324480b05831d5e13e715ae5923173d85213e31969f79ab231c8d18a9f0eb853a41501a623125d5e36585a16ab42080b2bc91e6ca82910d39d2f314e596162319ac410e0af4b187a5a0d4a12960139e0a430c226603072862c508a1d496cd0a926060a996e8618bd7ce6ccaa6a4b4943c1a54204b94b9106b73290535a8d11f11891933b9b37b13493b6f8755bba3984512c6b069013fc88f2f308e847c9c0e76231852342f2b (by decide +kernel)) (s 74 (k1 6 8 19 0x1f9d221592236156e433700d42bd06b830c04b907cc2c8d5e65261654099b8df3a9189e590d9cd37342c65847af8e4dc2ae391345aad099c806c60bc3132c9be14b3462e08af1bcfa962f068c4052ec15217c9d2c465b609c4d182ae205116839717c67cb340c3ab5fa0acc530e46d50d67b9921130911ce082144765e2f2fe52835c539482a64a35146045940fab6662963f111248240368620c11cb6d8e444d6e4892d22a7678b4c493d4c1b36035446dbb415a49add234258a4886316ca050cb9236dba736292d0464cf468fed0654790bc31f5c6a02cd7a152d20874239242f2b (by decide +kernel)) (s 68 (k1 6 9 25 0x6e41b9052d225c340c8be380a3a85157a6550c051284cf0a14981cd231d58cdb2fc6336169825c8582951585f50772ae381a1033cd34b74e083916f94837019808b430d170612d171c98133248528f0e44c36e35f370f265beb120b9d444adf8f67251293c9306b67ddc6cd76a373f1cd4a997d25111ca79953354a303fac0d28e1bb5c4916fb9944a1abe92f13861c962ca2bb216df09c216435f444324f38187301e2f820bc43c18444c95d6fddf6a471089ba4800966d7095be0d2702a2f3c8d0d3c735a4a083803c39894664091b16b40333a06548b4a3a05c047b0b42ff2dce290946cea26654f9284d9066168bc4c1d5866c9b644b8188f932a43501dee691187b41951230cf9e35c4c6110024e8c21a101cf975bb0e4184add6c8b0b5ed6d316994bbd32898908d2ee15c4cc5e7e148838d4fab6103350e28221154f268853107d5258004302281d96e199fe610e6d4c63b072c36c270c2f2c9b0d1aab0350199043b0ebe4a1080eec3e9b222f33b0c785930ab (by decide +kernel)) (k1 6 8 24 0xafb800ec790144a090de81b644492fb544ec6d5636f94dcdd8cce58a31e401112171751d565984449b9494f2d2b1c4444209bd5f0cea899b046e485fa92261960039cd8a528277343134b2bd214d22062115634c073a496603203cedd2caff2c5ec8c3926ccdce0921de734c0308acf5292764c48fb9cf30da3ffc0a5f52be4b4767d1d6232cd84d2057d261de947652d11c06d91a43ae58ee278daa22e1f780e089439e1903986d2bc34444c8c8d1686a59cc5e6c3c00374910b9f434b46e74b586c90eb2a3171a37199b8d71aa455cf9c563861b499f475d654a438b03942f0cc3ad7988d2b (by decide +kernel))))))) (s 74 (s 134 (k1 6 9 20 0x274b9c2d085b0b5f060e82b98840a82074bc2af0cc118d7b509daf104caa72abe1d5168e182ddc86cc5cd7249c9927ad02372217a58f74433218599b0da767ad660861a346763593a3e98866e6a05a91b1d875d8c18e0f246b9856e724ec406cda067de8a5c022d4820ec41b56385aa92c19d30e16a0deab81091e04719f5de0f28251448ccb8306ae6195783cf3cc1130d2a11555fd276f138415308aca28cbead5e7f4a023667d5a67cf9c761b14b735b876b3711b0d221c518b1bc1b8cdd69040552ba3d6c2c75c0da935e8c8ebd95c92767572359aa5e20f827b079ca34ccd2b231b504d1bd09f8a4217958adba54e30ecf3e442f084cf24096e46e684c2d6e9c2294fb21af3ea93ca656e61b484624656d98aadc1575933 (by decide +kernel)) (s 142 (k1 6 9 27 0xf9c1b40cc2b4c84d9d2e56ce94afc8cfa7a6d38aac29242c2e63488010c98ed850a42db3559a48410524963498012a9b9f8e13e108069128daaa0650cab3ac5a14604cc96f04db473080aa403329ab4323d610f34152175475fb50013a4c9416884e864e83263da690921a17a588cb264b42cd04d2e2c10af5c93e5cfa4ba2d57188b8f48a1405d1d7088f537c8c999d7ab1105ab05ca678c2d289a20cae937ad2a9a45ca1ea8139242f2bc7e8554e7282270b88cd2b0a22aa9e0e6917236d7394525028193cf1037c7555391a6443932d13882753d1845a75d5e2a9f00628723a7434cf33786089242a4110aafa0fc5cf96f1c08fe804d99e66d68930be840528aa71d116dd2f8ef5bb47b208216cc02a56a9d198f0d6abb192d022d36b81969e75b4d652e516d31616858ad3671615a4d904da10e9273a16f595a6de063005111d7861944ceeb (by decide +kernel)) (s 150 (k1 6 9 22 0x5dab49260f910cce260344b3ba5011c901971a9260ece4625dbea408e425c3cbbe60e64840c0403359ee505a8d02914d343ec08d8484c8d4978eb2ccb3bede183243ad85aafc4088aa550a861b6ef9af2cb3206c92e11bac8e69993d1aed5aa2d1b44421841012e699013cf2a5a087670d32243da0827d3feb860a466932d13455832dbac5a0104e80c90baac56ef529a1ec74e6307a105b5e835ac13f12d0e8048585239593213eb264e4e7f18d18b521d02a66675b2d9f018860a4954a24f0aaeace346425cb3494c0342386c0ea49984399af515849bc08e3c48f963854a0ccdbdc8c4d2f06ae6982da64d68236245d135239242f2b0669a834ec90641b7cf7a486e75427a1396ed9249253cef4744244e50f064e4c6247a12e68134a17c5096e1d2071e266b4a19311b085cf24d5760d662e3a749ae4836c5572466999ba1d9c2bf38e4a1684d78cde6355a741ae7825e564b44ff496470c250e9820e61a9d316d75933 (by decide +kernel)) (k1 6 8 22 0xe91a90dde0875d4534b9a554342580d12501437b7742729e75656037880c82725f83589250136999ca568ecb4c6c423a2655066af5a211b32ba1ca588288440085350be9199ddc8ea79d424c42a1426211d1726ba1f6d0252d8521e781e8eb56cfc099d59583266d06a010e81760128f54c5b524eade88329d297a425a06636dd2da13c78428f35f960a879d36746110d2f16e83a4e76d51d8c970fbe21edc718325689f14696e20719331dba5c2a99843ab6cb72bbb6679c494ea661164144d623d576013b2140c126a4f1c735337ebab91f64494503da859c0620107563d5bcc8042d03217c096e3b592202023abdc91d6f91b4232f518a8c6e4f36a2b6a491b205b676a48a1195520e84b9acd9993 (by decide +kernel))))) (s 66 (s 134 (s 105 (k1 6 7 15 0xe6ab0156d0942f5e5435749414c2bb320c8b4a43f80f0a1cc1c6569d8643474c1f4f40a02f39a676b87abb494aae174836c8bc1acab526361fa8776a053cfc129756b46b2a0083 (by decide +kernel)) (k1 6 9 22 0x16d61441a66352c62c36880e480d6d6335e05305d62206a714bbb8304a4632920048c6141ec83e5e502f82012ce67376981285673b3aa955de208b20c4e739203d32d4626630c398928d96116c18ad4a096970e10618da15920a9208f1a46c7ab1bb242674acaefae3ad2a419b1401fb46297eb0e623428f5244300518066d4b243132ed24b859070296312ce714d19cacb381e5a8fcae0d7646265b20a03810abc9c45cd2cd7e8e98c7e033da665a4c3918e4b9406ec4614a580451831e7122dd029400d1547d61ce4616c9c3fd1a4c8bdca8ece36d94b243317bf168d26af751b50298c658a7d350a9061b78bea8b812c854d443bf281900c3bc3856b9484a2874e66316865a176f1e29018522e2841ac4a9d2c6180de829cac7c619792d029c41cc72a042d387d7a5d574992b25307202ab620835139b318b4203c0ef2b6b96312c0bce7687710c3a960c4803ad0505426c1312cd03d561ccf6c8924a05331e3556a1d199aa98b270de60e18c1d674001a06083025a0d93f4a4452407a66a88825a91b5b4a18cd305cb0a34294978c29b9608bd18030c82b49ad01643012d2115ee814f66975104b5b40c12f39f561b78ef41377831a86d2d12869c8bdf193c22d1401985cacd8ef837a55e69dbd4809242a594b046343c929e005ee1ccd3c40762330368e69e1f7ae08de8f5630cb06231153c1210f402472348984e0a4200fe4f440798243e7ca4096c0299cf2b (by decide +kernel))) (s 142 (k1 6 9 25 0x3b3694e78d2e76ed5d36964cca670b761d538a26998067a5d90a7f9dafae1a467d2e1872497d2726b3a7438c971e943280be0f6617b40f8555e0e01cc1814ccbd55f3c1ad00c84877612366683b4c822e069ba38ec06628b59815ae18512c92b4a82a6b52bb43d8c61fd423688c9a8b03491b34da2e585054c0715d2d0eff45c0a7185ebe521c1335007ae4a84313a3305c501585eae301b0bce10570c1b1f8d95e981e806b032f2111560b8a16b0a02a87a0a5ee14c1231e6570b7002f90c2d7d3285c91f5ec7ac1440a75496c116880e24fa9ac17008db2756a169ec7005a2dc1945c3db14fa6b4b1c359a3c82627850fc0a9e01f07d05216bae937a052d511708016eac4fa8a58a2e1993a1e73c72b910b974add3410c368a289a7c15670030698a0987d6cc465974039c68a8d8449624d0a39c6bc69cba170569b339f417e128f870e001a71e5a681803b0c2cb88b70ae9b4e2981414a13ca2c399a406916ab769dce5c0a628a23086852a8c2371e28ec64b7994425c51558ad3185d022f668831848261c08928141bc99dd70ad2c824660203199d0722005562b69f1cb85ad2d0f43c02c169f6678419f159b169b2ae29068da4420aa307e537003cc1a373b1232b374fa00635175813 (by decide +kernel)) (s 150 (k1 6 9 23 0x15b226ab90992159957810d4f0e9c2d43a481a41fe786318695982a9275597588e73e452c6d8e68a89360c619d29273d1557fabec80c638267a4881835cceace98930440073e25557bd012d3e96384093efaa2320ad5c790d70d86974b4c8030faa3c7949a60110caf1a051a06230c6c5ab143445873078bb82449a430662008e0c31912318ac6393ae3789286d133bae53140cfa62357bcd949374580e3100aac72e746690318a85ae931230c7758e5c484a6608e3323c4cd701cee9064b5c4a9a70f19424c099e7cf210e79c00c02b20d24a4583e6494e05661c5323690cadd7c96b45a1e335dd6a4c58913583298b21a0c025a706483f383ae42b12800e0be84bd4e05a1bec9b434d4b8d4b2a6ad3b4f1f402d26404009b97018e3d025d0e1e73 (by decide +kernel)) (k1 6 9 23 0x76c2787968038eccaedb8c0255297240b8a8d81158e06c8c920329956888b9641223d829957890184c6250e79ea04a13c901cae6e39222a32a99bc92052abcf798fbd7ecca322b91665eaabca5ae16315321ca092752c57ef838cb6d092ca038141101232ad410914b7a4511a7890e78b46971d8f4b3668b76b4be82ab80c9104f4ca0e5066554d7a96638ca49a5cd28a5ae7844392e0e676f3ce609136b907309006a19995e349aa3c2326b282b124a1afb26dc942991332796790cb4dba8018309897fa6c029edd2f083920d9a3ec21c8c1cdc1e939824751b046eb418cc200a6cfc4874e1f808073ea418139ab5aa7170a385114f2b8e90a090500d12e226780a48a1ed789064d58a3d176a4dc79155c220a32dae01fc819b40a7d511158d2bce693692042007d2575c0648144c0a6d36dc2515fa495c03c076bd9201ff5acdc1a21ce1e7381b5579881edafc344a2d1036683854a5aae08bcc87ba9e40d20877e5d656a7eb2829ad1b3ec8524aebe94e444339d8ed6450c0bc92e1bc87384384d399ac445337c9b5e3c2ea81780531c81d283caacad9639f4f4c19dd9690e0445c1083266e3a5d4a95e69e50f5384403988d4a3ca979404d5463d2716a799404bcd63367a5c65461c0a48d91c008d538380ab8db48e172484cd96f9472b81ced64995e779aca9993 (by decide +kernel))))) (s 134 (k1 6 9 21 0x39b5c40a0e8b4c21a94d30084069f984ecd96c518ebd0bda25aa018bde527c6a6140da859ccc50c11e284a2d21613ad32e648afc0acd8a129d5a2d96d2d391688719ae44e61168eb61a5ba6c639da0a1db24e28232e141db911348ba887326aeb4ce164cb9b3eae14c304a2d390998e58357be3b0088782aae2bb2464fb8ac1557d59b589a9b8d8a3b339d0c06f9fa73001703bc250b3ae4f13d556968a9444e632489475ec0d48baff2428ae49d66abb2166ff2010b47924b999cd16bd78b20120c46eb64843af84f81ad2e2be80e040c454a48e8d41a02597ce21720b32368e869c9f5e4a44cc4b71a80e909c8ec557cc52100e3f0ba20210620e76be51494a6015130508f8d1813648d4d074c04557a59cd21b4b5a5f95a5a3b008602965a3553ad0ac7759cd0da20d7470ed3b3eb466656965d2ceb844a0f0a18e502011d1a9b475a166ad4f3905a0381109e88818ecc2e1f23a2020c34f7611052ab2615639021d248e868a849dbe93d0e58111e8829487a080da204bcee5509ba7a17044169603b5a59fbada32de6110e27a62f48f3c64730690901ce2f2791d72485f6d0a2ccc109e84cf2b (by decide +kernel)) (s 142 (k1 6 9 25 0x8da0b5c50440c0550440c1ed88cf6c96909dc86414aca8d2390cb68299580153e58dad236f735086fe3de6b3a74335b0a24071e80e1424e121e144db55f8c73a4b4c0433341e3a56906502afaa883df16275510064a1dd285555f2689a40ee61e98267aa2b4b4a0e401d731e8b3e94d662a0cc988e96409d2955958e7abc9e87854e02859fc6251b26b85e488e60f854e2d368c41b330264bc4ea62c0d038a388065b7c74910432b4da0746312c071426d10940af1e5153ecc503864a1e73d5360d1501293a7e7009c9aa0afeb5a466542501d6222a905831cf9cd5dbfe8f85ca2f185cd10b64fe582d3336b4614ce1d39d882919d9660f0028ec7c98eec9c60f6155bc224d239544e68dc9b6d4edad21e47108ebca0601362460d611b0398e70fb104946626d4a650a8455645932eb (by decide +kernel)) (s 158 (k1 6 9 27 0x1599a4212014a4e8d9c90106100a918d0a8310868f31584fc7232ec169f40c9f73aeecc7b4a476e1685f8fa692d76051180ceab8df472d601307ab39cd12d4206117572649c452b9359d3a18f3aa3c8d7fa2e5539051270a4898f4241a6d0b89ce522ce1330bc62520f9f51126806a1f6129a44c43a865913444a0987ccdb8f7540110eec41a59b184c1eca1c01259c487f1cd07309bc5059ccc9f260b28c4ea02f34c9ce75509606c1239fd546f16969cc716384cd34bea3a74301f6d23d6b4a523cd08cf1cd00d95b9cd01d25097558b487257907b717cd9ae44467d453a985d52472e625166c8b584c064d52903ac27bc0906a34780c765ae13d789fa3b3ebce75464c4749b520a4f475a50438d366c0b6b91de14d0c2a9d894aceb3e8ec11813c48875eb8c43424c36d1c68405ef9038f04b62ce7958ad0a3afc4044a396ae16701835491a314167069c9809009e3367d7943b5c98a86d7ae12b7531ca878ce03309c685a31f2240087a84a3b028057c73893021b2469e7061b309185c153ae143a65da7190d883988d72add6404d536888b4e5094095643a0acb87c21e2830028d8ac62362beb2848eb850e9284ceeb84913ed20a7895d490d65493a869a0060ab93e0310ec1c92422db6c9390c8e4c328449147a911a30e63b6848e56a5f406923aac6a341865cd333 (by decide +kernel)) (k1 6 9 22 0x75afc12a0e473769009113933308984325820ee4c72220a3314bd625f0831c99360ab748555129d861996721d248b261248f544e073badeb06df209e8061789272d014066570d4e29e142e5d34dd3e4b282825b25d3a5c96518e890b19a9c4610e920041d1cdcaec722168f603dd650f78e6b3780c926632a0c29597ca0e201dd1d74b6fb4922983cf0148a02c398139a84f6a03a471dbb2f14128d194e374096034252cf69813c8a89461413d72339de581d7d1d534b4c4e3b264b0bde4a89e7702aa4428ea75f59e3cdb559b6a988c9af73a6565b44e25a570acccabb6d57263bcb043b7ce03140e0e6c105ae448c4ae20f30a4e4998992849c243399d20aa1edaf3bcb8ca0eecb5c4708a480e8118ccaad1b243cbcfa3169d998f06b3098ea55a48392619d3bacf6915df71a08b312dde4d2890914f9e7369b35f51278b930c2d1d977cd751d3a1ccda24ada8a1d2d398c283d03236909243c4894a4b90e6834807b902914119540c12c96e950f25a3bf430aa7625049959ae9312301941f82488311863bad1680101e423018b94541873d0ccd26b9571ea1798f4cc7059b49bd4837608c09913 (by decide +kernel))))))))) (s 92 (s 112 (s 93 (k1 6 9 23 0xa6cab14115b89286392a05006d918ac5115089c457392e0e652826af57055c0b75e1c905346c5eb441bcde61d18b566bb589178f3153c8196148270b64849c2b56aab7a1e11f1060c06f4b4bcd1ac08b291e816857b346a9822c1b832a014aac15f2c5013861480754a409a8c72286149402845dc6a449801463e9b4b4c1c2908665a290921a29125a9251432412c7181f06acdf3fcd998ad56e07524e6042ab3c1bd0b3448b193940ebc2cd14fa416935060f40f149250056d720112f6a960d65725b8b0c87817fb11c22bd41c72853812de0e1e875d62f1f805ce48e9ca02fa2a0050f3cb43332a60a651416116820e68164c1d60b01c15cf990106accf8434f6c9072c116614b0ba45043149fa925ae0050c3e7929049af2a69f105d3cab72d19296e31ccd7501365a9051a6c813292e68a41c2a63c21a304527d681e18b103fe623 (by decide +kernel)) (s 123 (k1 6 9 25 0xaa904a2a46655bf50f8c246aed71892938ab582e7c6004824603fcc86e05ec11ba0f1803138241552714e3f27a05323e412b100ad5080074c61c2c62321aa5ed73d49d6989089358091eb86caea34ccd8bf23cec78c8226286cb12858bf9a1196908ab1215980d29aad8658adad5b9b2c28a003edc2f67ab390c4c1c33334886e4def5e40520b8b44962b2056fc510b60b805354c5ae165d0f1c6cb32203e64b54011f179ead9254e627e0d577ce6f5368b894f22a67c12f07eb20f964a4626163ba9748221d5584126005b05841208df6c56101f049c1e750e953b6ad9347c901480c856442d0ad02b73e60c48037aa1a9b68ec5990e8ea34c483b2e88514a45b09b5f4eb6d9e83f1ea9f26a2ba825b73fae95b807bd2c1d2081921c45cc1a53f8cdcd5e8adcf835eb85148349ad414add010c16a8f12d43988814a4621a40adcf98339b05e5b9115e3261a26a731ce23201640e6e0e78dcc066b6178ddcd2830743609d49a003e71613428a9901a11873 (by decide +kernel)) (k1 6 9 23 0x1adc279707522fef6514a5ac42337162b36b312495e684c7ca9209097b54b96817340c92b0a4e1987cbd6230cb7314950c841087c9c50e1bad8f27a2935492b366e4c86011cb9c0299582df2022aed455a806b26406a14a7282b1462ce134ab129a40252233a85c41b56430402903b4821599253a984a6290119f548654cbe29557950c26900859be601d1591c267e9e210ca98978335a07864901283a1f1922df81ad425801c93d184a60b55804b47a427d7e90a15ef0a4829a61bb5c937309a19d2717866373f53db052404a36a2a781661cc5419fc01aa1496248062c34a17861f3f8240195b282d460d117842dec3aab74258807c7a01984a66b456a330938340a502cce94a63c583a00c7925947c6e073d1fa8b755a35548431a0414d56c223716999917335796dd682a6b92d127d0f0ca89ab1a946e0c404dafc82eb5c15bb9df69851d0cf6b30c6e8ba0d006941e3715bc0ea666695c31896fb60eaa7422ed39585b8123e78362e44edb230749e1f1b86780d23ca55380946118c1d27c9892447a97a48f4e081a00f5546041cd69d46929c3ca459e291688f267f48b02c96816fd2322b3a653d0d4f2c6ea44110413468b58a80c3e17b148c9aa54e5a7a292099534a337b1b35af6efa3808cae010d1625b0e93c20bc662532bea46c3 (by decide +kernel)))) (s 124 (s 91 (k1 6 6 12 0x1890a493716885e2ab8ec9562cf6a51997c927a29032424086e6c32db43509bd71052bb193 (by decide +kernel)) (s 76 (k1 6 8 15 0x10bf560f6a0fa80831e893632675088ebb4466832b0fca38d28219538c9149231818ddaae691c452801ee88c52d528b599a148f4d58305af5146c4643107635ac11609024c10b0b534a1ae701665213700b5a0a9865ab25a6520593422921e4e74684c26e263ea352d152c10d5e19433a8458904d5a3064a3f5049010c59fcd0bc4f8a116d32e894f222d388424134f9e427c558b2facd6f70881dc4bca2b1b1a7156c113eb6ae8b (by decide +kernel)) (k1 6 9 24 0x1f289aa8a0b70a4542d01985ae1384da0aae351900a1f4a1acc325a21342d1853549421213568e82ab3a091b244c305acdcd6e801851e96f05b5cc2190d19056e116b3628e1224061f05bd708b20534d69928b6b1e27088f440c9ab39a84324e48d8230c6034a4c11124315568c5052a71715bd5191aba1d29114888f9206919e0ec6ab612d434a60d18c18f0540277222121866415a2c16af06905b420e10b753014b7c07e0ecc14c052230c38634d0a06166964176e7f0c8080f74a2cc8854341234976974de600a7e772080aaf6a51c52983c85b2b056c02aaca6c53b904ec02222b3cba2c59873953084aa049890aaadcc9ab05e45563452a1a10072bac3521b4aa685222380a0d17864f231218aab82e846660b5688fe5c28f9025c6ddbe28840a5491635b9426914889c189f5c62c588d8ac02aad579173b6bb0d158431a5ac59a5385a4c16e4430e0d68f642182660d19235f87c461a7f914da37712ed448adda8b300c39990e110488a85a6bb3d00c0d58b3a2c16d761a0d137906c303dc4ff2aa449661e00d0b152630feb (by decide +kernel)))) (s 130 (s 91 (k1 6 7 19 0x3970822985c26ea383d330f68a60bbd007e746166990099f052c02c0a04a3303298d32714f425b8d1619780a2c057c0461c122560f9073e98c49b5c0084d16d960969537662482ec5964290040510c53e7ca600da237855c864c82ec3 (by decide +kernel)) (k1 6 9 23 0x32a28933118aa13996bb8e14820076188ac49334a60c19ae653cae5b0f824446112fcadcb48ca609c99a5688aa0e0cc11a5186ca4c2182dd20130f27c2a08dc210f04cdc24d327000430b802342f57d6a75d308c5b4e175aad523050141412253c73c6610d310278c14b5584f02a8929a3334828c622184e0ccd582c70c2b80d70d6c37d15c60b580d26d174c9a68b61865d8493ede08cd08218acc46c0c47630cd3308a1183c1611052d705addd6b9b1064b7d6b82c466e3528a24b6609a4500c2f7e2930be514bf3b5f06329a45ccda9c8c52635d525f3cb8809e925c102d3e8136b988c99bed62b60b751a570952a7297859a0356e044be308e2995382948b863268d63e202e796e64bb2025208c9990d62454ee03c2292b82a23c2d0b85a3d90849f46c93209b0e33e29294e1e7b02c8a614fb50a789de9974b6400a50ec60a4e185d17f5b4dc28045e982607a638d0242ba389610f2aa58baafedd30ff561198d213e1d1988c45a4c826947678e32a361a9058081d43022353a29233261aa53c6637c28de257eaa110691405a86551143cbcef82262c0ad818de1ab34afd4b807b4c8c515c6a0d0a8ecd033536a93681403d3129811804c2eb504903817978ae0b3567f3549ecae70467d3f15b9f0103b8d40c3826dcd8b860cd9af000fc23214e305310846ab6c9999edf216745873 (by decide +kernel))) (s 76 (k1 6 9 21 0x5b62943c452912f1e3553329b2acc1f11b143657b9110db6fd3730534b33411e2854e4110166415d1bb9a54845a059e207dd3094c6610d56a8c2ba8a22057c3548dcd00c2e60fc5172b1485e55967b486fd110a990dc187a128093e5d8459e84cc89414d4a5561e6850bc91bc66197cae668d08b8734aee6f315ba3e4ac0a12323d3f9a91083348f79097326040f48252597690658032a223cda2610e0b029039a17440b7479028b8ecfe2d6e399a44c0434271abe959e44c404b78331468f2cafa263515385b4c960b74633139c2061c52e2e9940726596b59668f14655d9ebd2ed08b2f05985e04e3569188b559cd35884e1f645ba124b584380962903fa817ac706c6044ca99b950416fa37a149908b34a032f5c452e6d30aa94c405492573c987f32667cda92b449909fc1288b9b27325645e4107bba7a1916f24a361537caf04fc202315cd26c9592324df409ffccf9a24cae9e44c02e0158b336ff09cba38c132a3b30876594d86209e0280be60c2e0739318268535986006d5a16a5de593a342860a4d8547a050be2a2504bfde88fc224d0c89584dde706097a332b3e659ae5530940b9c48169cef48c0af540435120726421d433d7088b4fc7da548a0af83e438fc2210d1e525634c16a73a9a4da8a2218baec33f920894ce06c5780af835763 (by decide +kernel)) (k1 6 9 25 0x329530f32ba551310fc4f9c28b84b51d188ade18dc03d302824425d16752c5c920c649b9a12a9aa76a72e8f45c46289a3570f1b6783bc99490f102b7422532499145521385d7d76345ab0f5460f6db00f5c860b10b1e1f14be56a8195ce5494c23dccada84526d2eb43e828d4c109285164ca5a54dac3a5368844b42940b32001f23cd8028051fc0a0b0cfae48add6c1e129d1b9746cada15438668a08aae48164531a7a9854e337817461860d19ae5070dd0031657269a2d22fad116126692199b57885290d8dc8daa24316a35420c0ee95aaa6d139e1aa82a53854a187a2c80b32488d71892ebd4dc63af0484320a250a942f3e4154c40d424566cceabb1b8d0a1958b601f0f2aa37f901aa99632630fe866f8aa3f3410a1fcca355b183305885a960a2c8141438d82314b4c8a94199c0d9a1514a2f90138a42cf06bb58987f114fe78d32e2fe0331385a0c7863589a78e2039b6f8998362d268b1882a855f1c8cc0ea10c2fd5aba2c06a941e00e8c23d05eca651e2c52fae56b96c2e152e993ecbe7f299548e3370651694f524ad44c49a3c2668924e7b309b7381411500c2660c33ec42ddb01a98803c2262968b709a8129cfe0f3d88c6664c21b0c3996498e71640a628b5a07a6250c69089e76a5a5258d9b5b802d78805421fd482630de832a0b8b42c2644d0aaa571f8b43e1d246595a0a127eaf5b1795c13 (by decide +kernel)))))) (s 96 (s 70 (s 103 (s 97 (k1 6 7 19 0x21a3e2e5288341cc212b658ef815bf5218e71cce4a22e5d6f34733d040d7ba6af96a563158e41fe8f2f8f423ca1699d1070294cf1e291c493d0c1d607d4d952a71c392f2d5dd22d511464a405a40c56eba7034e8895aac0d59aa518630a73dc4aeeb170b4714d1e9546a38d52d44e3928e020eab82 (by decide +kernel)) (k1 6 9 26 0x6a68849410d5a420120c1b4d6a04b54d7518920111c15a15df1eb05184462817c5db402b7bea879e36852241a40f7c16d51799c7c2565340602f8a490aad1e8fc849f129a8349a8a6a41739ebe2c1c305a8dc58c16e81a413439d3259401a4147ad4d290ebe56a2912a0b8bb1712b342137bfc20d72a2173c687e754915bd92080197084d12b48183ca4aa110195175581022464749c7e593880add48aa84d12978920e0847fc0cb4da3bab10d3b2b65163424c86e52dbd010e7822da645a60ca5b2af402412e06d685aa4f384226d404262d4a56e2328cb5089c19ad527558d431f274dab3a121887ab11324acc1a9068499e55b99477e2ca512d60400592a5314ad41431a93424e541a9eb21c66d7310d1c9d4d78b6c5ba6a5095aac0f06b11c9dc802c5a0f3a50a86f4425747459a3f9c87422405a3d58eba31d2d53894054c021aa6c6a4e0bd1af463629441ec31889d534f474a198d506482fe15e1254d93938a09c51b474de8c452675d6d5a5918848e894f3569340348b663d4c37c10346fd1b4a1a8b4ff934a4c49e2a93d1d15ff472fb3f258d21a13b1e8578203409b6dd06dc63e1d3ea8045b4180d9e751012612004b9fe7738b146a8977582d1288a0d2af9e39296eb31a6141072ed4e8c4d74391ac78fe12d8c18ce44035ec8e444b2a9a83a8860aa4626b6ac168b058e8a2e4d2855388a256f7308d412c02c0573e2a8955dd4f100d34aed2c554422b56aa891441f9d92540d598e7658b405b26a1c8d6af1ab6262b13a884a279cc0935257004603 (by decide +kernel))) (s 93 (k1 6 9 22 0x5e728605957c4d166072455d0072a45ae9246407f27a8674707cb080453d356334a8b8078afa01087a818d30de2165b0cfd124f5230b92038888c8c7b91a7aa2c1a2b8d066b48412f2af86680264c90af1538caea9b211eab9128d720e4d5dd116a8c88256acc07691aed414b5e3559e4c49bd6240c3d00e2129a405b758e5dc11a52131a52c46a978d21d0b8f554c2752e1def50cd286a01503042791343424e55e886e892150d4def4f0c4fa72002abd6880234279580d5bc811217ea048d5e66a40d427d54402d9a3fcda04d32e9b5145af1445446ae9b4e964e720e42aaad59c0d9ae2427036f34d3cdca7a5271189e173127439dbac0282a27a7820ac5a7508e16281c36980aaa88bdce8c48621232d4e202a0acf1895c654bc75012b7dae8c5272e9e3a8b9a4a1f5115640dac86bd179d501eb49d411e825bab7aba8f443d154636284b937f51162af55403890c4adab35a7c2270f5444b606048435a95a2841ad5297c02114d6eac7a752d04683b1c2c0abc79d5c544e0097bc2a55138852a81c5a3d5a2603a5d1c8d5012806accf2e5d594d60654bc6d182282f4124cbc5b8ce1a459005c2ce8540341aa7cbc93d304056e47b28ca5718bc327a10ea1e65c866eb4241542d1a8e401feb81ac28094435cff269b41455991700675873 (by decide +kernel)) (s 128 (k1 6 9 21 0x11b74e78d0691840136cee117a0a2950fc229cb8b2a1007444c6b6aec9d0e8c74b6b8791595441be81890a416cd5d93af0779f12472f250a43a125419201d149e2487544018b3eccafd06988218737ae1af5caf23303d2131748446a03a1087a16910251a1e8e7b151049a88b8a11ba308a11835823ca20d1f18839bf88302900e4ba305561cc72a482608273c68091a4a50e189316294bd06a4020156603166a5e344827111366dd38a282a8ad73d5d46618adc0e0554f5a388a46acd30cde1d3d652900b629016e811ad6a92bea93b9890f822828e94eb010ba7be0a18f34eb2b61a1bf1eea4f20ee96281104827983400cc634fd601165434cba51830c3a5009c1bde1c14b128874b423400cc7034898c4a20f18d763 (by decide +kernel)) (s 123 (k1 6 9 20 0x3578fe5a209558c0147b9c534791401aba551a7cc1907bf6bc112b0d6e510086a857a3ac072ad7bf392b4e2d99f18b32f417f8f54e38fd3c4acd09402c1d0f87d58b06a02658a4464f9277e59e34b662294848db64115e1cc7403f9b7197934eb58b2ae1bad2bd4093aac4bf1e95405a4119f286ca8b536b7a04d96928715d462906962eacd692d0af22507320fa8236ac68b6cf3c8f9649c8a40344b446c503b1dd6a48b88cfbe2b7161d305edd0345e195b76a222a8083c7922248322caece48cdaf134d22f31cd2abc929a4336ae469d500659f75e2fcb63530432ea0635a9e491032cb1ae4a50ab05440d07c3fcc851b5da95b8d25133855b9538454a069c841caab1f90c1a6a91034cb505031c8479c8b8f41dd40eb01873 (by decide +kernel)) (k1 6 9 22 0x5acd3c3d024ca6fb1f535ee0c152d1f88b00aaaf1e2900d7280d5241a00c18197ad598d28d7a8167900cccef158fc12312007136af72fa655928b03535c3426334018ca0ee37d0aa564012bad12614806a8926a52d6656357424dd78e02e36df64307c2a7a462b6f3e013d1852ee86b920052636a1558e4629822751904d1aedbd2d02bacf900a839a6d2292e3810d453d39184648c0d2977488336f4db0579bc875f419290d00e63ada3588b1ad68385404485cf8340e5ad304b6422f5facaae2906d41a652d0496cde69f15854248489328c000a061d4d61ca1c0b509b24eadab4522e037c559c48d4d456508034ca12bac8682669ab86569c808158ebe494e0f4aa12112120bd355433ae240d35f85434a14c3ae26a8231d8cc69250880c00f2b829688d11984e167a6294d0d62b48a13c44484d006559f56b5ba833894654815be98e0d1d1d31a2d0ad4276ce129df28e800d287ca34d61d2d12d164280e19c9046c548527a566d5acd522500f9474d505141dc58f575b9783 (by decide +kernel)))))) (s 62 (s 112 (k1 6 9 27 0x139f6490504b7224a5ecc25a02dc7ada2fa167e18c4e4c4c3c04278996794103303100846834887845913c382822929228cf902c148cd7230a455e00924d18d1069900a2a8b0e653479798469931a20292283bad3814d85211852131ab433240404a45c1410cb42f928553ac8c0b1451d0401231b0712225821de7608e4d42a110588201862073d2eab9c8d02905536cb48341270e454b441a11f3aa0c2251e368b8e48e61dd38eb4858c78bb619bc8232dd6a0718528b151e6f03b82f168b18ed2015bc32c164b5225718510b41b57c90882152680fe61d048289c8a6f21947625a952813b1013b5502c0e611d39239a26c6f08b390440f9481160235613455c820c9abcc8515312843903b1ed52e8a28b091de4b623841e97e959a143c14c348eec4708311ab602d38900931031c80bde54d810cf0603e52bcf46bd6988c5011b24c4e544a3de18d1552181a685a484091944a1011700976ab459bc823a33c42a48f416a2a8944132ae40a509a42cbccd4903bb92d4128cc0a441891fa5c9a9b8810a487275257c025ade153a221f96898047910c8592013520adf0003059ded024212810073c4252dc9a33452491d1d00818dc5147ba028134121c64a47e608a2720b14804ea0ced3346a9a6a556920d1c9462ae4de00f06c3 (by decide +kernel)) (s 103 (k1 6 9 20 0x16589dc311445ac5504d7582f79ba2232c183aa196596c314b161cd0a3115447424f554418135685e8c30b51554b51671013d2316a292b519921858038fc2a68b6ab89c1d3f079a2c6231a60a2c19a878a7e211697454d16ad186189f1caa0820200f44370b95188dcb804a2dd768128b190e513b1186a1f25835219093c5f0843220f485013d3b916a020d7e0872820d3cfea44729255621e163b595a904e2553698452e56b96f0c9c492f4171ab01aa4688c23eb058c40230ca6887232207264d0a8aa1c42e586ae05578ab5c4350d0c81475d289d86a92582cb5b2cb3c5c8e604a1888762de00fc9b924149918a49558732ad13744238d42b42190441e6da6325a624c784ac480d4fc018a4a941f8b5da8eb720e2240aef2a4cb5624862082e3c3a8053648c4b4dcaab5487104130c7203c3260747b05a304bb55ba0b000816416ec4f0d4a37265718ed2a206bf8909544311d968d92480a09f955916bf18bcc9900f640a38df6a8e13fcda8292104344116c243186f4eb636aaf2e51da90464524f1099361980c868344957d769e211a964da863d11d5547637684924622842191a96432c10c12c59a66af4c80cc6e5886423912a86188ea88aaaf6ada81ce6b (by decide +kernel)) (s 97 (k1 6 8 17 0x351834f1a7a25220e094eb4a7289a0480e01295e08a0a45883f0042314911435771c8afc4ce48f78b85b934a82128111411094b0166a844c431bcb23540d19670b45c27005a06bc0620112b11c3006a972ee58ad4046e1d0d2c8c88347750218a4b1b90465e58a44d4dc55a04227a1971455a5c800411e8d018db040b807c179413a2d933982726b4024061a9c8080c85592588bc8023c49d1cbad00854f2d0b457084095009da20a0cbca099872e05d3125755fe541921de9bcc1e9066850dc80db6f92cc3e816406e20b2d4bf6bd08ac9042cc31818a30371c62304e13f00b8b316a863d14b7262a8725022cc84d7812008f78dc8e157aa4547f29d60720d0a9a2445544d5cd6c3 (by decide +kernel)) (k1 6 9 21 0x169314c4e5d0976a125424d0e369444004018b186aa551442ab77248547289b34623d271684a29ab42d18d9461ae816695824c948f464120a6acf0691c4024f7a50119293862c85886486211290b451a314377a35256f0c840100d5257951c9c2521e2c4668f07a96a52160081093a03f8e3c82005db24578ea29f4620938145ae601d0120d33c4d5bc8085bed6211108689c70a18b530c726c801a357b2312402223f189c8ab5a64a548c860978265932e2cbe11e8271191d217c9b252049aa9d39735e0f5240055680f93aee0041aed12d67953521ea42cba05d520d57565e4d2ad0755b934a2c81de8c8d4e50523148490abb26a9048a6ae8b2cd55e622725205e2771e88a29abd0858aeb34730cbc90d0abb9e49722adc20f26dd6da6bf41d78a58abbea9e2b8975badc6340d34ad86c92540c4763 (by decide +kernel))))) (s 74 (s 112 (k1 6 8 23 0x54eb0be92465e068958f6a4f28a870dc961c816a082650f009c8a5a4f44315a1514e422d292a408ac00d16249252483781046a34445553d51f23e58a5bc8a80128a430cabfaed78a0a71a9e4d15249285534b3f6748a9e96bbc0b07862af4a3d10c893335408b40330e82c78a2e1d6d2a61f79349c2201c268f9a918ed5187721d0edcaca88e6296a9a1ea8939146247495ac3e87255009480144515117c9e065b0c9320ab9528a1a5481801311d966bf49089d345a7c0a38c5e2d6e1dc86520c9a0d89ea75142c416b5388f054c6250441540c60e4557190ad0c0b345079e359eb45924bce0b2aa803104703 (by decide +kernel)) (k1 6 9 22 0x4a8b2164be98c4a58f96952eb2b8618d02215b7abd061fc4e5082aaf41a5ea6d3191cd82be011654980aaec7237362090aaf6211f150a8582a48c097595d96cb5a6a0cc100064856702230c2ccc00975032bb3dc9c26859e44d522397d128eb609f7076b93d2d728248c4e4d4b1fa60556fe31111c9a995956535c8a80b48bc2255159d49298a430ac27bc16f0c492a740351b039407c3156bb9e3c1fb6e94bf71c9e494c210c2b2b45a44c2323a52d069c0a43a62e478abacad8635d668556ea390d2d20d3a853278cb3b0e5bb4c11b9d453900253a572d2df6b050e43595ad15341ac0c93969a887494ca4677146e9000508e987958a85232a765cd7934178a12fcb192a12d0b00296e7f279545110065a641d9fe624ee6b37e0d74a2df1a89a64f8bcd654c33bc401eaaa485b3f38bc0c08d952789a115660004e70522b29c90e0ebe2aca9c851389004d03959623 (by decide +kernel))) (s 54 (k1 6 9 25 0xd3207904ba4a54c87144952b649a11077bacea6986795e07752166298454095a72705504a42fa29c9e9ea12b95cbb95945259a7fa56b0695b591ed48d0ed72644952952c198c33ec624111ec61d2f346125112472932c76cf2ab350aae92a55a903cb9925110fe22d04e296617e4af60505462071197571cd781cc07ca94795e0b039fb172479c9c58ca15e8e7515125c582a809447a39b5af253838844ba2a7063a23c8cd72188e6bc0e7200694d570010c83bba8d59ed44ac2d2ca93225fbe651c800776c9575229781c9b0d066be7cd510a5892c00e26b49486bb361c2945216599a1a70c3b9ae586473144645285a16581a644e4a501b835c495af351ab5145221392938e3f2b5380248619643ba935407003e570956128c34bcb4188c56e1c8fa1585a20856a160c9416100f4b0519e94167a306a4b06944ab1aad0126a025ded4cae41e70fe208d45da75678d2561ec784aa54a0d4d2e450d4a5f08f2386255893532b5a6eb48115563e001ad602d164149110090346169de651b81b847b4beb06a09cd6ca37dd10f6592b1c42e9c479d38b04b28b4e280346725c15514561305495009a74cd0520a5a6ac2ce807a5a51b387f0e442cd2d356534e47978430b88e80e35f4cafb3211944b460abb3228888aa499d02e722466548ea18923672a411682a6b4e9418408ab7e8c34953d676311893 (by decide +kernel)) (s 58 (s 142 (k1 6 9 24 0x254c65194d18ed79f189f8b495b94d7ad009925aaeb5c8528b4941d74a193268814441c9503855d6ecb80d72d2bafa83a743949cd0ac2510c8b36562c69a622b09e002129145c63ae650c4618e30e6940266342a0a26b822d93414f340abe11251083963baeab11b24a4ba4883de878230522c54dcd11aae8cebb6096adbf13c5d1d7a215008a4eab1e62a91f2a88fe2e938e08a96f1116ca270c8890818b4d57434e50266301810ed7114a5cc781a62ba222a6102a138406050d5d11193a24a63b52987f6272a914a34f8d5c48dad454ec60c91dd740a38d57475cc855aae359009d10a957b4db2032ea96a944d58d352e26835f8ee9c62310132a00c39a205dc8f83d9c08da6f850bb439e9086215771cb14d40c511b647e0a804ff3a4a10aeb15a540229f4575d35c9440cf2452db8d5d23106d15d451ab4639142a61cfd82b48ea1c5c62ad2ce9b0d068b5b207ba28162318868a804c19950d103c92c40a0bd8142007790a1055e3bcee60b1a02f08040f10bb4c20332ba1a167a58ad16e040a5d25390737101b7079ec1a11e18a103dd3d9e43c8a1a42eea46560c25b6e3446711ab76d5005114644640ca4b2d42c59440ccc80f6b2c800ad2114d2e937dd5b2c9a94e002e18d21135743b8ea72a923b1893 (by decide +kernel)) (k1 6 8 21 0x116c8c23a072dbd12eaab58fc6292370a93204cf3548c90349c2211cd4a46aea49a4941986053019006bdd708b4326095bf28859ad9d57555d6d4a61ae5d53522db0b814096bc0f71ac8b46028860c627035d59520c96f3193408d3324ea512ead84a55719a9405580d312d4d60c4a9074c49b2ad3f18846b108e24a495a1c08c497404c89d2b4d6a21a73c212d3f2839f7340834d4fba90d90184b1a74d680c43dd39e3462b1d285233c58bcfa1f2843f06b353ae200bc9050c878e434451912622bda42b589ca3245890525408789c12f648cc8076a0c62c25220f58adac92e5af620d8242929037b3a7441a30d063b5886929bf3ab84c803183c329ad86ad0302a41d73e72910d76c02197d0682049953 (by decide +kernel))) (k1 6 9 25 0x1901ab41a86604ba94a91506b825702121a4468314dd0d077823bfc94a536068c382a9135412980da05405aa5a81402e357503063b74051eac75e545a3535241520c48c5aa5a8824834eb60355d50dcc120aac39cd74d5a7a8ada270283c7e58a157cd01032cf328e7565b5c25056c3d7520e684624a2c5282eaaf820212f15d3d0106be90494fb2746a490a94f04e2ce758116408804734ab8c025b1031781a3a09314f5e879a62ba0e7a5fa6cf7a2f0a81dd4b48689242eb72f889348e8a9678d4d70be43059b49c0d0328acf5e097805b40988d05ad91f922c148bd874f40d2a55204c428dd2166010831ab2c94812edec4608b9103ead86b9e024e531152058448ca202ea0d68aad625103519706401208d2b (by decide +kernel))))))) (s 97 (s 70 (k1 6 9 24 0x8f640b9832402224dd600c6c84e017139017802922d88acf5b13659b50d00649baf46c5bed70e459818a26547cc02ed5d35c2b13844ea03511b60501a4500f2166552cd8be9b14b0e159c310a990e0769f3c881b298e2d8e5c002e16bd38f04fc564024b160575b0c322732372d8018b46d33ea2874f25d3c868f4daf79828d2a0b3005279190e8c4d5ab33e0a953140e52a41a79fe9e9b3705ae63d59429787e40567da7e868c0ab166697211b6d59b00a9860302689f0d4f9f4f42ae574780ae07add008d567956ad2bed85ce03f2599adb089ab18bc16453e94805ea95ee3281465e3eae9c3bae8b47895367721674422ba2db742386035230895be50f98076f8725d2b2035113923328c302fb2cae7baf8695e250b35b14a464361ab832292910b43112bbcc0cf3e14a3864c4715348fec5147059a29257015980cd6a9703e6171312d989f117d9ea2684ae079636cc62988f96cb2e8b16689937345fa6a6a0083b15a68b36304e2adf3ab1838eebd2ef344c044e26d69252894b50c9b13b89b69409a70c9442adb3a519b064a56ce88c4a1c2504db6e7cfa8a6df14451f7027abc4b21131340cb6ab202531193148a68b623615603dce9230b82c6231a0305b76a8171a8b365e748f314718d331ac585f49b799f447fa2d5855dd683 (by decide +kernel)) (s 62 (k1 6 9 23 0x59ba4346a04d1a20e0baf6c9aad20e7368bb1d78d2c946853ea09d7d935350692cd298b0cb8518a643a28222e12e8145c7315492b4e4171ce92e224e107230c0b5c9576a400a51d7b070e4aacd4e494a9a270049637129ca2b41825cbf5370b2dc65adc51e3725060813842c903c608d52422597a59ae96d2718f7239410886860a6d518470c664b9a590ee93580c3249ea7e40626b07f5900b314a07f08a79fe9e859b21022173a8148bc9ae59d50cd20b65fd4d1ab8145e2d93b91444a54a4bb89a328059d706095bafb1f8b5c82f10b55862111f4451951e94c841492b2cb5711d1959289290b440f4b09b47b06e4d62394970094b58393c805f97d51eaa347a0803f9097f4b4295a27f5b5b95355b0b08cb95dbea0239788d1c8c5993c6c5189891cf2ee2e4732e6018d8806832ac12e50cb203caf453d31441a5133358cd83a6d40a3ebeca68a868c582f0c60a590c7208e0dcb2dd90d13e9d86472202af56994786492c8fc220d0a944d745aad5a352880455ca69922875a9e6bc95714aba2d043294875f4b644e01e2b6acbf2a22a81b134b2cd66b770400472e33b48c523521934da700220a20d3624ac59aa4c6af2c37188644a8a4521624c69370589434c4644c42aa4c24060a6b86211641a5b1372cb5cc73122c20051c1a6e5f26cd2c7054900803b8d4a3d8b11642aeeb (by decide +kernel)) (s 58 (k1 6 9 24 0x41a018bc8d9946492112d9445ca6d4e4d22a39a5850b75c90ee211e559649302b47c65e91c9a696142df2acbf0ab748bbf240b2847bc88829c8879567ad08943866d42ced710c6850ebf31cb30b9fae53adc1862305a394108f29892bf55197d2e1c6b7b1482cf15790c63f105254ebaf18b4a0afa4296ea47200d54ebcda6cb3a8a23ae136bb3531591d701f5017e921c759534ba2108c09e26997cf22169fa0086a058ae8ba413f376513299028bc65b80094ca3e38650c02d082a56f9725380184736859e64eb07a5e5596c46340150c874200828635381411e4bcd2fab81acdbe3002312cf6a761af11948ba472a9679b189d7c834e2328e552cf7675110a9ca58809d67af507c81de48943536a4a2cba4eb8d7e187dec9c66494512c72fd2dc0a453eaf864440254ff8acf763518af2a08835dea372072cb004ead2952a088a8593a72c72e2b01cd00d763730ba806ca7884494543a644e89aa1537f535128c9d6469a4da5144325f1b8b357becdba7f40545852edc17c8215a2cebd12d98e754bb912843a3865dc8a9812cb166832cc10b1a972c2001046c4d9c3f46c165501087e666987a047a9805ecd1a5f138cb8d981a2b1644c9aa79c28eb4f5f8030c2a65ae407b40b882b4503a15aa416e3b4b2df1d046492e9036a25a9c43b4293c5500b482cadd4ca04422e8bb2eeb (by decide +kernel)) (k1 6 7 18 0x1be385d1d78a2a167a8045a390f8748055d50c9aa2d5549051cdab062b6dd272a8555b6c875d39678d6eaf8013226a2d0f6f92f2082889178e2a06d534c5c22c60e48c9f042d02929628a5e775445503864d697792a62350b69d22967990c60b666cdce9f81840faf6a5562112dbc80a7060d8c535dd5e77be928fa0a2a683 (by decide +kernel))))) (s 91 (s 70 (k1 6 8 15 0x2559586212881e44b359190d207c102535f8da60b149c40b4841790ca43d2e986944ced50bdf0835227187c8089c220d4b56c5e58c6013de6948582d9f0b009457122c5e6bc1458d2ba49042167940c142b2724d01e56eb2d98ed2cb724d58c59c424ed31c5385181e1b2c0d1c095d619162102d1e3d359e47ac0bcfeb88830d8228daa23d7160165d7d4d09684f4b (by decide +kernel)) (k1 6 9 23 0x10a2c149702a4011724cf41032018385e6cd70a8982094a66d0f82c9ade84cd866a2c41bd51460a979c318a0e193aec40a6c12eae73a26f0014e4f8833c3127a5f2bb30483ae55e18c394c306ab0b95e665a008234ae56ea72c10b0a18d4c28b3c2c3a6788a9e4c4b02952b10788fd8f4321921f9464d9e2ae85ba566259856a431aa486f242a5d0177498ea350a80bb53b1897474d41921429a56254d41661355d281266a617b930005206c59cd3202448a5ea4c989d903c8d8142afa84b555eed50c31d8478c887e594bab1d57b48f63eaeba92829856e76af91cd0c1d97b638ec53dd760831059a12adb3ea7450286be3e2baf20dbf5ce72914e45e2558d562859ba897121624f4b82759de708cc83045cd941cb0209fd56b88c8c69f14c243a605106b629b287602ba829a0238a90c0a9f560b6995bb008aa5031f5a7a94718010d5f905d0b7641cd8e4558649815e5218438c367121e14966a010a70d15e953be828019309cb02a127138d968b7fa25ee33470cc94614b00b50858c46e195b75cf1e09ccd06454c86e328855ec943a9afce25914b85321e9765d2d722a79b8cd61d172b432a0c2d9955118acb128689404ad229a2aa8a288c4a5de9a782d3242c41932a735a13 (by decide +kernel))) (s 103 (s 101 (k1 6 9 22 0x3c88810cba51ab48659779a13790f01495740013653423e1ded19ea002be29268c26ad728d566a83546d4a0a505542f9634e10d56a74d20121728be48023da0186fc454e40abad89b9ba8af651101271c6db7c0175448342e09b9365880253041ede5f460ef692e19c43bd8ec82eb47212ebd10d1c3f2d814d52edcd03ce25a432eacf7a022534f7993d63908d09aaa529e6bbd3286c9aa9c2500b91c45ba3090b91c94615de64884a27721900aaa6b95e53845b864d6f35096590d13bd4884c52a9a0d12810ae92438862423bc907a29005239342f72952ce2c495e5eeb40c89797472cc0c12b55380307625623d0a4e1a5159a2708f84b8ca2055aa042e64cf8dcb66bc11534f947c4dc4f0d4689321f2c10d13447c12e866b84a2050275748f4a671119e2a7091702ac2f3a1c554f4005455811b11ab54d84645512a6820a3e36bd456e5a57eab52a0360399c9496e308afca94b800b3356d5170325a66d08da50b3dd8d434e3ad5d68db (by decide +kernel)) (s 89 (k1 6 8 19 0x30d1215e3479b6535b04a6eee4f34e84ac2c381cc595ae1fb984b90093525669403f522fd91531228e4fc52eac5279f1cd6aa1129aa6886d90d1aa04705244049938a472c959b036025b9f8f56b5191298ad7ab9a11ae5d0d48068dba56e75095e508641b4675178d86a8c01056f6932f0caa379bb45cf0a10807659f226bb2f3373891b644a1a962b13c857a90978b51a00d5be0ea356c3448abd02a81bcd7ee342bdd400ec3e1ad7e313888446dc0524ac46ab5d82719b413995c05105ec1d583531510d31009526f55b5f8d53460e00191489ce2be3d5108a165a36eeb (by decide +kernel)) (k1 6 9 23 0x1568f2c72414942694435cba5258b486164534b0a9697c4a2d552e9aa18f36eaa70d772ea7e5f681e4949b286e4d59a110695e4a6d16907ebe18d47c14f54525148ab14a9596aab54382694033205d93444b28094e4a317e19784e211cba900ab55b211168557ca3c91f8d48105d29caf3bb501a89992406a41304df62a40726acd080321d269384dbc0acb7225393ed22772ef42452d112a71e3957ec26d286d455cd128b99a0d0c681ee05475a6ab610e6ac629c2103e60a22bed934d3448c9c8b921e8be2b701b546a8134c2f045f0103c8939cd528b42236c79e0d12a24cad1891c3afd8f44c9b73a419936d322d1166a36e43688c902f8345aa199236cf214b432a212430789b658b4fc8608d223f0e9b92d1c252a893f1ce579f43c5ca36e5835e0111682599f6891bf2c753ab223d44658f19658f40a10e87834e83dccec4b2960b66a11ed06455ab36525c402b8ee7a7d417b546da1301ce7154b21e957d3a4c09356b4d1628775929107ad5bfa484000add790ce32eb347e2d356e95e09ce8aa5a9910d1432a79b820b99773a903cda8dd72cc8c895a13119adca5b18886e80a006ca4fd09fe28a2fee2b3c0842ad968490f954526836fb49ce0d0845238e8a0bcd2cb29a94ac11dd685b0 (by decide +kernel)))) (s 93 (k1 6 9 18 0x748915191f9740729a3c2aa61909213d552201233e915f04f41dcb2f202156acc954824a08db55306c2232170f914946b50825a3611a24ca891ba643590944035208f29ae0227f6d94061a269a91b72cf603b4cae648dfe23a80840509873a5caf2691b61432e06cd1294e0c906b8fa3246dbf382b3baec07221f9bf0f4810ab9a6180e72a42218f2c23d684231219dae126d3044120276aaddab46eab1abc7701624b7de2360af840f14c357511b1f1c89588d4bb5a57b40ed439b0afa08db9a1da648cbd2f8434c8c010abc08346fbabd089c90efc1e1cd8a297162548e8398a8088346df59258f904076ad1f815996acc060354f910b876045a37cd84059b0d362b7c03c3261a55f8663a87c46d3423eae724b7cd0accf8135f97962adcf443bf268aba0948db44b032323a43b7d212cf9a3220e0ba6581710bb51832022522810af4a41a36d66cd368d4a504f530814a3865891288326f91c5da644a41a36d3341f824726acc079922d0549920d5a678804f79843e236dc8bef26516bbd2b73e22538bc46da970ea6e82a861f26b1194d56591ced4410e94238315d763 (by decide +kernel)) (k1 6 8 22 0x2490128dad4828f0a8e1b3ebeaba4a609982e948a1a2de878a2d316294b8472794a2d46e882efc73d2b0dabc0261ded5a193d8add5335b702b408c5541abf328c5853ed0bef8c2d80444959e4094442f87c41a36ec77912c1b8710c0010ead2836b0ea2a02c3a51ed56f8254090797bc07c987d48db54ad3d25f0c462118600023b19e72854042ccd5c36c4500236d48c75a0cd5af2c7629702c1a97c344ea0a68c8554aab6d8a1c9c6d47a9a2afaf819432d4c96b21746b4970b62bc07f23e09178743ce48f26b8174eb5c8f8245487e0695a38e6beba2c12959adf3f11d1ad6a20d72ebe09648c22e593455f5bd797032f2251052f44a6848221e265a9a8b521c906b44a9ab1853 (by decide +kernel))))))))),
   (s 124 (s 69 (s 143 (k2 6 9 21 0x2154bb71c9730cf09c0a020200dacf6e1233051e014ed763d76a4a76519bcda5005b0c2df2043c40a584c9a0a4e5f0525d21765a34ccaa0e094af524a60bdc6e732cf00e2818e14c796d36dda32fe94fa005a2dc2ee00989f94b6e6881dd84d8941d0c6c501644e463370bf2618b5745ca085e8ca988daace7f011b424975d5b5911e603f1b8e3980541cf6a1e3538c95fdb4e93ca1b59ce6803d217192d22a185ee9c4fc02d0b4afa6df076b724820a8ec6a02c2cd2a766731aae83c02b1b8ce6352d0115321e595b4dbab4ea5408648c25811f918dca03fc611536a705da40ac6ad0cb6bfe5d087ce9e69f2c34ea59ab01187a46634d68592d77641c4a78971b45a20b4f4a9605b506d0ab4ad7d04183f37805954294dabebc2cc4e60685201bdd1c2d8533c543f0c63cc11c5506a7591a0abdd305ae0009abb688ef85cdaf2b3678ad9b0c368a18998e176a97d9517404cc6d991b64cea1f9f7a96110a06b65b4027a3a1b04a0f9894a42600420cc5175f58160cd9528a039028685a95addcd8945c466137894d06377875e87153b7a9b90305a7cb1c40210d094449f04ed4eaa10441840d6b3991ed1687edaaad84eaa65cf432fcc28f314420b02533a896b0f39af369a626b42f2d734d22432c1810a4c26941da448368440cad69ab0cd9f181872f7b4c4a72b746e3070bdf0c69179656c37a98605b668689a0733b8e7a845560174d5b6d52556638169485ae577900a9d2ef202a68c21601894e342e8b (by decide +kernel)) (s 137 (k2 6 9 22 0xebaa8c1e7060d4ca5a5e39206ec7a211d204bdc5c5e207631e0215066e92e21378c78868f329a8b461e90302c6755e12334503e969c98882727781556a98f57b9e56ea647618dc02772ca32714700ac207260cf399e6c92c83ad3b398c78068b7ab39c043aa07e35ec7bf23d1c816a82af748e408601043a80e2c96811e9dcf6483ce281d4b5a0cac16ef108a7160785462bfc45959941ad033d18a9cd2e3938e65f1b8d40263d852d39ce3ce8e4ba3d32b4acd4801742fe18f4a506edca11c47503586a1098081ea6cb017eaa1937484182815478e010400d170b41481e662b09d41441e8ca688fbd03b129eac560e5a065ad720181785be6cb2510677cbf783cc510b5b4ca60e585e2903afa12bd9b6ca26551c52558dde171296906a8f0a06c5692cc150c3a69ca1ae4d3991102808168122aab487960e995ef19f0655ab139722734bd39e748888c8e0f3d709866b5cb210335b95646a3f7224a67598d7a0cdb2d1cc7fe5e3ca4f56c4cb96b648c463f548d226910c28a0a985929051c08846172e0512b01fab15b3d8c14e64400f6b6a3ba1854f59a5b42044a2a9c39129f26288f272c11196802ff3a2ea808e0e9ad1a58f4704f74d44aca1e77118c1c10da81b739c8efc796c6261dc8a70400999aaa2da2002c33f5a4e4020f08170e9e6629b982c0c19badeaf5519d7f5060f1c5d6d40d88c723 (by decide +kernel)) (s 123 (k2 6 8 19 0x313cc5755149e4adba1e312440d6b44a5b98cce3f1cb9128a288f45256971840c098176dbbdf8d5297e73147135183a153025a78b09ab19fc5274b5ab090b98b78114bc7333ccaa63cd4a4dcc478374c802f9976312d6dde6e7708f40022d0c48d26816c34660a9269c5e54013e618a6eec94813792322cf3a20177139d148736401012892b39bcc861d402e293726a26b718bdae105c5a189181076d16c372d26bb1b9cc9a022910f914ad9514ccc431ddb9cc9a8004502b9c9a722d32e21623c502a381202d3640b98a313f732b1e6281282e38d0b5c5cc72ce883 (by decide +kernel)) (s 130 (k2 6 8 20 0xc7e9698f5969e403e29451280574c5ed341b88b629f5e1613749445588195e3ddd69cc75e63731ee6742aefc61faf937296a548e89a98f1f345962aead6a31799a29c960168862529623c1ed34d30b463b1ee2ba23315a10210187b8622d0761d219448452c661b76a0597b145100ee29171d542d74aa2c66d4c56400a22a37148c8c4ed7af42aea0c9cc2e65775de3e81d3996196be000dc9af2c2dcb (by decide +kernel)) (s 151 (k2 6 8 18 0xb5ad9011cdb2c4d499b62804526e6b49aca39a85be6880a4733b85350f02caba480a6d475a0401d6cd6623285c8dac8b1e1d2c6dee4290479d22698de5f27698e60ae13f2f2847d5da446cd616708999ea4d3b390745211f560c46a9400a2d0435606a2e263d8422ea2e23d444b42e2334e4d2a045a47e152a9d9a168cd06b724f0470c7926b120470b9a142987a3ac500961b7662b231a1a8318c3008a1d9917f439bdca30bb130bef52716b54a08c5f08a9e9f4d4204d09ac246365477fb855a78ef32e61b6f7150a8c45143d34613b35cf51b80204d292834e330805f3311dadb0c02fb3726bc6cd1d289a92313dd076ad2094354bd34595d24980f6a8fb8ece131b0dcb (by decide +kernel)) (s 158 (k2 6 9 22 0x6ae1511805ab90136c335fcc49bf4a39883d213b2d53e391400e49a858a11319a1461afa2e4117754ce1ba421df3c625326ac6aed3292655af887466d21e5c19b0c325a1e78da72002e08a66c48e3567b5cfc08298dce95a8ddc2974b5d4c403cd12302a5aac14925cf60947908c6a193a60acd4892f75b6bb883f2c2d8673545e643a94718845e479d2624a4d49f556805ad725693ce28235db44c7a87c3057e37188a4ee6335a04fe0285ccd3fc8e21173a9a0f3a18642f7613b9e1e9ecd20d4ea78a12166cd28a0dc62484a6041340a28031550b4ee0534245a01880b42118c86a5004d73322dd2448a014704fe399e5c334e849be30b086086b1db9d33e67910d17fa1685ac962bd8fcd2451c94388c11008067474b16891e0f2b (by decide +kernel)) (k2 6 9 21 0x216a30a6df663ad017d216d3970bd7e09c810c9b86129026ba9cbb55280b43cc6e0056a939e85b50e6df7d49cfc2d8765f8d1e293508c7d8401b8536c400277216850f9a48ae22958a10209a361a53668128012d7d027448bb561a1756737b9e42e01346644ff5f0f73c4c1d887bd199b535ce76689ee8843b56bb7318cc22f8231c980081e0ddaec20e138d4038332a809dadb0c74670000592de174935800ebe730169c3cac14c1192db2cc79bb8538919b8b9a27c2cdc01558877232c3bfd945c72e47b9c16078949ac89fab9f65b0589a332e9180383b3b2a7b30f97494f1599b535d2f97d09d99659d68f0b9748cc15c431e8149aca4a3b1c85c20e5b148ccb626c94667106d31199c3ac1b5c6430ccda22a6208a91826a8c089ad8e14a4c52ab45d31d52271e5d230b9244a013f10217e5c3956ee05a088298b8aaa6117109fb9b4c4e48b3744885180c8d89b0d0bab4db736410a083641062d19873f699954c3e083768d6f519864c66a0badc51cc8b85e1f4e2b2ccceabac46dd28e04b5f974c38a79c26aa808c4c4795a2d5221209e54935a64b5ca461f4c678fb4749eaaafe96a6bd50a6ac87874fadbd49801700f0c1d2eb8a6919c936ae8b (by decide +kernel)))))))) (s 81 (s 143 (k2 6 8 22 0x316c8af4e1d4e5aa82f0cb70896a2f2c9b81ccf9a0d5eb11af4a582c1ca6ef139c18151aa49d045a54d594b0224aeb42fd4196245864e37219f5bc221b141535212ab286397e3b3e452ce4d15ec1f9a2d3c555b403149419984ca02da90bf5422a70a589fa151b994c4e159cd355a6999abd5f37e4adbdd95a39db94fc36016238ac36a0aac94d17b80846deaa578178521e6e4fc69b8788bc9f8c31cd06085dd757cb6a88454a564d57ca6381feef1a94c461b1b80240e6c889b12b3afe996d292112fc298ee2d4a3384679242915674d2863 (by decide +kernel)) (s 139 (k2 6 8 19 0x386c5e845a854198e9b7d90a386b73844818f3639640e8168c35f94043970b5843085faa147148c30e15692b11a62464582d6ade155e558c4b4554cc66e34ab7975aab4ac204d02011d10531eb2cc928f43258684aca6259fead68f74acaa5ac4df8f40515ce76bf55a51c8c5509a2cbe4ae168a3413cbeb50c5caa992b6e8ab28c30b1143cd4b11e06dad4c608313cb5ac44707f75f09bd71681808d3177b4d82c67779240c391a0dc22568e131bdf1b99c32253042d19c8d56631698ac10e3c72b4f42352464e6e895a152d264864311525237a6ee851c55c589dae42b23222e373e2b2819346f5c5b0dcb (by decide +kernel)) (s 125 (k2 6 8 21 0x5b2413774a42b8d0e58dd61052c074c8a496902152501129355561e2140d870a3b607d2d35764e0b39d902e085710483fa47c9f420c9c3726c885239fc3c8a85df899904d581c7d657a346798c0e1d25386c0d1fdb33815070122150e8e79882fae72443a1851e572335a4ac3a4db08aabb13c8b484054b63e12098f3737af13e3158d0275511a23c188daa5567a82c46d9f788c21370a9b052116336f741370b3190e68554da6b062173c4c72468cd2b (by decide +kernel)) (s 83 (k2 6 7 13 0x11b57a52a889929384ae695321c1d12f95b25c105795e72ab4cfe802890d4e52a40c914c2aef21b7e9af72caa61d7ead45cad751a875e73ddb54add4a78a43a46dc600d2b23ea70d815675115b54932d4a4749aa48a64d6c3 (by decide +kernel)) (s 97 (k2 6 8 18 0x1065571cd88cb2c6452bfa04c442e16831052b15b22888445c11e329bcd5905356e54972dca3319d25c82b3b870eba58a3116838e4149b50ee554fb35452deb855da75a46adcb47b9d0230292326b6194d1dc04bcb241af405a344ad75505825b21cd393cd6531a904112eabd7814135cb88a9acc059877292d05554d67981a405621b1ca08870acc418ce1b504c5cd1d68f2b (by decide +kernel)) (s 132 (k2 6 9 24 0x59a04b7d92ab501c19641e05385bf4874b256116f46adc2106e35103042622b77a320003509298e48116224d6e3528e83814c4e35e86f7a305ba7aa023a107a155610a014e101d08b67cec8a996d32d0c486fa4b20265a004a4d9558dc366c735b94c46e70e26a1cb34ccd83c1180d92253056ef4a9f14c106540060971218b46081d48c5c340170db2fb08327184060120ec8a982ade5804de77fd5221715d6d1bd1cde31591aad419c594c780a0800abc168534827241929c1d1a823c5284e5588daa012082ee2570dc69de951c2cc740037bc85b4c8e8a8186c8ab2f23b215ac4c49ad86190204a0d88468ec689000455f48d5f452795dedc31ba73a0a220130e49e91568abc17c364b03771b8a96eec44261b978d50001af5c50312a6b408d4b86ef923f38b72956b55ecbb1e90ca7504023e6918b476505c2a0ca9e317f95568cc9206e2d2b1876484e5c2f404b5880da8043a2361e9062351c2dacd07381542a50aa72c3509728aa73420a929c06f6c59d1e952f56bdb24d2822d9d350067932a0a97a54f856495022d80d8789440b2a4bf80a92e0a1bfab0e897cd46dce60d07a522064dcd8789e200e1a8a0aa4b91a33 (by decide +kernel)) (k2 6 9 23 0x216d56a6f64950d92cad8b404c36b23c46dae6a923a4d30467f51923d87d3972b9472612445bf4d7f0bbd6454d98e1060bf5045a0241144a5942d2e217a2f30470a42eee4c3698e48534c3067ab672ac25f02889b4a4948074f4b880c4b1a331a82f85c9af2b89a8c4175f46c6ad733c3e05591541e08e895a2d92ef29c5a44a308f70a1c10c9497214a5034a373b5a4c8e6ac533e9a9aa4296f6ca97a1eb11ae60fce63019c535a92a493d20cd82bc4f55b5e889645e28f003b26e7d397e9466bd004c08f1e193ea11db023984ce734e10719ce288cb77d0a07f30feb28e5a16092a71a6cbbc941cc04d6a7802d024b1c1d6149584527a61a9504a442e1a39a2e76ad400c36d76a4ca350e6cdf2071c052b362526e65534a247999e03078a5a0a9d470d5f5ea55bc0d087b08254d9efad195a8c40bb0f48344b11f3c9045e14d63e55f1c7924057140f148f3d68e6a9988e2b (by decide +kernel)))))))) (s 87 (s 125 (k2 6 8 21 0x12eb0ab4f70e34cb0f7044e4e378b4fc14202852656039a555269f80399b4ab99702d244a18e9403e503934bcea9f536401822e43dd63805ba79100803309c82db3a78eef2071eb19b04f41cf58292225520136729e39149600f14bccc1971ce36e6792a003d7d95a7960567498ad1c6d73d06032c88c30cb6a9285a65384966b64bab19a692a69c50cc71959e6069de958e554c3e0b3ae524a3c50039213b649649c08c85d3ab925a4a9d867b96a46cd53080455ac5220cf305fd60f51d2b75bdc80435354e770b9058568cc2844814140de948c7b (by decide +kernel)) (s 83 (k2 6 8 18 0x548f41e59f593cdad9b829854d98aa51acf1443b58a40146c5fb416ab314cf661d0c8ac25d80d4410314a36c0c6117bdbc4220335669e15b0d13253cda092b73a4add491eb2e14c361a4495b131e92f9b3c82ec6a1d9b8c4807638f269e0435324f1880225c696045670347824a4c0c732da99e4eb6949c5b2c9811ea8a656dff5812bc5fa9e1d29390cbbcd3248cbc4f2c86cc1903496a092d665473449d6accab (by decide +kernel)) (s 139 (k2 6 9 20 0x5913c577208f367ee6d328064423477f40e803579a5310b2ddf8a79b4944bc4a2d589c9b49e58e8313f4e5603618912c1112b1cea129e9528a70997e08f222b1a541ee5b3748859eab716d113565248bf8b74c35232c06d4cf3a4c4e1496aab1919973569499864f48708ae98091ab538e3d34a19a571367245e57cba556b238da40cc86b7b8b4c424a5b5a382fd2c1284b0800c8f5a3154306872c6e1681599b14e58b2839a464d598570993efde5856770e8c41509033d8f10ee06d80ac240c157c9038620541c1b6a330bda32c16e94829eb21de53f561bcf517c3b89b166b1a5c089c91444e562b098b08e432f933dd8bd8acde806ab602a48818073060889abbd330d245b5b012c0bf5665cf5e9a401c09433150a00a4c1eb92c5d2bdc57f00e028eacb0909e96492919b3159c4dbac094c5956be1065773098929cb52da32cab (by decide +kernel)) (s 132 (k2 6 9 25 0xd5ca92552e8c41ec39880f15b9d269c6f8864d00f41b072c7b4370009e0b79b17ad907984c474226ad3256b71a89dd699d3d528ab11838cba5e6ee2570fc6f129139a039742341ba03a3501f607159da740fd62b3c68f27e1b3fa6c387c92878c4363f2e80f9c6a207231ce8c7b8056f20bb1c38ff5ee05799a821c5d18df241a14946e7059298d524549159a363c0455e32b54b1d060ce58fe658fb4ac55d8b4d4d0c5f2d621d32a663742d0a9c9484a45aa9e8e96006333984d4562a40e14dcd862ac4ecc4b1346645495bcd0233d8f0568b013668e218ac3201954968cce6b2db6310eeb26b22ac68c26f9011292855bd02812d841a81507bd253100d470c10536d9246394340d854d5a07aa6e196c3b4ec508d9479a73a3720b5e69549826014d4d4b (by decide +kernel)) (s 146 (k2 6 9 23 0x332add73b51cda55f9494a503d0c78589ae7698f582cfadae72cd84514622f34a68a638d41a8963249281804aa8e0657bb8dafa32c16a84afad2024938358af46ecdc69664e6968c4b8d2d1351584d9e7418826b17244b73c701c5af92449c9a8bc89c452c7bb0751f45784a83129496795a0e31e2269272af7ac2b05ca3631e0ced65251060d7ac27934416150b1056332bdecd8e152c492910067431116c2256d5d19ef4c7887794dc26dc9ac43c362922b7a61240452fa066594e1b279057c72fb4b114c42581659d2fe39e6c8a65709ad9ba34b19eae5cd31325d4cd5ac5a144115754b2b4b0ac3254b0c7fd202db2a5a268088961581489226308f016d3c3c79994e12e9a3bfc92be9899291530e864563d06d4ac891cd86b126958dccad72a4f5a5b0c064aacd2516c0db141b66b19a079810c85342b498af7f85b9727897c563322b2b5075a56a7c8cc26dc45a4a4e4d9a072fac36a5e8dae0a5a7afd4b86cf6b61b2dec60b8ae78b61ad6c2226ccc464973595c15bb918bd5699cc2492f7a61972a01ebe4ed1d773f87d192570cd056d1898f25f4940ce39956835f874322936883519b46e654365307984c7055a4e400a50b4723947118735c58633e82873c79bc34b83a60b4366dcc8a4b54a83a5081b3406e79b12bc1b87b1e70d903bb186897ace6a51464505e24b8e49425b53 (by decide +kernel)) (k2 6 8 20 0x5a6538c626d49ab54a020336e5a91762e548dc780c92c15b8ecaad60a80c3a19143d20fc8d889529507a324bda8e5ea7298e9dc552b8ee465b83da0402a1a41f36430c80740868a063c7414f5e2b1051003b1e51c160b256b809d9057b997ea81b219a70e00b228aa7757c0da9c01040595929020d6462da82586dbcd74c27d3701544710644f48320bc5de0f36b092bea8370d9da419249c7a1cd3ad1b71cb54813504b41a6cca93f19340c91a55f4c414a4a0948f5914a82b347b4f50009cf8da04a2c7d20d86e1125584e1784401bc56450fc4161a89ca074c369b159f2d7a5e38aac74650329aacd1bcd4eef4745e253500b12fd30b7792424a4c404ccfd2dc525250d9695311abc921271916b4e2b (by decide +kernel))))))) (s 99 (k2 6 9 23 0x227c9554cc0b45c626b1790cf164f41985b1a464ea5ad408dea0e200aeaf0a32488edfa9c98904adc1048157088494ecec7737c8d844c0edfa8af2d61431ab35c89d0b291882afb060b27deca28941ca157fd4f088148498c2b8281ded11659514adde82bd2f56d58f1952cfa2c81101530585e6627314c5f5b40a694e350093a3195e3aa9be1052c9e9f3002be53d20d2be883aa918b0ac16d5696278794563342b90eb06c4aba100e96d742f062c56a35262b91e6c57744543bcd93058319af0f250434a9483852715b404dd9e8c13e910e0b907a0027a7f5f272e082e879d7ca6d81c02e23221b207296a0a5e6846fccaac83ca150153cac39b2869f7b05c8a622215f4ea781c0ac46aceb691166b856fb497c915381bacb04422f29a86394a315bb713904b4e42795b5505f4725aead004d1e37169cb4b08b9bf1eb01fa53b817500c11f78afd3c9224d08b7529f694965ea70111c6b580d9209a14ea9a216b5150385d3caf0e61fcac1bce4f27a96451f7d38720057a75990c6fa64b222c9785169e4d1f409e25920e15a793e88424427344cf10664d5eacc1f301b812f9a113b1fed72382bfe2d9fd4858374e45260e9ec0338242d201515bcd3e28daca224b2282a086362e369145f748c30049e32dd08be62ef022b0a3594560cb6f0f6450c41188b3108af4f51119089b934bd95c8fc40f580c0b (by decide +kernel)) (s 105 (s 95 (k2 6 7 20 0x767a8af44f56d20aa2d6e0ea9215d997554521b3f8d4400fb44356b020eda67c37097407e2692d013ab8db17b3369070307785791f83abc1b212bdecf2ac0830e0364b5a54a692c7f2c1d30d8cc22d5fe612c86f0fe4a11ee70895e5d580d59cad02e54daf003020ea8ac5a14c96857a3 (by decide +kernel)) (s 79 (k2 6 8 22 0x212e0876b01914a376ad964ca5aaa4e28dd6734b065aad01e29900084aca366b9d6e1452c86888520c4309082119916520c0aae4b5d61075714c7816334d9bb579344e0518995b4361f3f3906608aa8a84a961503f5b55b694c5a400c521b3cf150cf9309c08ccd9d47dcd69028c4415e98142256b10296babada039c90418336451d7498e533a8a32d0f306c900d6470c106c4107180ab45316acfb39401d5822af6853dda57c0b26b1c11450530551042579d97490af4cd6493560b2624194641eee579330c66b6500460b779641caa456ace7394e4aa5c41d33e819813 (by decide +kernel)) (s 85 (k2 6 8 19 0x19729839297d73202075b276fd9526020c5a916d02590319975f5c05a601cbe28080e791230a9f4818fdb6481883864a41bb3808981229e9f4cc41959b2abdaa4a9273840d22d92a5e5013814b5f57ce938c22b252da29bc5e47cd54e8b4a40046c391a7df69e8a5604ee7b3085d664fba90f368821233ee32dd405222fc9b8d824d149644166b17616bc9468f007834acd68335894ec920dbb464527a08e68e7b314974b37870bc5400924d48124466ab4072ac3280957ed009a20f0becad7fbf985481cbe12d0085de192e84053d7a490523a4d300e4050beb4afab (by decide +kernel)) (k2 6 9 24 0x1aae5ec70d0e0f3845e8cc3f4888ef9e2b734813da01aed5e2d0fbad7929814325dbec72e146a92eac2fa82452e5a889e9d50325ae5ee92fc201d30338340b940e5f08198133615213d41df04f3cbfad01e46b5cac88968b414fb6b9e3cf2662100eacd91c25c1a2f5051ab0767aa48d81cc88f9b48aceb5665592d3ee1cb3cd84b5c88b0454370a3bfcb29698959e4d6a408cd2666d0feaa5a8181109fac0ea9241e108a4c4c343f36dfae9965b8a395406609e117825466c4ec5a6e5d55a8f4a4bd3c816a114a03d107d493da11a19b21923306d111c874bace72454dd6d81180d986d460336194d23c79b4b5e99a2a941cc9b4454c962118816d3159f5675b0de5bacb615e724f3065632988018d9d65929364cb0241361c29d75ab262da22a63b36a556d99a6b1a803a5ece93ee713ad29b79f522d0108980e9e5b4a572754f52c554fad860b4abca64e57501ec94bc9d358bfa0a61b5839e6caa69228d96848cd984561d9a5663 (by decide +kernel))))) (s 117 (k2 6 8 23 0x3281ea4a630511464611695492e8a732c5b2327527189438319d61b628d34c2ac122f25f4a0a4ba231cba8c201929d40d59835c75704c98252625cbbd1198163b5cfa608d4a2e08ee9f8a4c28246287adc6d55864e10aa38d3262a003ea025a7aa628c1aa4ea2b046d6e655300092b310a0c604e966f81d5e9f2322521e6b4058aad07eaf01b1f855d2a32c9f8a169eb1cc04a6a971a45a33d407050b414a989663f1e0d34d31186404f4a28d2a4b26ac0979b0a9c49e1915704c364f52353f32af82732113cd4664bd5c1253350ab4c5590ce1cbd29865cd6b9a604d22d2d0a0663ecdf0c98c319cda22463cd72ee7568eb0c41603739b5e57444946b44115d756604b02cd485520a0ea1693205a5298a96e305bce9837ad4b (by decide +kernel)) (s 123 (k2 6 9 22 0x61aade58a45a89a846c5a81b115e6a8c5261deb46fc64b94709741ec988af2a28d811cb5c6ac59968d69d863a53134b40a77c167012e3f0868c39341596576eb2a8e444c4e34684fb259d2d1885eaac07196a11c842250979a5872a8840e68c9f855a67079012213d54894bb062d79aedd0c454826051e4b4b13f3028ba466210b0542309464c0b52d36a320ac8e861298a5691311842705d6849842c942fc12c891861d5097b9431190e9cbc043558c9423274cd3229f2044d5247dcf30304910b5a419570aa5f5857b985c6095394a2bd64e61726b7e09e1547308b3513dd248fc2e60fa20c15cb122be150451d73aa54a2256755bb34cc9111cd8292ba5a32212a9ff0e69934a07f7119f7048aaaeb079132a5e0555d233322166992415508815a551924885c96041c8d4044a4b01bdd567e6058133513b32015e05e39c43a1b20872d4c4a5f9971aef455aebe06db0a4fc366648e55591e6c40d21d10704637644db00b0c282d28d805e67815169b8446209e08d884feb (by decide +kernel)) (s 129 (k2 6 8 22 0x4ba1d509d4647590d2a15fd4209c9a406238a0aa47a8927d1d1e5086cf4735d4644a0279d44ac4d29aa7188463a642f423d12854d558e65990885689f043a7a40da2232157d4633489d089c0e00c09b47f15e2bc0073ab64d5049c6f5a96ac79b14ecaa30e19900cf423ae6d2bd0975a68c08f02b306e881a8c60d18383aa684943d604cf2c42bc1c6e19249d96269169570c805666442d1723d1574381149b8c7f2924a31378e3066cb5ead2915761bb5e4442261c2db4a96d1b312cc7d5e3 (by decide +kernel)) (k2 6 9 21 0x2aa0806015e91cc86f52ed9e6a30f224cb9fc089c9321a8a3732293aae9b1321a8de4883064ae276b73a849000d2be06459296212034670e930f495e00f9349439bac9668ec8046ab2d68cb849375a64da6ad3b0be753139cd9089fb569c300a60a193805ba4a3068ec89901d85672c2501c30092530490ed3bb7712c5a4a60b218ca9f8c95c42074231345a842a6a5d8db007a5109144a6301a00695f5442257710464eb4d9f504c1c80313f46c2212c0bf9b83690404b8da50d42510814fad1aadd3cca280f3a15e4a154d2e5b9049412d73834954e0882904d198d4b5606d56333b222092f408b9302d4211b862a9368305ed257d29347aaf472702bd08cc9afd2ac1104258130c980387128e29781b032441cc25a7e6d69455c6d5a2ae14fc61350beb2c0061b05c14253b4e8319902484b08955150313a725cf4aa0a426b454e0c8d6c1509110e42925d5a5992d25213a331a97353980641791710b884e029a761a145ad3911c18e2a69469918a29688845d4a53455f8f13a3485ce0c1e8e500d824610116566eb4e9344b888b45c8619550005be2d98373e445743175bc60662b350558133af2b7a (by decide +kernel)))))))))) (s 99 (s 88 (s 134 (k2 6 9 19 0x19a0d7831f9d2711c90ac978c40422c42ab31aa38113031c934464d5aed73c7805c08895ba6980496070c9a9e82bf28581e9cfa60f1a80844aadb992ef40ed1e0ed6ad8f046ad48495b264193eaece0a56a625060dcc78238660364fa3285cb209be10b84ebe5322e55657c2b26259a04220d1d70a7404222add20d654f153428cbde629b01a17b893ed39486d028eb24ed30100aaadb9e8d207370634a3367e48804a2abe32ecb1917832150a62c168d28cc725b0db1e24f19b878f20963c30df2e28b0844936e977a491483732672029daf6a981a7c288e01583e5d3eac19a9a38101143d1304659b232492832b015fa983b155471278f5c08b3963a80b42c9204f064346341b2d5142c62d9717a2c92f93e00de268046641590655115e09a7f16006c8c299298e06d35a8c0a925d0ac7b77e6ad8620c45ff00bb4e831593d5d7eacd95b7412e55ead13ca0c5a032b07c8004146305abca39d5863e0f389c3d073008cb803 (by decide +kernel)) (s 146 (k2 6 9 19 0x466e30d3ca9bd13a90251b1124d851d597095403098c483355bc6a83b2f7b946e01ee1d81ccb84ab4e281534edc1a41a24abb06a7661c1439970d4385c8a0120c067cf0b89bc4c5c34cb02664999a508abb542b5191880c22f04d3e5a541a8aa0c5a72ae910d805d907046f5180a517836cac4318a89b8033e623556d174c91a3f6d84ac117b703803307555b9322504d367d4838b4ba5261561aa5b2c34c540837340e1961598d62bcd8622261473264250b09d83592d41f4d6a96e0d4725ba468cbd70071fe58393c4f404cb265fc901d2d52fb008b5d4f4c42e10601ce4cb9522b4b323e60ac4f3c18c444540cc710717abc583867137caa976b85e6b228394399b9caa0045eaf11160ec7cb0caae26041a4c4a372ed6bb70617189a1441016810cba80b868baae48562ab50cce610b9934ab553d4721851b0ab8fb10c988269b02985c7d88647cc0803e18268012c966a0b20e517a42b78f0e4f2c8ca8189189130ad76ad6ea440e172280703 (by decide +kernel)) (s 138 (k2 6 8 22 0x3e4d6f165c80aa544ad04ccaf3aed62c56907af24ac3d7200d693128e0b31ac50c4aa26791da04b2c56e3e1ab25124d26e17332881674285e635647cf2c29aad0419268894a3ab39a345c015587f0ed38790e24a5ab16baaa000c1e4a016c00250fe20fa90b94ef0987dfcaaad607862a163da4254789a0ec0115b0e13e4b4a21f3a9018df6a1717915106516754791150a21aaab5b1b0e40558db8df42a214d2838de5129691769ce307ac6133290b8bf28ad946a2b44b3098e0de0995c3c90b95077356b1a60b94c482a1c34efb48413d634cac4c1686a050b185cab035cacc48c29be672e0698882d285565014c09c12a89d5993 (by decide +kernel)) (k2 6 9 21 0xc42bd500ae41eb43dbc266f135781a6a004e7991491255c824a31a150d0a8bc6b2fe15c0a645e12ab03e10b0358a64406a45516823609147a60d4e20ac6164414df80b855c42f15680b25d70c602820fd70b89168a40243944444222e0a2198d493a66384b2d04aacab2a61137311ba16fc2d7483c8b80d0f7f0fc8a01d7256f4d6a23d43687dd461fc18683c1c8d6c9d537024aae18d12b45c838537dad40593f28d501a86334b54880f5940a705c248b872b4493ca8d44b638a58c11f6511f73125c44185f6c79bf210047a20a63114eb27e8ae5b36af1f2d55949f19ae644a3c1cedc28044dc6064159a481a3cad05516c5b4e1ce6c9c5861cceb9492f624b212069954592d40c29f566a07b022d54640b654560fbb72aaf3051938c1972a6ad02d71a76e58a23e721d321eb8013604dd02fa072c709a4b0f86585325b18992e018d064cc93e7815ca2500569001541a87974ca92fd498c7708333acdca1efe166b73ae34dca5d38033c496aae1eb290634cb3c48229b95545242b4694679fe49e832b140107fc6c3c19b3 (by decide +kernel))))) (s 82 (s 69 (k2 6 9 22 0x129104f4524eada062e4737b0ca2a084421444cf26d10720864409bed20f92410ea4bae00c91929170e20e10aa400ca26d1d6461197130061002724164dc94c51039545cde6e68f22cd2c3bada52d6174620bdacd9099e0119431088b54980cc93b42e41596d19ca9d23213058aa006684e5cb3c4cee400ca4b8ef724d06f757c1196a638490688822d4f99974447d507c720717be90c3511118c79a651b3b2dc981da4cbbddf18f640cc2b0488c39697095ba603c508cd8bd24b943e8f32c6a41833a2f54021a919c46cd76a88ca33867023ce4011951f5859df05ba99fa549e06cdd6680cde68e623c620b91d8fd235610fca2384b97750bc33cc8b0344119ae50a89ce7c86b4a888c8ab2c925c72716928dcb0e2c2eaf28451219e435ea41cb65ab47c2034559c80382d131a282519435cd831a8366cb54694541ea4423c91290c6930c8033d1be6c9691244f8842f3690831208f04911c865d0b46fd0f0ab69182248dbf88347b499a111744cb93b60827e19ad3668a6798d286429113289a810e5825d5ab0220220b46893ca0d5890293b5594f28550e6df324fa84b5c8c21014b3208cd2b (by decide +kernel)) (k2 6 9 21 0x4dea4a9659cca0b99c81258688b082099717955ae4d9148cb0bcb2ed6c03328d8bdcc68c268d00d227a486134d87cb1f13048724aa88485e324d90422c7eb4f905f4715d0db2f1440272b47652395ca40730a7458246889449e59765a9cc4ad9344a0446a8ae73855c2211e7abaa4dfe3acb6c33c3d51732eacb6e98a22430793cf4c7187896a695824eb47836cad8e4426e41106f37dbad1d0d112c87c4104b1f566c7db0524b4344ce2361646a811514568e668c74972308b8d31dc88aaa46b4398f96311d6daa724b20bd911741978b642266301864f84ddb639711387c72633a088c86200c96d9677c401cd786b54803479a31e6871ca2904b33600d44e4191439da222c33b881ddd33cfae09ab618b5a5682cb25e26d032288a0918bc4043c48813647135daa4e2457a4ab48b87301b5de40530493623c2f96a68a0c76302c66977265d018418f4473c78d52b4c900ca2117cbe9a21f269459d693ed017c7adab1a67197ab2d74e432c172840cb4889d916db2e2f22044d4c96aa668e2224d36da65933bfea549114ca683ca2c46f13b2a08cf9264f9723d3718683eac56bdf641c060de65aa0dd2a56fb31cc1cd2c540197d68ca05972691d482c80c8988e13a1ac1ef863e9681e653aa89c29223c6920ce9eb2daf5443be2839a24a4614df3f46dc929c724603341d4140251a65e291129b325466a08998c2b (by decide +kernel))) (s 112 (k2 6 9 21 0x1934187c16e51acfa971a91191355322bd4a1201668002932c4bf0c8bdcc9cb47e31a1da80c8c5150b50872dc85717dd204600deb852a4a9528b92485744deb9d8e8b65b44bb4731905bd1110050d6bd2657be838226f0cb4b43b11344038e438903a78fd5d3206803a0e70c20a63910b1c60ec7aa452529eae552859d9c9406f48ce46c9ca32b0c3ce2626aeac04b5e9061962de6502feaa67234eb434f1a270d554652df48168562c5afcb8d2a1f4e7c5fe096aaead84541c0b119a0d1f26b9e4061d5924896faf56913975911035494d371ab4c161330232852cd11844d882bb198dd42f3e2d4d0684011a32993f0403372f2833743002c13329f95c520f0882216916735c860ca3800920047342292f06234c1572631c184449b3c968399b840dd491f72a62b4682c11f4e58a669849462c98a5385632664921c16295bed24d9f88465f2501f0c9a08609a222316736682c8af5355dd9ade8b40b02a28af02d3e1920980648f208a8641620ec7c35596e4465bc49e052001638c80ba31191041250b0868cc0b (by decide +kernel)) (s 79 (s 130 (k2 6 8 20 0xc5ba5ad22d10130691d3ec452d8798655389a3541059850d2d22d8cb55ca1f00387a728acb24c1645f61686bf2d198a55d16512c2315e96519d458b435f82cdf26ce14342de4a72348c16780a31bd60db65d0f861c05f61691261c25701660434c56d136915cb39caf1f8c79a0828d61a89768b544764d2496815c3fac12606a8b0a2868096a41a4e2dae5c2e4783015bb118a31c42018b4b38b3a1e27734c320a1a712d65395b17a3206b5e7cdf1a2745b459f9eaac6cb45bd92d6c37cd9453b365af405e28ad5aeaa294783 (by decide +kernel)) (s 136 (k2 6 8 21 0x1b98a3842e29a2d502224bb38941868cf4a329324ccbe523811920b54caf2fc62216c90c96435a4a0c7aa39709e1be4f924022339219a85d2c8163149147458a5692308851b6e83cbbd0b81aef0f319b1e924ce38ea2c42b143226bfc621cab6b571417321a43fb815f956a400b07c214229dc0250c3c2c1d2321a5a02a034e1f26a880d21f4040031259538ce530b3d54464ed22aa1376195e455d8e100181f94088a9f8e48412d160d00b867913d56dac0aa00d748460454f0b82cd23580126415f00872c67ac01a3703295602620680390d20be922b5712dbe95928d0b7ad92c902f7234be1105663c395cf4c2155339c0084525833 (by decide +kernel)) (k2 6 9 20 0x21ebb05829221a4135aa63d327e880b1a819f88cb87e106a20a4075497060ec0a1162219cadeac20040089689c402100a48dd915aed42827d7165633af30ec32e8d1530fbbb312a4623d530c988cb2b4d5e3af42a20645954be11e0ba63a45834b56b9e8b905c3304cdd468aa35a58b5964994c21dd3a459c564f434f195304f9f4b599aa483ae19263983a671571468909628ae30dae122c1a053d53216dd51003d533c5e428f54cf16464cf99922609f461c6d1d94c7a0115a34c95a1523f0f5142ce1654f13e01228f54c51b2a819bf4ca01d5d11164170402b9f75e2cb8e116eca61536bd2fcb4628d1ee29ae031c5579286a23295c2eba9a6d54d386adf1933c519d000433cd5310d18a02c9a39ed40cfadf2294e66585647005276ae58600f066925b94c4e3e81060a7540c73daa98935c51c19c5558d32a8e8868cc42aacda02058c302c259a1421cd3d66914141054f067342823a90acbe93062550118e5b84ba02066459cd0187d92888aaa870d49cadc16434e288fbcd266b5251162a7409167e4a20155c3c78f4cb2ae51603074a3049d00b593817b33e10f56f5e7c1a5a60af8b4e3d935381671b5096894d4c298545a5183f1f9763 (by decide +kernel)))) (k2 6 9 20 0x578c415c72a0a56be8f4e5907da97880a22ff22c0afa13c8d5aa225702cc16609984de2007c304c8aba1a15314a8d95818725706821a9b5c24cbfd268606975f9fa6208d481403402f09722439f4ccbf5e3e1153fcbb080511e54dad4697e5a32145995eadc82c1834a4953ca9586a0afa7cf0b10492a2308e3431b7c32c58a34b86698e5b2ca684926d2cc68a3788342a21287e7a5259825b9464a4510dc99b4e5aab023d2768cb300c14e1615a0fd323d529061497d7c9da8a4e113466055a4c0107a916933458f47df83532878232da7dda9341618c52f4c0c383ef835ad40265bd10b3030cf1a66cc92034833c59178c95004d1b6cd099fe419c4008cc868c3389a99a416a618b49e190b0c4d029a88cd1e22a644f071973c19f5aadb3fb9fd5046922dc98aee81509c8c634ae74b49b8d16ae858299e01e47c349a4dfb6df208a046cb4294130c4100570a9e0fcb050639ee9ba16752179fc3ecc9030c1510929a9c078208b952a3930b296e4569ae115d10c460ff28cd498ad1e39193885f4d3c8a038eab5a31d45f0724a680378bf2bbe288996d8250c1b68be928a6a180044f07f46cf52845496106aefa3780091e251800980c23f57d18d967ecc2e5541e5380c8221e0d0763 (by decide +kernel)))))) (s 129 (s 88 (s 146 (k2 6 9 21 0x196b370ae5d62021a65ceb3e66457d9188130178644b4b8c483f8f5cf0066095aa02800c98ac738344ef0af401acd23c00618bd1e29931628cb86b5bc71346026e915681b302806bd6922546370651cf0683399941dcc193b77a81549b5c64a6cd22ac072498558a31d701558089a02b1ae4685436a966d712961ea697b8d781be91c3498ea12ca153d66de1a2db0747cfcb45ba04b83089c6c995f2cc9dc77e8355ce1e4648cc1eac11196928d57f961496cc6acd7822d6270659d31a7cb05e28e98943891bd51cf2de49e8028269d19029c40c05650ae97cea8e5e7d8ab989073b09347be03506651850d37e859b03506ac3965b8e20b4c713335008a39bcfcb4db432b8be03b4a9742cc47b10abc9d4899933e68f931190e9d166b5069e66c51d3d1560297f985e4cb48b7f2b9e504cab6a46f153b100734e44d5a00eb3e72584dd20e4515ec4d15409aa6200e1a2d09c3e48d388a6d7321ce8de2be2923451457c98a15e84e0643506bb20211799d0c8c487a9aff3f91aee86a3462069d4308b6971340664d99813 (by decide +kernel)) (s 134 (k2 6 8 22 0x114887b4e9798f34916783cd222356747a15b44b5c7ba5308f4aa4d6a9b20111a9e14312d719a80c944b5f4782a742a9259268808749a018c4054253a58ea0d40015493d88d9c6741b9b0dd20283a405092d290397284cabf097ca0d4c2bc357ab02af2ad1e2690b0daa348444dca81b680d491ab421e3109663ccb551e630bc327c48da80a602a8f32005554949a24d9642d1e12274943035c4dba1159ee22a1248fc2892f067b4b9baf2c1d7859838ec6220ccc13475e132bd694aa4266922cc4b3c5492ef54442c32d57d0c78c0546ac7394e3e386186df63258f238aa2a7095217e30497aa5c1efa036c930660024264f47a211cd87ca65ca8f43c900cc085e08b0dad421edd0ac3e44c43cf0258d3 (by decide +kernel)) (s 130 (k2 6 7 20 0x11b89ab82442353998cc26aca2e2026e34d51e74b799fc1e797b9f56e3b243d7d06998f56e072478cb8d499a4ca03c92ca9b4d064234d09691a7d168f9a0c600c9a2ff06915404b (by decide +kernel)) (k2 6 9 22 0x188540d2d10a5ccc11e02e35d096e86a300ba2d9e0f6c800143cf1452cb07463ea2e166690990da23a7678203cd6482a1a645e2e068b88442aaa2651a68332759821f0ab4511ed8a1a90e36a051209e6431a1226ef07934c4e174f0d4507b7c312d58aaa2915c31c25579d32f34cc127c96648f9360878c69ccd9ad276184268445c8d925f69ae3f8616761922c9515723863c2b5e97239390bcb8e209e17894d0f5a59044d50e619b11d58711465d10670366dc2b5da50f98d3dcd1e84e1a262b000c79c6a82168365b045ad7486e211400c3f79346096db80b122fb21f2bc645ebc36a60ca9d2f0923232b30eb6e2062d5bd7970972d3b30206291c0f084844c937d6b8f704086d962a1d7b388010093336cf862e07412a2745bed660d20708b504091c12966907092a23328bd5508598f5be30cb17a36a6a833ca885c8115f4f3cb10b814200615709910f6637289e72e0d35006b54adcc22e166b1e4743ad53e7b11462400cae2d1d1d0c68425a438151984b5068e0cc2115cab8c1d1266a023c74826021e5c339d484ed6b91401890603cb83a663a2cf9f8d12252a80412f22492f79babc08440f815edd889698419675f68518c19081e332ea6f89a6e564a9784daaa8b7619764c0c8ce0820dd3acb6789a3a3b344f2b82485a659824eac94aadba0c18658b438b6590c923cf5434752474400b6f6bb37a6d26b3182d86e1447dbc0ab3084c09933 (by decide +kernel))))) (s 130 (s 97 (k2 6 7 14 0xb360e81464c3ed6e73ca78b952ca4e6ec21d0311b54b0ab9a32bf93a6cf0b0c2d13107950335ba080b28f720a44ba979c9ac16b977989459c6afccb05382e30710585acfbe1679260e54793d2d1d049c0f96d5eb0e4d62334dd61b459c50730a06fe53034a1cd5d1d2f4341609784e8a8c3ba2a21a33 (by decide +kernel)) (s 79 (k2 6 9 20 0x2d72bda70afbd50aae349297d09704ba52709f59cf2478ac37d5a76a4bd860143260973920d009bc5690d7f2cbb84fe17188d43cb143fa5a62cd16d3a8c1e15192c3712d22ad2d3412ce87d18ed269de7d24bb4ed71f452df2866a30a9632879d2d92faf570fa2318a2c31e39af2c6bb041e2702fabc68596286c37cb05cc9305a15385a54dae2d402a73c3d0d6f75251e589634cb2791638bbdc43c7a321061a7a7c52d3edf6a0994d514547c6db347c81942a5e5712801eb8b5204e1ec049a8a9ebcb1ae8b576b9530ca05fbc4a07228b4030fa249b2594dbe19e07f596dda4605e3435c142f91bb0e6b828fd714b16515d4e6c40e862334c9ea283e479479d0d228a14b29d7f4795cde5adc2f3ff249e518854d547985e5a2d37c9aae9258a6e36508362a706b5a3e0d7c2de9408f737c5226282a3d5d783 (by decide +kernel)) (k2 6 9 20 0x1321102ff0d4baa05527d5faf21218f556bc88780196693241e55369d8f472693d2962435ba0e352484a942f3516645fd2921af595955220f2eb4b52d19ca2c125e75498665d2b1249c6d0800e47e9ca12f4e93511925e3aa35aac125eb7c9631a60a8342b7a093d44859a96297a7276ac88209a4f884835d0318a4680189213ee9898013144416e1932ea868c4930c43d51735a645845fd2ba460df4912da0be06a321934bad2c0296424e644a24e2326d2304a6858428b3e0f74888c13d51384179447c1cc8c185ea329b0c5079a2ca8698a45265d12a58600a9404d8a91342dc0152a719549a7d197402b319d34728d49c7229f4427f0e9166e056a30e837993886782ac80ad138d3d21ed1bfc392a888e3ea827148c78890c9c4e28a323c318d0f68b31bcd6917aa7f3c7b2ebfa3da2dea8a32032a1901cdd24f51c5335ab12ad47138a21a08f07631495352461e27a062eb99e1e9a53c4b2426b491323b8cc3aa7a5e57255855e5e802462b456f13a2c4623552b4d4825d4006a633caa7a5000c3ca04e7229f4b5ccbaec269f20cfc84774195075e28d4a5e543e928404b1664b05f9994e0009129d1d2c712ab92a5cd142a893070b523a015de4caf3794f751e129643a3d0ab54b07a0976a465a8228233ba448962ccc703 (by decide +kernel)))) (s 95 (k2 6 9 25 0x3a6aa791c2a1d15450d628e86869b2af78615280268b468a2a84bb8f3445a4ba8fc21a6b00843426d4906a840120a6a860544b4697bd7318d485e3824c0ab4602408ca6f81a384aec20915d51402464b3108a8201039ac9a4d33109b2689c41a46693a83841984b4c808414918d4e38a09305ee8bd515e4e2157a3012149e978126f56010cc9aa5f3cd708e116822729545b08f45b329234c4455e6f36cf00d7a3a55ee3421d15a77a1d39128b400cb21a647435c43334b054e653872c508f4fe94654d11d1ee4e6194d604e420d33a0f6df38e411e89b658a5c8f0546664b2ec714914745547b87269011988342f9234d4e220b227168c895a8e75a60199ee05f88b494d2aa2ac0065397545cb3c4c903d374b9c49d2806b325af2691568c470b934809e0480592d4ab844a29824492deb364d18951723ab15bd564d10c32a8724352c96f111ea83f7920b8907fb34d25908ba30f9d164b51824f20f06f201cf553ba3048bdc874aa0eaaa4708b3510a2c1220e6523e093ab69b5e46b488eb21a45581342703cc900ca962534d42bd8128e7cccf2c9fc261909ecb2310b8e436832243a7a4f7f21bc05e0780ab50d990245440c9000e96ebcba8b8c0c94596d3ef49101cc6f9a431459188b3524fbc021d1ee48ac2d265bb4236877c1f480b902ad099d3 (by decide +kernel)) (s 123 (k2 6 9 26 0x18da8d75aa270ba9035ac625292c20bed7452566b0881505982d8a864524aa8ab14dae20dc179e8e54843adf689cae6109069a4026db728c684fd449744303092aa14b81aaa6145828ae2ad6517821276a64f9c6939c069e1557d68cb6ad1a828aa8882134da63b1fac9f08a82442925e565488cac85745aa95616532655c8d42cd0b5531def70954be502ac1e395ed70b108b94479fac5321388cb60d50c76c1721d342c02623d1ee484534e3b6d469cf0ab95ca11459315227126e4998133084d074a2525274cc961301a74053809880c72a35e42d108e1461e5d7826265a968996b8c741088fc2c05c41a36daa42e650986109f53a1a4dd831229a4240364694d792297cdc95433548c98aeb82547b9266f9ecfa3c855a170b63847e6549aa813119892f028f8a056fd508a0520c59f25542f8655596a223e46649cbbeb0bbed1146d18131e501182c1712d08a479304bb8e44293448a398759321d27114b9015a26ef68b21570ba70a1238129e0b331ba50ea33254a0c2ad50426849a3354e7109d499d65af301c52645c251839a5f7a8a2755035ad2708940b6d101311a1381e67798712120d2968d339cc12402cf14c9a9488cc390320926582314a428020d319a8dc49c0a59abbc8338242ce8bac824082c6bd6bd179cae70427e345824ccbb108b5e698cca326836ef815cc1325a0319d3 (by decide +kernel)) (s 81 (s 100 (k2 6 8 19 0x62d4a0cd622d312e8599419885a5796bcd3ca0496895af34f2b6e94ba60da9d4d95163ca6927b82bead7eaf270c4c479980a5f325c266936028b01423f23270c15c29137524318b14c8c055d6d8857aeb3bcd4e94655f30f03a8817156a88164ce23003030142ce4623555878cf22e1371da8423ae75b6cf0f23885c480866602d7be21233a4d9e19c579485867ba0120794861e64c8a5340a32e1e6782ab0dc08e6b0501346a0500d2a9a40ce470298431182ce9234c4b (by decide +kernel)) (s 82 (k2 6 9 22 0x9a4795570e944f1009264c899be762ab45711321c2248bd0a9d024df6f14724b12866ac83389705372411fc0493224c397cd69c570a3595557588f40b48e0f08481250d12117cf81fd9a092f320621032eaa08042664a45f1201149aa9f06f412c609120968fab41b64129a2a221d2330c952f726483a7160887b448a37445604c469b684f2684bbc9f3e433b62e934aa095437d05f8ce9a68dabcc90466cb77980add1851507179daad0a98071792de8685644c1678bc9a42a265205a1f3a86a0824231b22d2081f8899558f96d7ea801349955b14884115690523e1108d1871c62cd56e97502380b70e09268e8a80690e13a4e7591dc544b9381c02614ab78753720b8ee120b70e2814a304815640e10ca979b4d219cb50af29a0ee5222c4995c26889a13 (by decide +kernel)) (k2 6 9 22 0xca34c1b9be6291a070b690e59d644708228c115b95e38e02cd1469e8f735deef8a2490f82130780e400b259af0976b8845259821488565be51015c29539ac96f9c47e538e20be0c6a47d3e46bf81ac1d424c67a37b4bb5f34e582e59a697785f2f35ca700847b4db1534e3166caa3d1aa44651d273722199a3b4f776aaa112cd09a0d4946e021b5cd104ca357170a5522a635ee7290b851181961e585515e3aa21a948a21ba91ff5c67c10fa4e78a72cf0b7754ca10d0f1870167a3481969c4cdf188239ad16835ccfb91213508a095175f012160d51186e4989cc468fcb1c8930f5c9e4816186668d352a6ccd3f5114578c293883b1daf5288629351f229795559ba665976f85c4667c49addcaa08cdd1baf57cb862cfaac6ea2cc034e0bc924a6ab64814578770b79e11fe424ea26110c25105931498158088946ad7884ff360ca87e45234ea28ce2c78c8b05b69caaa0538ec28006575b24a9c3ac8b2a8140302330c915d004622e0598d333d1f53 (by decide +kernel)))) (s 74 (k2 6 9 22 0x3f26bac91980468152c72210b168c153fa51ae24e6a5451bab80d684bc1ccb75a1d1469a705452d98140d1129c1c0d3fa21e34b024aad511abab4fc1a77638202c25be0d740d3d3c587b45234dc450eac68e0e464b4ab4f160e428593cc16331e2343001d6f04e2f2c38fa0d059a2a5a53027968916212f2789c5a2678a11b481d05505e2100c6b10390a02c2e0906814e26bc1e9a11c46024c170eb005f61c0d720eba5e32623806a4654f468e36c2af15e82cc49b494d07e961559988c8f11a5e251c3532cb7dafc797ca940248a4d002789a5e0b3704382103e5b13126da8a44e2212a7c908397982859af128e0ab553833ad83404c99d1110a0ee3b74156836bcca3392703a5b0c81558943143b724b79fc5230eb23c63c61dd09153fcb334cad3482a97c71c55b025234531a33ea635d621a582057cd155e857d800e129a4dae2aa504b9a4134319d3 (by decide +kernel)) (k2 6 9 25 0x7b74f161500b6509a6110f0ea4cf00049d4f93b48c53d954aa6d816654a3a05374fb618d09aae5212c314d6337c8a3081ad244b330166b9b43e0a3694bb662a92895ca0af6382216696eae28333a98d335a7cb6146321ad766c24852f4da92a1c91e6d0319a916b05834fc7a3b54ae2921d5342491a1140a409820c97d4636dba48ce4871c430cb88c492782524e82944d0422f93495c7134a34b54ad05998e934916fcc20842381934e286a494d1c8a4f4b094c521c204c9a0221381d514d5084024023cd45847e512b80307372815cc2135ed7258166e918b0a759a04e408fcb6da2de49bbdd24e84faf2ea78a65a9c652b827c043c253aa035c6aca44f9ee42b2a382cf0452ce6314a9cc0f269098e54fa0e000b0492bc945332c784531ba8df74f486470b925e247d4ca9913 (by decide +kernel)))))))) (s 134 (s 69 (s 100 (k2 6 9 23 0x968f0997454600b0cda10e78f3af36053e4b85404e7f12560441ac7bfc8a5703b2d14d04140d6cdd051d65dc29fc02449df44b5d799809a645443429b2633af1bb04499cca785495dd3d31263b6ffa5c765d3132a20d52190c2d38c877fe1800ec4ad0b3cc1c6b33b9713cce4110a2f68d9ce390a9614a684cff92ccf3c4841cd018afe81101d213b30675952208236371410d5823671370b92951872ef76951d4bec978130f133a89297c93c4ff018351c0e088a007621150a9f9a91d2059184292fb011b9b9625a3606b08a3bb726430e69300070484253249b0425039556412b60022272c28ca8d4829fc480e8d81c42f0394a9093a828e20a79341a113d3344a28704138448251b0c3e625e90002c5712c08755031668770a30de6020604f0b0eee17f4a0fa1bc121d433a8b80509a2770e84b880e08dee15368699c2e61e8630d695931cb2c0e0cef4a1975badee00d86282a7442cda43ce900f0b120ae33b78f7c997421682d86fd1a9cd2c06e92d334ec63370ac855b884802d3a89974e451c31cbd49d1338849c293ab08281c0278b044c948970e2923974c0b9dc82ea6e70b60981704bd561040cc77bb432036792b8230a40a3968891b06968c30b81a2c0b9046c060d28a18432a91b0d4a0a02a0125e01720e02ac1f0d834ccc0103491b0d7e253c2f115a64303445a5452a0636b20c1ab2db00d81442ef50526021b8bcdd4f8343282109e087a624f3365a78fca284ed2a9c1022190f21880a992738012b42e52e24e0ce6b (by decide +kernel)) (s 112 (k2 6 8 17 0x325c8335468713839979b9129b8852005d88143528f943315b5384da092bb8e22a22400a4a95ea6212824a80034688959284064c463f19a8d693b02960c08a0cb40a98aa5645db24148040139418928cb9182dc24cf18704e38892238bab62e49224054e2fe1931bad7025da1c7102c842a90894c3c04dcc49b2cb762e6108a201de9374685e2a463c5882c2173463034ae8b (by decide +kernel)) (s 82 (k2 6 9 21 0x842a08e400eb61c696550c3e3a4392310e033d53248626970cc4c88039e322c72c0db9ac10a819b536a0b4843486b8066437c9c1129aa25c47cb0e28b1ac150907d04a0b13c5f8df6fd04b06f170ccca59a4da2d24d35051812e02e34167181edba82e2c06810575187a030968be19e91eb2388231b51c980891dab0827a69240500cc9badb5a3f0839809a9480e23d2530534610cd44242b91aad0bcf894b29a006392644c1623a4cbc61343874c4724b7222ef03439647403d265b05a45a0d5b34032478996e84f12e088f4cc9a8dd25e3d006832aba232b2d4d9512109b64464b5714a749b7896a486724f13a4a28a215d0188302669da2f2cac1f02a692873156363cd0a787044e104e922de6cf269a8c374ed0283997330034c4b7c21cdb4b22ac4436411a5860349b65859b5a824b5c94f63568706079db24b88364121096eb60ab665b8e4c22e072c033823620e8789961d6903101b1a843 (by decide +kernel)) (k2 6 9 20 0x5be09fc1682a34c2c9ba8461d434027a37007e70b626234484bbb11669c90b19a55fc7661695a3c2aa68a86a0b8925016e669a8c396bd1696598ca9c8fce9c4faa1a9aba7643232e033e526c14d4c05b529aa5386391ec75d3e19840ce54b8c1a84b8a5b8d31517a340b3284c3ac53c81c4e35184133291eca1a6d0220f98263a703f059c91e71a0ac7092a08ebce59a19f1769f38160cc9d369761812824a6a0f685691800058d1137591e06b45a4486f113aa086929a6d9e0d054d228640309ac7b924782aed4e86fcec6534f6c82a30aae034d40e5d4f9a34207128a06b32f0a3714c9a4d4c4a29e1a92a88ab4a892571ac89d4d82500434994a7a0d2d43cba00c86a95a3538f043b5b93584d4618aa11803269a8c09385a3492113d835a1a8a98798a212e866ce544841ba969a730a06bca850a9c1810b491cd0ad0144cc45a64cc91981ae332ddf91461b579bd9220a194464a0d9e33c99432440d24f8eaa8b45ba47212d109392460375a7cc2d2d0840cd6550d00b21fe5d468d50470845e51316a932e165bbdc268c9680c91c2428b8a5b344c500673f27cd18d22489680c91986658e862b55a4340de4691d864f4b5d23b24611786435b20d5436384ca22064e442d2d2156ada6544a4d206735f802683 (by decide +kernel))))) (s 87 (s 79 (k2 6 8 16 0x25224044490d271acbe31019ca408e4ec923a1282f69c6f50ca8bd3452ce09c68f3e50651416d0150d46ab780a50589727b4a00988e531dd4817de58bb0ed449f2a515b95605b4834495971d0021571c4e8beaed6e6b02a63cc3d18199f790a3be0f84c49464c22b355a94e36b89291a104584605c81f092a2eb3410e6b035661e212a0b0a64af46249287ca8200482e19b554cd70b8009a022a62060d233524540cbbc298c12310d293052b48e4ea60dd0ab88a8fc1e4d70f0418959e0f52e4505986b94a9320cd420cd408c8e8831570506ccd48b4b355506303651128731578089598d3 (by decide +kernel)) (s 84 (k2 6 7 15 0x1d5d708cfba17018f48322601a59a340208b2e33a6d4c9a740086a892c6cb3452bda66b356c72691d270c949ca649588f12a47a54e9292564180530640d1588006d4a1cb101006a7565ce596166b604db640e6847b4f48e6fb1b2025875a50d310535500147080e9356c45c35331ab3 (by decide +kernel)) (s 74 (k2 6 8 20 0x62ef34fa0e51cea2b069004d5275102b206493a1a1252256d208e751c8b690464f1e0163048190408f3c63186bcc692b69f9b93b5948935206d8caf50a2ef3031845f4a125271b4d63bd38e221b4e4400365126518b6a820560169973c115e0185dab9368698a892855f5743686bd15706083225aaf2c60a9308a8c3a980d92be611d4d0128d725200d840ef680e094b61de34c4acc298aed591c15e3aaad3f26d538e2f02bec4e516b0866b43b1ded3abda0443bdb55b12b31a67b4004da2ea1d5880c375bc922613ea0bfce948ab7218d96a52c822d20594b0692a00fa98289041512866f0c68c43c45c63f356783 (by decide +kernel)) (k2 6 9 23 0x1735c490480f62353c1d031c855346cb9bb4a5a861ac41aed54f7227286850aa95c814c27a0add80c1ade690ce98e5c9d4942534dc026a11740236a889ec3ae250c40a0480cf95c875ec206cec689abec10629521d2ae4542395c18521360eb85641886b566e34ab1d12e525d3912826bd090e9a843c0f15837b1da9ce3d4ac301bc56d6c25313c23a76a2f9c9c44a2262385ac1eb080a6829da7419c0cf2c2d8c4f46af4a5f8ecd9ec2117063d491569c02d1bb4431531ac3a8e5cd1e448c20774c492c21580a4d4cd64b88f6957041b6028c72f5b931191002cc928222229071392352a3bd1138dc123514845637e2b02f3daf42471ca48729158f405daaf1a9d43a1072157192044b3956da4003eae26950e409c00226044c55ebbda940204ebe1ec4019d416c92a0f2d8838310dec082b3554a61240e05f3444e14805030a7a3466fd13b887044a5b159348a35214a0e8d8c381061aea6cf00f7155bd0d354f85a27276b156d0610e36270b33118614b9b67ead5815f2b12a6f8122a633b5374c432fd4f0a41222c438f59037596411e0d4b33f045b2c855b483444f6938a00653768694786a62883ab60d2b3521b0185598f4b (by decide +kernel))))) (s 81 (s 79 (k2 6 9 21 0x296e8d65bbf359b6496fec218d315658f8a05071958f0e500adb2812a9807690612ea0e0978e3170cf94807382535668a99a1903668a8594a0141caa70a563c3954e094ec75354f020d63381447e51089c024920d3610c6683319b05c6f629b3884704e1d7359b54ba160cada5188f582044c3c6372da140cd920c02490eb705ce59be5c05100542c48bc4a060737ca9736717712412f96c1d27280f1859355d5538182d9e1202755d721fa70cac050f215e80d00901c591d7578c690fb5e972a834c6ef4aa1434b1091a500278f15c0527206b4f168dec6e3f83884f4fc92eae15e9681535890933cc04275113d554944d42c435e4b44baa45324910159271c0831a478a50024261489f1606983341a2af2e82a841013e0948112b03914d40274960b329614c06bd10507504b3d83e024ca37f50f554cd803 (by decide +kernel)) (s 59 (k2 6 9 22 0x3966895e194886494cd049b6d42d960bb83ae0659e3c4bf5355af5759483c6e255e4e8998d1d36c89149e02acba8c38cbf282d7b2418935355550757aa1242ed924ea03ce8a868b8f9fa0d595524f064f0780b5c20c56b83ab2926acc56db00a68a442c856d92554c18f41474da88355ba5050d1d10564aaa826e90e8c1583fb622cd5240058ad96bc42e48ab41295b5048ebab81f1305a145780ff0943ae002d7c927804a2b33c9d7512d9a19372c9c5d3172a14db2289a6533a2a0a0638d5261df0999d3c1de64956803e5b159c04205aadcc949489480b4cef0da4996e40b965f60e5037aecb16cd2d955c47915bcf2978790e99ac0d2e13355a24c4291d2069585305b6454bc2db2c7a2164bc2e6c21bb0d2ab2a1c1298124697256c8a978c2cb217143a9a5e4860c3a6caa16bd90128613820c56d5e140cd50a120306b5e1081a13 (by decide +kernel)) (k2 6 8 24 0x28dc0743dd30037eff92e1b31a62c4c91325b91e4942a8c40d1ad065912f1c1087ba724a52223118f1800753dda74ab609aa78e5ec4abe1666904212df19d5d84e1d64d6a923ae22a0f2c100a01a069a59966544184621731222d954a49b056b0eb830aac034e26906d61d38aa9ac5fa578687b790ea7975142bc28633a70a27a0a9a4d8f954749ce26891239753de7414e0659d24df2dd0bf81ac4910cfc0838b263c46af31db0caac486a869362cd64e080d5520d3267e12404bc2e100a1d00d59964f865552ae52dcc899ea5063b61865359a9559e64bb538a2386312e96d934a0480674ed6cbf53072c23113837f8e09178398a014b75e270821312aa81813 (by decide +kernel)))) (s 105 (s 79 (k2 6 8 23 0x2571ac121bc6700f346f6b04838f400e178ec0264079e0286fa3387875bcdaa0a3d64a03c58d432bd27329b910e068c192c93443e480cd063b4054d3eec5c59943136e10f320441496ed36a85cc29269926282a4a6020a9a455bac44a33816d8118e398e40070e8a83c105198a1215901ad940e22d83525835662af5e25bfb0b8a10840d9b8dbe0531128292cb06c20c649c755009b3248503332b23add5e954214b44ab06b15eb92a8a9c6a4986c5e6f400432db0c20cb6d89c5e6f4b2005b6c8ab0d05302703 (by decide +kernel)) (k2 6 9 26 0x1cdea5a4d1384049eb525791750020f49c3669743c7ed26080a0528e57db0c0a330ebb2766b2a6c928c12ce0493a67c3bc291489245025873e596196559288d225112c101ab25015e84f30028817c3f9a98b8e0900d59ea5c8cc706cb2aa84d521d43d6593a9a292134e2ed01e088f7a7281d1e865c0c16b0d26556b5d590b5e80c13a10e6e970155c6a17ac8065c900617e962f4c01bc034b4ac369118bc8b4eac94eba9204a584933615358009586bf089b139312c96d93934f00cc208302f160117f64f158d401e1898f936d8cc6a00b0735f834ac3a9e7e188ab59ad79b0e6e1002147079e369c92b9480eadc6d5169b4d9a75f54922269aa4ca6a71f9b4343c4acd8f4d54ef1a92ea45281c4dce2b736031060ab4527e1d036a934e3cd3a1966c12f4b31a4db2c4a5405645c00144ae52f47e70aac76b81025a0c23afc92081cbd93d0d403970a25e4309795564f4400c2ac6a074b64814c2265b25bb510b27acf68536be08632daa491ef4a6a4910220336b8d60be3d1d81c2ac08000d12cc8368d59495b357c09663567035c07386a4e9ab1384106a608e702210c524e6140d09813 (by decide +kernel))) (s 117 (k2 6 8 18 0x11127525775b745231965c8378429e05be700d733c26f5555a5809073b23f3b1bcda3a9ee2e8f404271e7805aab22a3b0785c39ac2a879a58d345dc8976179ae9ebcf3c4900d2e818cd9acd2e212943043d0d3b3c013f5b62f9d5644a0091a21868949039a964a94f629782360978cb2a4eaf2150cdf6271ca0983937a01381c2907a558272ea428e5509310d3f180043285658ba8968f305a038b22a9b7584b7a31b7d8d864f503c6045c6503cb8ca5caade869e9637d4cf53825c63a586750d595565c010009ab3 (by decide +kernel)) (s 123 (k2 6 8 19 0x1c6d2dd4168cd8a409a646103e4992b7365d112060a0633c911e80a6806893d011d38445092188509c0d4be554b9331d92e10427cb08d60d53c1eac8813068af426246159aa609f874a9217cd10434e4c496b04a4c226172b27df49c102ad944835a13308385b23ac02442265018e68e9c34b5c84635242dadc6ab21de344109c0c09be7015602e4582ac291b0a8b370111f269cef5db141ae9e7482211b10783194db01484ca68802493544822abd3c56e002710529348cb02f33e2a8ab1521c65041255381571856482297aa516334e9ec4125578a06cd9354e159d64f9a4652dd458f08a458a85473a083d18d3 (by decide +kernel)) (k2 6 9 25 0xb3408edf32a7a88003351a10024b346b442229486c834c36bb1c5b2eac863421538486b0ce355d08800290c04243189813e4c704a4b937da18519c153ea2befba5188b1918db8992e40f2696621a7ea4a7600593c71b40bc9edcea608ba189952c801460d59a8d560d310d0af514aade028527200cd6c81c2e2137af576b494905a74a12910c66cc4bd196022cadd4839122e40ec56d321bc94cd95b48825aae34a60319d68b653678c8f4b436251e874a1a64da7a1b3a8e93ce4805d054f91c3d7ead3e818f036528f4a1c150e5c173426eb4c3d2536b488697048282302503875e8d4bb52bd29c84189ef257b42b6256f35e1380562a854c4f7608b4ebaab13474e8602ca939d8a682aa8abb64633489e9444c1c28ea215405e962b7d86828cb0f112509e899a7a68a4b4341e902d20c55e2d853539a5c41062a9664580ebd18d3fda278f881887f0d3c8f4b6695a95621a5a3d5aa25171e8241b59834f0070ab0da804b6b8d1e9c9323a6d43066a0d33039e60594dc259181d045d607a4d69b7c5b302b7b28271ae1e8443a3a4f0ab318e5405280734429714883c3c172904b42607159a1cb359eef79d1330071399402d1754086396e25189e294d6a92da75b720684c09893 (by decide +kernel)))))))) (s 139 (s 69 (s 137 (k2 6 8 18 0x2e6b13f16bc8e982880dad6e695e57465fb8db769b9e324b33cad36b0e0b98628e20af0b96e5d70f2f058c93558c9f9c1e8632b8906db74bdaf51a02115d3adfa1e715d08cd6b174aca50459ce2ba267b50311b74343a7236da25c37baff06dd00451b8c1c0427c174d42b75c5d44a1d099824c92097858288ce1ad267bb74804dc3ae74c4b5b5ca706635e989353 (by decide +kernel)) (s 81 (k2 6 9 19 0x22df0bcd1800421462e94009183c4c1c39e942a7da144a4519110a96bc6d415b215ef25f1092b4126887422f9e5826e968a4f876394e12aa08bc0a9596e77d5080428d4959acaaf3d1933a1ae14aaf5259052a6b851a320449532ba5251041d7f582545d0d211d54d3e1d292891542eb868c06ab4f3845a6903814c89c5d62dd513112381b65b824b0c95e7b25260c44e9452c549b17f242e1dd7537daab5cb49b75906a3ed7db6b90948c2c0072d19a771a9a8bae2f052e3099b6478a43015f05d5124674e1616f32d0e97426640466de2020aee6e42988d6188308464c92d40028c1268670c00b014c669861a178ef355a2ef31d09cb8739dc5a70d0663505f79dab461c57b5d0a52883cd24ba16d41b785d3f148d4c4b (by decide +kernel)) (s 74 (k2 6 8 24 0x9b4f9f5b407950d784a4a81e03284593acd2cb472865792d166027003c69abc250aa49a0d497234a0440a03cab12a3104124a7eb04e22ac0d48483b18e5e84186bc70a0fb659b4df0dcfa0a26fc7a2493bc9544d0ae1d110869f6f8fcb203921047cfd0100927236bc4878d5a1434616a4137e2a025b4cc9268381bac8a103e9164e7ca09472c8717e658c58527b2525a3154350049998ada0941182dd615d4df6e0263d0a88206a1d3 (by decide +kernel)) (k2 6 9 21 0x2288a5204cf0cc4a053cb45a60039206b368315170180784028943a7d4042a29d60615f323c5a09f8744ecf0a215e6672345aa4423577048c1680368ef024551010f5a773a825851332ac5400961969cc02d16f8ea708a402ac2985c24c92dd69792a85e149e9fd4a0098a5141686a07a3c5425174a2d0005381de2a345a023d38ed583d344c2985daadff4a2382066bd3e04485b52a4ce83e40834448503d1b13b2c572838a3c8041ac1da00291a4886944e2681d69c312156a6b96a0911489a9c378858948527735683452b027c687c71c987ae24acad1c865feb9144db6d565a7730944ea096e5d2caad1a8c58dc8424de1e46a2140e16e0ea624742660930a3c01d088930e5e1a9db5ab888351800e40926645f3d2e32a5f57cf3c78b4edbdc003cfac234dfae62d0c6459a6899ed6adc8f6b0e17898511c84b910f3242d0c093559ebbc23818240956d1308a3b90401b562eb6440cc6844c7da4079430bc650b61dcbe09674f6b4ad7341568937270952a1a01508669711910be6766f75f6a1c1f8c04bf4d56260930b15fa1a81430f2266683 (by decide +kernel))))) (s 117 (k2 6 8 19 0x74e03a822da357cb21d5141208022f4129105b5e03a788fef21d1551410722a95df1e92086d70331e922fc57300403e2bebc2506916a12d149e7d009a34f179a098586c1d8dd23caa1a90945a30bcfa49284108d821d057826f25c723545044a780af2f87035c9d55372f8c47a1312929b183e23a665ca4cbf2c46b6e8a4ce8443c8a390c805a53e99301483c13fd066df0cb1582e46c96a5da47f1e294932020a681f2069e5ca54bb9f46241351d34a3ad2a3ac0c842ad5dcfa797247e7b5e97d37cf42b2d0462664c8e59328514ed26e7402511160d42b3 (by decide +kernel)) (s 81 (s 84 (k2 6 9 21 0xdb6185792b6be9960aeb577fa4adab2427e0c1d2e50ae84577a260864570d18012acaac178a053e1a7125510e088000d4ef6414c4a7967d8a70c0b8284800e28f1a0c56f72e995a4620d1aa09c189232e01140a3c0a36c816991538b2b218128223df64c9284ad9c1699a8724b267597044923d250012dace9d64a332d22c51b8f4ae024e590c4828949645334af60b2303002781c26c2455e372c4993e02b44acb08c99ab3050be5271c11e4a0a596828c0018bfeb84e9c2d1b97cca827a6a11640e59028ae57946a421241193418907f78450680979aa24e3221a89ecb213b439244383291e567a22be5be45e15f0444d04038049c42693740882e542495d4d10acd0a34388426c5400ebb20a64cfe6ee529c64b8a8884073644006e8d000b666b4ab45c611896d703 (by decide +kernel)) (k2 6 9 23 0x1943dd752d71de72c263020ffd4d166f9049048fa7d1d70cabd6894b1f88354b817d421d8d4972c424c1c482d83dd203cf6270c6a54d0c64cff27dc41d4d048a8858ce9f2d0faca3a09fc491562bb10488577f4a72e880d9de8e83c41f2c1356e520b8372f82579de2926d561889fd5c744b835382205592593cb390ee841d099c0c26fd501008f32107dae139442e022852df08b1410d20864ec28e2ed42a68e3399462612863232e35c50c231029b0a5badcbf5c25d31047c144148ef2a3789031a5228d958a4149aad0aee129440510a20643ba9c1cbfac3faaa03b22bc74d4a3c05742c1c3868d2d70cf9f84b249592f38b6044837297f92af8d435e7c1683738b4aa2202e188bab1a38208148e59a0942f7707563c6e42216ebea78b738b493e948fe31e21110872e56124b44a5b0c9e285c356779dbacc73e69268208bc8b24388a20b5cdd67089724148c5c6330ba7c30c90323e317c5b6bb6a0fd640e14d0e19413b2e5ae209641c523ac29c0c9982ca816d50425c2608b68d690822e56c3e0259b429ab550bc2994d3207b06af085f66e9e44dd488a4c511972d8624d07f93204b5090e8688465e0ab6a8f1a0eb6a2f118b91680324209c43a720a7ea820bd5ba0f0cacf7d20a830d12258881ed7a3 (by decide +kernel))) (s 105 (k2 6 9 23 0xcd50417825e47063c3ad9e378151088e4a0a804886091d36622f41a9024bc81c2478677002d7c40ae72983a4e2d788124ecb84c05ac279e74427e556dbd48e57495c80dbc218e2c5d2904bd2f3382e90849969f7105b5a8997423ebda1ab22f028e8b6855d40ecbd18244c175b6bc0d0502d05acc3175c45544d2bc2e5c89c53e418f035e5e974213273af16315350a727d1e3337c7a6905052b9a0e8ab5c98c54832b891fd0487365049a3d00a49d0dae073b444712b001e14b060e8e99962a1c34f026f3c86013a0838ca15d3561f6792e7005e696422333682942972b569608ae21a42820684883662968cea442d5e710e86b76906609450d05764537cf03a0d1c284e791355f07884b25938661e507a5c12b234879004e06f5aa950958224aa658591943004730a7964483563bdee429291a95e2677a4a5a108619332830f326560a985012dcbe50af83d569f48e481a61c90940d2a9004c465c24680a0985d36c31939212e0cc0264cc56c3189026d1bf2929810d2ad14c5a31de19813ccc0728be81f3d9e465d805aa311ab3 (by decide +kernel)) (s 87 (k2 6 9 20 0xa522ba0a842b68e0877135c6d50bac0031512db354a08b6f6089d2830c4ee68f2c8638aa89715e00e15438e14ba8b53981d41e28e211b13d2c89a0b9ea0db3d062b64b219c584da0489005702709da21a580ec93b596c0c4b880a83a0a46969b03da13dd696158384caccce9c133a5e2e8c0b82d368d20d4a127239c296481bed7075f5407d455a022f02f4b1a3d6cbb5c8b600077e6d22d341a635c44429c1308b0d456c48363819214466157096660c21566201d2d21d6c02c09d8fce9082d180574a8e0970a22d6a85e55c273a0790311e96acd96e052131010651014c26e00ef0442eb18bcd4849f6e56ae55eefc906867d8bdc29d0411ce06e1127d9f421fd7b5758401a6db1944941a6d20acd7bc3a4e03944fa6259bb8d2b083ba10a5f5bcd20e0699ad86e3c83d021b58162fd0a617724ab0225893eab5d33751b6099af352076b2accb (by decide +kernel)) (k2 6 8 20 0x4e6001e6148d43c10f4411920aceeb570596265d5b2c1d00f2a4498f86e056700cb9486d72d9933578a49205108f481ab0d28303c802d1a2d353d10050ab59acc3181321a74725a8057804a707a42488a4b501e9b544dcc0a26d0502b44a139a25049b31169d3d26302700dbecb631602accb64f11f02bc15e09934ae9e5cc1a2d0534638b454c3512accf04ddca68b525d2885eaee50b8bc584a13350b4f4126acdc6a10015e941c871c08a25d605a0a126f58254beb4ef5f9501c5632872d9021804f42132571a4de88d43cc0a49210f4d19299db2bc56289668f2b0ac069f2880425d0c973146576403e0c4f550bdd78012464f4b2ce178fb76b068d1aa665d01382ceb (by decide +kernel))))))) (s 84 (s 154 (s 136 (k2 6 8 19 0x23708e4e0435650c15ec07cb2127ad72680015568ba31f73e7d9622c36fd722e189088cb822106328e5956c0074aab2da2cf745e156640d1d1d082d1aa12120485cc444dbad849ce22202127891598e704e385a7842ba6148111599364b8c18c51c5f04844b581ab2364cdeb6c8a8b34665f135967e601cad730d3cc1676485ef8293aa21a7f06ae82347c322120a4e825833 (by decide +kernel)) (k2 6 9 29 0xea54ec0e10c28a4569ebb85329d394ec91a7e1cab5651d213b55e69e699214ef20109c36a3d08690d60e59a5aae849883a16786a007a0a7401e14c201342386c4e12208f8e065e8c058e5b50d207cd357a27212b1dac22be854b32f8fc11e2e849b24471100a70991bd6b9aa7157184adf08095d116247295825108691397409de67de40706ba079541039a42e0d3333489219c14b2da7c8af97e880b3d1e0d62765f0682c9ae144fc7ae7d7161170486232e309cb4260cf4b9da9cd1c72202f659e6483324892925fa243d1795996f1912112959e4add2e2c9b40e68de8bc42e2b5cb9f20c8e86b0979e5a9fab232666d2468c2b60d3d178259734a46e26f206096921745d80ac328bb0caa09794db2d1af1e9c36a120b3f5ba111928b96d6a627fcb2853a74e650fe005cf9647eb2179f0c482341b5401a20498ed267111744bc8b14a439614c76e51d5105688b59a2ac85162caca111e20b8db5cb0669c7cbd108522f49d3e5a4234e70d09c0f0681e0dc593521f821a80bd6ec31ac51797148048a21cd900a212ee829036420dba4d488aeab2a884684e1c65d508947cc2974a5a9166e5890e9d66e832c5883ae45c583 (by decide +kernel))) (s 149 (s 136 (k2 6 8 19 0x58d8be19815be5058d9321f2cf7a20a4aefa6b50959bf1082c32f85995d6bcd6da2c597990755456e41e8e45e70c1139c64849172a965c6db3c83b2aa4272e99a78a4bb95579ca02a2c43a405504860845159de70bc5d2eb3b0468dc979028bff9236cc88759e242b22b20f599374e890a372fb39442c8c5f2c3fe22f26cfc32115649b0b3e9d4d762b056db733dd8610f5124e594735427319d86ce6cde055402f7117f40cb92a8b9b40a2111bbc844e645039266344614164cd1612e101273c99e28b31a65e9008509059242bed1c921d22cc016509c140f6b (by decide +kernel)) (k2 6 9 22 0x86fd39ed4951b6425094921043b2eb875c826a24d7205068fc20d51c66086a0a7c0020ec6a313fa6d64a7c3ab2a2e3f11141091944884dae48d4b670a2dc8b6f927075af45c909465e1a02487e548ba70c96eae368066e5c92ae9e7824be2533193b7c51499925e5b565053d48171370cbbd3ca0b3db14ca23fbcd6e652d2f84cfe8b3fc1211415f246f378bbcdf20ab2644a8a41717f50c148fcb118e7445066f01a822145e2729e8f97a6d6d42cd09c0e96d868bf120188fc62c0238cc7379744273e1779e7f2e09f9b9804434236670b4a420acb667664b0b28ec05bc3c08a1c8a76032bbe1495b380cc9264cdd219fe7d0b309ea835a415aa623d0d68d21a661cb4221a84491ad124dc423159514518920460386bc326acc5578578e8031108e49acaa27ab242120edae0920b8e1e779830508f5457dd7a42c1dedb20806012f049cedaa60c661487a09202105905933248d138ea4c767010841c82c2326acbcd74e491b04350044712b19a6400a3a58034273104ec162d3890990d7a6e5ba444b2c98849aaab13208c0eda2123e09388e6c091e5a5397b59d3 (by decide +kernel))) (k2 6 9 24 0x65b255c14f88a201c7114b3de9a9d9a30181084350b28041c9177901a053e9b7880576a1008a946524080a66472fd599144be88d45e70dd8d42acc12fb31c1290f47af4b7db335408ee84b8300212384c94bd28caae09d0824c18abb08b212c93c2e3d1d480024277a70d5235de899e67d305d13067194de0c02166f439512b658b1099e447d17249d8e0c9fb9650985372c533c70a51414938d00aca12a048c85c7ac5284e0b3a70bdfb78976600724ae12514948ac5387c56596864e08566aaa09a1a91c323d031a9f334d4e2288596669a9f41c023591890317823828ae14aa20179edcb0d6584096ded4f412e99d2015021618c944063978a5e0342f1e9c3821678b443d016dfe7d72ab09792264163a1b961a4a08750441e9cb0a6b97a1936f6575bf5a4210cdcbbcaf386d45912711082d09c0d76b12f3286a6bd6e9a500694412710515a13c801ad1a5861a218810d06ae9159f18ac8e814dcf6a31a5dc0b99e5c5179d198e790dae59550082c48998e4fbcd1776cbf04b0a48d32f2911c3a3961b4495ce0a176f01e8c6d90965c5da75d500c1b0247c311926e80296c8127108f06d4567f9fe1f2cb372c804ae0ecd4af6a9a760ad8a1613672815c02cb8a019c10ed7281341c5a54c56a1eb13890cb9952e7228dcbda745e55483a00193e14632f52ecec3629326abe59635762b2c3614db2ac9a76352e5f805837ecbf2f8643a40b2cb47004f5a800233cd560282c99c0d6bd419107a4248fc8081a518001597a4157ac4bc5a2505ed683 (by decide +kernel)))) (s 79 (s 154 (s 132 (k2 6 8 23 0xe9a0c928c85c328399c593b0d223a08b7b819c05984344190d62e1207a3f09d8742c2388d4a16b78a0b16b14ff382de7434cd247160ee0e2f74a91b14332a60b71339f3492a24d08e1479d0d30bd668d823851f84752a34d88a9ef1d8c35287821394422629648e2bd4a1d89855592b888a893525393664cc144875aba4de2d3d8b46c260b30679e280a9c0621c0f3ab25d356e72b868d2223c378ea88541600d0093c634218a8b74d12b3e3b521b244512698ccac5b8589179b11240a5589dd01843191941f5c9974366244e723b19a9965255a8a8c4749c8a327238da55360070220696aca3258ac6646c2662410f904d9c8d17ab9666210ecde94b (by decide +kernel)) (s 136 (k2 6 8 27 0xa7720e0a829841249d8ac680a1238ff5c4e31914c211571cad722dd1080228c3950a7946a1219373e3c8c868091a32724200a1b1fe6808a8a6708bc59bc50084b4590fc1670e556814c45d6e8b4531f434cbf8849852378879745ae02ab09247147e467c986504663478d463c452e984c22666cef22798d72cdb35e502824f84278110d4aad059c8d1bde38a21779c629f5d01261654cc6dae4226e348632429946a127e28f11850a14f1478d08666b229bd769903413c47d132b39c162105014d08e045833 (by decide +kernel)) (s 130 (k2 6 9 22 0xbeedd12b0854f294e146629e5845ce0b4f082ccd24ce2fa7e6e9ba10b2761d291adbe7f286172d171795e7494887d741698b334c51cae9e3eb16d0d28fcc4b15aaba51e7525f2c5716794558e296f79167d740c78b3443bebad1f0a8a540c31f280ce2c24a953cfaac2614962971942afbc6b8bca88a68b61ede522d994a24e5896fe35db605994714312c69927eb89d4b32d1f0843186ecf24263c01ab5f4035793514f4a18a4ebc8872316bf3548b7b4e1f4535e434cb6b54518ca6d56b649796e65e314f2d1456e03943f1ac05bc524071e939032025893cdb87b53092e20665293b2eb46ad4061c3cf06655d1adbae21ec348a967238a28da2cc9f9a20d0093a678f74b42cdd9032988963200d380145d0d16d01261e940183e70f1e5d048624be48b289c432829fc481fd623 (by decide +kernel)) (k2 6 9 22 0x18c8d8a2d3458496304876e304a4a298d3c1821bc40cc446d23c963213748198321264870878ee9b6d504b7994f0876e31821096108e8093ae794436e849b6ad40420934c95005a92f23af05c8a62a5485e13b1b6d51924384e2d40a20562550728aeb8b96ef561ba84108836a858c2089435c99027235e029788218d0845833bcde6685884b4f9341d3b49a0b2c340f2bf1a540185bd05372f106064f9443503458640a2e2e5bde64654a640b2c6b5754503eb45baca59fd9437a1cb16b0096a80d1721ca1dcb2d29b215241a8a6a2bec303301a05145368745ba589eb12c66d9ec3ce78b7b3d98f58a378d22a823ec2cc1cf1d162bf58c8e450978a28a62991f4dd3e6bc404225210806645d1304933f2151475ca58848d68d21e59acb7650166f44358ae88a8834110b0742081a50cb329f0a278b345f81cf18a60f62a91404fc4231133a2f96d5c99079a0702960d053e20d0a8cf22a291c2e9e291e7fc4214d2cd84c16846091634067c3 (by decide +kernel))))) (s 136 (k2 6 9 22 0xf4992f817d825c3ef16e58d7263ae96d02837d3221e2460abf1d8d6a4256333e80133126c12f1e57391ddb4cc96ea305832256615353b36a0ac0021801303d8bc5a204c65a3432d86932186455d812669c3ce468c400c88a49a17e3b1aa3eb3aec6d9efe35f7cda1282dc957ee6719835c9902cf7f007d6d7a683f0c8e424191ec31a86b208a2c797166ce0b0bcaf4fb3cfc06b1710a165010b1665b6eb8d7b2c8586b4a8e4140ad165bed619a16cec26dd22115249e4e5b4206a87824ad0450da72663e4a9916c6971bfcc0b8f8d366ab5d139a394ca82f9629998845166de34c022867ce76d72e82455d68e4a9ba2d7422a42bf0a825f72c6b5624f38937b224fc60aa622b29b5a8c975b11620b2be2ff2fc3618dbefc0960d2cf0f15314e454c49867e8b9944cc46e62ff0fc1e764999d0d049335eb271b2f7153c199745d640aa9b434fcd5791a24c29458254c51a23dc43a5e40201c2a50b5c59b34da2594b5c7e91599e5d86ded6e541603b2b9518588c29a5ae688480fd7b18f3d5f8ccda6c02001f9b5c6dfbc28249a267f9daaa601251093f0a99972315c2728a210056c1d8ac081a01b54e582ab78cac4a8b24924f814f2936e948d64338900f915e0f500631024acd1532633e7a88f01b3bda344ce2e64da0a08c0f5c53 (by decide +kernel)) (s 130 (k2 6 9 20 0x265d25c02b8d9caa71e335b3f5933aac39120149e89abcbbee8f3ac8123945c1e633ea6a8b8a3f38ad6a96bf2c006aa247ebe48d693606d3448b4da0cd881d0c59a28d367885bcb3a0b488b77e7d6637c870c0ad6a3a31f5a85a7621369be5c5a996f946a7e28b60f27394bb641975514a9914386724ec4652afb15052a454bcd542591eb1abcb1e1e5f9e97d91e17168a944d4149d06fd5e6a1440ceaa4b1da255cc69e2d124528a4a6a73a5035a564b9f972433496aef653da065738baca4d7a3900172f895c24745146af2d55f8957c2e5de06352d2b994c6092062028bdaa1be688f834e39a5685492feb11fadd670e956d9e1292cd8af5c99afcbe517ca2cc99a2fcbe491172120b24945e17175992f25ac680cd0cd56451f8a349e4e4a403d4c972305552a4794d55c76783 (by decide +kernel)) (k2 6 9 22 0x315ac603739aa5016909e947e1891b344a24757fe3f3eb06002acd146a01904093c5445630c84712b0a9d421eae4ba671f9c164cef6812f04e2cbaee3d4930f42e3a26e88291812115dc49f97f991a23c849bb001734abbd531a1e369042065efbb55acf2d08ae60cd088b8a0652ac84884c9e2ca304282d1d864dd52a38a2c94968345353992d0f884885a9de1110faa00972ef7d0d0b2cac71664e06b91a2e72b3291444109e99340ca89e88033ea785d327738aeb210b189f43b53bab198c45a662d64954c3dc884f5c3f2dcbbcd92d3d1c89c20bc7a918589a24afaa061cb1e2132dba1722ba15aeaa48327d38a039f5c04335cba32fe824c493315deb4da231d2171a84a0634a2c5688d3c8153f2f6b54da41925858c5a5710899d9eba127b3644196946fc56622668826551cba9f67b3458d3f2356756283e51295d0a914aa75c6a0ca706949d9f9783 (by decide +kernel))))) (s 88 (k2 6 8 22 0x32c57d8b8253461987b648afae61e046176d53ad921f0c4d397b762aa9e674b421a824ed7c969a8608157b183ec9d38605a20cc06634c030d43c0b16514d492122e032381c2c932b80cb23ac1b915e593e594f0076c3da3c366031f8fb2243679229096794f0f807b18345b2fe477e533279a4edc49e904012c6231d281714cf6864d9e051a4028044cc40d20d4c935234db2238e004520546526603076b7283814d79b1064dbc92000310c55c200c50c11830a166848f22ad85c92a055c6bf994a926622020ef3723 (by decide +kernel)) (s 100 (k2 6 8 24 0xaae4c514b242abc18edc29043e431c9a9124e557b1e6fd09108a76c41598abe790f32a38c42209f80028858100b302f960760ebb3242b758746dc13a72c28fc8a7d952de9cae48a9241cd18dd4495c3a129221340c2e265492462f22e652073e69e84059eedb1b51d6b920b10dcc4102988495c85161062075fb0ab1a6cb6b2f7ae78a00910116c298914d23c41b020200796600742ce6996c934bc20c9c960d3d5c12cb18f7757a82c36604e4b35815d287e2bd95ac0195f5b68b3c875043e7356351aa598e8b (by decide +kernel)) (s 82 (k2 6 8 20 0xeb7eb8fc424ae7f04f245c832554bcc34440a7fc060343b22059219565c5bd1cbc4b3369ab47a78448f24b8e632af924c4411332cbcd0e0f246742b27fa0a1a6aa1290aa14588df255b2968f8e41a3a7a2f76a16793680f3c65b4682bc18ec881b324f8ba303cb220cb200913e088631e797b5be48430f87554fbec93835e99236331384cfac542d15abea8330298b045173b42bad591e822cfa43308ab42ce4683 (by decide +kernel)) (k2 6 9 22 0x42f1e0989b5543114078d425cf6a5d7d570f6cdfb514bcc700b6da149201f35c730d4126d4131247e5e9740992b2b8c8a0904607b31f359fabaaad98f96a155d4d641e8d4a4ef2054535541542f8f0b5cfcbb1fcd5a1338881549e81f3c095d0e428586335b07c9d69eaa8e5390a10246301a25952e096cb02992b6581a319554d16101a2a528db2cb3bd27841f80391e240b6c54b34c8cfd4b31a21e8800e8b9ada6ed3f0827056916ba7e18ddafe88296697e0f0830300393ef202ce545bcf14ac08928aaa48fb35c1e4908d9276bb2af8f97e775542145ea576966166175c92a20bc87b55a4c472521367a29273cb86a34f9901a6059b3c579b2c2270c99be4219420dbf9551ea8bc231bbc364f1c96859677248ec8682990414b62c1baf10f8410859416bc4289550c1f00634398da242a1a48d46c892202c1034caa2e6bc18a59886b1cf723f2d8005bc93e6c4f7920977208218194598d34da25c4609db542662c8aa2dd68d08ecc9249b14e5be62807d330281c1658e4605a0d46f84cb9796f3c92decb7a3a2bc6ba6df16c521a3190a0999ee25e49c9c019806bfab161cc0d3e9e8a5ae5e8b37e88391062cc0ba511f4a40d7340eb25145199981728321e2c76be2669d456605803a2c1e3fe468e93844f16ce1ab4fc1658d8b069b4c1d3908b2290c055f2858ccfe58ed88391f53 (by decide +kernel))))))))))))⟩

end OMA.W315R2H2R2H3R1H4R9H1R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9.H2 :=
  OMA.W315R2H2R2H3R1H4R9H1R9H2.closed_to_case OMA.W315R2H2R2H3R1H4R9H1R9H2.closed_root
