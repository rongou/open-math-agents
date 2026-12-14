import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# W(3,15), extending the case with red sites 108, 114 and blue sites 97, 105, 109, 110, 111, 112, 113
We colour point 217 blue. A red triple cannot use it, so it suffices to rule out
a colouring of the extended interval having neither prohibited progression.
The masks below encode the fixed colours. Each split proves both colours of one
more point impossible. Within a block the same propagation runs on many partial
colourings in parallel. The certificate supplies only the splitting choices.
All terminal contradictions are recomputed in the kernel.

The numerical value is due to Michal Kouril, as tabulated by Ahmed, Kullmann
and Snevily. This case uses the bit-parallel checker and endpoint argument from
@elisemory's PR 226975, with new masks and a new search certificate.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226975
namespace OMA.W315Endpoint114Case4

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
  let mu := firstPerLane g M (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000))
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
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1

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
  let mu := firstPerLane g M (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000))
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
    have hu_cut : (Nat.land u (tiles g 0x3fffffffffffffffffffffffffffff8000000000000000000000000)) < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hu_lt
    exact firstPerLane_uniq (by omega) hu_cut hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 218) (g := g) le_rfl s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 218, AtBit j (pickMask g (tiles g (low 218)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 218 := by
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
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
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
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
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
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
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
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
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



def initR : Nat := 0x41000000000000000000000000000
def initB : Nat := 0x200000000000000000000000003e202000000000000000000000000

def palCh0 : Nat := 0xb7b0282bab3327adaa32a8752e2faca3a93430a43ba763a63135363a64a237779c9fa53c9d42a179747a9e763f8f387c3d9aa044954139629b7d967b81805f949740483e4990997f8a5e5d4f43984a8745477e92544e934c8d575c888b858682914b5b5984894683588e534d5560515a528c5650
def palNc0 : Nat := 0xad332b2fac2734a32da72e6530a8a432a9a63631353a9ca2379fa5a13c75389d429e3d9a448f953fa063964162643990744099943e8a489b4a794976547c5e9897454e774f927a4c47437b5f808b93465d7d4b81918858595386878d575c5b8e7e857f4d605289825a84518c56835055

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 12 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 12 5 height code st = true) : Impossible st :=
  of_check4 h

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro r h108 h114 hgap noRed noBlue h97 h105
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 114 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 114 (by decide)]; exact h114
  · intro x hx hbx
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 97 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 217 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc_lt 97 (by decide)]; exact h97
    · rw [hc_lt 105 (by decide)]; exact h105
    · simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 110 < 217)]
      exact hgap ⟨110, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 111 < 217)]
      exact hgap ⟨111, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 112 < 217)]
      exact hgap ⟨112, by decide⟩ (by decide) (by decide)
    · simp only [c, dif_pos (by decide : 113 < 217)]
      exact hgap ⟨113, by decide⟩ (by decide) (by decide)
    · simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 104 (s 103 (s 115 (k 7 7 12 0x5572c5d2f062e2c922aa7b1714e9784de8997ea14924807332d8b0489342e06c9f14a0ee79e2d8b5384d09bc38b01ce66a021689d2863c92a79ae29b8f46ddea782c024c579ae55f22cd8b51ba5401ea494c790e8b5595bbc59b1e099a93c3c4c5a8d54cbba66b8a763 (by decide +kernel))
    (s 116 (k 7 8 13 0x12a22cf440c1f070479420f6391c2601a42bd5a163e18a72f84871ab47c469e38564b48b4f4580c552ff0eb4013e3ca2af13581e3650057e57c345b208f84d101fd59910c52a5caf1488c9345d56859e44f625699256c5fc2248b9ae57196511c0f86093c88c10e5164325c24a03d6f13ae48b8207992d63c71a630183aa95c0dd5d439d17a3878fa04ecbe078494a3180f8b7acd5960f5aca8e6adf45a5e6b60d5eb61c582d34f1ec7558a40f8c91a40fe1ad1566bc77aec7a8151795c53 (by decide +kernel))
    (s 117 (k 7 7 13 0x115bdaf15ab423008a91570fa4d48b854bbae568252df25cac775d262c0b854b51924c6e305c1ae9f8586d9a054a9afac174b51ba890c7ca2961340375bbe163d46e352deb0cbf711ac575a9f2a65c08154b1228e8bc50e65c54cbc78e1952e6bf501a87321bf869973d129755e21902f2b01b07a1f111aaa871f1763 (by decide +kernel))
    (s 118 (k 7 6 9 0x103457cfc780c540f27a2cd68bcf635049fce5582debcc888860923c4f4555a16890e18f3ba68b8245a26590e940fc5c289c16873f531e8deb (by decide +kernel))
    (k 7 9 19 0xa75675573d9f8c0c2b5ca9f0173091ca82b02e8b0ca1d560767a21660a1fd48f13c0c2f656ae8749b07c0ec70b601324cd6ad19290739cc2a933a1015e207c0e4d1c2fe034b372cec69d35360837182a1c1275cf2b5c17337ca0f54a0c59cad9df2e30ae8b5182532d4470982a33327aa2783b875a2c8b05b45c888e07f562b47c032d0b64a5f77a900d22756a1571996b5ba40f5eeb95ae8b01b2a0582d52d062aeaa5fa91e270aec40deb95be1905e07d54222f16b325d66064790c9649cbc4dfbd5ba962ae73cbd58e07231523ccb192cf264a5b168baa030ce3878500d0b4482a971981bd7c39ae13c705c60617ae42a8b05a2cd8b3ca2e3a255667acd6478560325d522e0375326134d54a04b381e546023442f01ad64931ea43750ee202b71c2d8751015c0d72a79004c1f63a2debd192512a4caf44f1c07017244d00735e1b10574bc09255018bb1825728df400d08f6a12a5d8a95180e46b924d80bd4684c5d164943c327a9f4bc3d0033534d8e066acaa41ce56c745bd7e325afc05a1cde6a9f2353864d363e1c2a7c053b16091495f01498a6008c554f7182a9e0b03a2d0baadd56fbaf532f529417adfa37bc944e4a55c25c2160af5bae9f87f80a01f0f55a8462957aa84f45b5e96f0bd46e3d532f2a05a5516c5e57ea0296103cf2a5b16a771b6753e4a08f01f0054e8724a9dc6c58560e1fd6af93fab16a3b194d4bf8fa158276c91e8f0db247b2de19136ce54654f8229b230be1ab301ae4c20dd5d48b35e3b12964951981583d18ee9575856e37af8b (by decide +kernel))))))
    (s 115 (k 7 9 15 0x133abf7a915643f6bf7966a95325a80c80645bad2a30848b15019cd404b15a17233485f191bd0ac645c324d0c448b363a205aa7019aa9e85c8e929b62b35422af532200d7c39ad178e297c85e6df32ccd19191603d1aadc60744179253b90db1aac1f1295856f91396d4ae8b1667952bbcc5e6efa2c1692459e1273657a066f31ce06940bedc596de8b0af0709ed0add4f6d00acf6c108a6b896c4f13c8972b63bac9247456e761f22cc16ce15d16a3dcf0fae427bc27b42b5c857939a6a932122add476ba993320ae8b42d8b3520631b54acf24206a375238de01172e87a3df7493f04819cd4ad46259adde0360f80a37521d166b87a73e516e79f2f1f3f115b6c818b31ac12378b7a2e55028ec6e5bab1f870063163dc9460ba00f881d0ba570f1538aa56c5857aa073cb1ee4a312c6696754f63cd6d1dcb51d8f558f72bcf1dc8069cf8b549940446fe1a4dda238023e66d1d0be2a567981f0c2b3480d338dee5ea80d0b548f23c039a873280e5a8c4bfc8a90dcfa2c49a288aa923324986adc6034f2958964901a008ba2cb3a9b1ca8704a55058d46e912b3a706b5cf5e5343bb6de19962485ae676a8d4bd2446407c21c52f6b24a91092ba2c868a721625d28c86d83ae1f24d775a055a162a1dd4f2da474ae8b62e54869aa775e7858a8a89e431513ec7435c99e02bbb07ab0c9c72a1ddc516e9b1a9735bab1e6a19aa3a64cf39ac34ac4b25b77caa8c8516894e62a6443cd58dcb249854ba996430ca9cc39e2a877532c8625d27152b72a2c49c53 (by decide +kernel))
    (s 118 (k 7 9 16 0x6294a9daa0ea838e55bac0d49baaa459ed357a94a4693e346645c53474a25afdf6b22fa847d933c0659395fe301c0dc48af9f8b01a111e0904abd0c1de6800cd618191e4b489f2032ad0be1856eb6784743e92478a7a34ab85f08788d8a6d5eaa8a485177a085c0d10ae3c0442b466361266291e663c60325a548e42986ae80252be533a6d0e10e964bc69435ee6282b2de78951ccf327a9dd6cf12886a9f1a93f553ce48e636af6b15ec98e533dc7b98f180dcb12db2a04e0c2b961ce19ca891c43c72cc68b5e2b03fc8f14f39152e63c31b9625e25b227567895acf3e006a97272490e06888f25b16ffcb56fb4cf2186629b9785b644e24b96c89f0baa6aa203905b65b377b21fb660586d12a2598f3bcc538fe345e5aa28e598c07cacbea43d02344fa98f8fa0066b5488f03b9a790270ba9b3f8831953c5a041232e03969582413a3e26513957060e43e1856f5c2b9ea742ebdb374a97a725188e33d5e91e11deb3db0dc79d4e5a9c4bfc8a90cb325e373c46ced65aa6b9e26596bfeb21c53daf141766f35472731b27b97e701865cf74c1f891e6fc7ae9314c8e9585516093c80fd48f548582d66eb4978b7f58145a3e27aeb3079648e84f4eb1ce0a06eb8a44eaa5e17e2f28540c603e19ab3168ab994ac967b68152132750054e9998f115a025bd0abd2575953c6788c60322c33012ff2a4a8de88759444b6b54bedc2cc00fc6e5ad3 (by decide +kernel))
    (s 91 (k 7 9 15 0x1b3593e10c14f2033cbd7c5bcddca9f8b953e20d152896f9e7ccab459cf9188cbc5a8f150f4959eda18750f47cdc64360fb3e1c94960f71a8e554e841ce8b62d97cfc50358f057acd508ab8482e5ef5b64afe262e59d960beb4108064943fc6f903a1f95d678bfac95688fc392bd6ca37bd00f8f4260b82aac954a88dc65759e2d2b85c5ded42a63e13e3357571ae40e0795795c25c0b254cbe0c15eb34bd00f8b3e7c33c8ad43de88f21a64d512f5a650b22f14abe1c2d65088e45e2b50f22443e1f8c76ad21f5921e2b10d4ab35160d60a5387af867cc76dde9b53375d7ecb2b50421c4d31515166448aa2f1c08455b2e37655e78a07d8223278b25c8986d4d968197122cbd72532e2405c9355a45caa9659b3f8d06eb0dd2c6444a94a5996d9a2f8e275d468409d7ba7ac89e24b05bd0c9ba8acd776eb4e3ecd8ccb3e6c5c0e13875daf9a3f0caf25b2b4787374e07182d92f09367e5916035db8c0c94ef0e2eda1b8e881f5323e40e885982d7c82499ce60f4a02eb4e3b66092638766f973d0d120b2decb556a1940cf83b61907d1763c1b16b99659ff49579b0ea29f45bdda716b11de6f244c869810b580ca69b0a6b13b7cc90d7986d0211375c3ad6e3dc9aa908b25c39a88d6b2504e9a9993aade7cd8b81bd7a3 (by decide +kernel))
    (k 7 9 14 0x56b385c722c16c1f2752c520b696cd36a4291f8f26d6569f58d7ae1fc15759e19f395957bd4759955a6170a8c8b9513d1eb412f1b96793e75ea5c96911ed16756235dbd7e5e035daa5e2be8d1add3eb403314cf9e0e06a9457bbf469f301b8cd2e78012f46cf722e278c9f7cbf469138b01aed8ae41c6fb4ab99cb3434cb21b96f5de4ce07e3eb241cb5a7134cf53fd540e56a4bcab938a22cb2adcc886e58a8aa1116a42ae7a110eabc646b56a032fcd96b1ea25406e3f563cd6d5703ccb86f58e58fa2eb24739b15235a67ce06958cd0da7df0625b905c466a8f9018b8cc072f07632cd2d8f039eb4d9691fc243e41364eb2a4d72535eb3660b094e70f32f5a9775d282b5fa9163b60297096bc3285deb5cbd117caa5a730ccd2defb7d5eb22d4969e174b73205e8be505aece96e1723e00904dd36eed52a07ae54b026f5f8f94cbb1fc10d0cf85a7858a59bf152bde44ca94b24ad7a198e12a952e6c22cc6880e0f0c025c6f5fa91f07877eaa2c87a6ce5167eb4c22e130246f4b4cf980e968cd1661b54f84e27edf26d76f04d8f3e74583055dae119aed73956d48aa5a8f9f019bc5ad301fa8255ccbe8c63378f820219a6322c76b8bcd172b0352ca68b298c012ec6aca70787066f0c866b4502ab81eb9e065983e6f5a57a3 (by decide +kernel))))))
    (s 103 (s 115 (k 7 9 19 0x95ef071b90322541a8c8f75a440a034291d648f6386aa79200cc1dbe13aec60c2873a2c06ddf67166736590439a1c22ce6871c7e9de5720be66192fcb659562f34e48811745ca9674069139341d8d46492498ccba2b921f570ab952ccb42e26c670909d3326c9048b7b2e9c33843342165e21cf2e15028c8bb54bf9439c1c665bd6c58a917327bc9344073542e4769c3d48858e1b25efa2a2e75c16c9e2c2551dd664c5cd63921d9301cf4f578ce9e8cec6880d96ae51982d039b3fcf2d6a77de4946f5917599659f59421e70386390ee2c7c870c28e8f3c9dee916603472408b51d8db6a1c875e6485c265d72a08b327ad8bf1c24d59bbd68d1666c62a2731440345ae5d18ad5439a1723b4d65d6899d305a2c1cd1f7b6c6a3bae3260c9c282d62fe34bead8b0a74ac7b5c6614d08f62d4e0006f52e4c25196c7a168944068a16b923d84d3adf22262d46e306365988a30d80c1f859b64b36913626a363c6592c451f8c8b3ca918e1aad1ee4933cd8f358b916a33c99256c5bd6aa4b7ce7962d46ea7962e6836a9fc6f5d8f8b5cc8a253a658f0245100e130ab5e64a86a4685c2b33d264475ac54104c6c3202b03b4d974c7e322deb126881783d0028334bb4a26df68dc16bf32a1168a960b457782c9d46a4cb0487b1c0d101a05478334b459344cc82932dce035d70f7065bd6ea628b52dd308f0c9d8d8bb4e9f87bcd6aec545f9d271a8d73c0cf73a963b6958b85d7639acd4ce03403d60c5cb1ea73145826133a58edba9aec614e1225224c0d732783115293d1614c49c53 (by decide +kernel))
    (s 116 (s 101 (k 7 7 13 0x316eb7e22ac1ce9fa78f57ca9d206230488ea351d7e5ead132403a18a7ce4984ab8755873350480a1c25135587344d04c95fc2062342c154d0fd40f35e26dfc78e569b62f549565346be1f1025530711c530acd6c1c396b356bc78a40c46f5caca993951beafca02db2873c95743d1a79a18646b93e193e31dc44533ae0763 (by decide +kernel))
    (s 117 (k 7 8 17 0x32a379531a240846f4ca2731458a48b81cd51ba29882d6bd5e055d8d39a1444d6fa2d2b1dad7aa488abf5a2c1992d8ad5a2f72a1eb93e4c28b11d6686ab4d7393cbac78cb404727aadc07583b47a51117664861a56f93a35a75d29e9aa681d113b1a44666ab230666b781579ee915aa722644ca65c97b98be3ba9041d76381d668ac032d2a5da56fb4957c3b4af72ee79f2ed360eb81cd7990ce16c95bdaf01bd4d79560cd14a09a0cd4fa2f926cd2b1d56f9a3fafd50181e6a17c9657caa5e65c08cb4482d0bd2b39a0aa80c2b92d863b40e8b6a035aca8969aad6159a9a88deb8488b1f0f2b01a67cd5a56f6ad146e6dd6b8ef5abc783ec68309b55595a41c3118ab1c8bad22c793d92b7f0c2b1da838ef580f8b (by decide +kernel))
    (k 7 9 13 0x3d2271cc1e22c6cb0116cae339ad1be6aba2fd5560653d2e49e756391c0d59a55926ab450e69ea9d355c59176ba2aa0f0e7148d7257857aac7548711b956c9aaec6ae7cfe4e6b4ef922f35a5559174580f9566d515701f2578260f46ea41ac2b0480dd055fcd759a3bdc170980d583311a21a99357f120d9255d4d5e79f03b1a240f2a30cbcaf84e5e35e66d6aa56f913cf4b9532f75230baac1305794d1ac2b01f0ed7288552cd0c90f8ad6e9e6b85d56b58267bd0f382d8601f0086f9c203b27ca8baadf35407e2c8b848824e940dc2eaf019e405a6abe83b4b0e0723b49e7a966f5ea4cabb4f9eea0c61c0fd70b9823e16a5fd588c76fd2370cf8f2c8ff554a33c7cfe59576b74f24f4da1f963b4a972b5e175580f8685b641008917f182ea45c0795de7c7a68e0c2ee3b69bf96bcdd418c381f0dd20de0726eb156f22c47995cf96eac3a2c862b55d6f25ca03d142b0f4a567c95eeca6cc26e56168b0d6b11820798f18b669d207873226b91e185670b45385b05ac076963c0d16bae0fc32a925073a2f478b521f15071f408c96a823e432d22e838603e2deb (by decide +kernel))))
    (s 101 (s 117 (k 7 8 16 0x4a867a9ab3cf508c06c3d5daa1a1870e99914d3db236bc39d58d7f983e020d8ee1b6cb54e3152fc7a66941cd40c4615fa4386026c1c1344c8875d46c1eeb11bd64b5e82fa501b334eba9373c44683860f3aea465c0c32b780d612582058ac852cc688439940d8b0c8654bf4dd192648b81cd61902e5508752ca6a881d5639320165613436817241952f8b45a7410870ab56e0843c64cb81924ca13281d5624dc62ac7cd41e87952add2237c83410f25c31dc41d703c426cb704cd6553359a8cc0699316a3f4d0439d7e9321adc763 (by decide +kernel))
    (s 118 (k 7 8 13 0xf4a1c4e9940e3ac89d1689d49c703c57aa39aa1cc7e33489c29a307a1c550829e90e47bad8a43f56233c89c17bc8fa1c0e562a7287a9c8f44cb7c8d21756839c9b70adc64304c242008e1a1b2a1c84013a17ca0735bdb3466166cd4ef6848331e2c35db39d2cb38aa56adc755c2673ca1d69c60b594389c00ab8d99fe50e0132897adc645b0cf207f1c267f8aaf8b (by decide +kernel))
    (s 119 (k 7 7 9 0x12865eac2a433635adabc6ce2bf55505d6593636ad06799bc0a4a33f559a3a13aae188cf2996ad4552e48faa42c2806795ef379cd9be4b35ae4c3e870e111bc3048ba0618aade818b02e18707fd4c46fde042378784d94c2f366296e3 (by decide +kernel))
    (s 123 (k 7 8 13 0x401b7350a6966aadd52d7e00055e1689f4f500a1864afa56ae333dcdbc674bc201873a56bcc6f9839d7ea64e100c4635e300134149aa4475b43bae73be97840342fd394c7fa4cb85bddcd6b1fc4dc90e550c0b6584a0c1dd4f33f78640bc269993a02a766bc52c36cf7521129589ab29b200763d15b3debb79de29a86b2490e2ccc940e4d0be1aa7a6c91b9a2d11a1c369969923e6b81b8cd3b99e66df490f99c3b5180cb5e3595702568e2952e4991ba4c98b6ace6a1d8f51c39475f069d148cb1adc763 (by decide +kernel))
    (k 7 9 17 0xe5cbfe5cea592c5f8d9ceb34c5eedfe896dbeec3a82dc70369a1c0bcc873470e72c138c0655fa7192ac9d28f61c40c8b21d6d920656baca17f7e284c92f7c8eb327d664fa1d895039e4462b686e381f0d153c0e4b0304f0c1243d5c50aa1e28f7901ce54d686633ca663bb51d6606ac655f8c5468d20380b903c01bdeb864156ea98c730799d199d3f3220f25ad599cc99a6321cfb2d5cacce418c0655853cc8df278507205d5a268029b16a4bd49100b8c9370a603fc81e65fa51b80d5ad0897b98f7e50546ed4072af949bd844b9eb99ab81e635fd7c384aa57b8138c8795d6542a5eac356791180d02b3c1a3bd3b57bc069958e57cf3ab3cb3c5e9a8eb327b50891a0c949698f57ab6532cab0555a8804e15c4d86eb223cd0deb49aa7a1e7c96287323aec703040f454f612b35af355a17d9e3c50b5e2f5ce6f5f27812d2900d040b9678bd351b2b2a972341b299e55d289c17a64924b73c446832499703c64fe12935a74cc981657880d878196d59cd8235a05048351f2c5f8a0cebb1b8d8b (by decide +kernel))))))
    (s 117 (s 118 (k 7 6 11 0x1102f07aa68f33a0c2bef550bc8b454b3cb9d4ea42a87320ae07097a0642592675291d1614cf34a8752d10662b0932319a99e132718314ba2eab (by decide +kernel))
    (s 119 (k 7 7 11 0x5a6c2215a20c441bad6d5fe517af139bc932705d8d062ae97ad1342c6295a4ac46b3488895afd78f1dd40576b95278ed4559d2a0f86f580c327341935a27d4cf60c4a3858f0ac0b6533cd5effbc8987258ad7533d6b11a8352c9249da248f701bd61649039abd6637cd8fd7ef4a0af86e3 (by decide +kernel))
    (k 7 9 18 0x4672f07ef51d289cca0f54458654b84dab5620935414b5fbf2b0198d169771e35fb509d7e9049de990e00c8ba5da0157a1dd5019f350352eeb148734f525c9dfd9395ed63455d82e387007859cdfc914176a59db7d9d78384da1b9026a91f6b7310b5a2db252d06499a79a455587351a24d6af52cc6e30cd04a41a6359a45e685507f9452b2ae0b3cc373271a2b35d0d2a06fb58f048b3ec8d267abc1ca9d7220da74ead46237c8d6b10ba0d9a8e683546ab471103018a4dbdbfe588dc550e6503550593d5bb3f20c883a51b1649f551039adf2c7d9e09d28d552bcadc61598d9bc521c73e9787a264a183b8c1813414fad95cfa5a8d1295a4c5194ae3e561431f2c074d1732024cb7184d01a96135040012a6b759871c4d221d771a957582406230adeb052efa78260f701791704c1faae322e6bf5222376bcc60cc10e057658009bac8b057e4295490e38eeb52c06810534fb583fa42988f93e41cce6dcddbc9354ff307523a68365d3d4a6aa8399e60b71a8dd6d4198658f64b8aad4b2497739ac30a66365a6c1dba40b03954a63e57697135ad7795bd440b4b85be6b22c96a2805acab5cdde55e4a962ea362c2ba2d568b749942bbf07ba40b41d25449eca75eaa9ce878e332c1287bdb75e25dd0e3c3260b56f4054cb4ddcf0332d8bb491e641952e12a11aae3e18af0daf2b48f3ad564f77e36dc8b3271c0e6b09b07a562d3e8b0a66b4bb83446cc1468bd2e1385d29a68949a871d568351845c16d108874c534715a14c4e2971d15d62973dd74bdd5cf74a601665e5763 (by decide +kernel))))
    (s 118 (k 7 8 12 0x42e80eeb9b9dbdc1d1c52cc2b3ca912d2487321b6d249025dbc6671996e80cee1d9d1723a5948f102e4cb11a6322c13a0578b0ad124924cfe391d1603042f839a85305aa72a3221aa401919c85562b45faf3223f11a95402155ad739f01981c644f197190c12c91e00dc5562340eb933d838f8b22c9682e18991e09e48ee33db45a8d12601ebc87d9f19560b5ddd835c2f5eca4589cf6ae4ef6b9f1f4c06b923d48838cf6b30051755c8d0b85143916a501d6853b4ca8175246f4798fc6534168b6602e24689d0b6dac8eeba278acc9296eb445fab9ccb21a25b42b1566f208b464fe305468bb5cae1c0a1190f460acde47dea46b2a6771916c745ce47e8cf32743a32007e3e2deb (by decide +kernel))
    (s 119 (k 7 9 13 0x12a9e978e677bed28963d4f635adabacf9e8f4a0cc558fc5ebb186d060ad8e959584928deb82f9274a763ecee933bd6d5a0c9599a77bf331929a95bd67942f8759bbf143f8e45acdc3c9686f7e8d5986d0bec04d23d0b5ad1a39e6cf079e686e4c090623f553fae9e2b85d56891eaafdc56e17e5ae51bf961fb555a16e35086709a87f9647a80ad92a4c715d192d44dadd614a322e191b2d33b2d227887196c831ab3a541f0deb019ad4189a6efb519924cf9ad01ce442a79add1bad66112d6c5a8c5426d57abe554e90eea322c46c8d147c88ba5c23155f0c06cb535b847f0d94cf52cf207be4894b51d279be129e6342ed295c785a440ee008b0dad7870029629d3c76c2d227970b496913bac01161354bc2ed58a4826b12961b4894b46a314e81daac52f0f3194dc3ca6f973351011cd7295dd615bd6e3 (by decide +kernel))
    (s 122 (k 7 8 15 0x75338e4968d5f3320af574755d90bf551bdf303992a4c88754b7a166b52f5beebd4cb05b67f10accce68201c056b5e8deb85046f4bc2bc4a90af75d3dab1163f5fbc46b56966745c6140329a578844b8c26fde9517ba84d4a46719f2cab47c5560342c1b38292a1dc4b3b2c06ade0cd58ee60370f0a509663cf9440267d3c0689200856e34adebe1d6495ab7dba71192a159ecaca59f6167b042fb12cd475483dca11564a152abde4baa7401f7bd9593ec36bccb6ad615ea81e8351a250b75bbf46256b40f5b8c5508131e951a102a9eb9cb3459429abbcc16b9a8c3285c139596e821b9d0988563472c219b28534b0ac432b8ec797b962f05e17bb2a0eef326ce8deba2d8b (by decide +kernel))
    (s 123 (k 7 9 12 0x2d46e0b5f98ed5a73caed5161ccb6d1e5df4fc23daa796d05a4587371c8d4e0e9f85eba7b5e0cf32ebd4ecff0936eb4ccd9385b5d8f868924c4f336e8ba7978e63ce6e91498e79e968e9f1956e5465e1629d3d952a4e1931c352d334aa2ef0e645b8d92b9f3f488b85af35739ccb6cf3d2e474580cf2a4436f05dbc19ae5fbc283690e645dd745826133d8c944ec931d162cc92b4ca59f7220c930373824f2e741d8cf25b48b795c2e60d0d5ee8039f97f3654b36ca7482da726e3a2d46c5b4d5cf8cd4934598d06d6dda7ee0369a47d160ba9303803248528bce7a58271526a91186d8579a29b3040f520a697459738506d345ae7ce0322c9243c70ed347b17e59ad0c9b314a9310b9f25cab75a2afa653644d1dec53b580f0b5499125d991f66f54377c8730cf0f0b3cc2790e679726c5a8cd74f32c3d4f31b8d0b (by decide +kernel))
    (s 124 (k 7 8 12 0x110bfaf31a032113416b37d1bd64a842a674201c29af8d0f2ad55840c55ea5bb64bbcb753b266b393c80f5c962a077a61d172329a3514694bf12acc470116af3455aa4af808584d83bd75933e2c091ea9376a7a33e97aa1c9ac07c3d5b4d8166534475e85ead813c0f5494470b77f809a15873250a13bad825ab33318b3b57ce9fc909be5c96c25992987cc9fd5af380a344cbb6db5deeccfcbab42ed515e701eba2d8b (by decide +kernel))
    (s 126 (k 7 8 11 0x12d1fa75c98a3dd6c7724c001dafdf45a170c1c860b40ed4acd1e43d191679a3c921dcc00d540b82d52ed606858e55b81c92832553e8b2543b081bd723acc6508ab808c5e548dfc82917ac07c3acd1f1b18e6c87323066cb4b25c175902526ae7217d2837b02cd5264a9526859564a3c91ab596e50d320cc06d8d07031cd25081b8aa1573966c92ef248445a2d2621057666a0f520e78953d8d974f5c925b9a0e6819f972a6254c58deba2d8b (by decide +kernel))
    (s 127 (k 7 8 13 0x6ac1f55c72dc10be6f5acf6ca5c99cd82c1b1830e05516abca22058e8a149334cd844e391a9c26c90af0bc168910af3363478a3666890be6b22d72b971d148c07ca548b9c2807c3253bc28942a8b0c85e736082ac62cf56c41cd6ad6a99f0371b2c3772e1c252282c3215d16a362d72b992c1c2c26e5783dc81c718e4b855cc8c6134c2263bcaa8e008cd5171bac011d330ae525435b35877455bc04deeb405b6c2b04b376a02c8c4e5b58e637261378645eab52452d56f540999c148b8a52959c032c7327e135a97699bd1204549a65d561e335ad6231cc0e960839c116a6d5273415b8d1492941ce8b21d0d2067a266ba55a6ae86d32f33404acd94a8899ad6b11c045af975ca6e482c552b0745d8deb (by decide +kernel))
    (s 128 (k 7 8 12 0xb84be1905e07f50bf5572a5eac0d0b22f1b4a178af5e3eaf5c960b69708582bd70323c867983bb75583c17447953e55cf03b18254a8807f973a9e2ae781a175ddfa53e554f0373fe6ce41e6c529725bd723d5b4a170bd64799620c86899d7b4af7a3ed283bacd6d12d1172582da21119296c5c66d209dafe7e15a74bb1e0cc6e1e0b070ac063b41b4b8c8b323ceaab72ac0685b8d1e61f022689e54e9ea80e87088001cd1307e2accc9c6085e3542c74b008be2e722c19bd7c3 (by decide +kernel))
    (k 7 9 15 0x1169de17a1e0e0dd96c9e8192aed277a1cca076301a6567e488dadd360eb55ab93ab2f9265030adc6490eefdd92c493c9243bae55cf636586e87320cb2c37652e7a58730ae8b04a327439540066035d6b32d340ef43c0eebd532ec6db599e417ba446e906e63a2c598300f2275c9dea4655bc4683848f13c0c2b06f36f765867b92efe47565a1c727503b1ca74b544607b270b552b1381e8a96bcd720856b5b27af72f279299306c016a48305e865aa793a6214996c68381b8e56564b49b243982cc982b9716359caa091816ca6460e6b071d852d948f3c88cb6838dc088b718e5c58e0745a8df3c14f73be68be48f229a80ba7da54bc26934a919993863bea88e0e89310fa81e1cd46e3248ac0c9304e120b5d1645829734f64a508d968031060bea978328b61c247a9e10ae07d5925cfea97c2a5d16eb0332d0b454f4586036148b154a6ad5e0e332d6b1cba91e2702d152d7b9e53265ad745f292c73f502b2ef7a49b0ddad9ef17a6a3653ca960a64e460a75f930dd1b2e0ba2d06796a4813e27911a0c55ce65c0deb (by decide +kernel))))))))))))))
    (s 115 (s 98 (k 7 9 15 0x8c8de15a9d119f1e0f8e0a8ed528333ad12897a615a333614d9ed70a6df6f3015c3b7870c033a2c963933639231e1de892bf4225e9856f90ae67a2c59fa4ef44bd78e6890e381e70a140bf4f7145e0d8b2dbc5a73dadc5cdad06eb952fcb027e33ce9d954f3014e47196bfce63492d5be648a9f17c301da613ac68941837ae41bd167b4948bccb110f6bf2e33f90daeccebd4a215eb98f06b251bcc5162ced38442d3e39c98f07a906fcba445858263e5c3c16833f180dcb448323bcaa9e3cf734592c9102cad719b4a13e1b14d7a9fa0bd94a845a247b9e7eb421ad16a5a25de333585b2adee321a213428ebb1e8d1247d73ef3506e47f0b2cd70f1e64903d17e301b07ea4cff135c99af0bccc985b64c03372e1492c903fc415133a7b34e8546232602169b7859ac2c92cdd88eb72d185325a1b70f0cc737a6d923dcab833639fd7aacbc99a7630b4266aa792e163cf8b7ac3387d28168bd40454067aa65ed254ccad217da63bbd3908a17d1605b16a932fcaf3c3cb24705a158339ae54333585831cb3535d3f0b74f502033186d01acde68ab0acd2ab591ac59b29df858558c29c53 (by decide +kernel))
    (s 96 (s 117 (k 7 8 12 0x18a50315689e837489c880b64ddfe946eba26a582f5f36bd7560966b7cfc60f0292ce9070305bb79d7822cd0d0f39e177c264d4b2cc9dd34c52f3e4994eb41c0d8b24cac0e960e090623322673673c25689a972b456b9e0b81dd7436009735a6d8a2cc0e966b4654c9c4daed07c0d06e5b247b8244734f97dac4a3420526da64735a3322674648f73260924c7aba5d2954d775853 (by decide +kernel))
    (s 93 (k 7 8 16 0x2acdf2790662d7044831cb5506e136060f1e6ff16972d199138cc674bc68844419d345a5cf9b2c6a0cd4ac79ca8b1cfb4e1331993c5af481e76cb97085327c9b1f0b9734db22be772feb84ef55bf503c6d4c8b14f804b50846466a8f1988f11381324850f2a4d4f198c9307aa856b4e40f0e6bd1b2c04db199bc72e7a1381c31cf29d6e5e3a18979946fe78d09c66a8c13a628f73064c549263d1b2c012c599a5cf1ee95d1659c541d157665e5488bd18e5998aad73ebc479a258b9d0215a8c8bf194da3a171e2295f0e33ab84a34a62c570a86de7c2f3a1a255d2bfca503372f8b (by decide +kernel))
    (k 7 9 17 0x137c0deeb002b46ca5bc0d7a7001340128704f8c199d6ab60056e9d06df6fa2dd472259cd2da832ce8f19d6089525e9c04a0ad14a46627cba2c59b17ca9b679bf2147ba569b48f6cf131675c2cf7dbdd343c50bfcd9184d81833851ee958d70348f99ac58e78fa3d27c0333ae88528dc96cf7ee7d906e873a7406bf2d14bc1225b64ebf4f247860c9cab374cc9775890d6ea8a5313f27546fe4c5f25d23ccc197121ae8b166e596482083eab508664abf17a371b33666da6e933343f71cedf723779498e734d9247e25ee6455027d4c76d10e6b51127455b65bbdd127569f2ad93289f5349b69f627c90bc7305dbef06d246370a1fbd5c2ea72cd19f8cb2aa8383be6ef129adf2e70583f8a59de7cf3670348bd1a2e5c725444d9c1614e46db4cb892a85117cb5c96fe4eb6ff22eeb99a8c3a3e5c5d60a25ed60a8c1f23d1bad05726f91672a63cf71b5ee4bbb80ae8b552af2debbbb2f26de4797db76faee7445f16c5a0dda4af9a5992a4bb139495709a15f2984da50a724e0b21e997808379b49ea68c6223c128305b35fa92dcf28cd558b92fc68f84107e12255d7bd0d92674af8b72d4703540d5a540d1b32dbc22b34ea8318b2da99d562f868cc89c658f8cb1f04f82297a242b066138cb338233327ab49aa7e00f55710312d0b (by decide +kernel))))
    (s 95 (s 117 (k 7 8 14 0x19a34090a29c808c66dd280e719855232e72a7cd6e324850c6790552d9548160643860866873048967360838e3519242863dac1247c2c791ba48f8706c8c894661cb018cd04a65cbbad4972fde16a929305d6433563b918d2b41a03493358516b01a020116c97155d4e840782a968a8495964bbaf7710321836bd5dab17baf6972618bae4c1b3f2c17dbff307e35525963946d89a8f86926d7410d9a16c58565980e48a1c4576679ea127e6439563850c68d244b0da5921cd61583324b57454a46e9ea8c9969367334f6b2499256cb4d977c3d599090560c218ad6611e068a9ec11454b91853a48053d2950c8c7095086e5893 (by decide +kernel))
    (k 7 9 15 0x85d398df1c2f9f6b852ce8fc0570a099ac17476a14df22ce46a7a4b1d99a7b56ef69d3ed2c3027e3fca94deb936fe7e8f72a70a723019a42badf6a15e4685e248e79f19e58ea369a39518736c850c68e9e69c6d950834c6242cdf2cdf4ef96005fce4580d14adeb41a67c07944a990b528c14ed48f05ae60b836e6a3150e38150a370c6f5a0d426cdd5654623857bd4e2580dc49b720a5ba7ab4053318b354a1ee90e3841a63f2df26049c5776db5de17cb3668890b351ed7597ef758bb97acc695de481b74589dacd7e4b33f2167b946e274a7183855485351baa3722e89937532d14bbf9756858570a179b7dbe14db82b130e7d9bbf418dd247f0c99ab7dedff815e0e93abd5a160cd8bb49577563c29da70f7946e03354bdeb35bac8b41a270e3841bf598d76116a9138244b166b97025a5634d845ed72a27120e00d466358ef976e64cf255def4aef20019c6748a8c96186d3551c8c2998cb22dcf3b5c1d116fb414cd375879c8b1fbee4c6f5a57990eec9c1833218e65264e0f95138225c0f3269c1be468060cfc6e5e29648ed9d059302dd152b21b33c491cc22242cc11619d2b5adeb3db0be5be4598053c8d32340a245916ff59674b51c28b43225d3384cbeb34bb70a6966387cfdcdde606b3db08b3f4cd7dad465916e8a56f590ff3b40c949648683ace521b8892fc6e5893 (by decide +kernel)))
    (s 94 (k 7 9 16 0x75a8cd3d381e986ef22e52f5e418c13e33af926745e9c00af9732c5b248f3ac737791fc0d70b0a455cf87e50e1cbbc8f9491e6374ed78ceb85f035f96e5ea426c0d2bd334135d30be5b54b3f491ea99bc86f4ecb81ca674ad8b3c9063d08795562ecb6cc0d29cbc1ca5fbdd3777c98f12a94a3312dd247f298e46e923fc0242ba54a31f0cb2637cfbac8fe531ae48fccfd65981f8dcb018ed327543701a5cf4f01a00c629402912c86f9f5e055a224f480c5857f98009e1b26174f0296f65c30362fc685c2c2fe7c604dbbe2e1f83525cf4b5583909cc0f1a285683648578c42ff044c07a91f52b5c02bd1cd72994bd239e65690abbca639fd6d9fcc33b2f12d7e14ae0d2b31bd7c9d3c486685132a37865cf1553a5cd785d248f45429bfab34a109643fca10bbe9fc942f8b039ac13b4135fb933ab12c2bbcbab2515f99508bb5a4c4a01f657b8012d878bd94a0185331c53 (by decide +kernel))
    (s 93 (s 117 (k 7 8 14 0x115cfa786d1cb9f5fd0e4d762d899cd0a35349ba58cd864bad39fd4e54b335851a9fd6a30cb1ea70ee194ad12a1c6a5924cf0024638cb9c461e958a1f9305359d32498708c64c41780921cf825665ea518083a3a6de09589643053a312a4446f2b45c8874c008dd46fc1857ab3df14cf1223b91648fe4e698678f2440b6c957efd2242a4732e69b1304882a273a66412fac3387964c61435893 (by decide +kernel))
    (s 118 (k 7 8 12 0x1e912d047fcbcd2cfd64379a2dccfd1b3347ef5289a279910c068535c91f46b5e2cb486190c94df26c421e4d6240e69ca7cff59cdf199666d921e8c8b2da8557f0a9ef89085afdb13d4c04a1ae329447d1f0dd680652fc4bf32182ea4732f4b0b3c9075eaff5d7f4f24269b13bc91f46a37528c55dd4cf219a4b2436ae84285331e25921f8dcb442f2afa76614d50cb4b2a376eea54d87296668f1f1916491ee0b4109ea957424af878e13a91e55e828f131f872f8b (by decide +kernel))
    (s 119 (k 7 8 13 0x49b24899253854d78ac76a4978ed4b205bad37fa0bca9e8c9319f1b3325aa431a5451c664ba224a376e89ada74036e6ea54d8653757cb13acd9c8d10f35899d0528f47435bb9640e1404e32a1bbd0fc645a2148a2a58f324e215a1344856e508ab98d2be1a2151dc06f71e83cd1374d5c2b3d0cd0b1c5898511384a86ced70828168645a8e16a2a58299699f5ad454d098695b178a5327122f0b752af6a65f7b5679a1a8d1340122e5d2caba5663fc80da03cf151f8dcb (by decide +kernel))
    (k 7 9 19 0x1c9085854fe429aa189cd3fa05be23735ac2c75f14982b0926f36f8a36a6458adafc2b5a98d11c10af868cf78585926e483d00522683d7042f81f939a7aaedc0ba25b9d020c94075c4abf719d5c2665d9209a01c419d306ebf4df16e6b51945a4411fb3d5c26ca74c8b4532e30560959978a509734d89b17e912c7ef538aa97259249274c48864b4e845c48c96bf48911f18015f0c923dde8599aec5d46c5cd689cd0e7d6b9721cd666b972706a645ca4ce5b58fe065cd297ebeb95e0bf5c1fa910739c8f1134742695c321a4d65c6ef421e20781313aab9ccbf5aeef98e7f7a518c568eb5c26b0af466b4c69023d8946936e8847921c0c72438314dff9f4b776a64580040be8e861373245f062b3c725c24d0f2e18fcc5c2c79fa5abe88522f12c5a8c3980d5283c9385d031c29d7800332db4eb889a92da6983ae8625f8f14a62f35fd7ebd0192cdd3c4b3a12b7e64379b2517c107016bf4b65bf98ac8b3cdac0d182daa566590f0b9571a46348b212a1c45b04d790ea7f58e48f5f836ad6918da045fa6cb8b08734d89e6568ab867eb0449cb9168a1c21e8d4603592d79063e1779a1a6dd1291489665a24835ec34acc639b3e7b8ede03dd4630385a15fb626096eed44287d76a3de00d7e372c26c2e1e3dd2b09b0788e57c3244f3544ce98e6f2c30999cc99a454c396035ca2f894873854ac798cd19a1ce6bfc85e43c08d26951d59bb129663d1853 (by decide +kernel)))))
    (k 7 9 16 0x6914a5eecba238307f1ed6996bdd247f0606bf53490c2b14f9cc63e73ac129415b1609f3983a14c1c8e63b307f18d6e58b37da8c0e42a56d35db9ed83b03da4dfa84990c2bd583a8dd1f8a184dd1474a91b64c6d081ad5d7259e25ddc6aed68de70e963e3ae704c16a87403e06df6a741582d0dd9dacb2002c133da434b5576e402b4a05a1916c5f2908392d6a443989331a420e634835093dadb275d08b9faf135d0e16151d490e49b13c5c9e3c5a56e5a8ff375e7d0b9fae55a31a6b72828e06811bbb5505398919a5b941ab878a308f4cb56348a8d6e6d503686a372c061b57269e190fb3075ae057a855aa12a031615aab1eaac09be223819a8515fc049f8d0b0db34f5cd54e142a1474cc9aad621572d13639ee4d0f993a0be6ba18e5c8c936a2e4f842856c34acd4d6eb19ae5ff2448351e2870556fc321ea48ed36bb34d7a6ac5e65dc369d6c02b81d24011e096494d22dcb51865cf3cb0cc6a92bd01941f80570f01bd0a8254ed15aa70c97036ba4bb109413714c01661590c49c53 (by decide +kernel)))))))
    (s 118 (s 101 (s 117 (k 7 7 10 0x3a5ef0c98ce6a315828b589d598418975913823932dc60a9b74f34996e598f0b19bd4334cb338e50f090e01cd8adcfdea951c041b9625ed759b2f05815224e913bed12e06fb44f30e5ee6ab41d0e7287238504f9993c838c116f0a85c0c2b (by decide +kernel))
    (s 119 (k 7 8 13 0x62f65af0063125bd16f64c624831c800a7192456f731eee3478f78ad6bd69fd66ba4add6af283427c3d52c9e7811301a2242a2341ded92e0070a71b0c11daac01e66c8b2f4cf2a341f8cf26a659e40fe315b87e2d9e87a1f2d03ca1603e1d577936ef42bca6312c53ca677065e17ca6705a84bdaf5327f006c3fe04f2cad0c68344a9d0c56a9c0ad509719515435c668fa92618d6980dcb (by decide +kernel))
    (k 7 9 15 0x2cc37fbe73f7c908d0e0fab8f0b1ca1c06089f8b85808687031c8b057c935f96eb6502e3580fc66a6a675ac29de6f2c4fd5c5240096d5c5faaa90bd0f4660a1fb78531322d26fe5a964fd549b5b2d04ad66b23c50babdea4d6466cd2699488ac6b463284604b89aadd6b4f30e30b2cd0c17ef42400adeb87150887edb15f7ad6d59a7bb8f7a48d21301e2d0c44b81ad3e1ea9148dda0aa02589e526799d172bf0445bed456d5aa4884846b5b6d6bccf33a6daff9815d3c4f54c4b4455a84097b5d66b365bd3e82b156a5ae67156a12e73208f1211d0d07aaab68bd8d2e62386123c4743c73b9d17bc22312e067b516cbe1e91055d43f012e86535d69b30adc64385a9962639bbc32637ad36a2d6208c730fd6a3accf7318962913b25eb01a4dc469f4a6426e65851c6884266334bb739b65f071e171911e35bb91fca65f56a56f50b4cc6799da47f96a011ade6d9f099380d58ac771ca93156ad69897b5a325e9364828ac106c3fe9a662596692b4cc683548de597af52b4f86291bdea9205e111897e3a18acf36856ef71f2b654625c39982f142f213303e18225e31acd23ca3d4d9efa9dacc6b4c06e5825cacbefc5706386d99cfd78a20c21dd225f0e870b588e7a6de3a161973e03e5cf43fd7ca8780e5c312c59c26ddb323868e14e1a2ed39ef8378095d61936ee57b40b85246534d923863580eab (by decide +kernel))))
    (s 99 (k 7 9 14 0x86040d53e06d518d102fa7e9afdeab4cf9ca6c135a4747c591603dc927ce0321548a8a805b90cd68aab11bc5ad6d37cf57c116b8f0391685e3eaeccb3478e47b8951eccea6b172cd16b58b305a672c98666645983d110f478923c0fc5bd6eb83133e1e17ae0b74f813dd48e85bd22bd473acc17037580edfc09f83f3a16f7ad12893095a16d5866d2fc52eb2978f7c2fc3aa1ff5cd6a032dad96e2d24933d2d0157a3d4f28cc5aecd0b8cea51bfaf8d2add9f9384ad1dee49f166301f0cd4d6868b680969509e085c5214ed227a0dd60fcc80e32254595335865214e4b15d4d0c01aa0d7ad2b2a7bb448aba0e198d6a363aa8ccba666345dbe3297f2419e1619124a51ba9462aecb7032d5a01baa8dd98a70f6aef2ebc30a663d2c578b825fbd278980d33b49a6de6bc5ad75962f048893938a92c54abc972cb9345142654e2f4645babe679c2ece4f457ae1d652f0668dd227c20cc52cb64bf2ed3838547b590eb2880c1682db2724cd44a537c9203346659062933cfa64b51f8dcb (by decide +kernel))
    (s 95 (k 7 9 17 0x46a9c4698cd79214827d0561916eea23af32d3c2b21d544debcc88e0370e014f2155ad68596d5aa2e61f3f7c90a98666b425ee4722dd99fa44a558f1465ad695c289364c6d901eadc01c23a57a37acb6a37857e6c97ce52f30de49a021f2f8c464954e8866496e6d928fc108cc75b7ca1bb261219d3848fe04625a2df063af42f124745ba7f1dcdc4c33106334c6546604b7ad189a9912f410def4ad520cdd5d60bd12a14d1abf4b954a060714b31a671202f099d4b95f5a0581711b7dd0b54a15f7d12414c47e301c8e13278b7da9db80380345b049b74b139ad87ebfce9625fac90e74b3db35febdacb2b9d2c06a3a480dda41b11aa1ebd9a0dac953afde24ab9b32c8b71ae574e55d0437d4a519e3ccd50eea54dd4cb12e998aa50321f1a356bb87298b3faef379baf8d3b36aa50a7a598fd234c9a2ec90278976282e6237ce9e3c31a651152ee74db6f968312d17cb1383a1bae64a01d351ed69b608b315e2712eceeb06899e25a1eb4af32870e2a7d225a1c59b27060cc8688922daa4108c192e161b8843c96d639c129fbe48598332c89e55c92702603f1b96b933c8e99239846cbfae72675afd419a64566b9b22886934560f0ce0d146ea03990f89a0d6ae2b9946f15aa4544b6ac870ae5fd60a24a7fc965d9a831ad7b5d2cac9c29c2e586699c3a599dd418234c6a580d0695ec964d11937ceeb45a8b71447a5f56c932d739dd7b813cf12c8615c53 (by decide +kernel))
    (s 94 (k 7 9 13 0xd491e41b207706b27f3b9604dbbf654bd64eb66e0dcb74a256be5e3956393bc6b6aefeca130b5caf721b965cf4bc5ebc931ce14abfcc6074d52a5dc21ef549ba23d5205fc641cb867cb87e394d6a42f9603d779a4dd1167921b965cf524c11a07bac56d5ea594d73d08872976f27039250b94b97e36e683c58a237ace8dd283c58a156d7eaa175274bd6d96acd6ea54a39a66d787c495bf36ca121f3da94b6e6636abe8356b2495651f5e529175acdba79571cf56bfe6c4193301be4e91235e8d7acd22dd06d0c1e2147ae79be4ef55ba7ae398a70f748d641abbca1346bd57ecd9297efeb5569932e4c99e97036ebe8a6cc8b94c9eabc60372cc7cbca35852e48f3c93731f6408ede4fc3c6140329aedd16f8cd42b42f96af16f3348faaf2df2673da65e1b9d3c675be7b3e711a6316635b249b99fb2636ebec98e4f03b355f8c06e59ab9151819cd6005714c4b (by decide +kernel))
    (s 93 (k 7 9 16 0x1ac3f591294aa9c894a07134c800298e68e0916608de03f1b671b89fd4c625ea4b55bbaad623476bcf7dc9115975c646b01e96d91389697a98e478b3933ad739338515341de5129485bafde34b5997c305040708a658bbad5afac684609d304dd744c13e49aef342f52eb4c4ee88b34b52081394a150adc665f2fa9714e3c11830379bf4edfd2a33143c78eb4c95a11ba6840d2b12c87ebeae5fc116fb7d5c40facd42f721162b54e0781e36662a6088d4102eace078e47292239e005e65a0da5f189f56b1c4eb5865838d56d8d11990940c87a38cdde47f1137428c11e0736cfe4b83c51897a985ad50decb1e7e7428cc71945a2f0dc7867b8f56c374218e165429d1714e9f8cf54265cc4785ea4ce391cfb322e1139d3151ee20c68fd2a73025d0cb259a6e63474bbdabcc4c16459a7c60304b68f7bc917759e74b0b3c817138928e52678920d80204a522465e8c86197da84b3fba5ab4b25a05c4654cd7405331a56e5baf1f57452f8d5989f1247e375d9254f86791ee95c72265904488fd18227f8d5980e978e2a1444c3c4480bf8d07ab8ac3c5e1ea8176aa1a3719adb00b864068a1bc36ac5413181cf2a3d6b518d2b2a7f9450be9c8bf14372f8bd513ba46807a941a2a52374c2359966a15089f55c7f5a2a5b0cb2272ca0e7214e321c3f7a9d483215c4d327512c8703f50cd0854ae4b01a2487908ad669fce9e430996599c295392c59b2406e58345cc8c901adec92a1ae9f2372c29c53 (by decide +kernel))
    (k 7 9 15 0x1c6bb2e88fe0c728d70904a98248615ead5424752f035491c2f11ae5734371b256f54a0e009e80252b91a8d16cae54ecdf46b9f155fad020fdb00b8b22d930354e608b471f677de126e207860c6d0dd9f2d002fc7238c95711a45c6685dfe3b5ba78f74bfd4a84ccc6eb6cf8015f0c06a911bc7dad2936c97a541d246b86ece92a3239edfa939ede18a76b06867b407e3fcc1c8024129b5db88c87c4459a937627911e6a4dd89e455f0c2b42ef3798e6d47b4e6fd623e5f3983ad720494e7329ad474db2b9319331ae52fb7c1d307ce60eba1e219b2e6353a56e35d97447f079762a5d9e3558391f0b6abbad1698fcb54a65d9dd11cf6dd78dd5a8c62cdd6a53a8ffc6a4fd0a4fd5ab1c9ed966e486e7350e74dc6a3dae17cd5117195c8f34b29ab936645a8cc68f0f6b569e444ccc70bb793d516d31b3cc79c64082287d931f8c06e5d2633c7018cd526df3b439c7019170911e50f03a4a549f0fd70ed00d2ca6916e59ad56a3e4f521c546b42a18a95bac355c3038cd579214c540dd9c2d523ab9775f2ae5c6a3dac866934b574129d5aad5c7b5c2e926fc30198d96a37163a9572adca84191d808c54070eb7861374a8ee0116a1cd6a02188e0615c53 (by decide +kernel)))))))
    (s 94 (s 116 (s 127 (k 7 7 11 0x2348be1356b7384d2af0fc725c6c1d61507a4b776aa2f560feb458b36c92a91269d703c1b163911ae384ad186b99bd48d36e80b6eff9048174322fd655a6dd016dcd13bdc35799fbc0a8723e5ccd0caff3f956987cb41c7c301daadf89b79063559daad603149b715aa58ed455ad86637ef39bc39adc7aa1b6bb7879d228538dd56f61c0deb (by decide +kernel))
    (s 130 (k 7 9 14 0x3648fd55a2242e92479e5eb21bcde59aeb50592507e0d339aede1ea90080ebf500e36085c2aa2c82eb4c4c97c6f5c8d3215cbe2288f606b4492b8e1bf4d92171ab90526799af076ae3f8d784da1ad00e12135afc2dd586136c38d0b856cb6579f96d9c2dd56f4261bacd38debe1d25abd2a54325adcbadbceac78ff75a01b631660a997a20d57e6d35352783556a082675e0cf2898664b76f52f970f4ae9247d8d0bf4e2036bf6c4f5669ea9d76a774f5b1679149d71ae9340cb8570a00d64f1ad49caf003a6d29a2c82d978635b737573c37521ad7047cd78329eed7d57a6cb4962704dcf55e935833acf30c3c8052cd4148b9ad53cb85a5685f29a8b76ab0d9d7a4d0a4bf339ee5a8e9af3356a7efd495be4ea6b12c969179cf0b53aa26aa44ce99adc3ce9c19300f59e4d6973a9b6b7fbaf3f2fd5872bb7f538e8b3cedf40170679a4a3329a74cebb1c53 (by decide +kernel))
    (k 7 9 14 0x9574b8f1739d78c1152add38c2b35a808f45d26090faa55b6df2a2c599e6478848d71603d52be5320b215f100dd5c6c78a70971b27b8a235d3d6b6481cab8a7136b375ad08679427a3556f2305a895c8135611729a0038a735fa5af35aec25b75b5ca6abf2972705fab5683d5ba223e5a8c9957ea4471a8745c270946664f1dbe894972645a29ed7ac2fbadc7b9da82eebb545dd76b4b5ae4910e05745b16c971ea45c0d9aeb5230392d009922cd6468582d16de79c382a16b5b160b4e9ea5464c16888ba59a01c53aad4bd1a144b83c5f489673a4973d3eb38596692c59676f7a8a6c36adf69b3cf92a4c912b5362c94bbc930e2f73820b11b592e65358fc5aafcb60d5a0d53431436f14530afd3d41c4a1a01b870acc6a042d49ee46fd1a15c166b4cb80d16e359645ba16d5956d92ca15571340b8be5a9bb59ad7ef83ce7a7c0d92c72442a09a45cabc64922e8315fb95755f967374a13e3a1ad7a171613516aea227495ada6b559764c732ae29b0c064a17e64afa25de136fbd13ab64d5e64f1a2393488bc1e377e0abf968716032563e1e542689a0a5d576aa7f178cd685ba54f63cf2026bc5e2deb25355a2a52cd54f4a61aa48804d714dc7c3 (by decide +kernel))))
    (s 117 (k 7 8 12 0xbcb1e994e4295372ff3aacce222c830cd406fa4c85cf4b05a44c92bea8066364ade0b4ab84b8f50bf576b0e51645f660fc1c4ab29c26dc7e6b92651e1580e6b52e966f25a245933ad6d594d6a6a6a66b75aae2cab24bf711a499261c598c86cd23f7f161580ff3226f71f0c949243f217aaa32c644e17ab05dbe4b82b96df15e2f0c9682ad684159177370bb711555f9a97d90ac07359aa6473c321e2751de8b14878af901d14d6158970364a73f36799ec12e1d082b1499ec026882b46644c8699305a9dc2feada6cde09a24e0564342a4fe58efaa53ff2267a5fe4aa8a478fd693966301853 (by decide +kernel))
    (s 119 (k 7 8 14 0x466bc11e54340b35e1eb34c245980dc807adcb7533e9ee2af25ab4f5aac8b05abe460725a02af2290859a91e94d991bd60b37c84a85c556c5a960a47ead832fb5ca9f65861b5a96987d5522d00c36b521765e2912d066b821b7941c737afebc51bd6979b0f5c8c1512a7b258663124acf3d9338cd700a85d8d060a5dd16e29737083c56bc069f84634e29755f0d55ef5a94cd3dee3f56aa556ef5ad006891f60c69508f61fe6c88fb135b97a3 (by decide +kernel))
    (s 99 (k 7 8 13 0x4c1165ab86af6ac1f1c4688d14cd6636d69d61276e06e735fad5f3475db89cd4b7e653472ddd392369a9df87e324f014d565b732752523d1fab64aba2938533180cd697878ff3001243f56be000e18534694ce03e500b5c0d1bd73376f1a34bb7da3aef6a375248f2d1f00374bd7594501b5e38001566a35f0dd363d487e21a491f639ac4a06434a90086cd64370b21a434cb953606323c86a176043b1a34575d380de886e1e6af580c7a5a65a6b579781e8868a67459aec614dcb (by decide +kernel))
    (s 124 (k 7 8 14 0x215d389219ae24aba2f18136ee8aeb85bad8e93d44324e00ee94c7c2b974582d2522190d21cbadcb2e7a5a28a5af42d17d5afa242d1992c1ee7d14a5d58784f156f6bcab5459d942e8b25fad272d19993d51651eaa2df02e7849ceaf8647adcbbac9204a3e12e582d63d55cb166337064ad4b792b96f5e8dd24deab4f75aae3b339daeb558a905f024f8e463b4eaf307f0918a7ebd272c0663d5c38cdc1cb4485a3364e36373d72334eb0abe68a44eeb05ac78250b2386d0afab69b74a78a42b018a5156f7adcb4735d66b2d586d2ad5217a22cf031f45d6752a5a7cd70da6a9f2952f1fad422918e4603ace97afd6921731e2486e5a73 (by decide +kernel))
    (s 127 (k 7 8 12 0xa85e6f4e61f8e0b40bf2c1fb54798f5653e3a3c4b6dbe54782d667205990d6ae0b4c27009e0d8bccae77845929d70a628bf3c16aacd36bc169562cc9493b542abcb72c233cce3626fbe7e59178372f668a5b9cdeb912cc6a17bccd69cc5337a714b148726f5c896634af0e273a5e137ae539a9775aaddf2794ca6eb938974a9cfc679662a4af4e7f9e179a045cd6159648f2c91f6bc366629f3e47792cb0dcb3180e1415180b7580026dde9569aff566f20077960e598f95542f01e6d42e890ab2e438cf361cb0522959192b97039ae955559ad01d123c83969cdeb (by decide +kernel))
    (s 130 (k 7 8 14 0x265884b8335b74f3768f2fcee94b24bde75c985def2850cc2b653be1bb72c78af52725865664f6e6c5f8df2f9badd2535f99a61990cc6f8fb237c4d3ae75c376e58dcb550543f7229c1b970cc6691cb992b9dc8e9b9d56837c81dcf3587cf72eeb748b71be89cf219ad43f148bf49de87527441580d8516bb7e161b3a76ae571f35421afd56b0d933f18978af5abeb5582eaaf7704305aad0b45a0f5916e953d1309d67b5c685a25cefb62a4b7ae463b5d35942c2c8bf57391f870542de8860b5952f43ac90d082bacdde4563e1d6493b67ff224ef95d62b62fc2c8bc64bee7ebbbdf3b79176372e6b (by decide +kernel))
    (k 7 9 16 0x436ef0a23e442bd6f91a93bd78c1414eb05057a7097165857ab390a0e662f237fd52afaa8721f53dae8bd58243ba85156f90bdf3b5a53e4c7458b35cae60a4687d571bd6c586d84af25a5f1b1675ccd3a76fb435aad63ca6b1151d64b4a98a8ba5a239b0dd3885ca92cca86bf2e56f93ab16592bdb2c59d6ea618f0da8cfca8b21a85db3234cd734a01ba986fe04b33d16358b321b37dd11e4b499e46331b43c6033cd8f10b7e91b6edcbaecb01b3dc697295758b37499c06f5b960b41691684425538735f99a6eb3542fd4e6a0cd559bd72305a7942e5377984559be46a8b5502e8303c8fc7ebeb439bc8f74d14d75a9181c9680554382d9ac8b3591a175582e9e0b35d6458b983def92d0f234aa4b521f15c755eade51bdd6d6e901a8dee8c6942cdb6ad0560cf24b4ceb5a215a1745b16a5ee6116057d9b08742d92443b476e976343d968892560b87ba48bac90c148fb1ba71420ac0f8ae3c569b74690ac075cf95c3a71420ac0765fd7cbaa03b2e9ab9371a13253552e4735b27f320064ad49ab3fe8abf1baba9568bf9427968f5096e62b6af6b4cfe4ab33e66478c076ddea16f5dce6ad1291fd38d78b701acef3a790b15cd09ccd16e024694359af53c9f792cdf4a63bac86a1790942dc00d6f5b96c96bdb2e58b7a585c91126ac598d70b91edb26ac96c729e5df958ace8371e0e1b3d13268a33ea126bf93cb6741b8d0b31a874e29e494efe3f5ce69fe4e46301d57c3 (by decide +kernel)))))))))
    (s 124 (s 91 (k 7 8 15 0x22e92dbc34713513f4899221e8d6b11a3a7cd477b22499d9bf014ab35ad1a2ac456b8a60349a426a06a923ad3cdd3e4f16f8accc733780dcae1397c9ea9d2c39aa638c90e765d54b2dd1eb326ef53571623326663f2c26da88d2b06c5b25928f530d6b7cb02add7dbff0d6e930626c5c53a2c36c5142106d8a23322ec92175d671be8c4e4b48bd4d2be2bdd7a26b1cc57d1b65a813d1657639cfd5258f8a28d15445744c77d1b65b2f528d6b11fabde699cbd669226b5c3148ac9fc089ad45301acd9a03fde84e3a2555e9b16ab410125d09ee60f1003eb8a6558ab3304ac9fe5b1f6ab7da9576ac5c53a2d39aad63e2845e3ba3a7b51698ff58a76589ff284fca1089f6608cf2a9ccc99578b5c21acde6912671ccaf01b6436dde03198ed84b17147a6d421342781e93 (by decide +kernel))
    (s 88 (k 7 8 16 0x8989b77e811a3a7e5688a00e174e67ca44e9a1ab4491ce945ff24346238c8814cf7c23180d6b8513c0f73adc1d2c2d42ad1195a721ca967e5479df71feb17ba92ff43de4691939db17d2c16e9e180e17466372d52a4a992c4b0f12e5fa743b3acb11a703d3977590e16d664bf543f12f59ac5361c280358a6b34cbca80f43d6e598e8b6519aadc56c08bf03d315b6cd2c79e28cd467d9a064f732b4373eeb01b55f73f46631daa5da8afc4ab771b77e831b978973e8bcaec6336974b0f9551e25ef157a72eb3c32188ce6c139eab8507c9e55cbf59eff7ed4864b97c3019ac9e16e9fd9c2d870d0b85b84b7d2d172b4de4ee9e3e96e5bd6631cab72ae38ed474bac90ec39795ad3 (by decide +kernel))
    (s 85 (k 7 9 14 0x276c16961ea297c62aa5e2862b56855cb0e6c9ca2db95a38a68d566299ef89c2d6b14a1714c9c46e598db2a74551236d60b93f8c46e96c8f209461ceb227d1af7d922b1cfac9fe84ec3064ee5c163931ac393f8cc745cad040b01ac34e05e99aeac26f5fa5e1689138e66bfbc76daad605d2ea444d7d7a5d5a8c26a278f6dbba41f992a5a02d4bbcfdfa54afdf9bd295146c09fad6ee6370b4274afde95b9d670b52df36c7cdb793b7319a3972faf48a362b454cb5fae0b71b4af5e16233188df48b17be96f48817f4e81196d30fc60a5b2956396145c8fc69cc86aa78e9c9ae5689d39a5a253ba972a4905b2702fd64ee5d5a7351b2c1e8a12fcd56e16095189cc6bd0a8153d169ce4fe324aa679fdfb4c936e8567e57c714fdeb529fbfc156396145c8c16910e8529c20fc8cc6e1217a511d33f5b85a5b96635a609aa14f8aa63c829515b05c3f14311b041372a872349b2b782f03cc39e3199ee6df083995e292beab42c53e1178327c754c5329f1bf38295f005cc6c9dc847342972cae86b4fd688bc9df4afdca9f4e168b1491993369a4deab19b83c466ab86d5caf851c25c955ca0bc1e046fd6d1570d6998f3275b95acd23b569f0c52ab2322f558edd4c8fa71955faf8233aadcc8b6fd2f536adb21ccb6cf736f24c06b71b55226a66c732b5a655820bd3b6f7372a0b44a17106372d39e93 (by decide +kernel))
    (k 7 9 15 0x95f0a76cdd08dd38392a30e73354e843b64f75b0ddabe8fcb31b1f890e11c36b920a1439a8d5335d894e6372c6687753988a6d913c162f1e292ae58f3148a543168aa1cb226b34e9b247b983260b58f8a2aca98dcbbad1ca63de69b1cbd1d8d15bc9439ea2dcc76be4a3a2d8f85fca82264a443a689b00b61b99ec2333a19344c6d1ea3eaef24b34cd8a7d1b969cd146f349a416c978536663f2cd3679531e0c95c88b4cf05a367956e5169cd46e5ad30490db39a4c6e5fa91038694e669b19d3ba048de0837db5bcc647154ee3790d1bec7eb7983d466372d69e934419a3a71913a3f48921ad7f9d490dcbd1a2d9ca3a68bc704b170909b038a7494cc97c1cbbac56cde895bdab2a11ac587dca278eb5bd62365b07c2e0e13877ae1b97a3b1c2712f5be44e87bd48e171be2bd18c1c3d5bf54d709caf86e35448069999eb243478e09c1a8b1b96b4e539dd088d8db2f5e6b295689e69ebb074e978e2990e42795c135e558eeb0695419e0b85aac1d6719359433466d56f199463e1a34a23f1ad3d2743 (by decide +kernel)))))
    (s 91 (s 127 (k 7 9 14 0x2f2a4110704aac0712cd6ac6895a1392d71a73856ae5dd96009fe5b4d9610d2a6c309ae3a2f32c152c7a2d122dd39dafd71cb046f45a70abc45599cd716673927de7cb6145c25184b7ab7089aee6c51a7322c064348680c8f21a8b632af878a9d76a93838a88d160024fbc168a095188c33947cc3e6416a674a371d8d1415bc9488b4e351a7344580b83b6e8ab58ae02cf9654c14a16e8b4db8ed71e0d14dba4d1679724e14763a2d8b25362f0bbc912e167b5861b4954e478558b79deeef361b2553a73652a49364f807b3329a45a2786acd94bbe29525caa530d951b61d2f76bb40fca9a5662a9cf0b5ac468a2ecca8534dba8a1de68333811314d8fef340d9ab31ca2c35da274e18c2d6b0184dc528f9ee495463960b5c2db766b22d269f18b11c0f32c453d31941b669bb30db77e6436913565b33cb13b30268aa429b8788e5b83fe73944f9305f6e0ed991304cd6b5aa9726ff523f2b55452e67cca7b945370b95aa5f0623a18afaff3f2ecaac5a866f9f592d49e2a5026b21b8deb (by decide +kernel))
    (s 130 (k 7 9 16 0xf38a592a78a141322c55af4982d4229ab4f591f8ab447e9321e2af792a4e1d0ac70a84c5c8fc508ab29ab435e933c91dce6952eb5431cd8debe1e2b37ac91fa421b2f71bf0c4f0a3961c312fc6595a43cb340a884992a507ca1704f14da85b33055af49d64878a6b6a85956340ac4c52ac6ac7eac5d52e0abc54b8d7a4f92c713a53e54bad50ed5c6f5f0cf99e4a97bb084e97c66ca94f4e57a97bb01caa579b07a679c5d2fd5e336a6aac2d44744f93a43ec116917baa993c522d230da989789d75273fa88f144f45e29504fa4fb2cb0ccf223b1fcd3aed9266cbd5e761959698445cfc2937db24f369bed1d6c0474425a0c970bb36bf7e59cebf5b0e332d524df1579e2a4ef2a74211e294e1ebf52c95342a2df25992dd681d62ae3b1aa44e0b8c156b2a2a50bacaf73afe952c450f499f362da6f5fe487864269f715d665cc55f9be6876a2dd36a8cef12d62dad558217d5c73c559d9b51665ceb6baa17d588c32fc7cd0c06bb52bd265348b747cdc6ab3475e56eba2e4b7e6a1e68f874ee889bed9a3e00c46f5e2b1022a25e2b17138a896bccb9f24042a8fa84ff2d5227a1cf8c3041824ac1fa4428dc7458ad2027965eba2daefc160816831ca5612250f24c73a27e7041b61bb8ccba9b84742b48f3271cd66b7cf2cc9789d63b4c88dccae9c67cec7c960cb05cacdee34f9d0ed7af7cd0e3b896e35538cfd341e9aa44b21eaa6c3683c521f2708ea6b1da241b7ab1a7a3e62325b25f06bd2d639bbd76956c5b8f49c53 (by decide +kernel))
    (k 7 9 14 0xe34d4f9e9705a87e93c759d2564f990e92199a64b67886d9e82cf8835da5590dacf9321ac4f694e94e93274c1e65a4cf9b8cb69e60f4ee39709cf260b6351a354ec99d2b42c9693443282ecc21f96434324c707421a6de0b4ab1e0e8b62c14c32f5ceeabb4e9b26eb32a2c8709541ef36eac064fbe9371e4d461980d822d69745b160b43baed95a2f48e3e4c1e2ae395a2ec735c53448f03e31471c20a6582a9e6bb1ea415469cc14166ffad086a1ddd2c79938cf9e93e2f143dd629a90afc5290f8a08db3e932709e3c0b7cbe78f8a74301acd4bd0226847715ab495ba62be1e45cf988c96f1f1dcf82781a6301fa8ad9bf2b8a86bb4879965a6c4663b58bbbdd4f980071714dc6f5aed81b6484c4f9f26cbeb163cf9c1683c5b247b6bad60c36f161d094980dc39f782cab09b87d08ee59d42b2e5681f311aed75b67a1129d4f9e0c96b16df42ef10ea7cc1c5371d8c940ff1098a66a65f8b07abfd22bf1e4af7e5fc503629cb3b2e5441a56f2a00c9385e389ebf5460b272e4cc907d4d2137ce72bc2e29fd6898a425c7a951c6e1f14c07c5a134e753496b17164b4af1af57ae123595f17d68939b4305466205d4e0abf52a0d6f5c5a132c95759a37bd29787a6956c5d0c36e3d455a1759a1bd799316b59f3d27c3 (by decide +kernel))))
    (s 127 (s 88 (k 7 8 16 0xaa2dc12e4335c9aa9e5cb6261973f8b51aed19aa3e3c072b7932c48520b9e54cc8c719e5118224a331f5e21c6594c176a631219b95b93e0895773f8b22c56c033cc2972b55bd2816334cb2dae9cbd12e07988ca705e66bf7ae53c1872cfbb9667c321fa9b0120256b5785fa478c38cc0ca56eb9c3d7375e0048f332dc67cdeb19bca677adcbb2d722372bea80f0a3923e5345c9bd705aed03ba5eb0e70a0af79f3c1d160b58f84b970970882d36784740b4cf71b16cb5884795025ab72f06b3414f9a2f139e6351f2c0ccc951689965396f5d8c1a491dcb19b4a8b96e4ce6aac8ca6bb2c9cb82f8947b9aa3eeaae422d1275237207d4a863e1fa9e5cbe2c0619239f272673cb137270a4919a0e1643ca6b3694c6e4e0bb1a64b7c2b97c3b1eb9716f5ad3 (by decide +kernel))
    (s 85 (s 99 (k 7 8 11 0x44a845e23e7e9f1826dbb73d5b9ea45e17935b907d678b51a25bbf8e12b407b773e62381a136c9c8528cc0d2211e172bc43c51d28f71cc9c4629cafc743b5c6e6c058e0f8c7395b93b5bcb7984ccc9f64431fc0a78909e162966f5994c8d59d115297f914f1116fb489cfe22a62b4a94ba5f1e6546574331a27963221b8b5daa8ed708c7f5a242698d02df98a95365506309eb22eb3caf7e1eaccc68172a51654a5d648f44ab753e476bc3f1a73 (by decide +kernel))
    (k 7 9 14 0x19aa7ecaedf2d4116cb77e3f40a07916a335b4703cf9873479596867cf874ad47903e828f8b84c0c5560723b5e1f8ee6b9f9447a97a8ad22cf98aa2a582fd296531513924c6e4e0b9573c15c94ff58ad03cc6957ca7264598d52cc6bf0b34303cf98738c88d4fd18d66916199a52f951a196d03cc8c2d67cf867b40bb52edcaa1aac949d96ebbe409e0f70a866cc898ac8caa3be4dbe2758135662acde440fc779c55bf055a391f63b52629721676a0addeebb56ac16e88bfccadd6d4e5a8d135dd3adc492b77291f16f5a35912cc6a9cf8337e8894f6ab79f311924c69b716493afee30c69b37266382d5383a5ba37745498e59f3c0f36f232cbd604fc6bb56f7c81ecbe7a96dce97cf72539530e745dae56156d5bdd2ddcb6cf75adebaaf4aa56f427eb21cbcd6d5d65c3941e135af06696bc2d476a27d4e1663fae528b0ed5dbbf79ad113b1f29c9c1f595060c982dd7d4b9eeba8ed4e9f9816cb5456669d25cfbae85db9bad0e1dff696bc2c8b050e0ad1ee74ccf8a5559358ede556723bcb570c2698d6636d3191315fa424a646acc7345bd6a5fa6526344f54ce805fa5afc2cb6f148e1ca047ad4bf1a73 (by decide +kernel)))
    (k 7 9 14 0xda8b96d916391d6b965762e78acb91b139ce6b170e71396a309b4a3bf14896895adabfc84d3ef64db27c9e74b0b1cdb2bc1e787d2fb731ab344e5744f0c8e6392cb859f35ac461b4c6924f8c4dc984d82d12a392047cf066b4e84e0bd31204f9f8e062923b289f0b31a5c9bf2972fb5b9b5096a395b036dbbd304d77c12f4cb99f371ca8255f28c62b37c0facd6c00e0a98727995165d12a68950bc9af8b22c5254ca59abce010dcb7ac13034eb5572c66b64eb167ea2709a55b881b678f25bd5403e3171971bca3cd09c072f0609700981a27b8e460ac5a255c26c9383e54abe0ee6c135157e2dcb51d2f27096b6be16d93732159ced160a5ab5db835ac4659553e70309b00f254952af5fbc1c650baf0c9c3bccd716e5bd7637da55f2a12e583508b9ea04ba553c261383e1d2f1f8bd50bc0c1c0d51b9763a5dcc8c3e94c62309b879813ad68913894d40ef3946705cb84de2c8b14d9721b96f5ad3 (by decide +kernel))))
    (s 88 (k 7 9 17 0x1ea22290a605bb963348e7c1ae1412a3e6859e446db773daf31c0d3e60385cbd26bb18fca5bdab5da89576005c7e54f335b97ab30da79cad6b11aed474f2234dd1173e795f29522853489f1603d1bc53923e56e9b668d22eb4659f371864abfae178ad034c74f2f17a59533190772bbb99e8ab744a9b8dba1962590dcb7ad128e9f84b5b5e8e5e6c474b9ef84348455faa971e679f310232cac92679f033958672fdac33978d714dc688b759aa5c6b4512a7946583458bacd9e6895328c859bd6e5d8e12858a03252bd0f7ab1ad454423380f2b051ca2ad0f7a69b6b717bbcf3d3e12c331fabb76a33e1603e2ce6e169e6774f119c83d6e5ad38585a2d680b569622fa4ad59f06e7e34dcc9678a6f4f183de8e7c2c5374b290e8b11ab4c470b15e8b8134d1ee4773e8b0505e6e4c72c55ce0bcdc98e5d572b85fd34dcc8e78664dd82a2e4c1e714ec7d914d56b4ccb4cf04cb9e0b40453bac66913177228c7319bbd4136ea54d37e3996e590c4b35a6f27e275b2a1fc7ebd872b594cbc3da6c500f61cad3271bd6a98af245b56f8aec354d1760b7ed45771d164dd8229a37c5792f46a91a8eb05ac7a88cba68714dc763c57a23cab978a91ad33e703 (by decide +kernel))
    (k 7 8 12 0x12a47f873d76c5314c5112a3c397f783e73e0d743c9a2a7c1e1d7d6498af0575b8cc6c129fc1f21f3b9e2a7c3a6337e9948b53f83e41623a2c2691fe0f92b56f2a3670f42c468985f985e3139e54a6ba1ad3e55af52a08c7208f1cba1c268fd48584dbca108cb3a226fa1ad3f4a12a9c6e259bc5b9cd67c71e9315abb62beb38a0cb29928f4883748646f73c66d57a4c103cc8f9f0f114a906ac37e91ee4ceb34711f8c4b (by decide +kernel)))))))))))
    (s 106 (s 103 (s 116 (k 7 9 15 0xe62f1c85e271c85e95817c94a36f2523c54bdd419b0cd5103b1d6b2a8135da6d2b4c13c39cd0f552657a667be1d7235c0d151a18a46b11a2ce6d38361d1685da60513d6430482d90a3b4a8e1faae4796b834bed70e0ce068a97d16f5e8c168ac8f86245c1156923018ed5601e520520ab652bc2ba2d2755daaded79a59b8376bd8e695af044341c2a1fa4c4ad311ae4ef6bcd681e23e52eeb943bb7f21aed4c60cc1304784d3059d6b4f7321850bce0da0231ad0bbcaaa0e0f6560d5aad402342d2655e2aa8148d2e6942c466b440285bd07345d3aab56ca234af1389f491763e82e6f91aceb4255f2fe475d2b060ce0634f96968413520ed69300fa1a3124cc0acd122587f4161f54c50d6bd5e3eaad086831188d03e461f568603c48042d2517c5dac9f0f4a75a2a9383fa9522a29d7036adf3a72a62d0232e26bed02e0623454581d2d56395bf855716032db778a60f55a393e524c12ccf06392a83e83ad14444968ade88841f0d94c84fa3aae2c2b35cce658257037aed5af5bdf325dd68bb339103a55252c16d5073ace6b1d6f6bed4ab3183384d5f2a2292d595e34e567b9d04ec3439c0f944729a4461ce0fb92beab0adeb49c53 (by decide +kernel))
    (s 101 (s 117 (k 7 8 13 0x2b048795dbce8abb5625bd16b1d06b96a20322adabfcedea18faa84853118ad139505784d570c82bc69a0d13aa4ebad09d06087732e0635a0d0ee2ac7ae429b535c99c2b817454b5c88e465b4ef83d545e234399968b4e9eaa50ddd2dcd94470354c9ed4a18b7cb062f5f4b7311031a683f55399e2ac5f16e345ce2110586e2206ab603168311aaa2783d50733049110704d56e332c158faae2c2b44698b16b7b5f4ac78d1072b03d50cc0cd6c2a5b1688538469b8deb (by decide +kernel))
    (k 7 9 16 0x13327458673748ce83c563a10ab0581f8b5ccc09185355a5df568a0b13c3aa55d0f11a7af8c16e3f562e440a3582d13d6995bd48ab31ead1426861cf19e4a915eb9382b0c56850ade189f55c63585334cb7468f05a1f142b54dbd9e991e69943c8c6b11d2c3f4c791658343c4dbd9e0a1e4635b8e958bc5f6a677ae8b126438485f44ab61337fd74305a2779b5d84ee3d5d3c4f47933050f4302c160e2b4582a1c16077913de4c745d968d1e4ce134391e249406534e31541880d1337b8d36b5756d009cdb76bfa82ba2cc6c362d06e1d16800f103ab32a1585e9a2c5123b2c1212b35d0dc609300f04e0c19aa185688b750ca2709a149398c99eaa0da52389311e0e8b0553f8154244e080d9289119871c8c103b8a5eee04567cbaa05c3995700cb15a09579913c0f152f21c643a55e39ca6b2d02720ab81358d755aa95e8a23b56a4a58e836ac521fdb7c4313ad6a48f296a11fc416d5798ab3c784711a0f5322102f152079d5156b955029023818d66952e57c0c5324743d9e3ca5818d62342e961d498d87089e879b7af86e87c523d9f4b0385aac473982c5c2cc635b8e17141c2d5c0458f41c6f58d305b089c2a8b66ab1006d13af371820d164cc0b4488d126ca15b289e8bc1f2b6d10d7c561b48fe789c02168c33584d0260415c2ddc3688edbb07bd26b71d0f8b (by decide +kernel)))
    (s 119 (k 7 9 15 0x2688d22d46a9ec581c680b50f85cf21fc30416a0db6f043e89cf6c586d739d0282c7b9ed0b1a61b68f64b1f47ad0464cc0b73eb9f7199b154484780c934791e85b646988d3223c1691e858d22b0cd139e73e99e4780db20b48b42e186ff6e7d767c3b48d302f060d1fe913b9cf6d1609d1eda2ec6a31a02864334cc0977d3a4188c154b42c1692528ce23766b9f86235186d13a1c568a506e3068b155a1ed62dcf685d2d21e069d97ea2bc7621a39ec46a9c05164ce96d8a5a030402d64ab4419290f0c915202712755d167950295a6e7bc1c8db247e6496a9007c3458b09be08f0523d69c324aad41b1685c240150ec592a1fc634e57c4de4781c148f42c6804e9681c166ff0478d0d58b42e2b0573c87a1c9287b730db0a47b0220118164a01c2b74daa016ab5a2d66a201718363555a683a5bc7204962dcf723a1fa89d1718e4e82a8bf53cb8c13be8b91a9f32275bf9732235bdc28f860a2e3f516faaa3a2d8be5c408b455ece237034f468e24c94eca8a65ad6231da0985ac06ea74c9926bc018c72a7e3c2c5de746392e1d196230af9419e2750487002b5890f89e4ad66588ec663599aaa76241ee7d70bb71028ccbc49d6e984b9b1fa2a94f1513c2a59966371c53 (by decide +kernel))
    (s 95 (k 7 8 14 0x1aaa4412a511e32c0bac9a933c57ab2e2fac9324b91fa4c3806177b243ba99699262df253971fac90339ad87aa5dd9ba807c057968b1933a5457e1eb950605e0af5cd63904726cc88eb53cae0f0f5c8f460963d1744d68cb3b2d9d1a8dd32780c1ebd4170dbf266bb334bbded976609c49e0e4755a2d63cc0318e8aeac7b0ccbecb815066c7b1e6b154db178a917039a45aacf2673ca8cb6a176a4dc06c5c8dcf6eb57824dd8327b20583d931c8d52e356089999d862cd8b058f077bbb0f365c8cc698ebf57af51a632e749b2d86d95485323f0685dab9f123dd2b51a5dc5bb1cb6c5fa331bd643 (by decide +kernel))
    (k 7 9 14 0x169b4ad3860cd34952608b3739ed2bd15cf60ce1307a052eb4c69d8d0231cc946c4d2a31c6ba2d02e24e0b41a258eb9bbf46e361a69fcb0c49b9edeb7583c860c7d2d2b062ed7c62473d924d68178fd65bad18869da99c49e2c1b32796f4b8b169b500d3826cc52655c214d4a1c69c0f1a5b87148d614e72c9c1a24ea86ab8d9699818a4798d634cd3f4cac434b2c78cb439895e34839189311834aa5ce5803c71ac29d2b0b3e822d43f096fb914d97158d634cd35dfef5cd960a921f10e723126e3c4af064e29f1c664093eda29966b92ac698d7194a5bf879fd449de580d37ae9683062dcf64342ed23454e7f93da5c39f56bda569c3c198da5b2e23ec83373ec9f82d351dac9ea9cf2d701d2b05bce6e920c14870d931ed50f4362f554ba27068ad5f2696cb71e8e5315474553f062618d39edeb31828b8c76b9e0982e22b1bcd672f782678adc72384a20334e1e670638d876b6ab7a932be07a8df095bde9977448de63118364c286a6bbc05bd328247c06b7190d32bddc51c1586c5a25ef5a45eaae0086b5c457434c907c812296b47c6304cf6c57c31af18e7de846ca8e72841dad451f0f869062d868bc2bb42379d619a1098c18c39db0c8bf838e46e7b42e6b (by decide +kernel))))))
    (s 115 (s 119 (s 99 (k 7 8 14 0xd6a255cd9e9d1bcb714769c3d1f3ecf066128f4723bcc9c06cb35e280acd781ad1b8fee7eba8da7e7d777538701b4f0b8c80d2e4685d2ab0a8a98a67d3793e8c481576f0b04c29f1651ae191a166cf5304021bc13531957b069bce0d0b91e97c38da0c09a3de890f8af0f09500bde50f8ae8769c5b2f170742d2645aedbc4e195301a65c8e544e60169960b41695731cd7a372e13511989cd4da1ee46b42d13a527c502f878b67e2d8a1a38a17272a6e5c3471af18d335426da378123a3e1ca50f47d0e5893 (by decide +kernel))
    (k 7 9 17 0x7345343e52bc6b911d62902329a71e2de2728b333e6bf2879232f1b9729f3f0e53ca8dcb1503fc3a99735c1a1b1624dd5cbe1d55b2e58960cd46d1ce826f86c89312ec71b4846d96e4aa3d1c9c1449814003575c183384b203b1bae1d29f0e140f1490418e7c62a940ce13bc40958e950e77ba88d298d31ae669a40f13f0d8682879a62d799770da1c1a14cf3151a2e66ccd2578d73ae1783101f4a69e1b119734e305866bee4cf8adab0cf89a5180d4067b16e5b2ddec7b879ae7ce40f62dab94f26cf11a528c5235893a5756bc26a5316a3074a35a2d43a65fbcd7e04b0679b54836893b3d46e1ea344635c64368d38596c35cb6b0025d8c1717474c34af0c8918bb2e4fcb4ac5e0e130b170d9ec7f974351b05c0b8e3442f0c22086345c8832e4635a5342d4689fe7adb804e25a32cf801b2d01242cf31df0e5942d0be27122342cc8904b519674257c38448b31dfefc1bc30ea302d46af14a3ba2a565951e8d8b0acd3791bc86ab2dc6fd1aad03f544ff1fadbaf29aa60cd1de64692d7ec19a391a8d54b277f8cb2549180c54068b7060d608df991bc872342cd7171719db306a98da237cda56f21a599133b4828331749008eff7e272274a78302f154fb18af943f098254c196592499c2b289d49290bc1c8c93740cad7d9f3cce54ec68f92135c62a079909312d8b3579a4786d62fb946feac4f158bc660ac5d8ad9c57830456c78b65e2e0d132eb454c54880b997089c56c7658049c8cf3e7826146999accb469b58833218b913160c948f623100d1646876e19f134dce1b1a8c4b72e8b (by decide +kernel)))
    (s 95 (s 118 (k 7 8 12 0x3d7cfa9454af43deb7dade74624c599643dc6e27c3b065718712d8f34c23ccb3b5e244999b2d56e39618e7c6b59658b7ac86f9008a858dfa982fe4a3bca10de43bccb79575b8351e8cb681701ab5a2bf1464a03aae1508a8274a39a0454b199094c192970a84c362e470bea67ba9538ad96c526507642358b0723040b98acc5e65e8c72c46b55b8b04b5dbb72c28e3327fa99641eb12dcb (by decide +kernel))
    (s 125 (k 7 9 15 0x66cb1b9b0c2506748793403b4a50abc2f8fd4cb49b3588d13c30780a0c9aef22c6239a2c4a2175fb8c99e97b864e2cd60ced9e2a1e3699168cba5a940c954a654f19c5783bcc911428ad116ea95183640db0cd0b419aa1c0b9cd3a048b34da2dc0654d32810bb2ce6c54a9ac5665c04ccd64cc26ad4e60f324a04aaa0c19a50a9a4d51b962d6885e0e47d9d3fd283156eeb4853580d02fb9e61921be2c776e4d7659ab178226663dcb17ece0ccff5b6e41150b1e78a4c31a572a67ca4b9d2b97acc5765b261ba54d60dc7735bbe97a5b883ec98d53cdce86adcf16cb262a4e84cf56e7839ac19cad77c7baa74b8ca0fb28a8a3cd2b32d29b0e94a88deca6f09b0cdcb9e76f7be2bbc912d0584a7b5b96119970269335182987ae0b05840acad0cbacda569cd783d1d25b245d8d2047b1385b0c5d5525884b58845da56f20c598daaf07ea8decfb34927e6edf73b537864e9b73dcc676bf3d8d462b35ddbf66dbe6d723b3027b926e2b35b736cd8c065b769176ad9817a4f97a4db35ac3275c08abf7a89adb9ca7d587a0866bb5637ac4b (by decide +kernel))
    (k 7 9 14 0x257bcb2c08b35057b833f9da4abf0cda6c9074f02f068b579693a6c345e4cd76e7c95ee216bacc9e07d8c4b62cb6bde03649ef5aed48be1b800f1262fc6d3792871395386101d8d16d50685965c61d43addefb5008ca9a661b82a483dc89d492b06858a8202cb260958d8b05b3c91c9078ad9d8b5594b8f07a3253489c140bad60c0b35f5b1a59852eab91bcd42051bd69877ad1fa9178c7205c0ec9718791d576a9782c970c269b73d5b6b74e096a64d6b8da94c72a6c9c389c0f4591b042d8b32f16182e278122e8c329434e8b19e58e7425f8debec8243fdc85e4cf4f7183c543c8db6e1c2b4fb4a0e3297997aa2c26e63619e6d5c60e9381eb12d8b21da58f87b48d6b7a1e0a34935c1a60fb1e8e1f02582e9d145825b332cca9676b8274913e4b5adeb55046faa71ca6ebcf1c88dcbba4b22341a8c111ae5ed62b0268830a983e7c1f6301a3e7a1c6f36e99c3b8ed287b4e0d8685c8c170ef9004ae5c99e091e2cf317cbc572e2c2618d3367fae0dc767daef746350b066c386d6e975992ed2b79061a2b8c4b62e6b (by decide +kernel))))
    (s 125 (s 99 (k 7 8 12 0xa5a189a095c3e0051ec7ca678a9538ac3ca48b9579aa1a28062e29d21055eeb09ad4e4613586b5ef4137b98f3e529a54c9bd666b519ae778a954054e47ca4de8256c345724559e05cc85529866b6fb127ecf7922a811cd7a331a4dba8bd16ef456a723a502e22522128a9cd0a7c743cc94efa4234e1f5f1cf375802909bdce04f39a783533c3cc84d4ae1dbef33b4eeb25a4b96a8251a9b0d0b (by decide +kernel))
    (s 93 (k 7 9 14 0x45b3593693e5d0ed30f82e70b696e765ca48f21838cd0d86135ab8248b85b3e04ed51953d18254ba4d9251c534dad4e5d3e2ba02a93487e784dedcdaacb49ad7e0dd5f335d0d8619559aefb127ed66acf61909a9454fcbd1dafdf95e1baf054596402d729e9013b50cd97ab5ab4ae2998d268f140652ba4dafca7f39abcf5e07d3751a715de7c979f2e2a860b5dbf28301962a942a953de69fd4e6835331f2619ef65e00670b618afadd56f8adac26b53f1b0ef2198ae7297e0c388b515e604b0838a685fe55899fbcc7e9aec5de3204cef0c4da3dd2b31b0c56c0c520941d762eeaaddce6e9ed58b005031cd70a393af94c561ce70c026c99ae92c492e8c562b6060fb6c5fa38695996ebcb71709d97399ce53f2357cbd5f6b84bbd08479d1387c994027db708499d60026fb7e4e2b854039db6df2611e7d4f140613158075b0fc7f94399511d409fe5c699fe12b8af4093c556e63ef5099c0979966a673261c2650315438ab8d4accb12714c4b (by decide +kernel))
    (k 7 9 17 0x252ddf46ba49998d46c57862b9d7634dac7d51cd15d6ee49a6eccf279aab674aecc099cdce01711b6b35c09acd5459933b5d6e2ae4c5935b736cce75be4d9afc3ee719b61377e12e5ceb3e270b0726eb8dc59b56d96ccd743f9a34f3d8c06c919ff94a0db2361e2dd6eb98ae262c81c53e53af24d775d1a47912cb857edd6aa69b137514d4d32eab1cb148eeb85d4cbdac49896e90e3a5c6c985a24da4a6a6096ae9378739b2fc059ed0a406298cc2bf3f1a5734c525b4cff0094ac5dfb3fc99f8ccd6d52bb6715b56e9563015ac126f8e59c205e7223866b4a9a62b4143893a4c1711e3366a3fcbcd6c873eb6aed3a7b7f990bac176b62ed6181ba997806582e650e641cc49c5315758ac268ad961b707231502e954aa26b61a6783abf76e78f035ed35a6a56a312d32eb838a60cc534900d7d2546c4258ad16e878a763c1a6ce16be5a2c9e83051864492760c5ae6803e560b9bd70758f5ca9b004ab820873418938a694d0b (by decide +kernel))))
    (s 92 (s 128 (k 7 8 11 0x16d2551d29005c192a8f868aa71562c2b39ac5f0017a162d6e9f4b424b4590c371c3459ae8f8a1d862c07ca41b2ab61a82b2ae86d24542b8262a0cd6b9db178a83741e0918a8d2674bb4b0c32e3e1ead82e1b725d2e16a50c314b8d8b42d328a0ff2d5e4bc70d97c119f1b33b5e53a50c521b5c13c54bc96b58add19265c6515466315f1f0e7393669fd313176b62deb (by decide +kernel))
    (k 7 9 15 0x1a37abe8d63c06201a25eafafdfd31311b6791ba42229dd70826a98989870abc4bb729a7b706b588de0a70034b1a8daed9dd1784b3638ad0640e298d70bab0c4bc3c180d334b288d2ac40c96ef62d0b05d67775525dace27a34598295c7e5e3c52ab01b15d8b1266b838e8a818f00b6e8d73c0b6e0eab8a635aaea44ee383b26934c7189d298bb5f1bed61c9c6e274a62c49a16d943e29c9d1b55e9623744573af158f758a6c375e3e2b162a8a7555a5453126158269bc579c8f036c514675f29e2409e2509b8d63b8d12695bd66594d05baf071c521c843999e1a935c96de18b3c034c521c838a73b8a5ab0e29304a1de6f0c59f28730714db3c71a28de3a28d39a6db5985582f1fc0a4964624c523c101c1a635c21cf1818b4504ed5041b250bf0c3914d0b04e03cd7fea9818b14cd72a7562d0bdca1f93f5a2cbd501969d6684d930bd3fafce8b2f54062138e6aac0c92b35a5dcd84b4d82c423ae0714c2b15a5c86098a40b84c98316b9e1a31cce601d6ea47b0fc6cac015860c39c013c97a604610634c963baad23f82adfa62ecbb5bc9323a63cd158e2b7c695893a49d7a029d6685cd6e3f5a110fc304730ca1ceb8a5021386c63cd158e95ea5040e29bd643 (by decide +kernel)))
    (k 7 9 16 0x7563b1ee34368b3eb71ad5e7a5714c2f7563de65294c31a788d3ac9102de9b48b626189394993a85ec352d1da992f116d9eaa241e604f732dc36d773bdf5a969358ec5c5365a5714deb51a612982ac1d8838612a29daadfc3cf0b2f0c49dabae0d8b04a8de1a252a7bcd775dad8b8a6f58a70ff029126b4d7367c9d81a5878e94698a190c4c312694d9683ab1ec355a094ebe5f274ffc98d16a56d5c3cb3dca8461b4c7d5ba8738a788a43967ce4eb8a78f2c53b55cc53ea7f5f2e235f18a63fbb55ca529f4229f536a6eb15d131ddc60e3283c7c7b586684e62b98e321cc6b7ac162bb73574b54a0f4698c19d28a41f18d649da35aa42cd0e69d3d070d5458270ae29d8ff36781f2181a409878e9580d3a50cb0e944e3589305d3ed479b288d92c9ac9737a6ac02418255d85661bf28d08c10e68312714d2990d0b15016253f9619a584964b46f49bf7b0c878b5783c94bbd00af4729a38d14d249b3d1b337ac578764061b42b44a2a8d140727e5500386b4d56c5ff96ae3983f9bb6d83db9813458ae878b57210b405706b5a4de1c2b16c39cfcd1e635fe5abb313214b5865a9c3d1bd6631530c7cc9d307efe505c050e16fa8d619f0c3b585e03598d328b0dc70a3c344e0e16e6178e86f58262f55508973d9782468fac9f0b1ae1e6e0b276e60b85b0c19ba4eb920cb2e3384206bb1c2d11ea04fd70fccd0dd3c71ae2b46eb8aa2f133bd85adf195084e1b0ebbb87e2fb46b366a984c6c391ad342e6b (by decide +kernel))))))
    (s 101 (s 116 (k 7 9 16 0x29257c2417060b430c89c4b8bf9401ad0c4916b8d8615eae1f942fd571b0ebba5def2f4cc84ba2ea689fb457e2e77a3ac158e9b5c9498ac4ba2ed569b966ab903f02ae53679aa9fc3072a636bbfd5a9e499ae86a902ed5406b71f2a9fc22fa0195e2b06b7396da3ca46b2ac2b6592e0d7b2cd50c4bd553f0e3421c7289745eaf5e2169d56aa9965e187173b589e5582c325b1c143da90335070f0059da01acfb9f2952d7e29ee73cf96b6c94174b85d280f89c207b06bce9b2a1d7274104dbea84eba1956358a40f2be1225b8aaf1468d3d5e2e28d6235a634c168a44f8b44e17d113302c2682c56058374ed4a77337c56e39481057431cc5e04995ef992ac154b9ac9217e20492eab357082103cabe1e205ef2d421c457ca75e8017c0698d66a35e13c303f3325c18818a0239654c16c9ee22f0232c66e65eb992d7eb8c1305027a98ae4be135897c5b0d3da2c1a38d7225aa682e4efe25ed657e2271af0961a8792dc6f4758282a1f321ce9255c0fd2c482e52a20d943995e34c6b1c965af705596d557115c2538f6dde8cd6a4b5513b2a371a0e7b971fa4409655c0eb2cddd2e78ac76e9665072580dd3f06c96a953c438cab62c2b5c8d72bf7257857a93212d16af0aa0b97ab94ab353c72a465b8eabc51c8702b12064f5271e656f84865c6a585ec580d1ca1dc63912dcb1ca9ee712dc95e15d57c5c53 (by decide +kernel))
    (s 117 (s 100 (k 7 7 15 0x54e92015a05278910fc447a58487035c8531c8d2ab11c235f976b1a87ef5c8b39c8d3e58bf9507b5e2870e0d643a481ea4c4e5c5a168b5068176e7035b9a5ae61ba291f89b9a0dc6a9704ce29c91d8bafe5eafbdc7a5ae572e78668386f339d3c0b929da8567ee6ab126398190d948ec5c588c2b64a01adca6d1a687e2ddf9384241e7b5c23590e10adeb (by decide +kernel))
    (s 118 (k 7 7 14 0x5cf844b2cb9ef5b0da51a39d12f5c96758285069243582b1e1596472349c856eb6ab85fb3408059515988e92148b548cedb686a81623b2f146837ee60ba97243cc5689de99a429a8d215471211fd721073995fad26bd241d78bf5243496ed4871acd367865e983f5856e387163225965ebdaf14eb72c865956e27a520f35a8344432dc65972eab (by decide +kernel))
    (s 119 (k 7 7 12 0x324af84816a5b9bced63425a90ac55c6b5a2e2cf1e4b7e573bd30551c96889c150b43ce44e878215b802c14dbc9639fa43ea95739c5fadc6a590fd5084b6f24bd3ea3b82d9615b17eb248d9ff7a1608b75a9271d24ce258a89e54cb2595acb325996e58291c0f1573e4f32e12c93064e352eab (by decide +kernel))
    (k 7 9 15 0xb5438ad91728396b94025827d5431396f586d93c598a1c69ee50b99bf7c071e21b64f8469bb316096b961a85fc9ea4b9d0fc8d0efec9721115a6d2eed5a17cb01891438d37212f6b2ad868cda576f4aa2cb1a38c1604e64ee5bd725c285c7835daf72a4c644e34d0b04b8cab3ae143fefb3cb696db1ddf13249418710bfbc59c2c7c978ac44c871722de820feb15a81a9e22c702484558d3045bb16325c254bc50fb9a0558d3e51117e28342d321c4125091a6b9b2f0c73818970c1f089ed5bd7b5b0da4aa50e1c138d342d26bd2442d2a81b8c720a34deb3ac87ea876bfd5a9c60ab414c680b0dd0e49bbfd446648781ae429a0d1a72582b50e4cf81d2853d4aab507079a1d73c5f14eb918d32ad1756c1c3992600287fd78bf7ed69354b9b7064725aab5108195b5dcf33a4644f431a683218d6592bdc682d96c586d064b0a60b179651977c2d11ad497071cd93d72c8893e06c5a0c3682fac960350855c0ccb849576059138285a0d7333556cb11ce5c605c227706dd8a4bfca10af34d9f098fadc6a5d24d253b461b72dbb427044b167c954c2fcceb13f27c84b42e06430ac156fca7455b90264f048d31ad268d7d59f090eed7bcd2a8270bf58b34caa87392d93002834dc6c34330716625924a9d234ac73951a4db8b206658281e0aa5ee606430aeab (by decide +kernel)))))
    (s 119 (s 92 (k 7 9 15 0x4a56f9bc101ad7882adb345c24123b101e54a2d799736591b653cf66902e62701ab53c151a7e173a2cd9c256bd769b2b1f34bcdaf0cfe40b6dab588c06811a5db8b1f6ed68a15ad745f97491584ad6d588dd54666dd69408c9692d926b4a006cb990279921d24db9a8deb5a89af563344cd3158178eaa8b92c536378fb9dccd3a0436202f520a110d8907b93a0e6b6ffa459d4c522df5203abd9960b5022bcc5819019aad7ca2b65a124be135b8db6c57df440b41729c373182a7a20245153fc817303932017ec997925a8ae8b32e13205ab5864c5d7b292c578735ca4980b56b89b048a92fc6e58a55690c148ec40a842ac0b949062d6010cd31a0f535dd331cc66d9654dc6d942417a20c79f8c698a4d68116b8575af4f1a0e14cff0d95671950b5ead9e3c23f28f2878e5bf291feb4188e32a16f33c1e18ed155ad8b064f0507e30186dc523a0e5309011996e3e5820122bef43ce54153949832c7283c6e5faa02a11ef2c5ca6290e5472d972b9d7021a5971b810b98f3d2e311997298c88fc745893 (by decide +kernel))
    (k 7 9 16 0x232212b81c161a636cb11a2cdab11b6489b60f1ab5a00cc71b432b52423dc8031d166a45d58944087d4d41ca430adb2c54589c1689e368283ea619cef2494567e50784c15e6e38da07fc89ecf04af0ca53aac2b64c90df6d7734f027354a74593302c4685fab0a25c4694a2c26a906449b8c368974ae0744ea6a84fd933c0624cc7634d9ea4312e27a2c32a781c68e38ac4685e1905e884b2d40adaadc6a935a04d2322ef49f2c547b065f9f509311eab8e8b02f078b8a8dfc88b09ae7aaf523c2be72a5c595599c171b57b40c26af31fed46f097e6d5358578a150a918d699247b8974a01c56eb696885ce6a9ca69c60a0bccdb35423f511a55cd61581319a9403a4d165535e6ab4cc7490402d342c143f281d56af7b2e6b71c560a0a05c57e906dcf52d9d5aac09a01181743055a4a20f5e38d186a0c860bc752c16f9e87f1c29b752e13584d5bc333525c28e484b31cbd3b2f948ea7f2924868465be7c63cc33caadc32e10655c3f59ad099aade6ab7cd63921d17ab25d1ba91af24cdf0931d0c855704e76990cff02b4535ade6b636f97a4e14b849005a57cd7936ab92f5247f034c09d24062ed0052c16ea479b5805afd5ebe668b05ab7cd60b7c66b55955c96e962351d32dd88d4403ce72c5fd50b9b321f81a71582c6debdc6968393841cf4a2dc2dc665c286509b654799f521f8a2ca69b199c2ab11816cb8b6785013536592d969b07325d496b8accfc50f05c090bf0d86a28782f246dc11a72cde967bad43d9e34a5a04c18ac79e656a4a8b21c3471ee0b447e3d536f2933f548704f855624c6b (by decide +kernel)))
    (s 121 (s 99 (k 7 7 11 0x14a27b3c126709f381719a3ce95c8474335ebe11ee0286990283d511c13643c84d5723118d629c3d826d9389ecb046b355593907cb9623a1a170b518d02ee5d1deb8ca1c0bc31591e723c02ee5d1e160f1035c67ead6c310e84d87889f172ef21482e732b432600e4663 (by decide +kernel))
    (k 7 9 15 0x4cb9ed7c2c589e335eb4db2773e2fc71646f5ba62f6a9c8cd43d0deb92ceb23e8704ff4d013da9e2cb2931f812d071963c644b72f1421ca30cf0d58710ee425ed78a0a897361a24ce173f298e8675957f94262c0fc21e36b1ef30351be391fe546a1363f843c3e70a48e4bd48f1d20442440ba1394b5eab43421e6834da8970c971ace00f389de6f71de8db0079e59ed42ceb91956999108f36db1485e470e320a5247e394aa95e0a539185365c6f4a5dc09e989c150f41f24171897036a635de702668699c1a941b0c5689e72c342c5335f05087ef4499d09b0dc70b9d36d9ec3c09347bea4c7437acf6b9f0885094619a0f824dc1824398978c27172d878a170c1ed5477af97042618d7f2bd6830e097b5c25afb572f142f962fc4ab71a4da3c075a44718ed4a78b56e4f59d78a876bdc25152610ed7fa62f71a50152917f04cb57c50b41eb342699e0e7062f4a609b704eb7a557a96ed4f4eb32deb2d5fd63902f14c109a0ecb86ca1b21182e38672234a723b55bcaad69d33224c4b3705a4d426aff225e80908d063cd56b2e374cbd31182c371e3578ca162106ca5c12e063590c56f1c158b2c81e55a2d073e377826ca835625a0d838d6d4f525913804a01394893c2128608de57b8054a614e462b4a818bf848b3d944f83a0e3d4bcda0e702c1606d7896298a42e2b5ce54058ad0efc029b289c4a063590eab (by decide +kernel)))
    (s 123 (s 100 (k 7 7 10 0x2d70693490c2b05b8b9e8809b731e4e5c956811b69332381e15a0d26f45a0d93fe6cfe19912056431ac4608e448158e68b75a541793702c1681791c2d0a9593db3d576605c146e5b42f526d5eaa640b86431accb (by decide +kernel))
    (k 7 9 15 0xdc99eadd36cd3978117835e75433519b65a649b81ceb91b2d5220de38e47385c35662314957ca1449b05ecf04cb86438183ca65c2604d6031ac5293452433255720e62be123b2d7273536a96aac416704c32a7cd00c92995670387835553ed6c1e14c0bb77650a08c36aa6cbc5780c6f5f05cd7434c84d727f47b5c94b15864b6989ae0b92c0324cb8635b8c3241cf091393303c1413935a974e38ac140bc1a2890ca6b3793d32e31ca912d55b27851f9b50132ae6ba1a200722356f0ad46782bcd58e3c4832d25a1c36604f320595799239902cd7031ac2b85bcb43e5a6f0a84e870c140f81f46354ee7f9e4b048ab97c3b2d960026cf8481f01ab826990c873fae130006f9dcbe18b39cc2dbac73c5c09ce47337dd6dcc14cf9a15f3b96d58cd9aa180c322002b7dcb5f2993e6fa1902ac26ee4d8438185625a24df00244b449be6588e7c1a281f004b8272bd99533a6609c635bb392c1a531e01a1201826214b309c0b09aca2304c5e04e3c1a2d78300862585745eac25c80605e8e0b40b6ccd719b35d899501c72028b918205e86644f070bc870b05e409e1344630a635ad32cfe4b3c31cf0dc9b08e159a6ab8f08e05e04b566230da45d588892b246640349a7434292c80c8996559c9d5689c494910a6434512e52035f29022665b8c1404ed2389dc05787351ad148e2dc022158974582d02f276cd0c53a7c2997880f1896e5893 (by decide +kernel)))
    (s 125 (k 7 9 16 0x55ab5f7240d45875ce4e95680d6998cd52bc6deafd4b7c908e526433c733598e8b157a02e1493fb2558e5322ce112f2b4735912757b7602fdf5992ceb0265449ae5c29d96399bc282795318660ff094c99d178bc714a1f442709a63b2c333414039335a723c5dbe32579d78b09da31ad3a4a0d7bcea4b99bf78f0ab6cd676b6c9d6439ca8df38f331a4c51ad3027492bc7275e29dff7953c10e1f38f7c57a00f4d69c575993cab15ea16cd72a01ad391d0ff3b58bf7ed02ed62d7e265001fde75957b9da8bd0623df6f5ac28430cc00a4173539ac7c4d167b400c6199a16ee30c8f3a929fd72935339335ae8b0c9ac5ed5d59ad0e929b49b80cd429d253207267416b71a4de966be198d69b0ea6c122a5b86dfae01afde6a3cdb686d6be2bfbf6b2adb6c90f775b35da825d36fd765c051a3ded7155b8925265a0feb8607b590c73ea24923131cc3188e4cd76aebd66c9ee4cf59dae19ee44fb93180627158e65329119976b6930ce9364623779acc7caa20bc6632631004e472bad7ae2b12683e593ec858a306f656b95a03689c5497b58e4a807e3a2c4b (by decide +kernel))
    (s 129 (k 7 8 13 0xc5ef49b397af01073425b2b2bb70501896098a0481627ed655a652bc65dbad76b25e287fe52bbd6396bc4097b590e140a81a8960a9461a284da1e225c2c266fa1c244bfae2f25b0b8354b9d29f5b0e39aadfa8bcd6b9f95aba4d7a68349b2dfe929817cad5e5b9ad73a53eb61d96396027da9664bc58ad06081e65c0c2b3564c9057ab7dd46ad783c9a476a002705c7aad5f548627d571e0ec6f274f5e627a4cd713e9e6494c9981699139846cf92d0680e466a1342b1ced76406a94dbd51dc99856639cfa5af9cf57802b719a8f74a6c345192ecf0489133f5f6d2657fcc9016b8586e4439a247becb92f6b4dadc155ad4695301f290f52115f653691da84605f676f01d931b0c2b12e8b (by decide +kernel))
    (s 118 (k 7 8 14 0xa5b191af144f55b498bfeb6db54921e6b5b56db46fb3fd237ad079ca4ce6912de9d281733fa47bca7eb914382f55abe2d9e35bd35646a90b3fadb2b5f06ad078a1e258ad7856299035e6643650b348978c77e51ab2c2b56659dbe946b5aff3206f91bd437817ab2b8a3cc6ba19a5e9e9faecf9154a1491bc798968311e28de390a1bcd99159f0ce4cb7a78bc2cf3a0a14a1f678d7f5e288b3cf6c3658d723719a42a7327e58bf06db649dbd2d963588e1b3f73990af54b9d930e723598c7215b93631e4597b9dcad615833db6435b8ed6af734e03a7cbb59de1710cc09be7d5ab1cbb7b21ac4625d16a9a3c16b138bd3685e458658f6b34c16c56d5ca6cf3be4e8970c3052ac05e1b9d306f5aa74f2efd932f1754d9d9e7b6ca473b56f92a2c4635a53 (by decide +kernel))
    (k 7 9 13 0x225132484f535d986d79a6bba663988cb227ddb59b6dd1e0b064f42d4857d5de5aba12ada388cc683a4e642b55b5df4245fa90ad6bfca9655927eb859e29426393acf68a50f658d7eac06bef42056e305055a48e5797ab95ea55a5cc469990e31ac1509eb8a69221eb8565cc4b8198db3f686915805708df07ca75499f5623a5f59261ce46b31dae03db4b658d6e30513bd749a6312e8ba5612963d7eed6c9541ee5902fe7b0a2ee9b8d7af6bb78f39104e9652804e2545817ca27cb7844f7a6cbeac3a2c26c8e4ba5e1be4e80fc6e277c89c4b65138de08968381f8c16cf1e46da2c92ab5ff8cc133cd97ab439a90ae4b027435c8f7d5f0c9e188e69b3c016bb36cd968a1c0489fc7b5c139cb302fb6d199a84d141ee0c794fc0131adb229f035d67078a2d6923f5470679a3cce15f861853 (by decide +kernel))))))))))
    (s 99 (s 119 (s 116 (k 7 6 10 0x18991eb552701d2c2cd60c690bc59381cd70f216bb491fa372dd50f2601f392648c10035823790cc6ce506ea62cf449995393b97ea6702d18d3 (by decide +kernel))
    (k 7 9 16 0xca0f2da6f697e654a2f460b45b9a6d275d1fa3f544ad5168d4723451327d02353865035324d38d8fcbc4d9f0b11e0f86cb81f3854304968bf3c1c2c6b09a044dd57069955f1d550c8b25da691d51e8a2a35ad6893af192d1eb555c8c13185eb27d5138d7a5f0c066b678a040b04050c6816e1ff3e713aaf9c074322e13275d2c0fe1ee68f4501ee487ebb5fcfc23af1c2d40b403872342c32d91ee60078b4745a0ecc3320f38384a94301ad78a27b08e903610654d14974fa666432e4fc355b4b7302e2b40823302b67302a959968b678f272a30642d7629ec62a55cca8b9af46e5a678101bd9323e533885bf478a6923e831a434013d211816c972c573ecb93e641239d729100d8dcba1bad358af802431ad078d9ea06f1583ec6954a42f3a45f8649dcb05cfd19d6eae7c9ecf068629138d6858cd352bc56e92072e47eae5a33195384817410902e3dd01d66942ec6eade2013a5c573e86348311f8c69a282d1ae33e39495557eb8745f1b2d564581f11a3522d0b35439a8d605a38689ac5f8384091543bc99fa372d32946a35e3a068eb34a1788d68318d3127b9251bf464b640de1587e182d1bd148b25c201ba592e03ae47ea27f1aac9eab6489f8603d51a4522d322dc048cf3805b852de4334e245be708ea47e36534e9f23e1a174b411642aa568ccbf099c3e8126e5c6697408e720d9e874a35a0f150e2b64f8dd55ca4e8311f8f1224c69a53 (by decide +kernel)))
    (s 121 (k 7 8 13 0x1a60f55a3c2587a1ab84b121305a0527094109c5068ce1254c53476afcb868ed7bd60e1252129461a25369d627556094e8653440294c6b42d329b66b95132f21484f8e87234a71a3c0147b19abd3a9564013a3b504e8cb9bad8267591ef0903bd48d2a8675f28001a801b3e5241fba26614e46aa05cab8283ec880a7437586e99b2c0be8c5672049493391a640bf674b4ad86638da99daf799a65565c6d85a946e596c3b5a012979b3c79794429bcd2af1c8c46954342dcb6555300df15ea2f450765ba93391baaa833a1a04cee844a31c29de601b973450acbbcc7076c1667266c3353504eb8b08683050eab7991ee487059578b17c2a0e0635a2b79501427d48a28cee5b0d3303d19f3 (by decide +kernel))
    (s 123 (k 7 6 10 0x6a679bcd25dcead277e8d151473e3a67eafcd4727451a13b97f12701d174bea033e6a36534305cbc9f3782df1c8dcb (by decide +kernel))
    (s 125 (s 127 (k 7 8 14 0x13933c5294452ae0431b5cc065c16a7b1865147b5c7e6f0668b5a92987b18a84d067194a741eb3ad569d531f28dd2f86e7354bc8b2c09a294d86f24e280b99719eca8e5295b0e97c9882a4dbe90c623938aacf0dc6f9e2307359cd8a8e3d729b35999bd492cd15e9d960ce66bc9f89fd36e1de883723454502f233a14cd6a30a66315a15d161826019be19b930c89d5648e431c164a19b3d246f64b3cd199709499c1ea341a05e0f4a4a3d6194ae0c0ccd5937629fd3b5678c99253061d61941be4c670c956e5832801491cd08f0745a294bde8699c1804dc969c3c540ce6c5607a468b4502ee4067359f3 (by decide +kernel))
    (k 7 9 13 0x24cf3af562ef5d46a5663f56202620ba2c32b5d9b014122ed5af6b41a440182d43d6f3da8dd06a3782759a3d6bdade6b1369ebd2606a378b8660983e5c798b35ad74580c268f709b0343f8715e0e32848a15deb9aa120c46835018d5681e329475c650e3b4e8a985268c66a8581325c5a3de12677a60345eb8ca52de1378685c5743c58385315ac16f9f8dd7f09475926566873cd76d159725928ad6679d95df590aed4cc7fb62fbbedbb85eaf3ed2a734e76d935342f869b5b33dd8934ca936c178a2fd60936c139305ab7c9457c099fafaed362f4517de4f2c4fa69141c2945cd3c1e2a22279cd74cc96d013134d899550c072325a6467c5a2d76c0d10a6db68f15e2eeb04cc6993ef0345182614f6b6c8f705a4de529598d76c0d10a6033dbb5dc09aa3906ac5c9bd04ade6d1de6b51d9bcd01a17d9c1594da4df000e2bc525aa7dada9e2bb7aced643a2f92893375428ccd18dd9a28973265a707b5803e6b5a2d01b55fd22670cd7d9d3d2bd5b0dd14af168f751226b42f86c3 (by decide +kernel)))
    (k 7 6 10 0x1169bbf0fbaed7cb2df21acc6cd0373ae8b04e6c16f9b49d78325f1d1e7c51c8c26f0d15af459ad6f33a67d6288f05b652b8c91dd62ff065a53a2fd51607447cdeb (by decide +kernel))))))
    (s 117 (s 93 (k 7 8 14 0xa68b2b6c9150698a6723c1bf5215c17b9621a3568335aa340994d1659ec9fae4296e344f2a0d5606aac36ebe52efb5b8d122ce3d2e521aa68b74b1a7b987866347834dab846b4504a3209ce50f0df9589fd7b5a5323a166904c9feb01c68ccb55120a7531dd468f36ad0639dbd48aad5c0cd6edf1de4407190c4b85e6b52aff7527f4d8b5ffa6cb51c9e75f2a1f8a87c56ac59c2e94212f6bfbe488719cc92a8ccb0c9cd61850c6ea2a9465b05cc0c4bd1b960aab038bc2f554089522ab570304b97aac380d1d6068ff75248d53ad4b7190d55156b74e066e4921c0dd452d5d8700a69d296e3b4e1dabb1dcbd19f3 (by decide +kernel))
    (s 91 (s 116 (k 7 9 13 0x2208962983b863ee7b27b1e03ccb106df2c73a0dbd523305c0b366775a2d73b17a82516b8e4982c3712667a30cf092eccaaf06492bf322c6553c964b45855c0d72a25ba509f9267c5f24e3d1b2648a79939f7255d5675f2802bd562f65f3ce98157036495ec5a16ebe7c92e701d124c78a61ab418e55b8e7fb910e90623b5040b45a74a5956f904eb92e598e2ac1620d9830df93e4259d0b375f3ce90b81a2ae5d6e1ca766cec6c30e913a9270b6e722d3abbe599b3466b953cef1664962dc64344983942f2c46ec5d5a2b9c0744931a0fb2a4672ae0b2cb24c0e44b5af14c20f14726789655b570ba659a569421dcdbc8dead2e79c2ede16a8e4b0ce91ed512cc5679e02e70b25a0eb11f64415f8a25b5c1d2e4b87e3719a7b1629f52aeab01a227e3a1d52c7aa558a98671c4ac19d4af3789b1cc386352fd6abf7784b989d2856a9665b8f8b (by decide +kernel))
    (k 7 9 16 0x34d139df0751ac78277c0cabc5c522330731ce061b7021356a377277a11731cfa60e75bf3118e4aaa80625b254f0da24f73f7a1146957058e52fb541fe6e8ab6ac728a5cf14389311ae5d364f4fa46739166ab6cffa62dc6caa4b97532e06b94a86ee34185ced50ea34ab31b560951b8c8679945b67ce52b12644db6d77a1b048e6b926fc32cbd2d5339da7e7079ca50933ac4708774a51aa371bc339c8972264b44bd9fa588d29a176a2475bbcc8dbb4d0e217c95ee4a6ce4b6f8e703dca1629ad8e68441b6d0636d12655ee5f285c0dab25a84fde0f6b4e89b2b3860ef5cb98e4125cd5649f99970f2d04adb69955624c462590cd6ce4a5ddc08f5294637c8968890288c09488b75dafa487a224b5aa81655e66cf2cbd34a053bc494725ea5421c95d68d38ccb3543a170b4b86dd533dcb9a58ac96fb4cffca0dc623d4927e8f695109c7354c22cecb4a319af9e6c1543c9625f0cb28ee496a16d5a0ff28456f8bf78e78e84d062305152cabfca3775166e321c26f2a42a832ee889796bce175119b314b5e0272a047a5facb733d94cf11924c6e362c721913d6b6bd555bf26496b119247367aaa8fd52b32dc7a3e52bc0ad355f21096bc038d2ccea582e15b9519755b2502e5290b95ea64816804694f8b (by decide +kernel)))
    (k 7 9 16 0x84b24ef2498c5699e0866bb79cc93a0bb810cf35c39d08ea763d10759ce598ad43e8aa841719974cec708ade3e864816804694f8b24b9e04ab515e3981bab8ceb24b02bcc67cc158f024f843835cabaaf52a9263c255030581870e70bae0b0299f2a8d11b8927a3450e22f9c1f0eab32c723de42e46b957b933c525deea132d49c0c531941ae4abd4a081b57494a75f2d46d57c1c8d2e3b311aad3283a1e1e1b8c86f95bd54598ade48f0cb118e406fb54f5467b8f8b755609c521c5cf135620ab8c80c171a2da439f0819f312d468d71a32a4b966ab91ae758d6d1f32bdd7952f1a60a0bc31a26d71bf595356c34eb8c8706b1669955aac41a67ebb9c48459c0dd449c234e069ed643a4b102addcb352ae64e7993ccb8e1f1633536d24ea2b648d70caf3e69b5368d34da74c980e51dda9c6d71582ede0a34f06491ae190c148ec407965cf2a7ca7c73bade0e721c258b52f8b0669973c6695e758d26500b704b8e1a6d04b9477dc88dc4565916ea48324c1cb307e2634c1ed74928fa5437076f1a3133ac1739ab7796c04171f5314e739663590c93b798d53d89c806491590e732d070f8bb1c3f98ae321de10e0b391a87d2e1e2fc0e381a7798e15f0871780953fac1b3cb82cf5254e198d1e26d2e70943872cbe48930634dab255212667ab952069b63307c1f1355a94eaa5f2d2a40e09de436c9189ee61bb122b071bc37d21e20febdaf93a7b2cb76aa01c418a4690d96231ac86ab558870516fb405fe5922cf694b840f62e725dcc8f5dcb65d3c947bc8055660483e1f1694d0b (by decide +kernel))))
    (s 119 (s 95 (s 125 (k 7 8 15 0xf5fcad5b3f53661b4338cf56b1555b301d24db88d5aef26424d469e693f4daaa96b8af07eb24db44b89c59aa83314143f099d1960a578dd4c9c97e45b9ed01e0d42c49d97394a19733fc133355af511a031278391ca64e6b67a0f94987567997693dbb539019532dea66e9f652acb32f72874c99655e33262a6ddaba6b561c045754b5b2d5a916dcf2a3f1a236bf69b488aaaad980e4b2593eed2af96abf992a727ca045668394c51ac8ca9ca61e48f00988d17cb72d5a5749016332e13294123f189312f970eaa6dc948bf2d1b8f89252256351aaf9ed599519964aa0dbc51574c997b95af3ec69b14645cd7a3 (by decide +kernel))
    (k 7 9 16 0x2485e8a058e40804678e4dbcd7fb5f8ab2cfc625ee4eff4341875966eb82d5306056ca6c3a92f470a2b6af82e2ce14d225ddb8b2ab5ae730a45aaaabb058431af47b93db2592c9fe32db4c7e2df55d6d75b79b2f5fb061d6ab25e8d47231c816011b9cf2159bfc0ad5725b2f8aa12635c26abcfc1abb4af8a9afc4a66faae4bbcd57812625b66ab19eb578164dc46e9329d78335be7fadb70292f551b8b0eb12c8b9ce9f39127242f9468dfecf8b8e532b795093626a34599e546956758e4f6ca5b9f64458ceb2c817f502f294188c49f8cb205fd46f76edcb02331a05c72591276332eab9180d96924773c568a27e545218b31ac175a475bd4a92b7c560a47f005e0c8b458be13c5ff315d960897fa5a7cd9601a1664335f1c8d0b855e151e56b010a02154f124133cda6168b3bdbb590d6bc1c2db42f439511efc6aa1e275ee94df227e4f2447a5c6d32c99c249d3c141dfefc3e449c9ead2cc90253c18164923fd0b745d3c480391f651d55197325d502e94ab90b1f5c2d53eddac00660b81056b5f97eb8146dfea042cdc7490ad5c1a835baa55b6d322d62cef3600624c4b9c857290effbd8d0291bb7897cb67a575cf1685e6cef2bdd32f90ad6b16799125fefaf79faed557b22051205783e5250bcd9ea8b351e8d8b (by decide +kernel)))
    (s 91 (k 7 8 14 0x42e0e84996520467cd725f9e312d468e56b71a311b25c0e446611f3c46c962588dfda8dd55f9cde04a18205aa892bfb35a8df1e362ab12c8b018a9b00a1343cc9a95fe58970b1b4d52805e0c1f3fe5fb8126ba1b2872c34df3a8c4e004b22d0b29be799f326aa4f06a34af35f2d0b250027302b2dc9699f5711b67467ead5e0d129a2cc1c131ac327cc3c257693351b05ecb07236ca192d46a3406235ca50383a0858164a87c27cb928449b5f8b8b3df14b99b392b1a2a83126230c9884a375125badb3d455093018960da56b51a6933e68f8e3c18292b9c56893118928f47c384019c13e60df2a410010b040026dcd7cb8489382625c30a6a4cfd52983d3cc9008e36a0052b07410bccbab576407e5c244989605826df97cb5bc32e34a68d8b (by decide +kernel))
    (k 7 9 17 0x34dc7cbdced3e5d449f0e92bddd4c9642dfcb8489362dd58f40aaea078932ac69b561b6722cf1e17c7cfd9b5412783148d052acdc684d1e694b5b2890685590c73a51b7343cb5e1a51b951b361a75fe6cf948f350abe79490e4624d06230db67b56d77503d8f5e7e7b4d90343ae133962d54aa72c5f960d9e1cda84980d32f5f538df87a9d4c8c86c407a8d651209f8749aaf64342182c5a0cf28b2302e8414f573a451661b76b11997ebc26b718264a5e1ab7e4ab0a9f266b050f294a3267b4a8b5b6d91c332cf3236bb731165c7d0708174a32699da6a5af95421e400d40558d3f1d28ae67efb3c7904cf3f781375a05d555b88e4683750260db3cea4654c140bc2234a32cf2db408832a15b3d679d48fc624dcb148ad2195315bdebcd6abc1544e4302cd76b9b3cf3aa4adfc1c6659f30dbb962ea2cf91ba80158a90e5c2050dd4a69c78354e139c6be49d35eaa0335bbce9a6b7129ab7551b9625833356bcd844e433469924d5a936ed6b5b658869c5689060d73bc920aacce69aa968351a35cabb2e73758391f2b8d4c1791c751be06988c6b749d39fcb99e38d39224c4619eaf84e38d1c765a6638d4e78f78c88f6b9c865f9b67bbf31b9c8d7e08c0625d8db219fbc3295b16897c8d73acf235caf550391e548cc17162160bfd7d30519b16a361699fb4de985d86b120fcbb2e467923b9124d5aa3295b5ad6d91a7158650ba50161b6ea4783f5af928fea54b39a0e102ea4dce11e7a92eecbe1f9d2a1fcfe588e870b67c2b2f0c6884d938871064b87870cb85e3ce46988e4635a53 (by decide +kernel))))
    (s 121 (k 7 8 14 0x1a742ace47835a1e5255c28835d72bc549186b5ca71426836af12392cde4c342ee3a4dafa837c1c2671adab45abc84c213718edc3ce6ea2f60d5a6da39d708d694d0ba4a2a2248ef8b65a2241e6835581b568b5739dd79b28910ec0e9d262f410df82383426e312c8708262ffc817a1894a6c48e728340bd0ff3204b92ceb8cbd74aa498a4a1715a0d8be870fdf6942ff274eb7598d860bb474a374f8bd83562590df205cceeb17ba897c18704b45112d865981e8dcbbcb53873c12d5c6bb5dbe3bb9eaae517a24e80b65b6941a65cb61b574a8205a68bdd186e321a291d839ce6ad1139659850e6735ef69c3870e982a5703d19f3 (by decide +kernel))
    (s 95 (s 123 (k 7 9 15 0x2ccd1f11baed7e6fb5e6cb35641701a0c4cb9cb6893766997396d1262cd6b7cee7a682bb3afd82fd783c580aece09d932dbe554c19a3f54512eb7a1322551269edf7895a56576df307e092e69727e3d4bb9d39073e31ed8e56f4674cd46adefcd47231512151bc48099664f8acf84b8704d9c4bf5c0c9928025cd67c22d55c9078e58bc145639f1929ed821df34f06d9c4bb33c1a2897aa4109ddbcabb04eb58e6330424c4e14e544f631ad540b892496bce25c8c06c9661104d01ee74f3202f54176f25b2c15c135aa9b05e0525b6856ab410bf4b5ac8605e0d16170f2cd292499c00391a0d1504e0ece659f346cb58b9e40456a376804175dab5e8c192867d5d6af302c87347c0ac4b62c26ade1980033ccdeb7c28933504ad715e0c564f161ac9f3793351aa356bc1c8d1544936547ae0f6ba1be2ce9933e068a67c1712609baf0c5ac59a64970729b6e096e60d8fc60312dcb (by decide +kernel))
    (s 92 (k 7 9 18 0x358406262584d3935586fb7d9157a90c36c96831ca5fd9f52e79926e0cf6bf1aab77b0f358836e336afd51626c4636c357deb58cdd24bf592b166ce2ba5baffde8b7c197366559cd8ad1ce62f63f8410f85ad3303d043166937730bb5c0e76ed5d7e5866d4a491ec4435ae94a845e7b568f065bd6cdd3e576eb7ed3536cd0dafdc96aa75ccf0661f46a331be7b3dd5b24ccf36346ec4baf2b58bd9715ce5b264cab4da54c41b7d9e0d621e4ebafd86df222fdd2cad9c960349b8376f010379bb575e18d4a490d6b6cd2779d26c917b1233e3ba7498661b62f8642b1f2189ba9d78ecbfadb28a1fc62ef668f86ef62bf61b408cb5698a2b916cc84961361949b2eb4ebb42ce2b2580adf56fac5665e0f46f5a66bfe99b6727950adfbdea2fc0439499247a7a6d4db6c30e4cd6c6811eb8ae1673a375b660d53c19534db75ec806e5c6b8b26e352f626f5c5e0b82179d1e0ccbb1ec32cb9546e4ab827caf447fa0268ad4e116e66cb7ae2b948891a0e925dc95b9ca612e623052879f8c49ee5e996b131cc3072c4dc986d36f6b008688b745bb5bd715cad757e033c19f3 (by decide +kernel))
    (s 127 (k 7 8 14 0x1093dbb455b056e60c7c91f792ac59a337de4a8ef92466134aff3deacbbc9b741a4584db6e6c2adf247cad361562cdd5c3d70cdc9e6732e7b1d565fb3d56219a3309b8c210b0cdab55da55557198b26abb56a6cc59495ae19bd715de55569c695355919b35576f99b2d5555d9ed493721174aab6cd54d99570a55198675456abe5aa62f95a55b562cc966bdbab1817026933a56a923a96779a5afffd3e2e746ced6049106b9322d469909b95d469409ae394ce66b9cb9341b1598deb82e9672404e947454e92b5f5c14879966f99daceb8aef3248a6aef3f5da8b6b5fca75cb32da779b351d2b8d66f69dad1992d5591df75af2d554645bacd39dd529d0d33ecbc0b1bd783 (by decide +kernel))
    (k 7 9 18 0x19983852142bc13a4b11888ff4b11965bd36102afebc9b8dd186734b5d264bce8de57c316a94a58d2cdb13019ed9bd6f557bf6b3cbd05332f424c872b4d90795a55c29aaa37c5163d7b586d0cb1e2cc12140cb17b5c1341a24c5fa1d2376271365a55cc988c504c071350f1b699d494fb6c6ea6b4cea11f930dbb7f57ea8678cf736743e36890cf4ac7982c370da07eae1e6f635e9dcc0885cd6b5c5783157a93c54ef2de9de55836156d99b3ef5a8ac59e2954257c1339a15e136bf716dc0bb7016d9178531668be5ce75bd6ea3ddb2d9abdb670988d0bfad55ef92ed6be7cf8ac4c469b62ff095a2c5e53cc82ed325e39ac07658e4f2c41b62bfc9562cc7239f1a8c72e40db15b1704c41729f5929afc6032666b8ab5b5307233cef7ba2be0424805349b8a55c064980a7b5e28b213b5da4f8d481e2c2480b36498dac29c1346006d820536cc10285580e92f519019e69406f55fba4907d0f7a2e61b6bfe47dfa00c99f2d27186c13dc2d0db036b20d9e48f7666be9d7ef062bc43bc8b35cd8a7767835b2d5ed6d4eb365d324cc174f162fd5ac9eadad8b826c9066435ac5554cf0dc32dddce74db699dc2a419cd699b6eb53b608436a4ac59da61937aa8f3b4b5f6942cc6eaa9867047cf6b3ced2156689b32d3d786debd295fb8ae369d60315c546199add2439d31676943d16f57594a7b5973a4f28fe82ec93232701b20cc59aac6d8ac064cc36be64e8358b019cd6491e2b63deb25af4f36c6b1764e192b483138bf3321074be31664bd72f3c85f8e98bc862cdd529a1765fd6c3 (by decide +kernel)))))
    (l0 7 (by decide +kernel))))))))))
    (s 104 (s 103 (s 115 (k 7 9 15 0x2158f851a62953d96c7b5f3c6bc0dba30a3a18d16d93d5fc4b98be429f0206b0c69e0ef6c9c8f525533ca6924eb91b168b214f33eab4554986a65b646a7ced618d38a62b2753e94874a6200646f34c8f0b1db74028735a651a6fa403517ab4532d4b91d574a1de96068e9e8aa5c9eab1268b62f44abf0c41b2b0e1a24176f659324ee9ea01430e6c58ad52339266133260358faabad157343eac69a162ac78a48fc434e17894e850354e1942ecb9192482aaaf1f758d3149278b2e70358fc59040578b1a765b0cd48f24f1edc0db75a128d55d22cd0a1643a78b518d3a19aa14de8a1f558d75b64e74aac7a9f758a64e936eb09a75a8cd798a798d559baa52f6a7334ea46a7f2c9d8634e29b8ed58f8a3a48b5cb8c511a1dd2a29bf35c8063e2bdd6a5bab1d8f21a2df760820124cf048e068870c30524cd70c12a406c5ded93d5714d4745b2e247c8c5bb1e1b68e34eb6084489a443a6eb58faae064c16937a045c8d461b6558f02c16c1f25e0f23864f354b35c5c314c152f16c5d0c183cd49c6b01b28aaaa8b2c124ce462a45c54551991674a18d3153a32f4a0363caba4cc27480a1c4d03a9735ba7d2a3d235c8e8aab01a44a78a9d20c69c53b1c0d3392a2cd65370557c52751c0d1a4593d5e9364ec38b51f0c951a3b97808aa5cd7c52724c9e6fb5e2f8603a534a9e634593f0a1cde4993d562442f14bc5327b3d130099d2f1e8685c0da3d8c69ad3 (by decide +kernel))
    (s 116 (s 117 (k 7 8 15 0x4530a711a8b54bf140db583e199851835adab34aaf96299eea3562a70f2aa35ac468e1ce9af4511a67686b0229d6a4cab14cac9d6b2a453ad1ba701d4ed9291e562b27b1fd747c580e16bfd50610ad5a4ac46ca643c30037ae5713079d78946e0354e9e0f03c4609ac1607a969e46a9f5587339ab7b1ed5320795795aa40864a7d56b95ee22abae60bea525c9967360f54e0f8987a34ae8b05a65d869cdaad0e65058ed03c1f943402cd4a90b9ae9c0b148d701b0422ab41d0ec74ad788abf29ea136311b45e93 (by decide +kernel))
    (s 119 (k 7 6 11 0x6a817865ee2469aded5a217bd636365e85e036c705b0d6ad06f95035deb4823559de7540b5aed5cb8120c474b8a061a2f8c76d2d03e96f8d6bd180ed6d7411e03c4bd6cbe761a4e8b (by decide +kernel))
    (s 121 (k 7 8 14 0x3540fcad3bab0dd72f524565aa257acae47880dc1a96eac35adaba5b144921a6645576a17b2f1c858e0bb56ad06f950f5c74c90eb3a303d96832a56c3a5b9791d599e5952969b1c85642b1b181ec346b5a2c772f88168311822922e4046d609d6f95576e6306d5a5e79868ea5c475685dc75079fa446ecbd3a645fb25bdaa82da8c9be4efd18578a1ccb8158e552f0a52faa07937ca42d699578a2b6db9720b078a144b654e9d8e86eb621b393301a4583d586c68dd3217dd74302d960b0e97b2a17089c38eb6580d22c1bd6ca77b2d0ec723ac8a42fa1caea81695b0e56bd7c40b01a07c1697a2da81f430e3e7025615baa288deb9501a05d8f4703 (by decide +kernel))
    (k 7 9 14 0x237e9766350ca56cfddc97bbe316b950c8734583ec6941592d32fc9bac7691639b3ca85603a18164a34f43b64869e8d9b29172a71523350bde8d508d42ba196dc6e07a56c3652bcd207c8756180ce6f252a55796302e07e3757bc94294ef4b589c73aaa7c46b751e3d644c06c92a62f5ecbd22e3b71992d5e60302cabcae568fa0c056c1f07b3830169c8c12150c1e07c0b1f0d4f8927d549956caa4a3c0fb38495400f34d08188d66adf45a166952f0704b0652e6560933c6b11dae5516f590f103d689457f2c970e2d31b1c0df220ab865b632d78664bb3169e0c725360f0acafa2d1556c6fb5698e7cb9d516459a56a56075b64bf803cab04c1e8b07cad0c0bb1b664bb2dc1e0ab65b3c1f035a723a5ba3bf917b0f91a452ac2be180e954beae0f9235c9d503f1ba92460d6b11ba6400e16156b22d50e1771a29a3cc1b335cf891c0c1521db030ee8a1c323cf8eabbf12ba2debd1b2d5bcaa54cbd8e546969a2adfeb630569a8e4e0a02a0547c3c4a841262b0f9545a1709d5b14525f0865255d1297a4eab (by decide +kernel)))))
    (s 117 (s 101 (k 7 8 13 0x30dc3e8066af2a5499356a5c224e128aa5e191b56206b09a648cae1e616b6ad14186446f5e22b40c4168729b045588d33c4763c7192e159b05d03270358f0e375f551795a064cc98bc72b02e950f887354f16c79e4ca6bb2ef3709b85feba543871d99e7a979d56a586dfc81e8761ba4e945d16f567b4c9a9634dc72aa9b08b5038c964864c78299f55e541664fd58fcaaafeac7e541605aa43355c39ae6abaafe7ab3a6e352d5654475424e8b (by decide +kernel))
    (k 7 9 16 0xa866af29b4bc58ad9f72863c1ad6d5b0dc3fa678a35622c0d51ad6230ce506d222d716033c99f12c4d452e95548ba2f57958d32acb6b50569a6af41c8fd2990e11743606f5605e94a5e7b9abf8f566814bbae13263d960f1dbc7a1e578f1e6b14dde2902e2febf4e96b922e163c3335d52a40b8b52d46135cba2d8e0729712038be66a598c5456bbc8f9543372dad7a891a931dbcaccc55a9dd6b371526eb0cf14187166c16758d371b289018c80f4fc2c5229c2f2f858b44f1e6b0db3577f2f17f582e96a309a135c99ad72616942431c2d7a2ac41c780dd6fd255de137894661c6a5d2a283455bd03561b6efd023c4b57bbdc634deb0da25dd4efd3dd1174a1dd2a10e38c57b5fff61b03b8652b7e6234dbae59315b1775a967360f54b8fc9141664c36c1e0588debdc1d752d56a849a8e8b35c649a465d06a4caa4659ad1ca6e11a99dcbd0f86194c9d00d4b9ac1681ea4ab4781ea4d4d568f32f1529af478a3420b4388451a2ad3377c8718ab8a2eab35e3e1e39e14344d51c0327a181cc80bcad178ec507a1d54ab114b09d6e31a7eba7460f72f2a64f8ec483c481dc5129629c2c4d0c56880ea5cd68935a1e57c582d8bc16b51568f32f46692be8aab848d312763 (by decide +kernel)))
    (s 101 (s 119 (k 7 7 12 0x1ad801b458285e0b45b258f5cf8e8f26605c8d1229fe7444ba1d15eea5f9c16a9f35c56d902f07cb17f288d53c098ad6629f15ae54e42162d480b7188d11a04c082be5aa858f0261358816ab8aec743c4062a53953c568644dc7f903d060aa7d16c3c6ce0765b5bae295e605437180d02a2f2b (by decide +kernel))
    (k 7 9 16 0xd4c08bc131781e46c3d64e07a581f8cd23c34c8c736146074cd654e65e0b1583c0ba57daa3a1b8f2bf48248b3cd1e07d28d40fc68905a182d221901795b282d1dbd565932464a1543450e14271ac4990d46eaf502ddfd544d26a0327295205a830606659a850a81ec66a1dcd74fb023aafea1505d164cc0b05a540b455eb42819250e0a65cca0765c2ca55933918abd10eab66f40496a2081c56290e2ad6aeab5067921b8d26a083857099700456302d730705b0848391d0e73f9e3866cf0ad6b24d16c92083d5a3a4d9081c70361929281d6bd5148a816bcf5782d6e30c81e5580d0502e8bcad8b0c89784ce885715e1d469ad6a70a5a1c0b8a48909070490c1335f290e01a4459bbbf929ad52e59e041c574304c9eeb6986cd98095125c704f95c29e2402773718194d6ac44e5a852a4dc7158d6290582a00442439919325439a5dbf0718ae0a2d4b15a08d2120e8849c8c56b9e8a4e0a65e2e7a22a92f173f0f2baaf143aaf2a332270c1fb3518d599351bd5c2602a44685c2ce646ab745ca52165b0d54e8aaccbae57aba1ca810a68795b8c12996271b2e55ed8bdf255a332260b8b9e898a6cf8044ce9a4d41948dce864f143b2d1e06cb476194e3bac2b9cc9d173b0e960f8305cadeb65a3c1dc52e52ad1e0ee11991304a0c5c51324d1c899d345a0d5f141a2d7b891993b18d3 (by decide +kernel)))
    (s 118 (k 7 8 12 0xa554c9d4baa4c888474485e2917221db65c9c69eb253c993640fb3c8c067905b6732e40302721de8b21bd7a395516793aa4aa12e476e23a293a17558ad149fd48f4523e478c074b87f382dd1bd7c583024f4272578674f030ae73a1eb35e3d6f352ae54cbc9c06e8e0763ac877b1d45bd7aacd972395001dfc1ad8f4745b16a993d052ea91196d160339504cc0b470709808dd96eba1a4d2107d1856b983d949f002746f5e268ed93180dd0b7b56ca23c4e1e4e40ab85c4eb9914a478e275e8e076365a1a1698d3 (by decide +kernel))
    (s 119 (k 7 9 14 0x1958e35c36e0ca2200d1c0a745ca5388d154fc58b1aed5acd01ad629dca862e158869be7d469b56c35182daa8e8314b172a81a62314aaf9ea08b71aa18b0185789c3ab04e1b51844d3dcd63f578e44c5387ab3cac064960888c1a0debc4cde2be361a1b49234d6b6ac921b4694339a6482e95ab41acdc3e808e970126556f427234795f94248749851d0c076354b1e2bc324aa6cb91aa6e698d4f61a959254ecaa7973b22262a07a0d87435c894c269d235df6856c3489b0d5ac0b14a532c64c6bceb235c89a97a3c485e2c63f56c00c9549520149f2d24b336e6b962e175a8cb6f025a1c36e450b17e5c22ce9476a061a8c69d0d53a06bc1e079ab1e178a80b1b28d3a18a900af503d5244618d34af2b71ca441265b9518ecbc952e46a31590d9604babe5e8c8b01da80dcac9279f1d8550e057a324b9c2f1674ac1972b51ae6c05e0362ed700e54882e5152bf1d8d186dcadeba2e9780178248d761ab5b564961b677a82da906b354fc78531ac31a62af5c75678811516b95a08311de74eb7e248bf541234531558955bd2a0eb9c64c51e49d2d1c47c301ad3 (by decide +kernel))
    (s 121 (s 99 (k 7 7 12 0xa529a07b021d2a975bdab471b1c1ed483aca101fc720eac3a503f2b8ecb8e56435676ab5cab2d0d062355f2c4fa74656978529344aa709499cd02a3a508d0b2af140fa3bab0f46207b041ccd1167757add6821723a526e4a0792c169911d0eb317e8c8703 (by decide +kernel))
    (k 7 9 15 0x23814ec993a9ed952eb950496063c1ad6d5be5423ddd8f835622ad623a552e0e5ed421b594d59be59d6e360955af766b9c2d26c831e0cab15a3ae7068ba76a6b97661c151c8e54451f410e06a9a3a248bb383ab44a24c9f668756a4cab848297bbf103cf3230e695037cd9e4c69be547f676709917d42342d55090e296a6e9ea2194d6bca6a8d5285ba997461d01eaecb91d2ba52f21c281ea50f2c8e065cd550996020f962a46ea43b2d86aa8dfab727946674b2ef57f4f159bc2c73aeeb24c2f978552605c2b0edbaa96672351d0e9486322e9ab9cbe68675e8c578e2bc732f05fae883c0b84b17cdb4c82c76a9f874329a2921b59d4aba786a34af2b71e270eb7b5f6a23c4a97a3b8f103d32c5d8986eb4752fcb5583d1c0fb20e0c170c3d2c13a7500a17cb25cb8acc1b5355738243b93303f0229d2373a5d50e540a030d06e97493303df2f922674baa18ed3a5d30f410dd5156f6af534252a5d2b22eaba32add3a046ab67e2212be5f2c590aa371e5615e248f4a77ba5c180d33a0fd3a30eb7a06ad66dae8c188d7377ae707a74041a6e013f26084073c5b3f0684ae47038574a17e983d948e14bbc2a1596c37c91f460c651bd95d697e56e37ae550ee2140a440eb327cac5a8d6c168714b8d140a440d1991345864707f1948b17c8caa26935061e2f49a820ea5236ce5644ce9b2b5745f4d0d062b07fa5ab71233278a4d4183c7048c8b6cd2b56ca235bd66957aba983c0a86cbe0eb81eaf9e77b8f4763 (by decide +kernel)))
    (s 123 (k 7 7 10 0x620b5d7b324d6b256be894b65ab7cad9caba2d18ad410c960b55b82d76e8352fb2cc5ad472384c059b25cd2a5d99857899c68b68576395a511ad3844389382e56a3e1ba4805f44e9310a15ca980a7163a21674beb4595a8d8b01a6952c0bbad1f87d583887143051ae2b2db7dd296f05e1c2f5f391a76fc1c6a975c1d16a5c8d52b7f0cad0b (by decide +kernel))
    (s 127 (k 7 9 13 0x9f3c24c66903c8bc15f2a743503b1c2602d384b5f45d2d25a55aeb588d66957c3053bc12b7fd2e9ab824eb0af55727417f86a6aa65b2a5fe7cae8b5566f21ce092851d7458b362df685f6156cbae4d982d1e1d0b322fd50ba570ca6929332583d0d8b34e1e888ba93812d62ccb95457bc1117a9e1cd60b452c5e30503d094563cad130980ec0ce174409c25a7e384b884ad331b641209bbdbb36cb97324082c76e57ad33522231b55e0bc605f0b1c8c074b6721aaa5f3375917019af2c87c8821d73d5f1394bc410d49ba92a174a0ac942f6acf3a94a0ac47835af554b9ad6afaaa444eeb24ae52b21b8fd4948b56eb0296ccfd58a32c7dd7eb836a6eb8c52f3c8c105d2e30e64381ba84dbac16958839a96f9ba0ee436552801dd1404a87324c01e695f8e540f63a2deb (by decide +kernel))
    (k 7 9 15 0x175406348a077ac40ee202171592d1c960bc4c6e5e062adc0ee14b91d0da3b0eb32ad5d08ab15b8c6045d692781ba48ba1195acd68a4b242b569c97321ae4603f1a4dc3a9c2f7a25504a14f5ead8a5abcf1a66acd6846ea8455e3a44b5e82bb045d4b92d7abad094ee3acaa52fd3f0b74e9f25f4a344bd2a5698ed2a74917425e6c12bf1e296d22ea30ac5596476301e562b60f2753d2d53c56c9e068582580d3d76a0903f860991a9dd5480795eeb45bac0d0b34c1ed60bb5a2debf1ba813a89df6b8f87ebc10b064fe00e176a6782d46e3525f04ac96dd192d00b7af2b2182d05a0342c504d13de2b2ddea89dd60b7ab85d217b53326c949aa7a241957e42fb10332c138509112a1cc2b0410bc0f55e0839d162a4783a7d1f55e08076326605b2a916f68b6501b65f0252d0655594271036501aa5a1caa0596cb00d60f63dc81e7981d164ce460b4c2562c5e47a91071b2b4d23dc40d48b9ea91d096f40f90be8b8165834793361c28b7004923c2b735491d49ae7cba900f6175a8dce0a979e65bb081a85583b3701856cb77b28b2954664e545ba822d559bcac8c07633c80d5262012b923a8dc7ab07900342e86993a66214a9a81e15e2f0d97564bd5e1af371a4dac88d57190cd5c216b5eab64c90bc5664801956ebf983d4e1464f544f55c160b54f9c292b02e8bcad8b (by decide +kernel)))))))))))
    (s 115 (s 99 (k 7 9 15 0x89a067bcf134daaf186c78cd7b369b82d7e75580de2e46a32da0b7468a55f73a3e2c1b3e26765a9cb1cd6795231b34c39783d182aef2b45a73b1e8d124d9f47c5c8c065b6b6c8c92942415c5a254f12bce1f40c7a9815415e0c966aab5449126491ea982aec3e2d466993cdecb6bbd9e4fa3d498d10a303e40a980a61ee6468f8b01f0d26f1ec12c9feb5224e1d6f9ccb74240e1c5ec0120b711ad4b91cd7ebc04f148dea7e1f412a4755a16ebd78de25799a414339b477532cd68e94c3c66b0ccd61ef99be86954ccc76b4704d012c576fa2df2a12bc4ab99c0645e257987a260a548906892a664c26a08546880e862b4705a034cf0ba64503b1b966a842bc7804cc0fc5c594a14a98b180c1295d972a65c0a1287c0c99c8c10a19a9597014230337892bb2c1420a304cd87aa858a8385bb5f1607d70c11572314a04da610929878b6206e59cd2bf803c70a02d026d16597f89c14b3daa13681cc62a958a856c3e2e86a94bc09968e83f4b2d0d29878a8790e50312c699a9656aaf42f1717886bc512d26e1c0456eb6cf81a84df6b5713f544b8b5181779e3f47c334e225e2873284a85932e9998c5712634a1512c8bc4a172a0a6eb9140ec6e5893 (by decide +kernel))
    (s 95 (k 7 9 15 0x59aabcb1f8b7c977252678072edcd3e58248b16723539650192e6e82957cac7a325f2d3f162a59113469d1d8e460385d5aac46ad66a952342e16c6055c3b77b0a32ca13f74513a15d74a51f23b714789139e499271251b2a1d3875d8c59b2892f245a928064ecb079335503d4a47168c4ac6032ce24b24716684fce16eb4acd5168774e4a81ec605ba892dba14ad428ac86866dbb8c0bc1ee7025e2a5cc0e361faaa81ec66a3b4ead9ad150cb24db1697254ec717a32503b4d51e012c2b62ed5d7478312242ccb375e0eddcb204e3254eeb952c8930db271a16e03eb01b054b0322d4609126e5092b219e50e5432f2b61bb106f16e59dae54070334e9c4849d8dcb25121ed239d73951a435499e59b98a7907e60dd61cdd2a7ae54f21d871b2f9e21f2ec54f9e22bf764df2a7dd3856203c3224e09b6d29a05e599351caa2dc075e08c9c21c238162bd7d8ccdcd9acd6c168d53558730ce9d52d5ccaab9a5c90dc6a5aab5753eaf7224a1c3843127b59e54aef8c92d62ead47899a72b180ca6ae7cb3563dd74a9b44957b1196934caeb52e46c970e29ea953c4994dc59272933c39bf324b120acfbe4a7873bac8695c53 (by decide +kernel))
    (s 91 (k 7 9 17 0x592c91c0b6188911c49e255d951b90f8baa5596e2a54f8f6540650384a373bf183a93d4f9717a301965af21f92027957070489f358662f49a99927f50712eab2cd52d6859a496eb66eca85d2b0fd390cd295c5c0d81a2451b1cd098678848959a6484503f5a0cdeabc19e468138c1312d26867112c8624e202d828e06bedd38919bc2711af8b4273368e07b0e3d479922f77e079a35242ceb913375d8d99c0c06596ae649354f24c826584d659127d933e2faad0be1b6dd05981ba31665b6ef2c9d6f9e2c065942cd6810154f33c0fc1a8d12d554f32e2d1c2a930fd3840786449bd3b503c9be812fae39c0d148b0eb8f4665348e847504f06f03ae3f06a3a1b8407c271245af36513f419395bafa752dd325d56916a4834579aecd159bb570a240bc024859970374ee519a37cb9edba110f7fbf11abc1826d4860a47b1f8ba1e2a812d2b4592e77aa99f034e2de16cd7e592f4c33e068f06ccdd317fe6e84b42eab62e1838ad8d6a10410302dd54f05b6e84e966ed46ae2b44b1f03509a8c5818178349a443a1141e1501aa55529604c12d42583a0e2b81a410b9aa8d2690410302e86eae0982a958304a0fd24b7cfbac87290dad5903ca9c92959aa13a1f16c385155efe98e605b2d0418ad1d29879b683d784824d415dbe57a65cfd34702e06258d3 (by decide +kernel))
    (s 89 (s 117 (k 7 9 15 0x30d051ae0774ed30d01d5302ef6f5191132c06a265f332574f5754c16c02f3325aa7b5a3cdc96a980d4b652ee4b70350d7966b63b93309a4dd7bba58f1a0168d90aba69b27c30c873fcae6eb4e7dcc3269c26198e6abb403e27acff3c214a8e9ea9ad79865c86864c7699277621a0173cc53795e664fcb1f0a34c0b167ca5dc69d6badaac68eb496973ab8671584d1a38daaf066b7dcc82b66f15b55997c3a55019aac39a9785a247027244d52ce681156d0e591ae494391ed94c156f861354fa5660d3c182a07491ca99ad23cd6a954df3a22961ce86c348429534481970a3461aab5749b2391ad491c2af32c524352d2b91a2b75e9e6afb4cb52c55a922c6ea2b2107bb70f15a18652b0e62b212b86430cb290c3bf062dd4ab9919fe885872d1b0b934e9fc3c2d96e9e57f0dac934324a5755893 (by decide +kernel))
    (k 7 9 18 0x6aa795eb921ae547e6c61934ab352cb24391bcd3629c56cd0d8359648f63e1c8d03e73814b80c920652dc9b8670607c2d9c933eb2a91e17b9aaf6703e022e168d530b0ea580c5249c19640f23873a1a2d8bf8070566819bacab0695b173996e34193499eadf0b012353c54c2e486a993a974385e049212381cd72974e1d8f24e9e4932f8715ba8a547604b2552fafc94aa0a7b532a5cd7fccbbb753f92b9e12cf029f85d01ae47558a66f41470ca562346f914128c74a65ccf0ee9c755180d9aa09463fac1294290e50c8669c3f72378940ec6e5d2a552e1e95392649f0f4ac2664f970e536afa1c5f8b1e44320178a530eeb24e1e1b70f2676a97e0c170f0873a1f570ccd3a9195e8a07a2b0f4f40c580e4681e0bb78081a2fd7a4cb268a304b1609aae86a963c04ac4b1a78e3c76da0472c6b155bf52a386b9e1818b02d133d1433070e64b6d3bd59970f0b1da43aa868b412b0123c54f8877c46b8643e4f1ec625893 (by decide +kernel)))
    (k 7 9 16 0x1a364b9df29d3c8fd315c13478a1178b1e1364b9d45352eeb9cc0d6ef75438a28c06e8d8ef07d2e1d8fa5d1f173352cc6e9e3dc98f22cf31b835c8e952dabc18cd1563f16ab23a18a4eb0488a634c36d1e469330e26d8a38c8f31a337eb22a398da3b8d462b37a5324794ac7e9e4cc4998e56c0d73bd305c3870141687c581660698972b67abb81254482393ba69361868e5c1d56a90405ca989193361aca60ab687a5721aec4cb694d1062470d7774a8dcb82e946ba97b219a0575f0c268aa9ec7b901361ac5158ad3035d4f91f1743559a14ce65ba9ec5f170962e8d77dccb7070861c99dee0be07962e2e472a2442e4b6c345f0372f47d912ea3496b736512133aa6634e8e331cb036ead9ba6a9824e9d0c4b09a1363ba809a44eeb3a61b2351b3481cb8a763848d7251a48dc68f1191cd3952a9e0434f06793cb15d5e51be0c2d4b2498e94f3274676563d184d83d86993a51ae0584d5e19033200bc2e29a733593e8dbad4f19b1421ba78e49e2c526de28e9e3f17539678cde29e2dd5cba66fb466cb3149b3466a330ea24a6ea7fcb9e8732da31c0de3ba78ee50374f1dca18a624c66c536b748b1cf8a284ac8625a26832d93e248609aa66e42eb855232dd74bc5a8f865364b889ad02bc794d2cf1724ca689793a8de2c46ca24baf8603bc9d715b6c819675ba862e24e147b8ad71c1c126049ed60b0704d571260315a24e3bade2f0b4db179ac0419a9ac5723470cd6de449de6e9c938ba1b96298669134d9c3c2bb79ce178f2cce6e283a5d4c874a8c87c3a6714ec72374fc5c77201b892381714f69d20d8c069cc6b (by decide +kernel))))))
    (s 118 (s 101 (k 7 9 16 0x1d903d5275452345690f86ca8e8b12d955646291af0bec81febc06b6cb5f0393e75be8b12f6bd5b67a4c5609e1f2ad7f4f52d06b421241d0e72cc9cab0478a679b2cf07eb419e71569d1cd6d012e074415fa91d53622fc3c644ba2c134415b1679daea77a13d113e872d9f44024509fb590c1b201caa3923ce5eaf6b0025d168a1cd7868a1c099ac574729aa28804f58ae8096b4e16888a91c7c56aa5aa4e882781296a978af6b2aea1d3323874314ddfdc9179addae117ad34cc82adc787c72580c6b72d1416c9e33787230cd1e9943b9ff5a3258cde18978ae7c9c185818a5cb1af0b86cffbe182fbc599650f25c29981f0e870b471202e591115a1f32d5c84173cb50d45747c44b81d105755a339aa0ac1b10b6793302c46e0c46c8e1725ae6742355a58c56a08015d0db2d7a1e9342078ad772c009634c468b7006705baa4cc0bd563cd48f54a0c954bf188d62a492407e38ac168178314b942a4b5e96c5663149002010574b6f2a404e735515d8e87a9d481c0be58ca811d110fd40e15e3d5aac534754ed639e00372c6b855ad5f3a0d94a8c7ce6923ccc78c062bca633cc71ab6bbcde5aba1e2d1ee295180dcb8ca9e17ab6cde5cbdac3680c2a8b12f8b2ca1ce88e59439650ff7c9397558ad5a11ae5e17f943c34591c55ef1a0cd16394390dcbdac960fc0591a239a5cb9c91e72e59664b1a55683a1c53 (by decide +kernel))
    (s 99 (k 7 8 17 0x79e0640704d11902d21bd699e3e2cf31bf5267d192a971bd14cef5a305b008fcb5d9e32ef29f38f315eae33295198c4bdac9654c59e2fc1a27cf606b8c99c134563d180d53e73c9573382487a345c699ccb8129f189695c2a1ef3008f6387099ec4164ad5c64cf60074372c52852b47c52a0b8106b94d094f9d2b12dcbaaf720973c064a4726e059af0812ad4aa840341a64290f020f75b014d590e55a80914e5d0c12744072552a05e4f2a42603508450372f47abe357ced5a1dd7142bc50640ab14a0210387c7247903e5a1a5396258d33cb28df25c9204c8bc607c4c1f191bcd325db9800bd003e1bd624968779f095a3e2c00dcb8481dd257a5e4c02d1b107c248356ca03a19e482de6a3dd08e5e8e12d7b909634f8b (by decide +kernel))
    (k 7 9 15 0x1676bef5c995e607a7854e350ed6994ac4b21baf5e024e6a35dcd1eff9eaf96bb079d5b58054a5625f8c1c08ba31a12ace9c4b6b06a94b17e1e0b01d8fd6cea128d3210b2ce84ac4f244b0ad8ba5b39a4944b5acd325a644fdadb295b9755d1e08e753a9227a301924b35582d7d0b04a45e8e0608075aa0921e55e960e3630e8455aaa37b3c5e0344be535b67c1e8e06d4cb6b51af5c89e8588d2cdcfe7855f04cc0e8683dc8ed15266058ed7ca15d743d0ea0795f0c0c4b21d2f289647456bd6f80429327c839a45e4f39ad7c8d0980d90444a45d09c0dcbd1bd634c57ce0704a9d6d9f88de84d400f8629b3d44e48981d94ab62c12ce8d49135600db241073946f89002d140096558d345d38d1a55989dd6a83ce38de29222b04b01c296586b5643c683354ab6017a52ca0dab447227e822ca9e24b2fc82dacb203b1b96f592f9c552856c0172511f9c07232cbac82af63466b27f1bd62b2b6701b652b45040b9172afa3bc89615b1669ebc0524025097e72cca80ec6e5d17c5f2ae48ee58cd53f298f6b4a000804572ec7396a76d418d311e5cb75e56a4e5a907b5a4d3503d2a466a833ac6995f095ca06ad73c314188cb3f7a1dcb21d26852469d25286b957492bdaba4b97f984cb8623aad0b253a19a35c9e991daadc474941c327b96437500b5f933d80c90dcbd1bd64aa557e0dd1837eabf6b9ba765d938a05a96643bf132cd9742faef2bc72d1d535ce9ecb21a2c159c95cbac91783dcb46030cbf724fd767ae76b5c9575c997a323a5745c53 (by decide +kernel))))
    (s 121 (s 101 (k 7 9 14 0x8cd9f46a9e6355215429b3c99275a6858264887152ad37afb3d795e87fa6c76b143af74f5b2f2f24870312d66bde0912d69ed63355489f29934281a74ea6be1823af0931b05e0eaceb0db27951de298a557cb5987ce2eeb71c381ab9de1b5afe2e5707135f2a3df6b053ace9d8c46a9746e732d560df687384b912a0f8b6acb6f1f77bedb0d5b8c4b01a875283e92235582e26ae1e02742f944bdced41f73d8cc173378b6ae102a4c1e51f43c0c47635a7432563cef45a0858e538d1686558f0687013e312d66a225ed78b842c71caec6759564b5dc596792b131cb1e68d9c54bc5cec38adab14a3188b35ce99cab18935655ce40f738a40fa025926cf6ab1b17c582609335fea4fcbd79861d96bb60fe2e007b2b0c99f64abe87c9a334ab82e9786cb097261f174301a336c899d5d8a195ad301c2ca25a268657e312bd86597a47385ca14b1eb4e2eb335c7375e6696d73e2e59b65958b7a7659ae5f87aadad3ad66cb5ce878f0e06a0a3b0cb367aad1ec7788145643b5a0a5a13c6ebc5feb17a0c17032d0f944b6a6cab5e8eca2590e0729c3ca62a866b7841c4baae578137c007ea408afcac120782586230e72b0ca718a54b9d15f09e2c8bf65a9c193952608d52e209bf546ace9ca80d02c12e2b9f281f54ceaebe50e01e5780e867cc2b (by decide +kernel))
    (s 99 (s 116 (k 7 7 13 0x2738a4ce4e0bdfa345129c10f5ed6434afe3d53c7c026643589c4cae52b0326723954ee6086c1e04a502cb2630e95ca0fb54e7b903d6f72e2f46a91107a732b01b2d8a4cdaf1765cac978a46f65a365ac5f56b2d4676505c25ca2bcad2be5fee87f115f00d5f2430406a0b1c0c9981fe903f160649319260f4e694c304b2c021f168c1012a2703d28abcac2b (by decide +kernel))
    (s 119 (k 7 8 13 0xecc9f44660ff3d442d7897ca4983c42ab57e5a8b1d0d121a0340bd6528352e46895ee4c3b2d9595864ccb6a9e8916e07ad6e5a384f0074e892ac0b15bc1132ee5a0d1aad5ca59266354f6009a968a044ab8cbb144ad31b96c3a1b2da3e257bb3c64fc15ba8ec656039ce9f288807c448b207f9f46b5b6d6bd49cbca3cfcb00559679686c72cf8dcb4af13ead5f2d1d07b97a5023c666b57e7957881fa92bd87a92bf2bf5d180c2b (by decide +kernel))
    (s 98 (k 7 6 11 0x49f088cd10f5ed7eb6b2ac25581935488f3816299aea5c8ecb84c9dcb46a91007c1656031563e815cac2b (by decide +kernel))
    (k 7 9 16 0x7583b1c4a52cac16b352ca5703d1daab04f8e215e225c0eebc40e4a99a1c0cebd503e0ec09ba6442660e03a18ad00be0e25a17abc09bbaf64078ab5aad9130ab61c654bb525e57897a5ba4eb159499ca81406180c940f600912c2bd512bbc96130116180ceb05320342e8683557bd97f2cbc319f9e07f983955964c42d32fc43c56cf0592b564a290242c47438492d9eaef090272a07c011a1596aa0795f020fac81eaa0795703c7a3b50291a87c0c99c24abe87458eac418b03626cb5dd13bd9d4178a2b604d304fd7c3a180f1edb84a134feb1018b4159e2c0d89e4dc2164eb2ae56492903caa078f4695c8fb3a3130c3c0bbc0c4bdaf56f012b02aa782458a2c7059244a668b751636ad96046459d9e950b11d0d959607a769aa507849260707b5629162108e860912d2bc5c3ec41c0f61334bba9d0a860e377ca9342fc9a085e07a384e207c0c4b0ac87399503d670b4ad1892673698b09505d2f0e866ae926e57997a1a0cb265d183ccb80f36a65b988a1a3cd0b944b4cdd7ccb939532663a182679245e04a1a84f76c11934ad878bc913f6b2c8ad8e8689b117f4d83f4603c60f56257034da5497d9e6a94c37512fc6e5d2ba90f5714af168f8a56acc4639d3f029a744b232264ac5f1787e15980c1eaf3c101e724a84c2b03da6d872e4a05d0d5285e53e7ee6c9562aa169fe35e60ca60be5eafce05a5655d661264ea110780df6c1fc1084ac50c56ea57864eae151bd934da1c17e12b72f2b (by decide +kernel)))))
    (s 93 (k 7 9 16 0x1160f240c57bbc86bb40fe55add21de7380eb81f299d0bc072f462b97acd56627c4f872f8b451283aaf2c1e0370bcbdcb92c162bee60f24b8ed416299d324dd744c86ff7e0c3d72b227b9aa1d1cecb0312c86cb5dc8f816f5db94436cfb6fe501ea44371ce5aaea72ddec60cc6d83ae540a2f0e10d26903e70304bd156c1cb98e4830caaeedadd381c16e5e8e15daac40231503d488ee32cb5f89b1b97c5ed689cbdcf9cce629891d6ca7dd769d7335a8ea472b2b95b04da1c9cc170372f46636964f74c664fdac8f6bb7bbc9117726ad5519e8c970f02e6f29b08cf2b1da800f12f8b018cd04ee72f1db14dc65972fd37424d58281fb590cd6bbb94ad8a60e720a0598239ab88a7758cd8bfa6c5307eb2cf3e4a4fe36ad15c01fe36bd1a2acde512c8b80d15c7292cb1dab72f8b4ac95a9ab829d7ba79a44c86d93af7407b2f17295ab6ee96ae13e58e2bc1f2fa415d4e99137573dd643618292c0fd554c29e85d29c73905c7972e70321a29d3501804980e3219f321a0176b5e3b50b90dc7c5e8e15a9d5d559ad08c06a5441e0a56e3cac2b (by decide +kernel))
    (s 91 (s 116 (k 7 8 16 0x530774a1f8a032bc97cf004bc349a034ab81a65f2559172193302e12e9e53264a032bc0b253a32d6a237253a664f96eb8af060b0292292ad94aff2d411314ff00845caf52f09c199324c0458ae101b0302ce9caa1cb6e0428ad54af438ed3240c0bbaca692d3ac0f2bc074384f92822e2952e408b9d51df245d2b3a78a45e4880a48b95775ba48b9d32d221560361c2f2ade8a4a7595605b2d1c8baa817221578c1e61c6a59aaa911c68bca435ac76956c399b2de09cac4ccc94db9524d62fcb162664b86d666d4c1fac1e040381e8f95426d6a8ae86bd16fa1b07e93071b166aadcd7490985af715a958a7c88bb2d2200d14eb460595795c251bc204e8e2920f9e532f8300558166a4473a045bbc0156c305359aed5b168f8b (by decide +kernel))
    (s 119 (k 7 8 12 0xd935b97e1eb368655b654b4e24cbca07e16f4e39fa9b0b3e7f2e0e5374200655c25956b62f146ec5335ab1490d46fa20bf2f163e515f73d5231603966895efcc87d341c605bd3b2e17133492c084d36ac16c23735a382e9ec7e59164b6ca090d8f2da6b4da1d8748935783256a0195684cd54fa3f29099b4302c15030c4bd5aff488c8680d168ee3cad462b0a45e7b1280daf921db56216bc794b2c5f97ead7e0cab1dac7b1c76ad2295605b8d2b (by decide +kernel))
    (k 7 9 16 0x454bd5827d480f160e3c5c6e9e2a5f072b121734f15e6e0c48b284d4ac70325a2bb4e2a4b14cd7ba13e0f55820404b1eeb07aad6b0504b1f55dcc13e5c8934dabf524a240b24a5703a1ea48807c5c7d99afe401af654aa1c0eeb0575226b41b56a66d535649024aa19ad7711078158e0783a1a07a541e8ed95ee0902ec675e8c5689c76ab007cae32cc976aea04d6adbbae1d1489b566ac196c899f280c1ba8968595755a592c1c4f049def1bac94eb9cb168f1cacaa7b8d2baa149295684e56ade0a9424d5f2f291ef9686a938f39d0f1faeca3b60b926acb1c0f0649a01b4e945c886402f183896a37489164af6af5227ba40f126beff659f1c0c4216d4f95e884a4d26ef687e2edeb5d4d9ef8b1325b87daec7032cf2d865a1e0d0a0f880d63c0b1251b5355a842dad43a51c96cac04b96e894ebe542ecb053a5269264c940b2503ecba1bd34215679321e6e94fa1e2d1c068248bc1c57ca65d325dfc40c4baad060935a80aae814ebdd5137ca678644c56051715860644c998169b76bc940252bc941135553e0452ad172201674c12cde2fe4817e48575d0cb6a8f222e2aca959d375f3d9975b0cb6b1132099a6d582bcd81b5e2cc126dfcbd1a4df3c0f2be1aec5df102e062590f12017be1ecb432bf105c016578a6e8369d685896740164396773712e702de9d969923fae2e303f47c97aeac9572787cab97a19664b92913200595684c158f2dad43a92c166bb110d46cb4785a057c168a45c76e8c48af6ada6c1ed360bc623956bc568110e5686e34af2b (by decide +kernel))))
    (k 7 7 11 0x1529b40694d35a6d5eceff64596ad93d780128af6b5ca730f3503e1dae878a567595eeaa46a2bd734771ddeca57b8a3f56244369ad457a1714b814b832747419e54bba5ab2bee6aa686e352eab (by decide +kernel))))))
    (s 91 (k 7 9 18 0x18a992cc0d26b5ecb5982ce56ad065ab95b1e0f46c582545b48b861c07295dbcaeaa4c86e34f827c1ad6ca5dc8ea5f022b50a694d2e64311a540deb9510cdf0e438e0942eab5a669e06915a5dc4b81fa48bad038378941fc794bb62fc3aeda1b005039ad9797fdf8b03571959f3e1a4d83f87d51e112e2f84c817068932ed5d050f93404b02fd28ad5d49e7b550fd59686e3e56ae804b61c0d8bb9ae78a0584b80260b15d0e12a492ed7b2dc4d9b8c6b15ae7407372f2af87996ae43f247cd70cd5ded4fa8ae8e0bc9a1e24209c2c5635e2f2d0c4b81d57a4f16069f3e2c722c076a44f59acaa5eea05e0d1401add783c09ba817431dae705a2d86c582d5ebb58f84b8aac098151f940381ad173b0f49c260f10e30ef95a3100c96ad7d264a07708dc58037527c01a931adb681c4b649087103b856e892c80d6b4167b15b437101ad7dcd460a89ee2d65495e325c0f595674b48680d6b65ec972ad09c2557559d2113325e4d2f91a2ae86033e605b2bb26bba90d30034054d103b291771a02aa1b0c2691e4b4e975d5864ca9f6adf2aacd4ef4230dab464cb3fa99aa5c4a8e894e6a3019ad15b1ab702a3a538f2be1c282ad60e361c78334ad249e6b5f39420d6b42a7a995b3d17b95bcb345f96b422cd3b95a5a7c301b65a8b6baaf32229ee355a2c93f94ab7c2407ad7795eeb5458b349ad7885bfd40f605b54b71b2d57253a64b05f2a5745e0c9254a2fda2407ad62dc151879f2d7b92d1675fe4f9c301b16898ee94ca7cc9488978763f620da44c065354f59b6dc0bb56e6c7e6c21af394b56648644dc6f5e8f8b (by decide +kernel))
    (s 127 (k 7 9 15 0xb6706ce552b678192e1c4fc3852a309a33caf0d4f176304ce0d8f06e5ad3ccc1f07b3f0df2f8c3e64a45c2c7eb34498b5efcb942577b1e44f7321cbacf9c7247f93112d7ae0fb198dd6eaa47bb3b07ce8be2c9732c5779d06d5ee44e2c94f8e5bd7997a83d3867d9d720799664ea0b24e64ea0bead95399f3a2e29c278ef4aa295bf8ba565a9c9afd78bac951cb22e06954052f0ba513ade09ea4e3b3553204c8f8b0bf1e337b2de2e978b0fa0b596d9055daa2d3722c2e9698454372cc61378966cd71117c018203d945903786b59e797c607956737c40e472a6dd6a45126606e5d8f73b992fb966783c9aa4c6517b9e2d17ab7387267af57d4d14999ce9845b2f9d97ce2cec68125324c1ca7c7294e607956cb07d9e07238c9805a9cdeb95c2619501cb3e6b4c06aa19bac8064f9891658f2201dc5e5cb0cfd19c32bcbbdcea5ee40f1daa465b9f73ddccf72c866b55c0fe9a40d6eb22e5356b32cf9c537af7374a9322182728f9aed63eab85e563cd5a872437afc70af79f3e2ed6e995d6996a9327e619bad4b4c871735482493362375583cf681e641cf894990e068717b88aae0f57cbd4e90e705ca40a5355f5cf151302ead4b3503d57071340839996db7d487fc4b2d5203619f38a745b64fbd1fc4b348be009c3cc729f39181d769666bf2b13dac6ad4334cc88cf8c1fc087cb0328f9f96fb488cf034f980dcbe9b27dcf9c86a5d6fa5d489d1b8910e067944867c72d168b783f888e7cdc91488c91d1bc66cb125afc745bd6b4d2b (by decide +kernel))
    (k 7 7 12 0x164e8af5c966c745d6dda14c5f258df6a34258b75e734e93c526f5482b1c56691292e8ba5b39a4f9dcd82e1275dac32277982e37c892ca7b57f1ce0a045d9f125a035e938ad69b963b40ee1cb8f24cb7a611d52647cc4a16a90b05238d02f16f5c532c9669999d6690cd2254dd878c66c9f2aab04a8546fca01b9716b4db36a7ceaa8f2c91ed7c76a347cea969c0d2b (by decide +kernel))))))))
    (s 103 (s 115 (s 119 (k 7 9 15 0x3af81af0e2d35fad4b62c1586830eb6c8b28b6da67b1e34a5aa7e1a166ac7a1ff7c3c743d466be73551b1f4593302fd6d3e722ed247f9c6984ddcbde47f8dd5d7c634e2b3cbd11fc0d2b20c53f0c0bc182d3c91e66bb0898be0a385108b438edd8f52d0b4c9129e34c1691e293cb1e759e58fe06351d2d1576ec5a1679e04069d96c98bc89926dd26ad3e1e654e444399aec64916a7444bd9c06034f6f564b40685b164cf954f225a19f4b7867921e0e46aa80c32c8e1ea4d84527538ed3a4a4088b7ac860a3610679029054d468f702f4a8352d8ba5a879250f41fe5421d0f6e78af4b4acd8c0b8f3c9b048bcc7e3f4800da04e2a6ba1b27c102ef4b50f314345a3dfb82d46e0b5f9cb3441bda68b2a7b925aa3018ad015a06304bbd164b4583b58ba8f06f59160b5cb9062e47ad226997454b200b5db9b339ad4212dc1695322d68a315a3d15a603853da6cd4e6a6ba59aa96b4d0b918ab2a9c47999eee453a175370b884bcc68aa713e6515ef5198c8bc5ddba46352f86ebb950e37a35bbcf367a8dce792ee0cceb05060ad07acc6195061d4cf0b5c8a3d2d1d3d4b74f57e4cb21a1608b003d291e4c886fdc14180a0c2e6083099a8e72a9004ccc745b17c906e0a634b80cceb4524973056e7a7da50685e2992a2d742d5367d071b8d505ddeb11927050c477f6fb15700c5a5deea23c56ba17dcc1c7494b2e759166631a6c3 (by decide +kernel))
    (s 95 (k 7 9 15 0x31472c7cd6b9d6e14162111d8f0c8777ad526400c7b250a1a2f29d222d8b2193302eb22aea94f3bd6b5c2917831551af5adf5923916793c99735f90cad6cb95e0b1506e944190d8b61a28b8ce88f3ca51c03152c782b1e45ba43bef311b27bb32e6395cae779c175cef722d8b266a346c239ce4f549863d86744dc06b93629c577905d73bdc98ccc03165b492ecd924ceab42cf2a342b9128c559885a7da5429093aaf07233c92a823e06c952539aa9e6301a02c6c59a99cdbad0ad881d5649b2e8b974077b257ae3dc56c08c56c20e06e953ec22a4d1b003d5b44ebd29f7a8d8b4513b80522d4aef51ba57de36fdec5a8ed2a7006355a3dc4124c7630a66a6dcb6e96e0b6e9f5b54b12755c8e954f0522e0eb9d9b27665d6a7925465354f31b168c5f5b54f918291755996aa1dc18e017ebb4e96a7050ae0c31829a98d4b952202dd602c735c53 (by decide +kernel))
    (k 7 9 14 0x1912ef7ca48fa18d1e54e25c558b1a48e92a7707906679327ad86c95ca97b5d8f2db0de2f2487363d72edf829f55925db8771daa7d5fc3b2e470891d7c6c35ca9f87c9c570f93a9fc3abc9357c9c49baf1fc78324c9df691076c8e294fe1d5f4a24c93c3c635b250528d0f3ccb0dabda9ed5ebacf9c48358a8a7a8f58a8d68cc89b0de0a7b5e9b44d8bbadb3c25b9b14f6a4b64655a2d438731f1b16eb7368a47bea36cf0ea74cd180c1c781cc6bead1580d1964342c954e345569b0c5924190d8e29da62b8a8377ac9344a5166a22bd2a9c19d2a9c9215e8453b1dd66559a53aa3aac53b180c32a7e1ec297868bc1462901a262fa0c1eb5a6630534bd4570db34762eb35514db7048cd2f515c32262364fc0164ec106c9d823e03943a26c5dd60a37a9f00cb11b23862c580d92a132bdc57879d8743b5a3853d7845ec106c8f0b31ad342e6b (by decide +kernel))))
    (s 116 (s 117 (s 101 (k 7 8 14 0x1151606aa836be57d3d483a1b0d6be0e1ce548bc1cebf54ac1ccb11b0d2be041ef9460d024b9dd4256b06d5a2b5fca83e5ebcab09bc983ce9c0e861983c1e092ef74d587344d00c817e9ba5cf566503118576b070e32dac0c46f5824ef4cfab5615ca81e2a47952d40c46a953eafcc9deb42b77916aa55c0c39d16c34af329a85a6dcf3f455e5c2f9a18d4968afdc788b433ae0763 (by decide +kernel))
    (s 96 (k 7 8 16 0x1da6945a201ca88c76b30d68b9e66ccf3c3e8abcbd5bbf56ef6666b9cc7383cc448e4b79b24fb4c917c332aed1d06992ac18e4a82b3aed3c75581cd69364f45667260f554ae8b5ef889c7680cd4ea8b3672405f260f1cc1e05a5196f93a9af559bddf99f2c1ce42bcfa2d16e00a3ae07a3c482dd3a2f1d06bdcb9866780b4c9178e832e66cd9419a5c32792eab478ee443d1cd6892b14dded369686033202f2b8514db81fa711a294d10759568a6dfcb131dd4820eb818d3e4c1e9467cd234745cbc1687101984c603e19ac1e9467cd68f8b (by decide +kernel))
    (s 95 (k 7 8 14 0x9688d7e6093afd982ceb878b5bfd14237f4bf3018ada95426abc5be7f168d19c5229261874f2dab0acd74ec955d3de54ec382c0be4bf152f46dea9fe5d9645074fd6dbaa7c8d9aab05e01705c0c4789074f0581feb99d3e4daaea99add3aa6ab3a6a58aaf0bba2d352273dd169733673923cab86d10068fcb3cc911bbcd23f41b3c4a8ceb8187339ba7ccd900dae62966304f6438f4235148f81e89e66ce1307ccd9f53578d592d5a0af479589c49962b54baafcb9523caa0f94d360bcfe2d19d763d52e79d06cce685637e572ef90ac89ad6c34af33a4c92ad52a08bba8167952d8699e223d4a6bb55bc76f9e45ae4d6f96534eb6055c0d9769e7ae757066cef69de7582f2f88ebcceaad773546c3d1833 (by decide +kernel))
    (k 7 9 17 0x29e8f30e8a678d116ab01a53a4f93996562ac7c3a24c6b5b566934f976b3b7c80b51a29969d59be7cbd929c4bb2482cac1ad623453a349d416534ce7b4c31f07193adab7cb299fa149f0d6260c4655ba4e88b924ce7491a29d68e96ab445375e0b514c97233acad568f045e4c645d121992d6be2c065b641a59bc8119cd93f47029f8e709a9e8695006cc659e29c049ec247759a533279e66dfca958783c60f29fed75cbf7a0f4d16c1e7b479d0c19d703c48b7dcb2a528f8bf56bdd82c4480f8f31b0d6be0790004f9e09166ccc101c5dd66b37ade0941c344f911227866899ac1d2e49a337f2ade55ccc13fcfd44f8a540e89a066609b7e3a1d52c96ae54468901ad7c5e0de6c1cd58f9981c975b7041e3911c1d5203d1b0d046bc937c8d7226559d615bada98dafa5e26399c068a003bc2d36ec12b8196d2e69d167b970d98a4cb4bbbeb0d156fb55e72b7680bc2c5200d6b1cd40bd1d0f3219c2f548bad30d2be4a2a5e5b644f3a52e66cf125dc09870311bd613742a543abf006e85185356b5a25841f7b7af32686acabe59ae52efe524ca6c135333e53c9b339ac391c0d96e9d16d47bf71b1da8b87bb8c53b5cb77e5c1ff31a657eaa91a873b4cf25524e6ad7b7c3c8d32268a1c46e74ea91c0ceb09b89b5b59a2268df5746b5b5653701d69cab31833 (by decide +kernel)))))
    (s 119 (k 7 9 16 0x6254f671531d28ae9f876903f4e34f07a4157a93e9093a71a6c9c3eae1f87891a7a45adab5525b7451b55266237cf5015bd51fb347318a4cbd1ec7891e97c7e961833b4a9e4e4aa7e1c2da58634c9749c162364f5993d6418c3e18a5131a75c19b0c69b5683c481f0a29951a6c3d165931948fd0f7d0d13a744d55674605ab34533cd690c7fb2443f8607e2d85a48c545786894bc280f1a7a35ac5347a54508c37275982a005a0c4649339e7c43a7c955639abe478bc740c32676b595a616674499d19fa933d1d2d2cd3227503e469f8555c32744ad6b4f078a47d65080f31c3d25aa921e47da99defb05350be1e90899e6a8d6f978524b58e7c0e6ab6561a0e86036575b27a930c72756921e8c558e393ad191e034c8161d3205876045a176aea07f27033322d1bd68a1dc0f61a4e8b (by decide +kernel))
    (s 121 (s 130 (k 7 8 12 0xdc85467540bc1c662fd502c6bd00e971bc10ac5700334503d320435eabd09c39a35e65ce5440df1796d25418164923e8dd319c1c5e0d802ed363473cf55e819178205a285ef40cd1973366935d6c3ad8da6bc1dba436605d6429d5d419e37c19ad62f60464b870e0f3d1f96934f3cb8329a8ddaa864b8707498d715da7bb8b096ebaa862aa92ac2b02f946acba145f8a208b01b6bff4f5576cab75a4dc8969c8c17db0594d36e55e7856cbe7e022067ca22c6b4d19d78a3b4eb4815aa6aba1f87d14e9189a650615f25eb11aa50f65e015bd50cb6d644e3bbb7fb2aac1651bc566f23e9a5789a0492e6cc905b6460df24445fa8eb42066c3 (by decide +kernel))
    (k 7 9 14 0x5615869c2bb5d3833b187eca531cc7a425cbe4e5b62f64c8d4b5503e32cde4297a3a553f4f759399f48c35adabc5c5749d02ba198f4d1ec76aaacac38ada869eaf2dcd34ce96c5643067c9367971d94d20cc868a2b4c18c382d927517d529e6b446e97c3c77285d54e983361b568385ae40aa1c7c428864af5a303fb359cadd343b7fd252fb3c98e9a1f732e30d66c9dd72f5ae43c3e94fd89600f859195e8d598ed5a11fd23b7ab22ecad361d8de4c161252f349a6cc0f61a35aed656839374f512c2ad382e80168311dae0caa08a87e9053a5e8615daa1e63c6c6f93bd0819ba8330eea0c3ad54291baa9d32268a24e92bccd8cc9baa649bbab0a18d2168a0cfab65b230e8a0cd542bd192c3782f179251066830a5a6a4e3297d83ce806787252e2cd36784c0c6690a3483334de7cf6f957ed699d6f9ebc2fb1a4e0b49b2052d490637cf5fa006b539183f4e84506763b2b4cebc4cba2f5fe78576349b574b72f61a96185d0b543cd6f5e15eac17ab85d002d66e9ef9c23ac66aaae8d798165414ff7c4b13c5fad869588cab (by decide +kernel)))
    (s 123 (k 7 9 13 0xb4d0e69e8bf5ccda74b419e40f659e173467903f4b5c9dfd980cb4ad3c2cab4545066215b8e56be51cd8d969bad341a8e470abdcd8d4216683310658d06548ad79288d6fb48e60b182114cd66b576341a8f866b64b4ecdd970f0992d1e24ab2ba2d1713459162b74e9b191734e029a15b270f63667c304c22a4ee992b9c2f06c96543c976304c605a72301ae40f34f3733a968a07a24ac180b5152f03d152a508f39e97ea05f33a4b79aa2d1645c24400e18170ab79a88e1e57e594da503f0bad04653705084e1e46ebc746efccac0785a16896bcaf4480df32a8dda8ab1ce100e870993b5eca6dd9552a5c8c061cf1e3a26801623351488d0bc558f9101c1cf950d077fd01bd79911ecab0ad970f94178865549d14fc1873a2e5681ad85a5c367a405b240e45d92832ae19a6821f11a2ae4bb1e93 (by decide +kernel))
    (s 127 (k 7 9 14 0x3d6d2b4c3cf20dec5a5699d6559a5686deb69a4d30cdf80cec2d0eb81fa89d14ea08425eabe78337da8cb1c0cb6f1709b258e60e0c21be648eba2e968e6a9ba88d5ba2511125ad7992db25da70f95c41d70391a8cf3e78835ac1ab654cfa856cccab65c3ed80bf0e4a632dad4c3b57ab6046b5a8f865359beadaad3c18edb50bd476a17ea94f42bcb92caba2d14e872756369b875a7c37cbcd49e75459168a3c450e7879d0a8d496e993dd4ebb1aac1e0f39a2702d57ce95ad391c2468efe45dd381ab74c270615be6c7c301f246b0226468a977ca4d5e6c306b5e25342a8e3577bb1946b4d87434b170a35a6b40bc1e16b352b566ca5ddf2d55de9549d0e144b2387d01fde672bb1835ac47aacdd66dd7eb87c8c06caadc56a9f0a45af329baaa5f54862389a200077f0f90aeeb69ad5e43aa971043c19b3b4da5a9836511b0e0699c3b2905ee8b0d6b7caf76045a2a5e3bdb2333cac68b3dda6f962b54f805cc399b3a2deb (by decide +kernel))
    (k 7 9 16 0x199c565eaf72e6fb59b991b3928af15a9b5fcf85b8b49be5cf2a1e2973c82b5e63b615acb6a02e7950ca6e2e2dbec89e902b367d9a3dde0094946bd27258176934d9cd2f445e2a7982f79733664a034925c8fd3a5c2f42f4aa6aba16a95480c2bf49777ac46cbd5ee75c998af423a1d64d46f11e054a1695babdf810819b0eb2696045c06734ce0c63ad76963957695ee5de4a2f1cc8e0735a2e9132d4c392bd6936ad97a8da93331b4a63a18d1131dac75ac069964b0dd50f25d26059575903eb2c3bbdf2eb6ffee30d0b34b0d2645d95835339ac791c0fc7ab6032f5bad34f77a06cc152f22e6dd6f591701a4dc392e936bfd2ebd59908ff2035af336dfacf518aedd1cd68e677266435b240d8a678d9cd9816831da0a1fa4eaf559982b6852164ba4c0655e56893a03d4ad2b5cef81e2d996ec392800ca884bc1839b1c0ed68b02ed36982d0eca23065bb324f95ca083ae072351be446646f4192b122f0cd9c286b81da6090eea2345d51181f2206a3e1daadf99e1da4f3200b520cad16f52655a678eeb273666b40ff2e13273ae076a97f0b5c24aa0058a4d9881fe59d40c460923d669b7ecc5e9783186b5d1685e2f9600cc94d25c36ecbe5a93819ad4aa16b412856ecd455a6b5e16059a680656b41c365a52ee6cfca06237ce1f29d58745bd643 (by decide +kernel)))))))
    (s 101 (s 117 (s 100 (k 7 8 14 0x49274322e68f4c9551e202bead8b84b1301a6cb5c8085614c1a3c16f5e6462c683b48829b53050586f801409b735ca2b73d2d736172f5a6438e31e7e9eaf4dd3d6c9608a24e8b74d8c472305862a429ea8846ca452297eb2db77b9df68938ae335797384d9977ba7a84725c0d94cb925cfd5b16ca249265ea52e94ab040feab9a24e0755aa526dd1d754a96e345a202b51b07627aec0d341b250086382debe1326c5f16835ce2a35aa835c68cc89d2b065b6a5ce899a6bb9724844ce9f66abe697124e4ec196dd1968100b62cc992b9e4e0ac3baf2b (by decide +kernel))
    (s 118 (k 7 8 10 0x1b44ff98a63e8b05ac70532f47b160b5c0536a7ab40c1ed32e44e3abf1f9b0c11830c71aa488c6c30410a7aa1b2d31a3cbaed446e381a0e1456bd52231af94ebdd09deb7489ec68b978a82948863830375b14d555a0dc70fdee973b2dfa11c0d33052c80c5ba406cb3053044c2982a8aae8b91ea9e506995bd8b05820a0522747a2cae341d560b755a6bd6d368b11d6da2bbfbb786f9a2d82dc60c1f2ae3b1c0ccb (by decide +kernel))
    (s 119 (k 7 7 11 0x97f2c785eb7b578d9df32505a2d00e180bde9ab418e6b20588c3337faa0610b1605e67eff4b5eeb5eb51b1e4b74d172dac7d57564464a5b8c36c1e65f5438e0133d8aa986d82c0b055bd84d55324c20ebcc98b52e8b (by decide +kernel))
    (s 96 (k 7 7 13 0x55a99aed058121eb2346de328792e3275a6504138ccb86fbddf194399304c1eab078ac128332d8b0ca9f89de4b62f23cc9c7039ac131273ccd614d153cd26de49d221c70343ba5ce2b45c8c06812902c0ccb9aaae17386d0af45e5609048251991365ad443e51d38ca1cc98d3 (by decide +kernel))
    (s 95 (k 7 8 13 0x306912a81275c13059d7d953d8f6081c69d0cb65cac2b9503dd3d5e93bd848eb2fc36ed34eb32d566b81b2488e9ab7585311a67332a75c8f327465f6da4c56a9dbf4f6ae9304758642b62c1335b2a2dd5ead4b0ccd40eab5593b2e973414c39daf3753f551baab022c2998c339788dca82ccbc8d45b05816b90a908a0cc98f9a91a134c8e985556a582f5d964b96df4b731e5d62107c91e1d7523da042332f1686689cd70309b07b28173127d29a0e6b342b0a6e3 (by decide +kernel))
    (k 7 9 17 0x8954ed689a0758670fb4a4caf0ca03c9915705a0d61a1446645e12a7f5664d5ee48f0ae23f593c1c386397081dcc9c209a2683489aa8afefb7d21e87c9820e674c73071cc1f3307aac399832c1860846e0dab0c8d2a839f5635864ce199bc46e5e5584dabd0705866566fa1ba426c161ce076b0dd0e642372b45cbe86092ef741cd5264636ad0686d21fcad86e0e83e49d7ac970732c32ab030a4d6230ad6682519c33474c721360b838730c98ea6d101244cebdac1fc982eb4c96da6e824b83996237ad950f099056b913bd74cc662f927e9f4a93731e5d7888d06392a9ef95e1bcadf0e9b288d48cb81ae4294f6a42556c0e47e924d1703eeb0713f55856df7d5aa5e8050dc7864d062a07ade0a916762b2a81996c59e4c8f264a5ca91ee993917d7134ebcac9eeb2da4596d32e2b2a81cd6799be0f6502e624e395e1134b9a0e61342b0a6b9442b53d33d799088ab192f19bad1688e0683f49970254a1ddb81296b90a7234496d82ccba95ed82818119679325c91e5b4cb818526baad9596132594d9649c161932e0515b2a0e12c18a6a135cfef4cfd31f65d505795a64aaaf53da8f960c42354b31a3c92f19bad522381a0fd309d7ca7e965bafa8468a052e468b5796a74f2b1a6e3 (by decide +kernel)))))))
    (s 119 (k 7 9 15 0xe4b94792d6be88018d12858644fca27041ead298561b44f4588d151164c36f5e6534c36e170579dd6e304143d5e15f24443e746e0039d173969b55a1f0d5e159ab24b9f931fe28b4a64cc0b54d514f2582c1685e203307d8c49c2a532da34d3c16a514f2e64a61eb0b35f5406305af58938ac1abc2f7ad51159aaf06555c399e6b243f094e8b02f07a943f1eb2a4438610063f182d173ae0a4588d01cd62352ba9fe3f2cc2629fe1b9d6492874a58c79c2b108cd54f8500b5cd604eb247d4c9e8a973592b5ef5e387957b9316b62c26af72629e4a24eab8ac15287902ed95241b73d4811008c0ba1e28562f5e299f148f6a5067226034512e27e50020c7aaf46a25cc7434192448bc15c2377322498c89fa44ba0d153cb9f29ad40c7896d86b5f0b1777b35a634c113f489741a33b2e16ee7912e239aa1b8ee699d4f0cb4db2c0230548bbd918e72e312745b4d54a960b54fd2d530c41f242febe7225dc665ea432156586da2c4694d86ca876bc005e6a1407d166a6a235ab0adea86737321992cc9f288d01e1603596a100e866335c3f94050ec62a00c12a2bcf0b1cdadd3b5e3af3a18ed4499605b8ed4cf0c905acd68063cc80bccb1c863e392c06f73e87beaa100aaf8689a0e7421a694f2b (by decide +kernel))
    (s 121 (s 122 (k 7 7 11 0x964ff991c3f4eaf56b5b5f2a4ad5a0c971715cbd86c89d59562b7aa08cb816a585af03264a05e16034eba12c50f5307fa6c70c2829b8d32aa0a148cc89f670a4fc993d131bc295688aa44dc674ff31584050a4672a1429719d332629f4b0dce14f575a53 (by decide +kernel))
    (k 7 9 15 0x6a829300b9cd505ef583848282d73fad1509a0d7382884a765b0e36925ce94a2e74c468f014c664c52e7b54a655d58d6ab412f5c9805ea4afd4c08ac0b0689d016ebeaa1824e853d1e45f7c04d13eac12543dcc1931ada99288fc9dfaa24c1abc2fb00593311ac93a1245609aa02f06990273bd7a6ce3cc418a1d66b3f586d0dbb4d99d782dbe28c44e2bf5ba9eacab61a65a89960cb5a944ce982c379cf0421e6234c664ed794a8ebfdb8b07fa6cb24dc77b62fabfce24fab1ad064a7b45874e3056264b4ef3301496d8c89aa6cfa0e79a60badbefd5cf6cd36638c969d2c715b56aa85caaae3b08464d55ce0b842fab2ac1c3b52a44e9442ec20d54fd05809d7ea6add285d97088a1b8eab8db2c8dad515d52add211a8331a95f4f4144ce9ce4ced7a305a52328014c784c46cb76a49b00ab46709d33268a80aa035e091208d1d2050906e3e4a2b737dba4234a7d58d69945c6cfc08cc89ce5e6f51ab64a0a2709133a7a9b199fc2f8aecd3254cc9821ce4d938eeb7ae472a4b03e49a5a9b8d16b20588d7a91e2bd30c469dff562faabe64ae3cb46644c1269d3d29caa571220d932b0741d1386ab172b22322674e563365d9823f55cdce966f75215586cc688deea4be694c6f04a64af80a4c42172a234460a530ae975217b0e86ad9fe732df7ba92f9e2a5d99a6d42c6b71f5643 (by decide +kernel)))
    (s 123 (s 100 (k 7 8 13 0x1b657a80f2660a3c11434ce2b704633e8d9b3017140be18d659dd59e7c932fe0db8af97653bdc96a98bda9c6034db8931accbc50a23cf24cc0fc5a1c28dce845e111d582890cb1ac86496bdceb942e16a1dc8e7b2e3222c124db9a8843c9745a261126859330502f0b41b125b841d0e540bb77c5058663970246e683548011ae649c090cb1ae462b64f9932fb219027600b0da6a346b43f195497d93526e6b4365a65858d68926e858e49bc270b0af56af1c66a079a81fe384cbb1f0f2b (by decide +kernel))
    (s 118 (k 7 7 10 0x40fc03407a2c48bcf8c1cd340c78e2bc5a1e702d07aa622f02c3a6608034d98d66582824cc0fcc89e8f05aa91185663070d0e136e3590cd2848a8d0db23580f11ac46889b8cd2e75666b4192233542e66b52a447880cc67b6080a81ed1adc68307726341ba79066e27c1d1723 (by decide +kernel))
    (k 7 9 15 0xdf3cd1a8e4b945a96190ab1aa27859670a653cdc8e305adc41a2304d60839d841ae5180b7ab2193302f543955d4f4429f2d660a51ce6a7e9649805cf0a2bcce64472a033215a0d82118a873a2e540f6302f0689059513d160b6302d72edc88ac73b2b9cc516a582e2956399522ee3a2c298ad4067423ca9e87b0c7b54f43cb314a2a7a0e799edc3ff53a94f726e3b2c96b5ec992c201ba51d2f080e859a9730ac6ca8a052cdbb2bad0a7a5924090f25d164cd1265d4a1214d1207b1924dbe0d41b34d99a5d178391a2a78e5c4560a6a2302c93c9c242c72872ab1c2ddc438e46081740a50f0c140a064305405479fc80d4b0581cd7430c94fe4f2e6142df21ee87f48e40735d0cc68f03255c083d3325d1bc255236ae32679b7451cb731e48c061cc969972a9e831c817905598e16be50e1360745c8874fa9964f839975369bc9e8374ba5c2c06230757cb45a146dfab85a59d9e2b385a84ef7fa9b1d94d42bbfead86cd4db82a4e1e1239e75dbce7e901bc35b675dda26f3ab9481484385753f4804385673966a9def2dc052a1313f9b8b2cdc96585f65b966722938afd3d4a5c930df84148dab71cac025a44c150e74e66c90088732603601d7650581f135232e132740dde9446654b3580ec635a3146dd891267d4b8e472b84e74499dc1b332cd5f345d094a11c729ba039958c0b01b47eacd39c168b5e60aacf172f2933b883e819302419a9915725a38a305a3624f6ad065589d119ee8e164cf1c2b180e16be81d7caee9cee2b4e9cf75e6cb6371f0f2b (by decide +kernel))))
    (s 129 (k 7 9 17 0x62d1eef484cdff584df18b7e94ba2d5295d32e36e0807af0689991a98344ebe52208b218283d582da266441f2d24e1394d5ed6f05a830513d88199609e4864b47d268f4a6a94aedcd520b40623d2fd6a87a2a5b8228b4193302f943bcafa4560b96745aaa119e1902c2855c6414cbc555a2de847035cb895a3ec1d61976e7485a5379ae5d954907e953c93b34ea2ffac49c2853962aa9e83a2d334789c92e30575b4475d8e066354f09d60a9dd69d76385ce858abd6ab45a53b2f14d4eac60340157394519bad40a3864f3a01d16092d00858207b1ce51b9deaaa30145a5326723f5a4a968c9f2c5180d7a6873c90c92b535aaddfda9074392487ea55f7cd71582090c9345cd4468302d720aa79ade622f83bcfaa4b41954a89c162f9241c0d940b82834a723a1ea9a85517d79845a05cc69d364a9734e38505a28ac26f0cf3070caaf538cc7288e8b0acb98652b977649770be8bebc330900ada6fe40baba2c479b442054f370a2a4c849d166304eacbc3016a30c8c4e2f410cd70c16867eb8a0ccd59ee13144d4c147ab21856e3b2c16a0d1208e1a23182dd3d05281c4694c99a65141d9709bc3fcc7705b2e005743619a853e4ea08cba2d5526605d16d97a0aa182d32fd4640b4086b64fe10993a39cd2bc2993344ca64fe1430a4d6033186652e993e79e11d00ec61357be1e6b4335a0486c32f0e9993b5b0813b005cac2786ab4785614dc6290a0285510e994d0a95ba60b6c89be174cc923302fc19305e00a74c140982d8ccb0c94602e0a74e5681fe099c3c3c58c0694f2b (by decide +kernel))
    (s 131 (k 7 9 13 0x124929981c8f802c5f2783d64568d7c3a2e74cd69d28f25c155c51c16470322c53871a09b07adf4354d043b1e4b825305a4a94db9a7d2f5e8302f56d855a3cd3205210703f1ea8dee7b553d29579914b9cc6a531af338b232ad19913152a7a1db27060ee2898d6c0e9c6d648175fdc3b2873f123a1ba4670bfc30c8b0a68950a57ba6488640592d22faa74c29b8c7309ebc0ba50a745da92d3a556021139482d8ccb4a7958643267460b41d642facc56795668ac7cae196115ad6c9c4690b0a34bd619ea31a0c464b59a18d45f8a0bd7624703d5f4a0eb6a149d16a1c298765ca88a1ded8be57afcc996839cc036e158d6e3157ab2938e4cfaa2754826598cb9d66cb61fa54f4acdfc94065eb11fa4cac783a2c541050635aaeab1305128ce11074c6b8c888ca333a3d644f575589c5e8b47a8d928040d7d5aad03f150e1491ea89d8645a640b0f991ac1416e1c6846c332d29893 (by decide +kernel))
    (k 7 8 13 0xf491424070c0820d7899d0ffbd0839251a71c0e2b4cab7a38d39dcb9ae1ee14b4cc0e47ea5467c3cd4cf4361f2e2d1e66a9451c04caded78e55bad00e025247e31ccd0e5a93504c154e94d3d8689b026c0d29230a70b5839cc6cf760e7226996abc9564af5828de75c76dd58fb98f305c54a78ac4fd62f6ad520b55ab80b24d080655e64d487f2b64d6b421afebbcbd565cf65a0db075cb6dd6d582c97052e60b67e0b3d82d240fb1f732261922f9960836da0736ef567b059a15b63ee725ce4d64ba4d8e5a259a6d5fd6a31ca1d96ce4ab5d6506d5fa9922f01c265c2875e6ac38c161b8ab9c146b3a669266f35af927db15d8d29c8f2b (by decide +kernel))))))))
    (s 119 (s 117 (k 7 9 15 0x2525a67699bc8bc3de4cb2a68c64b458670ce833bd7aa746019a2ea7345980c61592dd067066b5b568924ced5924cef5ba78f470ca960378f873105d8d079915f4a9d79e1743723960a3860b15c2e801689a02a05e257be1f431205ab31503d06f5c3eabcc2dd3a287639daa4bdb24e3a34df46a3451ce128d6b4ac46496067ca454113448f715118e4c6b5aae22b540588f1adb85c7744d56630aed6c9f842a15ab55c0ff274047aa3ce3e8c3f12a4c304ca4b31bd68915b47119d064a7f9c93ce8c76301ae545829bccc569277494760e98670b53d2a153c2159ad9c81785ead8a1867292b11c2c7d266b53c56e8ceb49b37b9739b858a8b002aed7c96a1ae961b6a90643d6a197ccc33ddd8616a598dc6b90629ed2c785760f29799f79320bd8b3cb920f064d6b58288daa7040c53fa99ec0d56f40c58560592ab79382f57c22d7bb64ec344e969327f90bd1527e5085ea3ead526007ea80cb62fd556eb107d48a3629ad96d7f4094e45d240b4f70b594dbbcedc0b4f7123aad4b553ca8c558f329a52dd4182ac4a598c145419b2a508dd548cb3531da66b0ac36a9f63d1d164a8711bcaa962f4b40a592e564bc7cbe33a3c1b25eb0f7522f12c415ba4071d0f956311f2749fba9ea9f3c031e0e8c2bb145a53 (by decide +kernel))
    (s 100 (k 7 9 17 0x4a7791f6b7535c9315b56b4d5f3f548b79ad5eaad3e1bad5205f60ef6cf658067479415d8a2c1d53ada6aa937619415d162cd8b69a236ebc2d56211f6ad5daad3c1ba42ac137c04b4311d2de55a48c949bd062cebb552f0fdf1394c7857235f963a2c06c9be4118b91fc02dc00a44ccb03c32a5a248846ad00b3cd52d14b91b6756acd5e6d94181663479a54b410664a5b1799d270795a11df99e7ca9619bf3c6d9328bd926405c8cac2df27963c99e003f282b5ae96c9e161d2d23a26af0af2be1a164b47249968d138921baf1f458f2bb5f0eb200b528ca51b791a38ca542c8f8783e593baf1f452973cadd78f4ba3c1c2e1f6286236cda91ec5200b4cad0849d894b59a47a56194b4f8685924f6e25f990dd7c66ba7b1d16f582b5eb424e9c152fcadebc483128f215e26943985253d783cce9d03252f61d2bde959588cf6e085a8dc8bf2c4c83db822b6acf2a52dd66af340c5c2c72ef401bd85a675d67923cc2193868f8297922187ece1f383309916f923d1729ebbaf92c78c88a18a5564795ad342c699e41682d1661942d8bc56226607b291e1905b15813de43f183aca1eb970878d2cb6c81c46a164ccf2d4f58391e2f9c1619a2d54f8cb9a1c16ba48055646981345a8311ea70f23c288196c38cd131e7b408071910f5c6440d3d1893 (by decide +kernel))
    (s 118 (k 7 8 15 0x24b438e35cd1fca0adf632dab922dc65b626990c9d9977d10a6ce48832aaf0745a8e462b57f89502d1ea6a8ce17e3a2c68b1931435a64592c8c078c2d5e05a299f88110d12ae8761a2d06003c5c6459e5b2a996e444351fa89d36dd60a003708b45d572342d10bec02618f6abcdc64a84b5baddef652724902ef8b65b0cd4b697751e8e8b62d1b067d1e6ae08f906704ce87a22e6c3051066ab1c808d070a1dec51783d513c26305c10e32610e03c6c543a9b87a0adc4e8d1c068b8d12aecc9047f0098b1d17a37ae3369b0b5b5f69b55a7a96399def5a4169945869906ef4b4f1b56830da478a8574b87c4d0debc4957b188d1844e7931b1ecbd4b1ccfa3844f43718d3 (by decide +kernel))
    (s 99 (k 7 8 14 0xd5c38a70ea0c64aa745eb93d659383e1924ce34d145468635adab25ac8d019eabd61cead78e2951daf1deb74929731a66382d92a715e1a2f5e20c2ee671a6d5a0ed6b1def9ce0cbd4f6a85f0d6691d96b3b4eb2dcd8634e53944744c9e5509e994b9f9657c3bcc8e14abc3c90366f5e8d968e47a52afa395a1958d35668ba790a7d525c3e9d47c3bce9c69f25970f85a504da1a16b59cd0283d86b9702a1a0c478b8724d0d153b2d5ee74acf4647e276be961e7482478b4ba15be168e2f962ba7c2d79acdd2f145489a061f0d1d3f922e960e1c26d0c32234785ad603 (by decide +kernel))
    (s 95 (k 7 9 13 0x11aea05fc6eaa7bb35cbf3554bec7eaa4d9b4e0c0b4419c9b4e0df9b4d967692a6c35cb2c96f91075b283087736896044d057a3959532708167b668448b55a97e92ee87300ce46a34ca2e55562ac726ec9abf06393ad5f2d468c8b4da44a1172a4aab9180c46c56a8178791a07a5657695bd4a2b0ec923931b2658302c929792419b0c8bb499706ab830bbb802e162f05aad4b91a174aea6761bae56d901b8a012bcad6b8501bf7bacb34123b4b73932df4bdda6361a96c911958a47825c54f964cf296b6c9aa8d53bdd0953e5c1766000ad0605fa8774af3867282b75b1be60f4579eaad62cf94d69d65b4882b51dac5f6a159d00f46c58654f0524b9cb9b0dd40f52c1da967eabe679a024291f21199e5898782583cc982058654b2e7937d847c1e8c96c9e8c1e95a3654a91e258bcadeb (by decide +kernel))
    (s 90 (k 7 8 11 0x272a784d0ccd297a31509b04bdf0b4acad932b70f4a2e6568916ec7ee4698670f7cfaf566495a8ecbdc8d744853d7431192dd38ad412301ab0a83854b59abdf46c5da4920c2e62be565c3431a675d666fd3d663be561374f64e4c5285ed66979ce5c9e9f73197ac02f7caf0b9cf274b9be130cd428cb9b8a70bd1a966371be7ba48e45c265c324830324565c8c93692e6491db85832cb6192708c6cd28cc6a1c40d3a19ad03f0f61b43cad0b (by decide +kernel))
    (k 7 9 14 0x18a9ece2a291a0560c0c8a66bb1e0ed22ded361470aa7aac198c56cf6964d8f0fc3b49ad3ab18d359ba7a3b242acf5374f43c1acdc4e5173b4e0e818deb14a9ecec9d5e18d30629c3da6c28cb7b806998d6b6ad86f9ef92034e1d1c566b28c0562a1461eba553eb3edf6806977c398e1d0ec78ac7bd7457a01e88d761a8c54c42a16caa73ae460cd7235cef30b9c78e34c5c9990c6f5d64cbd1e94c6734c983b1f25822a9cebb53183382d12497761c71a30d3ac9244325d18c198a588069de34ec78e1f9369c1d031bd6d5a0f3339c0f372f0aec28f8edb43207aa54ec3e1a16ea5ccbe15d7862953e8f078a47e8a1bd69903c55eb2b23d640fd1d250828d6e87ad8634f1c4a10af0c54698572b4c61e5ccbd183d36e9c680585e0fd289a531e8e86f5de5c9c9cac2eb343b1ab344f959ea7448eeb7fa277ba9fb9e0c54bb8670ba08b43292b42c46b10670e07a2747c9c5c2f2b51856135cbf274f941585e2687635aeb36094c50c960f3cd0dc9c28d280ad541500af17ac0b4188d66f1d126ec58af1c89a24dc06a139ba249999f2bc0b5c2d62224c7b323c8bd2a26c7fb445b25831324ad2062e2bc5031e75b2bae0f3bf932c8f5caeeb6b0baad0b09b57ade2a888cbeabe1e2b1f419fc9463559164b545562ad62b548362c2b44d1dd512154311eed8cdd68cd3c670f4acad96d288e86637ada6e9e2370b15b054711d2b11d6eba4cb6eab223a3c96ea7598ec603 (by decide +kernel))))))))
    (s 122 (s 117 (k 7 9 14 0x212944bdd52bbd635dd5af0094e5014784b52572bc753a5253227ca9466615a240f8917bbc001fc74a763accad2e69f85a25ef70e9facd5efd2d465b6ef09ab7a8c3d06bcd53f0c26b05ac89b285199e0c2b14852dbd2c3c722605ddf4aadedb8a48ba26460580ccac74beb83d522e74f56fbeabd71d8113badd7ab1a623848a86d8bd00d37182d30174b0612e31a615d0dd293f5429fa469d8cebacce42b557a726295ee23672bccd5c9856c34e6db31e3d7859292dd64a03a1a2587e6c49639a4fdec3e1ba7a869a57aa57b8077214e3bac17ab39a2c0a0185331fa5cf2a94d4e9963c2b054a3a98c26c1f637f2c722695cadd763a530ac3297a52c6b5b254e4b592e249ad15f09f3d40062c2bd563eef0da037532ec605a6426aac8ff2c5a8f16aa789dab933182c972bd326a55b1615b27d200ab9a3562ec614e8b (by decide +kernel))
    (s 121 (k 7 9 14 0x65a895669792ad3564a833db6a15e125f89b19578bdf2aa06b9553856f96107dac150f1a5694f954f0a5c31ab5837add46f52e178a85e44ce9d66b305d65c5f395157185524d6e0deb227758a85feac734b8d2beadf359dae84c2d2681e45d1217a934c8f35e779c3a5e8b63857acd9ba81ee3d18ad27cf5095ce528590aa30ad06a52c6c96127c712eeacf9294c86f5ad31182f9b207048df69514694d26c9e54469922684cf85a655f646beb82acd1479d04a695c24406d53a530ae111893dbe4b4cab84ab7405dd1500f3a094ec66976e637299a59b96d1666966eece2b01a0507d04a20cb6a9c9695ec5e5856e33ac76eadd759d1e2569dabdf0928d24562d3727595bd022d71993dc8a4c9ea42bc4cad7260a64debc2c94c9752ba35a50c96e8449d2d3576a89566b423449d297c4e0cab4ac1a5a55aa48e85c4587185331f2478e12bf67ce95f09ea5ce2a9b703d694eeb06d4ea76b1149ba88cab05c7d5a0d40275560a475d50a6232ad575bdb0b84df922315be12b4a6b4d0b (by decide +kernel))
    (s 129 (k 7 9 16 0x1506ad8d5b0a4c15950775b332571aa5ee947897ada98ac36391ea8b750f443056cd8e720a944ac2b85b3c2fc4d8c59fa57ba00bdcfd90bc78e129a8c9494994199c3e2cf23019d699c3c282342bb10b61c28e13bfb2135c614836c6cce400c55296fc506f598f10c88ca688b0c6455b2eabac5755c344ed35599ad78a0eb69d492479c28ab01a6d8bd05ad1135c371bae905e07fe49ba578ccb8a44e9465ead29374af180d29a16d984ff72015b6496e80ad47d90bc5885c280d51a103890a18dd264d0a3429675cd10a2565fee402bde6834cf62b99cd62e802a36ff0805fbcd369cd82c7283ae6a344290b8264b0ddcbc112a0e3680d5bca92bf1e25aba4d92be6837449389a8deca16c77f5857abab45ce98e4c9d8f51bd905f2a95e3eadd61297f8db363d1ff3752525866e4e0895072b6128e965ba395ead2bf1b24b84cebec7e4bf852aecc37ebceb1778bd79d58ed19a4dfee85658e4ab95a9e8c2b966c92163124a956b89b7558c815c13f2d521798b14964e864d5729d3fc4973cff2c38db63cbe67e98cbf74ad28835529598dd4c58d19a220542a4f75aaf4fd5b1f89e608245bfbd864b27d562d84a057e5c6df3851d64cc071b506a558bbdd2a24f01b6747ccd95285cc94c7d746eb0c90ecb7ae8b (by decide +kernel))
    (s 133 (k 7 9 14 0x766af0be152ea7aa3af3417d0c57cf6a15f642f5bdab6cfaa902b2ac0257e952e57fabab53d0d9f3f12e6bcdd74b6ad1203b1e3671ef0b055c1be47d90bdeb1b1a8db36be782c79412b4a6895ee1423a5f995ae356334a5feb558572b87c5b4de0f4a74ba57921a56e9b3c32a41adc74b61443755fe49d752f6b839a6158670f0a252c6a30ca575a29c468574aadedbb26afb6e059958c064b1b56bbbcb08f6079f2712b496f8351b242f15abc0a10d2b44d37d2b3e25684391bd62304a829d42963b5a38516982b5f96cf43050a7ead7ced5a08d2b51a6daa502b54a5d99e254f5445c56a999dd6cb6e92f22f99abd99e0c06ab75a716072add02d39180c268f7502b21c9a2d3274a13479e160e9c15a60b314bc801d0c156ee029c6705deb45a6bc446696eb99a300695bd663c5b2a475f3ad32ac32ea60290152d311faea99d8133ea622d22fd5c3fef1e5a99cd6e9fe34acab7ca24dc47aa5785d56036480dce6bdc41a8579adc6e37efaa5efc944e92b3024cd8d0ac268c32eeb5497588d01f8c99c203556988d930b400b32457e50f1a5694d0b (by decide +kernel))
    (k 7 9 15 0x6584d132a530a6a903f16a5029a2a2cb31acd91b569a8e9636e1e4e14c16a5f7b7e80bebdd4b6a931e196b5a166b52f8da625297a528b46e44e86a5e9432e3688a2325a0172a69926140b831e664bd2f8e8b92e26ddeb40a6f596dd5c3f072aa793db215e5d16695a1a70b6c903ac15b6e0b1cac91c8ab83a667b696c136641f8086aa95e8bc6a305b08b67a6763699e301c8d13e12f6a25c3dd48fe1d67343b19b34a68afb56f0ac56eba2c8a67631cc16066e0b23cae0a2c363378ac72a7154a5ac2b2188cd5c20d7391d99c835a6b47905e1e6b0543448823f84ad6b31baa508f60a6a5fe34cd9dd7c6b58e64745bd7a329a6303377c92d2649745b284dd5fee8df001cab7502ebc86b5a168965d2c95af13ba98c72edf0516a301a9782d02f4f447345f8c06c944b85ae17c01685c8eab (by decide +kernel))))))
    (s 95 (s 117 (s 128 (k 7 7 11 0x354c1ab9383f548bae42f46e3b42f46e04c8b06679d5b0e4e0f7da17faeaa8c8b067a30cd9d563367b8f986315d00cd4bb4824ab7e731e6d75e7962a7952919d64a55f4cc10577395bbc41e4cba26e381da4976bda579f967362b4b5c83794e25a998d1b19d6c95619c1879d1e4d7245b794a44d19a34b64e2f2582e54ce1cc2acb71853 (by decide +kernel))
    (k 7 9 15 0x1e4c32a53ef0ad6fccb29b02b950236f637da45c2f05b1ad62a2b05830de9961e9a6439d59170347b275d9ebc2b51ba6afef5dcdd5266032499f86c900056e901638ac95a99aa9e55b1653da2f19019aff3da6a989266dcd5176f926b5956657247a8d522452d9454b99e44615e65c58e0755ca4409733e911324c297e953d874a8b0f5c799add7e5548b51d811ba54ffcb5e74a305cf6341c0ff293456ef6d5c24eb04a9456c5a665b91295dff96a111af9522403ad46aa47805480966a3698446bf591305127d1115663557ae3ddd20046790063b18533543a9e6deefaa7bb7e48166a0c96053d2d52a7a9750e301aedc0829a7d6d3576e0c9a6a5893aae46c922069ba10ef4cdd60a8c8f159a465ceeafcefbb75c56a5ae766a57eaa04615ea4abfcc8cca8f710e3a279905c605d8e070eaa8d579803adae9b2deb2489725525ac9283748552d9f6381c57ead4dd7cf0017be4058cab62d72fb44b98fd220144845dd4eb9272922e09d74cc2b15aeb17c0d4b55b21a9171e41739753af066a208b82883ac2bb1e8c960f4a2583d2b4699405405ba82ab38c9b741a9609e76bf96b953c281013dec66cc9299b1b8e060aa7d8dd20af12a4632db14080226545348903b1893aaccb (by decide +kernel)))
    (s 123 (k 7 8 13 0x10ef7b4d97cf205853785b4b7aacfd283766a3852da2dc19bcc93a78644987774b8dd9a161342680d5249366910cbba166b55c19a79aa96c782f943dd247b17a590c0be498e4a0d4f36eea1443c543680e7992dba76e87973d2e153ba40725c8c999e40f0ab7fa91619205de2bd55bcc9f22464893af5ad924590c0b42f7287baa015a65a9e6cdd408d4c80ff552c1960539a70b594285cd99ba85106f641997342f4b65bdd65d72a720cccd441ed001cc188589391e0d173324e048a31c890066b991260d46eed4a65b606c5997ab22951b9324f01cd7a3 (by decide +kernel))
    (s 127 (k 7 8 13 0x55b28cf06aeaea973666a25529abeac13d5d52e6ccfcb8caab2d0ad1980d8b5c98654a22e6dd883ba97199c9b7ca60c76ddf24e922e24e2bb18ed562d3178deb55050ae9402edcd56c6d0263cc949be0119ed83c2b830c6d915bddd975ce13cb5cf892d14c870b9ba62f36f836660e57052b2be0c321ce76c572932f1ad62be52445bd64325b82dbe1dc97cf3a7015aad9c384780d1569720acc928ac8b7ae6b749128d2a6bf065b4ef2bd558b0182ded02fe723893fdad4cdceb6cbd79a92e16f75975c91d99f64b6d9335927d5e4b3670a74458289248e98b518ad912b90887395c8705e0e4c9e608872a596d9221873444b8664bf1bd723 (by decide +kernel))
    (k 7 9 14 0x157482b8161dd6f9c96853619e4b69131369b61d51996d6265582b00afe9ea127c92db8312e6cdb3a7b8beeb966615c8b51c8c1209b523f55460d6bf1da9374c9560ef6c50169f87c1b04619167945f114c34da1c71c8c298a9561d1582d6a936ea725a0f5655c8c49a17135d244c4bba6cb9382ee4c7b9338972e764c304f9e26c674f60458530c96dbadd2052039fa7d2fcc1bac8b9925306c624f06f5a2479d3aa1215c86799ad529441bbde6b01b250691cb9a17ab59bac95ef32f15eb148f7a21db640ba958d671b4a82990e3692d326f9bac72a7042bd3d49d6f9fe3eac101b652ae9f37dd92f941d13ead55b805c41376ebc6964590c99816896d2223a8d09950fe2e6815a4399e7c6a389a444742f79a6480974a125063981bd60a40e88f426da191cddb7d14a40c26547aecb3ca37ea33c2a4d8249674a3e4a16e91541c093c9653e33ac064ce46881d548b93a4dfa32ed335eaf5e88b33ca50c3851eaf5fb48590c1247a661de6f52332045bc10648bd50b7a8ad95078aa132cdd4216f3b4f961590cb9c29de17eab11abeb86c17a522e2b3cc5e80a7aa40ac862ce92210b45ebb2c12479e5152e47abe7d86ebe12dbe415d13b481496a85322c87699ac99b0d8b (by decide +kernel)))))
    (s 128 (k 7 9 16 0x1abbde790771b9255a49301e9c768de44b45382412e146034723b5dc9280e874a6b4352c28c592c214adcc818e3150ca960c7c8b1411e15f67d97ded2ecf6ac70324ca83304c9746e2c5015ded7658f472a1c0485ee30523f403304e0b4857630a714e96cee11357aae8e334b659daa13b591f0f07891cc9d820e0fc4e2499871ab1cadf4a83b182b4ce6a91a453a30a6e351d2e9e76e24ef61582e9c2bd29d50ec76b2704c852a58a68614d1d2d56b4c07eb4069129357bb3287083361faed30f9260e24769b4c1687c428237043c58b151cd3715a4352649d820560d13aab5b568956f4b87ccd14c73a1ad62374c801a2512a5851c7a37ac15c8197bf0b3c80a192db546ed59103334b9dcbba5cbf4db29aec4f58561743951b91033e18a82b93d4bde2342bc2c96872b096ac19e8ed2d79280c56a05cd17bac8b935df76fa3014b45f0b71a968956e27449d00ed360ef2ae5255da5ee6e35b804dc98edd2caba5c022b3718538a66335714b60835e2092e66ba5a2ad713e203c2c3237b8e2b3546d77de5b4c45ea5b8e4743415c999ff2e5cce6be3a1831869973f1e94178644d32f52773dd60a8ca383380285305910322ca695e6714d1e96061411ad321820106c8cd6b314b801e86c18b248500b83a5d903e16e22b34a9e6a14dcf23aad0b (by decide +kernel))
    (s 89 (k 7 9 17 0x1a52bbaed1d5a9ae54f83a5173074a59723d55bd030d8bd56204f0e12942491fc2cb91c240f802413dadd3f0a944980f068b2744a57e18d755925869a65bbb79189311bcdc76c9c4998d122132ebaa868dde69eac19d28179d96abb4b771e124db977c2b4b0cc614e1d582f83abc5698d37cf5f4ab4e5bb0dbe113af32ec8d0d75a704c33d4b4666a4cab757ae3de968d71220ccb12ee741902d56471cfb235d9a18310e64a4e06eab7a2529960634c57888b3cc2829a242849ead1c4be21557a2178539cc327604cd920991e0f568624fd9eac86167ea897266ea885345b0c8c49e0f09916234f2c2cfc03424ccb85db89704853614b2df542bc56c44cdd646a5053a51278351aedc6beafb3ab831a29a29b2fa581f22abd50ae4dd12c0ea8788d634d6988c531dc5375bd126af74f50d34dbc03814d4691746e4559e175d972341a348bc1b3c4ba0d872924a0dbb88a1a8d46e535d9178d7248d786e832dac4ca6cb78aabca68d3e1f566435b8d14a9b2a314937aaed2c71aecb87126f5f66a84835d656f99a25caf82ea3706f523e08ceb387a117d646bb0d06a89ce07ac5355c8d146bb178bc52a314d577cc570f4bc34ce1c6bd28937ac89dd6c903e1f1ca40faaed20405e95a917f075f1e9614d56aa817d202cf6c178087648539182876189322d14112ec365e3d5e241accb7575e488c29d2977c2aacf6f015b23e4b0c9baab0a1f270842ad0c6b1a66902604dc49ad34a643 (by decide +kernel))
    (k 7 8 12 0x1138e33025522469ea7538cd8689009b0c56b035b4b626bd624c09f8f13812f94bde24ccb11aa7b0dbbd680ce96bdf4b469893b57be4bcfaa44ba5a0d3a5a35ecb30d5e60ce96a2c3702ef589382d064b70fd4aa35aac71a526b4c6b9574b7861e96a528c55142bb06950b4c69dae812eea340a7aa012783b5d3ad2874ba71adeb11dcd53c960f0e700a70c9c49a9ed4b6f2d66492931cdd7a37ae73fb459b9b2cb8c3a4f50d68953de9a31a6e3 (by decide +kernel))))))))))
    (s 115 (s 117 (s 95 (s 100 (k 7 8 13 0x49aa922c5476a37ccd37d23a68a2139d5856036c6c5aa6abe64c9d568764a9d4b86a9ec31649bbd46a8d93630a799125572321acaa43b7c8a9526832e7d921a55d48930441cf39cfd4110ea45ccd9a2e2e0fecf2582683e4880ae533dc8b91157024e7a5b26723ce572bd0d8249364856239cfde050441b0e1bdb75b2e1c384b44644f574f41d58255f4624c878b4344f692ae1cd297295759160da80d41fd6a9326972bd40c22d477b7eaef4551d5912e53855d868c86c912e14afec13147b99341d8dcb (by decide +kernel))
    (s 118 (k 7 8 15 0x4d242800773102ab45152ec2357e9f2933a9683533a7a95576301924cf612b11ba798067232ce929e920136a56eb4cf48c6eb25d4bc87da1dd2a96eb50534c6c5b2da4a54976a66a9523aad4bc5b1b25eaf8add64ba8d1f8d1da27f250080d89829475b1615996d35c5802f2931a377f520c14ebaa54bf9afc302332d959504d304a1cd9e66cbd51969b3e9cd1a9ed649acc976268da997059641baf06190e695de7f2832c97705f99874f97579a0ab13afdd9345baf22cf5e634f2a146c11231a79514ac9dd32ca6dc5d9647376c2c88c112b8d86448457ecb3a7995d3aa60a87ee2b05f2d6279704cb28781856590bf4f2a033219a89f0833eb3545067a5a9c326a875ce9ca999533facc81c19a598ef2821c4b53dad7255d2b0610d36c52305d8dcb (by decide +kernel))
    (s 98 (k 7 7 11 0x215cce0a433498b1be406b9f744584da50a663550af279a950aee5d8c06a93afa799755d202d8f64e855d15405996ab25c32c5a101e43bcc1e149ac2b01a55dcfc5763ed09a1cd09f990f1337aa85331de5149855c84d615833 (by decide +kernel))
    (s 94 (k 7 7 11 0x23514bbe9f6a25a8e558e6a14cc669f3c369d6e083b5472e0a1cfebb572e9358b07a5e27cf49a75e27cf61f59674b31aae9e1b982ae5962d0c30ae6b648904d12220db87d2d4779d0248348b31b96134122ac76270524c1275f457e2cc93c1d289f0749b35873649854a10a935ea4894e2585643 (by decide +kernel))
    (s 91 (k 7 8 12 0xed36ecb54e45c1c12c79535819d7993a55927632cc1e998207e97d90e582ee614b62c94bb984c8a91703aadd5a6a5117fb7dbdab13359ae443ad8b99a5b4ebd1e2e8058ac8aab656631e7782a189c70332d7274b2f3b4ebc1413857be9324c9c754c0f95b2230574e132aa6a5de7b28463d48960ac0cb4af1668a03b9773da6ddc6651ba83ac46aae0cbcce6541d625c0c86e9749b782d5263f3e7b8ebea9aa4e9fadbaea936ee2a98082d4b7c91d525452d1d51b78551a140ef3434029614e6b (by decide +kernel))
    (k 7 9 15 0xaa342adcc92a732cd2aaa582487358660e336eb34c1d16853518669541dee5032188d54d8198390c1559bd4b24830321bf33daa436ee575c64b84cda79ef922f85c12092e70a4ce799d6e4a30e6e97265aa790c5484654b32e325591681353e6b71c379bafa7fbe6b9daf9d3cde0a65dd37cd96a59e5c893a79ac2998e119b35e266f1ae16f96266f72e0e1342988df337e9d4f19b3785331d8f86aad92647c1fd367749b78a52c93036980dbacf48124d8b54d7fcc899cc91703aac540f80b98cb8cc29665fa44e2a4582b73d22332e46c97d181e0b55c56cd1a95fb9533dd379b65a96534ef6571fa5490f3ddf86ce064395d491e0699d3ec053c53a7cc31b81cd52634ce9ec7996af998ae8ba204dc6a5cd62a8c167953c64490f633260dd1edc6ea323cf259426432ca823d058e062b8931d80a6e5ed67360ba88f83929d745c9aaa96c5a31444ab03aaf33e7929d6c9f23a62d36e9e4a75853648263cb3aaac11231a15cc6c391b2513ad8196b9f3d829cc024296325d211bf59991f974a75a9735966d668cf05966e88f8c873d225a8ec19329e9b72ca33905929fdd7a9fbc8946799082c70346c764cee4ce82ba30a6e580ed6ef52b0234295340ec33192555818ccba4f9023c0194f6f6a33bacf2c739ab5a2cf2605331d872c121b5eab2c7acb9724d898260a699689965329a0bd724e0b048644aebc18643990d2b (by decide +kernel)))))))
    (s 98 (k 7 9 16 0x1578310ede3d5603408cb35a14d3f0ffcd518d1214b1cd6c37f20b639be0bbc8d73264bfb6ef2aaadf32434c0b61a0cee6c15defdc7234dd28cc1091cd84d46c7e792b164bb726894488d118d3b074d9608c3a639a37cf292b2c782cc29c8c068518be8fce9f89621d117858339c13598c068518b9d58dcb41a074a6e40f2c8334a3b721ee016e07828b7c094eeb21a0d0618ca6f972d96f39bbc4a998b311a1493b900ec77985f254f866aca9441d57b94a5dfd5b90185393de696ca8b816431a635b0daa01e4b77f54d3905361b5403dd24b34e4e4d116614c06e36a846b5674cbcb7eb0cb5365f1a14eebc9b35e72d5f5ea66aebee7c91cf9a94ed95185c6af94ebe27ace16cf1e42cd7d72352bdcd6a108e05aa429daeff3c17864fc91c0bee6c35c6fd63c6523a1391c4e79b0d250a64bd4437254809acc859e161375bcf0b6eb79e237ead2d97a8488662f2141a60cd128cfcf0bee44bac8e2b4a814bbc69a5342e36c73d2c5c6dc5e1d578b57e24c9b25e9a2a80b32d940bb24eb8d7065e529da5291cde9ca504a732855ce18e654feb14aae8c15e7879ad3a02d1245d13a5a53cc9650b06684c8709bbe1285da487b966e57dde856921d7335b87c2429c7364d96ce39154af0a70bac85ae60cd0996d92f872db25d1b9d68350b2bccaab9ac2b09ae796dc137fe5a8e5e96c9b3fe8c6c916e0786753a35e3adb3fe9550981785e2419a27425321a29d627ef25a45ccb73a3426430ac66908502c66853413563649d741f94044c488e34deb (by decide +kernel))
    (s 100 (k 7 7 9 0x299cf57faed225e682bf5cf3b48d7abd5e79f7a338cab7fcf064a965cd13f7f0126c35ebb26bb3d0b9c8dc2fbf8093be62a6ce044eeb54a9ca6a821caddfa2c69b48ba37853a70ba37ac95b6833f28cc89c654f60c9a8d93b021c91220eeb42dcb (by decide +kernel))
    (s 96 (k 7 8 13 0x62d004b26009301c4d53eefd0f42af487d5d62b207ab004989749e3850250880567817fde8cc89a274f41c7842bbad468968590e9469e98b825062b4b90906615cace68777aae8de9d20f9ee246740331aabd0502ab781897aaaa0dc89c8da25cdaa40e921414e76f00ac2eeba4c5e81d3c30a018289685cd69942f018b89782a592e09419d61342880c69b62f4025dad62e8c1609aefe77a620c6b95121111ba664f400304e8e13acc5240434312debfcdd49c128342dcb (by decide +kernel))
    (k 7 9 14 0x6dd253bacd7da63d4b30c9302586d12e2bec9629f6a95e4d9aeeb35d898d09332e76957d552f4719dbcd244c5367ea529a9ae70f1aed448978a5c7b59968582c90a64ffca0c49ea4f69d49e24f6b451cf0d0b8ac0b512683a1da8905325a562590c92f354ec5a4d53f46498075c8949d190e32a4678024a9724e0c9275eaa9e43d198f9387e244dd6a8c3d4f8065a17f9fc98db690e8f0b0312e6b09a84194ce0126e34b4db07995af708eb49a85f24c84825f2436d704b850bfad128ae312d2d462a74f4913d4c1ccb9542f95c39a315070b3ac3285babf79dac5d2f1628c4b218e529368d09333ff23953d37d2fa62603c400974a12ce6870ab997d10d198dcb458b9522341ad86a172961a7d5c1d485aac1d8983921cf834dc3f250bc0e1a16aaa7602a5503e48114f099e3f742d098562590eb2a7210a85f9254d96a37622ac2bf50a39af5d2d281301de46f49bf441eb0ad198d15aba9c285247ec857d58a7b21580d0b14a1e342a8443a5027ac9c6b31dae1ceb53077ee4c42cd6a9ca9560e84c8615897359e592f443c4bdff91523f6b3ce8c06634572471ac4b4ca2d31179a54f83d2c8216e5833 (by decide +kernel))))))
    (s 100 (s 119 (k 7 9 17 0x3a99ea7e0d3a84d734a2192483adae7274ac3f0d170f75f1d2f91df6372c72f92acef4e18d3bc42138593db4a906758874ab74e7234a1a6d9b0698563d1991385170fd3d01730da3cd39393a2bdf3679d3163584ed74f52f16119993b4e9ea442124364e35f0e962a946b72ed65bc549c6f15be2f8c9639932ac69dd6334163c14269785a2f0bbd146f6293e16a58a5958316430da6972fc665a17a94ac3f24cfc392a7059f5c2e1d2b62c36b1d0b34ea4bb88618d30acf2fc1a42856eb15812abb702f19139d10d081433335098f047cb9b4c8867580d3242cb986d23c8fcbb485e0d8608f08bd247bd2447191165f71ecc11e23322e86337153843759d7109ea89d2b1ae33493a1ef8d8be68cc14e11fc1d47963b75be6a4cc68f0efb5c601046aa47d5239731a02f09ccd9829c1e25317a37ae15b3ea15d86cbf02859eaad365b99e61b82fcc9685643c1b16cbe71be46adaa372268a8dcc9da85e65b1685bab1cd3878bd878cd34a65d0bb1b96cafde147b825ce1706c32dae43592dbaeddfcfa936e4306c7a37ae8b61ac35eb7c8d77a4acd215aaf5e0cd2e79a7cf160d38ca53d62325c0e7bd517ab88d78d6f8ce9f87b0919242ac70d136be3a5b1b968972a3d28d7c9f0c31a685ad3 (by decide +kernel))
    (s 98 (k 7 8 13 0x3365bfd066ab11a4dc0b8cc5e058389a44560129e236cb24e0c33879df744ce46cb57c2c77c1e80ad13678f22f02c3ded52eb587cc9d60a7465aab378cd736fd546e759b30544d7344e0d6b21f270f2a1911dcbd1bd62350fc563c9b8163362f85d3c2f63c0bc1c2c8db34936eb4437bf4745d66a8468d36c996aba77bc684311a14bbd4f20f9c177a0da26490afd599069c8f15f688d0e704c16c301699eece2bf3b6d8ab3e40d372c6b (by decide +kernel))
    (s 95 (k 7 9 14 0x6282b7a1587afcf8b55929297732e4cc0f64c5e0583d561b16d95bd0f755bfcef5e25bba129f170fd92ee218779d1856c59978934a16196491e64059e7570685aa5190a0bccd3a82e4ced38351b0d8b34b012e8341f1b1c8b51be0cb4551a1cc33e3d1bd64351b0a4b46fd3eeb0a6b926e795a60e544e358575cbe69b8d755ae701de4a24f46a31522266eb5a05725aad0bc553d1486fdf1279c5f2c99a0d3bf06a31583f1205892c6c5c8f158917a2a12d345ac44ce0c6ba543d2ca74654dd654abbd6c3b4877938b1932307759160364e19d18650688e0fea1afb2c7d04b46bfadd6ad18b0f27864e4c5483306c3548306bd2ed2190660919eda52678186b9d1916a3f533ef6c2658171acf22a65b0e76ed29d1438f5e8c878a8732b1b87c55a92321ae2b9c89d54cb61f8d5508992731a22abf64417331a87854eb5c47058d77913a64ab813d1d8dcb (by decide +kernel))
    (k 7 9 16 0x4c873b2234ba552f0f508b492230c2b44e0f5e0358294c3f1f249b81e0aa7f8e38d60b55e283869e1a9f23aaf53c7d3f0f14e9e3c70a3b50ac49d646a92c7a8d1ad19dada4d25434c5224e46a364f7cc8975f25c01ec3c090cb21ba48ea9b3d2aabc6ebd78d32ceddf6352e4a5dc960bc4d0fcba574a57831cbedf189352547c813407b5b865c176a75fab518ac51e686d9828c91cb9bae0e830c9545abd7021931344ed7a3b5d187d8aee9435bd6a915d2fc4374a71a66974f97790a28d2ba5f21bcd2a3b1e38f9281aec3d0f5ad31cb0d17791ed7c70f8b1e67ced9b1f9780321923d80264b23602cc13afe54dca8d92cc09d3eacc69033dc60c518e55357b9612c170215083ad2a30cd98d3c4680ba2d1af0b85a2a8d8799cc91f0b4551d8d1bd675a8d539a64f6387c68a836460ba78861b264688c6b85ad9faf16cb0f6b94b77d244d850231ad1991385b2e308b9928d079c65b23441e13849479a33326035db9b7e117e644bc9d828e96aba56efa7d2d5137a01c418d77580d0e1a78fa5e1e6971f429d2d471943b1c87d94c93711a231ac14a61f8ccb69b4232a378f85a8d7e0f147a58a46f7561f8f9237d8e17af0f02e7e069ad342dcb (by decide +kernel)))))
    (s 99 (s 119 (s 118 (k 7 6 8 0x1897ef6ba0a9a29801baf842cb6a3b912c8b7af10661d9582176ba0c6eac712f868b42f264db78635893ed33964c2112699ca99162b55f2ae6712b1e8dcb (by decide +kernel))
    (s 98 (k 7 6 10 0x18b8a4c02c6681c52e587a1767e293391e29a8f193231a76972c6ba5463901cd4d519a25cdebd1ea8304b (by decide +kernel))
    (s 121 (k 7 8 13 0x492481c6b24bd747c6a6b1dc8099a74b4ae53e7a8a3de7cf5035d8ef205a903d9323e1b264010aba072e1a38d78fd3406f0abc97283d75b52b6188f1151ad93c739b6941b9655d4a466b17bd1abd153c6f299a1deec8f6c9e5a16fbc609b2792035cb1bdf2d0b7de46f1c6df704bddeb3c9b6c2ae2a01ea87b4c1a383149b9b0cc60e1ec744a549d14bdb8c3b2dd4ab95293a95752918122529864cc926711878d7098bc95fb4fcf24e17091f5f3b4cc75947c11ed94ab6dcd876b744a04c39372e86858a57b977149b387cee5f29d70ad4f6d85d9b9302a1aad43f95eb4ac5419b0c4b (by decide +kernel))
    (k 7 9 14 0x3134df33a77e739c0c7757ae0b4db8133dad4f4654d124961e87ce9617282df3f48e691654d879946cf32157f2c1c2f46a3919adc3f481c3ca698f72a0a9b0d120e1fa305aa704c8c6c39180cb339f58ee17a131e1264783cc89ec964e16d061c0bcc80d0669723ccde7cb45c2f46f35af24e915361a8c10579864402bcf0b25938235e968a6110a11b0c07c364b2e168b87c5f35fedf6ed445167e324f9eeba5f64ce04a49585a3f7bae96a4c391e305d15029c0b449b1d74b91bae9f7933a96c3e1a168a214d4f16af35a3884d2a6a7fad10af47896668e006cbe2adce8789812d8e59dca863d0fc763dbe2f7949640bc4a99b3cdb6595681092d4db9b0f4645e39912f16a1096e051a530d1a605e9348b52d1f0deb4489c4929d4cbcd5662f61e26461e034cf4ae9998c06b1cce4dc692f05bd96e31cc60ce975375f8ee34c9b0f0bd2ed694abde5e986e4ef264d6ab2a7041c2e322146eb4dcc8632a62a55f32a77ad87a322f11223ed2837532f17ae5943d2bc5a2e2f6a62f7916c3f1d296787694182da18a645a1ae2fec8d1979182616a4026146034654f143f8f13c2ebd1c1935d8dcb (by decide +kernel)))))
    (s 98 (k 7 8 15 0x314b214d5c187e8deb2cbdf8b5596dba421a6832545c2c0e892746033a6519f9068ba67a06ac6037ce0c3c021614d1283526a9685a24c03856301d564b794429e2d9f8a4cef235ed3f2f16cf26616893480c19a5ca8300aaf34a97f903d9e3414e4b1a723ac927c68943c0fc593f052eab32d14cf600f4b69c2c1d280f866915a6de46a7a3270a6858a62f1244a9fa37ae6b25339974429c275ccb80d82f1214f6b01ac34c9059a4974614c068adf8749a15e464ba3c2f138447a0d34c8d2f124598cb3e3a51a60cdcb (by decide +kernel))
    (s 95 (k 7 8 12 0x3cc1cf3e3aa6cbdeb788d22ccb2dab535824282730f9b192f9e442cef28a14c19a9c9510af5495a162a9b42bd9f2a4ccc6c987cb92b180e462a47f813d2f65f6f81ad46f4631cc81bf429ec6d912c392e9c122412d46f5b58a8a88fb263a5d12a35d8c07d933b97f1d933d801daa16d930f5a5683402298bca1f028f4b84cf8005e54645a6582646b54a812fc60cdcb (by decide +kernel))
    (s 125 (k 7 9 17 0x14b79618d7a4e8f14bb434df9e385e25472a89d2f15eee481e344f9f9370806a0698d66b7ceab469e81ce2d61e8b2e81af9cb6f9e0069a0d518d695de5fb8d744c574715f52e60a1e3952e501a6c34594e12822f46f58a7c22453e287e78d6a3122360ff14301d8d8681761e0469a64683b5a05ef2c2d7299ed6a0270ced488684cfd4abf8b199309ac0a6cd59e3c5e7cb9486e1926664f0ba572e2a441e482a7d9115922c11a6c335a3bf155ee3cfc66a6af567b6cd8f2fd6408e6ba186716b1c32992ae45e8ecb94b24c999e6b25daf61933acd6587e28695babac33154a52647e23525ce52a2f3cd8d195305eba29577a51ca49bd04ad8669c24af274c1ea3c7067972fa701c8c29d2b1e96aa6b0a5ad9f6a4ce938345beb831af4bc4957954055de9874b878a0a645e2294054e1e135852c788d78dd24de9686292aea71ac698330c95156c5787bc9171e50c976f062972582e04518d6035d409857154a4cb500845d82a6fb4cbd189331faa224e0920068d187c7f52ef04a6feac3f19a75b9a6799a56b8ad1514c70e7702024476b35f8eb283522387e069d0c966b80c9468c34992361b8b6cff1b0d1f3d0d2b42d14f6f9ce99972581824940bd578396c28de849d242699fd7c78369a558f38345a6e3484c58f8767d25827e35184df3ba469a168f6d6678c68f5d0e5681795a671a5ad3699c695359863c6d5b64ced7d051b0d0c864a77b5d99e342da6f9ea6a8c698eadd26acc6f5a5669da42f8c0db2d7a67af1ad86f8dad49a3b36aff1e0da6bb725afca1a2e9e3469ac93a7e36ad460cc4b (by decide +kernel))
    (k 7 8 13 0x29c3dd58fe334b2f0d1387e123aac5224c9387bed0670e006ea3c4b17c00393e265bc8c7120cd474a03e1da58e53746d5f12b7f0c1bd68e1f438fea6ca38138ca9f00af66f0992e44c3d6bc48b8f0932cd090387158a7d782f347c2dfc286c34524f0c13c7aede1e890029a19b3612342e6bc553d8cce8c52056941d56c9926da4469e1b0c698a76f648916b821e15a4d7bd46a16959962bc7b542d1f0f5d1ff21562076bc7538339ac4b (by decide +kernel))))))
    (s 98 (s 95 (k 7 8 13 0xf2e56942eb369250af5459be50b26605d665418fdd93357583a7b80ad8b64b9f744786dbbd4b19a0dfc6835c31e15c5683716ab64a1ec953ee828cb5579a8cf20bf4b21b1605e0d126ee449c1929970a39f8a4a75aa54f3192982660b77e0d8b1663362a0691649c180dd247e290fb263067234573c1b3bd7eaa90af2343c26adef580d0a12c564b2372c59fac843db2e583374ca850193eabb1bd3900c6b3c991e78bc0c79e4946bc0e584d25ac7d51d6791a72c068a211468eb45cf702cc269b77e29e490a20d766497e64324853c7993a7246f6563dac95cf01bd7a3 (by decide +kernel))
    (s 93 (k 7 8 15 0x850a24d553ae49c3f688990c699e42bd52081833693878f39ca2479cb34483028f4d0915c2a1238d370acb02f07337ef0cbb08e085761098a4688786486c34c4539765b6406801a6c360f46e74b18f31ad56a10d691f7dd6b065348f8c972c8d99d68ae0e8cbfc85f6232cdf8297359a536851d6cdf53b7ce526926c3f6b9ceb7da3aec9aab3735b87ea54b0a6d68ccd992753c7f2f830b702cd12e10bdcfff9ab644661f5cf5633b5e1f493014e3c1ad64344aba214c8fd482545e78783226853219adc3cc889570a76372f73f78f156aad715639fd6898e58fc668b3fcaad8cd9a1305da3d11243dbd12758f3466ab653355c8e7d749cc9d684c06c2a963ccb9c646be2f464a4a69f192ed64a033a665c975354f92e0e9c28d7b3d09b58002c4b (by decide +kernel))
    (s 91 (k 7 7 13 0xc36158f1a01e83653a781e418bc1c0d03e8ed3e712d974129d01825bd38e70344b12cdc5b808e6c786d06e27a17f592e9cb28923e001a32c828de2403e2f868484d95948378753c6bc4d0007e1d868d7e9354206625a0f140fc5e3b12966586d9aeab (by decide +kernel))
    (k 7 9 16 0x81a7961a55f575572eaf7cd10ae34253015ceb72f2f96a6ef3e977d57259e4ab8b9182b1e34b5b84e37335d8ba6ddadcb8ac4699e0586d2da4b42bc718bafdb17b5b84b971dd6791a15723c1d2f161ee1c8668cde2c3c8b557e50d2a0530b52e06f8cb69df34aa4971f17a923dcbb1a33a541a61cbb2c148f526c99734e583d18ade5b075cc9dad02f6186d8aa7cb0c9ec674c0b11be71a03312d106e4b2c1ee4923f1e84c174fc5238cba6abc1f0f94088a14d06cab97c0a5dd6490429cb7c4926ab950a6e4ec60b77a9fe196af9382a1724c8f8bb1f0c067b71215f120ccc7ea75c46833f1d2401d78cc1665df3b5891660029d8dcbb491dcb724741ae5fa54a58f4e2ecb86ce65c945b8108ee90005e2b8b52c283cdd37b7ab4ca9e14a269955d66f9b2c936cb03ccc992eb7b25cab341b15d17fda51b5b8a5cacb24d81e664e14a80f12c598a40f2552d36928b30a60375b15d5f580ce46aa490a5177ca0dbaf000c1923aac698d6c37c00d45b604b1aee932348d76212ea981629e3e94698df4bc7829971a68ac5f33748299754d4b05938df77ae46feac29ea586d5e236a981619abc0f54f1c6835a96690a7b5c0d1a30d03d4994c0539192416a982b9053c1b25c325c55303c4b01f2d94b719bf584d53eabd495ec41354faaf06291a4e666fd7544cc32430605f64cf01bc44ac5928d2ab02d958f74d56e9abecb20ecd6970267814b89aa7cd3a6c64a65eeacbc014e47858cdfbea9d3d44dc0b9cb2d578374bf73bc26b56f945abb2c26e0ce6dde4ce46337af01b74631ae1234c4479cfafd755e3eca1c46f8c698960cd0b (by decide +kernel)))))
    (s 95 (s 118 (k 7 9 16 0x16a4a0c1ad6f43e5269844bd0432cf9c73b913e4f21b0c9459b45dc946b2afa3e2d14a2389e19d1b332cf9d1d0658ed32d1e9322db2425b67462cdb3a7abfe24d9f4f6b450e490b255dd1f8d2b21ad6f583542354b7490e76c9711772525118d6edd725def235f9649c1bad76fc91af2c59be7efd2b53ae042183351a28d55e948a806685966afd3f1428a59a44ac60391a2831280325466af9fae7225a598cd6cf33a966a2796d4a866e5e2b126782ec6b9c3e2a9f75a2871bba128ed6531787346ea2598c144adb8172a5aa1615996191db7465134c80bc1ce59707237cea973472bbd41f65fae0d862bebaa05e0d15964b6b4a7ac4b21b67720c46c10b2e460a470a44185cd12165b0d53697e647f0a076b302bc198dbc98ef215f844abd8f462b29f18501e899625f16c5b64843e78ac954e88ac978ab18b374a9c19b26cb45aa7c1c8d1b181ebd2d91180db1a8e539dcce8d8c59b64b3b2a23b180c952be4b65b99806635fe4d255cc6934c97254c866365223bc98ec7a331b614f0b61eb4a855383394b7753ca5bb98e528734c97e36cce56ff3813d0434588098afc58c59a3e296c60312dcb (by decide +kernel))
    (s 119 (k 7 9 14 0x2ab3abd50b54398a8509659001563152c8563355bd8ce999309b674523d4e1562d7c62335d0630c873d4a84dcc6337c23a3b199382c324dd09099073d4ed29c29c66b4161b813c490426258a8a88dc0291c4bc57a07ce2be2eb6c5ed600148e008fdc89c164f9133b3dfd31615d53353dadc3ced601462a27701b5e84becb1fb590fd4a96dfb24363c2b3a7a933fb205c39865c78b508aba70268093aa70a94d97f88fcccb11c1605a656f4594e8c012817d3bd6458a828b355d380e466ab4429582161357b9d07385da016bcce160b31d254e6029c789b1b16a5d281d08f38923fcb1a72f14cec77ce8ecf71bd7e2d80199c99ca61bf9c1586833c2bc19a896c5a2928d76a4712deb4ae15551b9e7c6e598d69a4345afcf1aada9337005c2b62f0e33694d321cb7667928fbb0a9a2e864c8d14a33164351ea817d02be394e891ea81763967c180a3ad8b1572c074aa71a1532e03b3d5b1685833 (by decide +kernel))
    (s 125 (k 7 9 16 0x1d389faece013916a309b85c4fe309ba731e25db99fc58c08953b2670cb8dd9f6611af458d468d87acc9b6485885c192928e609c81ad83e746a3150e38b0f5c0d1b182d61bd8138281301a444b55f0268cc7634946b9ad4789538ae9cc761eb0a6a953ecd13b831059a509c0a8962b08f71aec7797629cd287b19d33da673498b1c1664f15b3895188e154ee3159af0a9fc37345d04312cc68f06f09ba36c8976381ba541e4828119a48028dd158991777a6d8251b8ce6c55b720991acc6e9d037c5f630a62cc55b2620b45d04a258ad83a779d3d9e0b3268a0be18679048f21d8d18abd11db36312e068a2a42726361a4d8a948a98c8b257af4614f6bbca9e321912c94e99935cb6447d931aa9373399382f52ddca979bad73f7913772a28c18bc161f8cd3a04ac70395ebd4f3995266633484d83f47630a6032cb1d06e8d32348a47b0c4bc65962f056dc0bd656b4ce80cd964c2a659ace8c860b1cd5e84bf1bf30c94623e33e10b0da091614cb2790aec334e8c8775be5f36dd098759d1d9e6a844ceb22598c068b7c4bd6378f731634ad123db30f822d143b16c35c91fa35cf9f12631ac36aa8952b15d6459a5888673436cf309a6912d6bf1e0cf225a1132f4a45ae49ba2c87e625bb3e49823ca9f250e621f01c12c86c95c98e6829a8d14c689e59bac8b5063668f6b700825f8c26c826fd9502598c068a2d43e0ece1d466a8731e96413299438d6c933cd30fc685833 (by decide +kernel))
    (s 137 (k 7 9 15 0xbc9001a45a02999ec02e953c838f064a5dc992caa54b164b6f7e37d970cc96ecc36a00e17724aa90ec133e5b4dca835f961b436a00e7965ded4999176a2724cd38f06a311b65cf2a441999cd1cbb3bc937251afcb01a73609040c8b51a2b9eefea0ae3792be7029755a162a37daa866e5c1497f0bbcd99c2aa49be5383ff2a1c9aa507e5b285213ac06c061a0d62f04e322cb2e2efc1b162ccd2a913857baf56c1e0b930e16d39be580d80458b3042bddf8362d73818f7cd5685a56b923f24c6835d24586d748d643c19e4a3eec2ae1b74433590fb2675ccd614d46234161bfd08dd2d468a4330858331cda9d372ab4017b4b1d8fd054d5287a96fced215df355b258116a57584daa023777cb02a639b4b0c29a8c36b17b3d06b173da540a4164cc48c70c16926d1609e0f09a83f2c111a53bf226e236686b1292c12873aec603 (by decide +kernel))
    (k 7 9 15 0x964f7bcb3595135e541854d8645966cf27b377bc920c2546e24f5ad76a096380de88bf19ab675756ab833c6b5a17559af250b25bafe1aed324f9f8b44f5754b9993004cc0bb4f274a2b552e370d4461c01a0cc0bc1e285ecba5da48b61ea81dead3ab6cc0982418dcd9418b58e4b807b4d03ce9aac0ec625b1609abde9d4928a56f5f9d6b31a399a7e07205c0f559160b6b05de4e9ca48fbbe9201bba128c1568d44eb40a04ed9a10560582e1e2fc50e3802cc6e8d4b159a37742819651ece1c2b027aab5db72a5aa1695b1665ae756098109e4b7078d1580536591a14c1a4897032c833d19a6d2690a6b5a164a47c104f4523c0bf59522c0f80597c8132cade44c34afc6695a9ce06391614cf3eb94fd706aae3d76b4a0e6eacded56bb57c8b3b54af688bf1e8deb050aed94add20cc87b49d66147cc344d9245821c32c99f24469e0a0e8b82828334b22d924dccbc18160ca8538f152b9592fe906e83b48565ce56d283b2cf3ab05d46db50b441ba1d106057e59337575826c94bec9ba6cb649776e033c1b0d520b54fb274d15efdcd53cda4c3a7b5c8d0adb295dafad5183312d8b219a6d36bd5992d687e260f4c8176a69d4b95b3e9e066929a6953cd9e8e1617462cd554fd380d99e25482907ad6f58e40e0a0c058af072a7374f2045ff3a403066c315000dc4b62e6b (by decide +kernel))))))
    (s 96 (s 119 (k 7 8 16 0x51b276c897d1ccd3bfccd3bf916c539f2e959ba062743ecd0066b4675d4d6e1379386d8a19bb491d0c52e4a762d198db2d93ae64c56a09af14344f3e3126259ed96eeb4abf97a725a8c8f40970d46f1c48074b692cda51edc52aebf2ed205ed3c346ab27dafd6ad3c31fda224eccb3b5a8c544806e5aa9d1f2a0e8c193002434c6b51aa3407a761ba0ebe5538012c2b44f2b96494449da40356ea7593761a65ee9558f01d972374ed00dba06635a8d12d0b09a134eb84466292478ed2200233c803ac098ed3a111e4008cc456aa8485f18546e44c9274e9235cc98f3f4a5635bad024cd78817bcb31ca6b3ad46a3736ea3183e1449953f18cd62375b21b762c54663d180d120071afc09a207986d1a3574312deb (by decide +kernel))
    (k 7 9 16 0x3a78e3465802442e134f1ec8235898178badd5805034cb11938df8624c06c3653e7d3bd6a378e2dc368d05bee58b80972ef414615824540fe3f82ee6049a8ddac7224e38241224fc7437ac4b34da46fa48de8cc899a6eb61a0a35ea9aab881b6456071f6b0a12625a1643840ec4694485f996aea4ccf46f5be6ef0572fa3c4a8e1e25eb0583c9327267392649f4629749b3f3dd2e983d88e5e47259d50c066305e3b101db3741c9d3937aeb2ade0625a24e6837bbd549b80e46d9da4483322f69bac6b557025a1735a8d04c8d04cf26e89512264699dffc989826aaeba1b666a8e7588d74c8c53a326ef962f4b75e8a198fd3476cc0c53e04989719a3dadf2d44668fe4a11b9138cf951eeb15d1be68fa31e1e2084980dd418eb25d89e3cb049075e803341da50fcb0492fc675da6d384ccbee6d22b25d0eeb15d198c56f8838a7c310498a55bf8838936b048a44980c4b1af5247806c9d6629245e929b7d98ed46645a6d01988acabb9c4ca37226a3407e9a38300875981ad46a8d2a604959ace933c0c7a304a224c1224dad4680d36c5e8c0418ad413503870f8e8625bd74962a4d5749ba4501936c80dabe541c01bba50702672391b7782426f0c26f1fc785ed2251b91744c9dd0331ac56f86ced6d901c1db224c4b42dcb (by decide +kernel)))
    (s 94 (s 119 (k 7 9 13 0x27321bbcd7ad02edde68ebddbd9a124c558e7424bac36b5f6ba146e598ed6ea72d479a1a8dd6e9c98f34631512ea358b0daa1cbf1c3e3b30992f0992dab50c31a6258cdcdae494a069ba7429cc76a7b4524351bab1c6b80c4b51a47b51a6eb48f5ce4e7b6f24351a560c6b0da348eef5dc6b1ff5b26d4bbbd107350a5dd158b1a1d78e8f08ba08647f2b1c49c35562e1f0c069896a30adb691d8f1a22d7a21e6946950cd7274508e6f5c26977d398da1fd7e92efa21706a33af18e2895c3a56637ac0684dcce96178d6b39ba7da89e4391ce595828e42570e528a5c1dadcf4b6560f4908375bbc018d326b67a861cd72941345dcea158625b174aa730c7ecd29539a01b3dd1726c3d2cb3f7a1e16b92830fc6e598d02f0cfcc8504cd2aef87abe501aa8cd41d0d31afcd87e04b1a663792dc938d6974a83a5756198e142bc09624d0b (by decide +kernel))
    (s 92 (k 7 9 11 0x46b0d6ad869d7fef43858fd004f9408c356b1ad92a75534a8618d342c52fb78ea31487173c149a8c034da6873b225f874982f818b5382700a7028c69856d971a15b0d9a7d3757035655d2eae01a7c91270d470f01ae29127e06bd56db81070f8d8b42c870b0a5df86a7b553faa053b1615fe4cf6b5cbd093dd2c3e18e592c3c65341f9a3e1ab3ad8b01aafd6929db6a1f810d5452c3f18a54e54c404549b7d28ac52c4a76185685cd6e96cdd4a7ce34dac9988df38d039e2a31514e0318d273f7dd4addafc6d58a438478583f8e1446f8f06e9f380cf690518a70bea5068ac3f10b031a635f2bf10e236cbc33022aabb71a41a8f4be562438aa8d1af864301a29ca70dc082a51f51bf4e56ab326739515535ca58257e36ccd769b7515bcd518a515b993117c756358d342dcb (by decide +kernel))
    (k 7 9 14 0x3f3090d4e018ad617548353d52a7a33481343333563b16f5b6468dde6a52ddd17c696c92ee1c74b735cc3341c3a7f89ac6b15a03405cc6cd3f709b8584d51b0c26e8deb72d86ddfa186856eac723c57cf394af46f5dabdf75f9b250f7e8ed60fb5a1f37b562f476e68ac7fe6464cc0735c347fbe97582426f8106937a1dd7b42a47e8e569015c21935c947c0bae75bd01c89326789126bbae174635c29a4d384cc9bab1c8b01390ae05d288f21a37adcb31fe45679a27ce241ad142a52dcf54bbb734b7ce0e08394d2d10884cd28c7759a7b2dcf4f45adc41f56c9fca8c2a1f186d44848c52c3b5e3a242477cc5317b031a670da344391913baf545235a25c4560923c8fb259fa56e6c3eadb38bf77cb02666301cd69954990d4c68331bc046d9334c33c08b707a89387858ad86ee92e72745b79c18d6c1462370865e76e0bad140663d2d935fad7a90669e190fd533834686a926e87e035f6528cf34c3f1a28a68837c5f75b253283eac00d372d0b (by decide +kernel))))
    (s 119 (k 7 9 16 0x9501a0a4582b1ee465a56e341479a24c2571582a17c5c3c2946058a9d1b3858ab970282d548e84e33c9929c0f2498f140f527197344c7742e8951c670f31aac1f8b85b8db260c92bc1b0e338a391e735ea88e92891a60f523c11a11134cb65870b1911b5b8a261370e1344644ce992493b5b804c10ec183e33e33161b4759c6772233165f71eccc69de491e6e350b8f0468ce13a645b0d50d51924b1f359d6d370b521588c26886398c0743d5ae0ed3a00a1a175c9a8d7a1a24cb9918c79b6512071a63dca68d046958d7c994cd50da8176b6c8d7199ac4694073d51e6214a3718652bc198d1e6666b8ceaa8c39eab8cebc517e946cb8d86c011669c2ecc15a61160c2bc60fbae640443154af188f1d5363d036fd71cc26be54b1e60c1f4146d35e80370b07412b31e8fd265c55f8e352a2a9c2a17e5519d3d4c8d3a17770a3dac154e0302d56b1d089b76bd354c8f51daa4dfbe6b31cad6a6511b2c777e66016ab8a64b5190f16bbfde3c1ccdea3f1828463dd7458fe1c9ca447dea2150981634e86ab4669979b5eb9930d8cd0c818d87eb6ab50d7208fc6958962ae03295de62b02bc9023f8380db5b48b153197375f21576da43e0493c90d8bc1b0c11e11704e9aaa37da1efa902e8046608bd5139801d0db2423295c3721af1dac4eb23db294e009990f7d57536e55c87e31b9e5148f0ac85248ff18133211dad5ee2314acc7a3c5fa2275c63b823cdd98a58a468822d46438cd0009463fcd26802eccc0f394d9ff282146394afc625893 (by decide +kernel))
    (s 125 (k 7 9 15 0x14982154ae9247e1e09f18d22b351ae3b50b91e01f9826f234cd6811011efcef2f5e6b0b8ae868b7ce3425ab439f38d22bc2c6b75a18b0d819731523c81e401571a705ba997192e0d757c27aa039a45af3f1b0ce6a1702eab48fc2cf2c5cb9814669c195c38a34cfe190f4689048f00fde8e04f9235a935048b7e7854370c329b853b70946534d8a087a33ae722c1eec5da897bcd41a97b136a4563b7d8c48a014395c2c2197321add5af0a3ab5e14c2665e72ea15f0743162fecf0845a2528cbc406c3edbf4b3ca6a5608514655dd78e65867ebb3e9cdf2c415731b41868a97d57f179aabe5d9604c299168a1ce043d198c568f6a08d785daa52246f6cb0d1991334bae1733b0cc9a6546c561e35bab0ccb42c06b0d510315853189345be7c4c1f1449a8c1234f6b048900609f2f6b0711bf3cf6ddabdf5df834c2692615a85e6acf72928f9d2a9a8c2698e872365227f18a4cf23a659bf8df9b6469e2e2bf36cd0d478b17856cd0ecb8cbf32b8658fa5b56634ac4b (by decide +kernel))
    (k 7 9 15 0xd2eac35bf879c5224ed4567b8acf79a7b58362d46aaa1316a77512e63b54bfc625ea8de25fc6f8d0274794e957fe68c5d06b53619168a25d8e3465ba9e7858ecf3c059b67828db253458159b3148ad60f4327cd9e04fc6b5e8f16a62359a4dbed749c3c6f46e44ed468cb42c14d235ea99a4bb88323a639700a05e881b663355cd325c07669b4efea345a63126b973825ddc1d315aa7837411e3971c376fa951fa45834e068b7cf1980ecc161b9d14624f6b65aa35860c5600731535b04c0a0fc355a0434e48140d1516189341c300ebc204e18388fc74364d6d34a93a6fe792d36e0f0c304cf047b8e6870cf1a8f502ec7f064631269589643b534b092f1349d3b52264385852a70aa58df57237fb7db53d1c28128e35aa93486090e3852f46cccd68ec18bb5c3c9265a6d661240bb1e75d1c06aa43f2d4ff2a7b334520b59270e4387a33196dc5984344d0e1dae1e2a89f1d0c899a54f8065a179b4b9f42b4dd36fd6631cdd71ceb77e4e64947c96a18d7990c7375c1727e3a396de0a31827a08f0312e6b (by decide +kernel)))))))))))
    (s 101 (s 100 (s 117 (s 118 (k 7 7 10 0xe973def54b9deab3b590e184598d10f8c8e4688371d57d9ea6497395c0dcc76a1cebdd22b5756231ad53a792d69a4c22c46c0eac464704c32d55367d510e008d0615ba468d32ac789c6bebb2cd367ad62be9ba7af6b54cedebc8e230ae8b (by decide +kernel))
    (k 7 9 19 0x5afebd88d367a676ba3dcb64c25060af34f4069a2ead3682d4664b50b0bc89aadd260c5c4e179164305bd7c347d1364a0326c5d2824a20b9e142e321d5605e642f13b29518013d56272d2cd2ca270acd2043488c8bf510e958b74c1f8bd7b1edf491adcb34951a5cbaad0725d2ae6ab0102b731e10f5479aa51898dc1e10c06d1e17f5ec5e960ac46901a2cdf2e7b2d52e7b125e2ae61985755a0d4b854dae5ea756829d3b0f4c7982d54e371cbd321a6d0e3d772c460e3637af1364f61941398d116302f36bf3152fab41c0cd2fc1385f279e5a99a6aa8a46699cb50aa8b72c29c650ee75490c739b7aa132655ae7af218d7a9110941a6d2a46e09d322fc911d590c2ba5cca94021e67142bcb2495580a92d52ddc78e341d5634f54a8f3459ad23dd110c84405d25efb0037930b9674ee86bfc9a6cbaa0ae4b5cfdf47ce42f92c1691e558539cba4a8848c6f0a1a795fe48bc911fd5c82854c34872ab34cbd29d39e6a923853d3d4e5d963492c6b74f50df27e28d05069d56d37af93d8ec554879ce17512d422270922e168d110eb911a7ab92d5234c8689ae7df0b65d565615a73d54eec735a83ab142f227c342f22c87aa65e8f62c0fa4d6519df7e52a0bde859bad0bde8d9b1c96df73c8b321af5d8f946cc86035eb9cd82fa90ee5c96a963d851e0b6ab34d5edcc1479bad2a2380d62f4b05ac782ee64b45a15d568352f8b (by decide +kernel)))
    (s 119 (s 118 (k 7 8 11 0x149048780578b4c5ce6a90f9c86505561593302e13223fa99ec592c175aac90fc02d62e2b9cd10178305d4a17435098b0cc9804c7b82d9ce0bae0b5f98131182c301772858f3acfde73509d108d06997a82f593670a8445ea810edfad8b32d86635125cdc0cdb50c90dca5998d2e387a765fab6d02e1c22761865cb4270a1913d92d799b3e4bb5f007f5e03a2e154e1094b99288ccbaac6b (by decide +kernel))
    (k 7 9 16 0xcf8ec99e6ae22bc1b66870b2975b65a1192e564028b32c6b858f3c9572923c87d9050260a04416332f2bb584c1721ccdfacf3aabc35721ae0d6b62cf2477a729604126e2d2e2d6c5fd765c2c258e65a1335ac7cf79db0406cbd563daf3265cf54af5a33fc6ab17e582c3a2e720b45986dc270036cb1225786c266341b72b0aeab02c33e00e79949026605b2817050743c5a67e2b9827e32521e1cacb19a84f336780a2c66df76c85493d5367558d6cb4e6db3dcee59982d16f24dab040ba0a1ee6b26cc86c31db887722fd4064a044dcc880cb95acb5abecd0d8759604790d73d9a1c70d46acb251bc9687559a9370e517e3cae4bd563e8feced721455582b1e6976132ab6e61b70ef963c96aba1d0d618f32da3cf5ebc860b5b96a3cd8bd2e5347eab1f55a0f1512e09805b268f64b88ac0b06c99282e0b56b1accb11a4c03e72e7d4857d7f861b2d82f578d69cd4b54b1cf2c55dc36c73caf93d4c701ac3b9cac5f5e563cf1cdbcb4cae639b3ff35669c13021ad958684e132d54e7421328242a7702c6bf9b945e2b701b95d7805f66c19795d57c3248295e410bc578785480bc650ea5e22ba1b64c6eb7b242635aa4d385d4e34bd4a1fa971bd5640982a16963cd523dd070a12cab23cc46698bcd2ecc1ea027abd790dd25dfc2169cd87ca390395e0abdc0e5790c570c38e6f4cd7958ab99ac73facd327b11044d0f4b8d8765a2de5739d326581e7958d3 (by decide +kernel)))
    (s 121 (k 7 9 18 0x3b397d8b554c8fd26b6ef22795b8e1903df17ef62f80399580c14148b9d3b5d3d0756434ce1e856647f98bd32d58edcbfef6a316e9cbe83d7259ed0a5ae538d38437ab95a0e7b083539913fcddee21b1e2a733278c5f0e2b96c3c59190d21b6cc86bd321a4440ace97c79580cab21a1b5ea16b10a919da90dcace99138539d590ceb31ba7dac31b8835cf527355ac741a2b787259a956432b54b8d3cbbc2e1db9f2552c5e09b9eb3426035cf55bf595b1ff28441ea5cf2a293536cb5086b1fc20f2906d002654539725a0d958be5506c952609cfab21d967b554ab21796a3cd6a92c85f321af5d59d424fad2692c964386435ebc27c614d56f3c34ca65b9e9e9c6a64b346afae0d90a725aa487d4c9568a96ff28c8431a24c86b53259a350adbe417f44bc30a4966a642ac86b3f1bc5ea6cb7723af1c27af9558b49972da98cd83fe8292590b2e47c9a6050ebd854b5720d9c0d6296c36f5c836a96ae42cb11fa951b304bcc56d4c820e0635aad95b2f539348e0b5715e0d269005d3cbb88427006bc5109c2a0489d38834da5409173a60ce539f564361dcd5ef040a14e4f2167e5615aa53ba9e425241064b191115a1e86635522331bd7a9e9cc95b3fcd52642bc09928122b41c37de2febc8635e29301687d905a1b56835069332501433ae169acd3c54cb8eeb1dad4ecb51b296e6aae21bcaf06e6835480119a8574e635c8eab (by decide +kernel))
    (s 123 (k 7 9 16 0x6ca1e132c96c3e65fc70cd428ef43e2d17f06de54eb95fa92ccb52d126785e24c54d8c4a905b3c0f16c78c969bc9ec5a0c86bd72562419960bd782913050a32c883217b164305386ac7fd1aa978b60103c9333f1a0d2685fd791156811384590f56d71df2994a966ce491360499964cc0b05b05e54ef053be79864ea8f702ce4bc5056af860bcae78261b6afea4e792c94abe87f0394e6836798e7c02a73bac0765b6d16eab6794850b69de2ce8b92f1715abe1e292996837a8efb2edcc523ccf367c5b014f188c064ce46b9f0f5e557205cab771e296b90a604db284aaa7b8fb2852b631e78a09748002ec62341d0c66c9e150ac5c73e39cc900026dcf17b3637487216c416e219ce652e7d9f25d2f0db2c401b7341eac1e532592810d429c8f92f5c5244d5449d590c12e5eac1db224cd5cf02e6b6392d9496798938683119ae642b9cfde033215a963351b9b1950bb2fbc00540d733dc2ad8cb643565344e5c85c6eb6796505d8e4b2dbfcd58bc08868976217c9859ef05b6d71d8f86a9b1b07d9f09a249829c3ec65cd132a044258c4624ccb9c800ae533c0bc97aa637af322104c3377f83666b2352f15b690f8639e0024e4029a731ac94cf25fab2c960b867eb16799c2ecd04e1d729b0e30196d2294af18b0ac3219719de690c87335b6604cd501ad1009b7389a6484086586d01b56e974b8fb203a1ca595076392cd50b13526e85c267f8b1dd7d9b089920192e1e8592977a0e36afb3fc6bfb343eca1619218299f631afb3fc9a35e43b387a1615f0f2b (by decide +kernel))
    (s 125 (k 7 9 15 0x4222cf470da0715b1866e9ebcad66f1d668532aeb21463fa45265e5643dbf12149352acf2430a6240dbb9ac8170a5964a4ce46d9952a050099a89d0743aca30f28cf21664b6ca08a3910b6c806fd655f9dad8bcae4b3af532332f5658675ba17c576e0247c3cda85c33659af09189335da43828782d8ccb81aa44bfd00dc5fa65cb3d6bf4f56d609224570da9de54e0952e935d6e0ed4ba8c57e98851eb91cf355a6e54a57aef32cd26bd2d2975134e962bb2d325396f21bd7a9354cd751ed7c3457864354f5de978734c531580e4b350ae55b651b8258652939cce519ce4a6a8dace9913bda44b3cc6a736beac52098bd6f04f0dd994d767aa176590de4a7093653541d3eadaccb218d66ac5d8896b1496b9dcc9e75d67a8ef0022cb41a4ce460d9e6a4cc181c6429b0e97d21dd6f7663993aa56bb2cc6a66484755c16e756031acd2022f202a752a778d002672b479de4807387c137551e76392e565439853cae8b (by decide +kernel))
    (k 7 9 14 0x14a5dcd6a1d876bd7faed0511364a708b02c546f21a058edea9182873234f5e9cd87259a64fc355b4df32758cc4ea93bd070305b279aed782d51b6d922efa7a706b1505aa3565b8d66c2a4660bd7d2d481f21399d3226436d7d99d2932475da856b90af14591614c16a9d9580d7bb5383921bc34674ad7ae46baacca9cce9913ac817b074a4c910d0a6758e6b36585639d50a7459176a4a05dac97d915b1d338665e560b5920adc41b2b0118d7598616855908c6bc5faacc97c2104d108c2b466c92ee0b58e233a644f942ff4ce58fab8311d17e9263734f407b6c8284635f57e9c3bdf49923ae16dab13058ef585645d268a2fc3928ad160c9805bed0506fb504560408131ae53eb8394a0fb2a9b3e884615b0ccb127eaedf802e1e80e70a95c79580c33655933ff267d96b5d66cf92c873903f4f04a0fd339eee437eb01e56098bc08d7efcacab0ca1fe9b18a91ff932deb21ed609e2e02925489b221fd70acb234b04b091679301343419297739a45caaeb81013cae924de94bb9332b4e7259d64348ec765ec99e9c61e29d13779a64c2f9709c795c2b24c938c38e7f5c2b170ce54d3559aef96a63b53966ca1923b0f158ba0d3af2bfaecb451381f0b0e0615eaad6afd29fab7dd46ad7838ac72190ac075e6b6354d10c80050460ea973d3c1418265933250015c9f2122d78302d3277a4d13a64ebb3e4b1c9b7549d60391f255400f387b265f574900b7b4d65eac2b864b11b0e921401542f004dec4a439817c93bf9277aa80c99cad6a1e6aa4dc796369b07ca40bf01ce4be48f0390414f2ba2d8b (by decide +kernel)))))))
    (s 118 (s 117 (k 7 9 16 0x12ae7b0592cfdf0cd0e8b9e0b2cfde34626f34eb21cab9e1044f81aa44f45a843842cb28781b970b5cacb76c71ab21fd659b0a943b8e4b052c90818d3aad193e54127590d86c90660fc0431ac119a6319ba5a64592465d57858cd1bc668660b2cadec4e7c568c8d31d425a0e4b19a5932620dae5c57836c9a96f6a7459e7d20b5c8c760cbc5868bead141323607d63447aa4b4189643daca6b9ee046d93460b11ac3487832cd664f3ac6680d73ec83360b92c6b444ab20897b5a29d6a91ac860a8567ba459ca8dee04a4b8c9853cd204a44307ef1bc4a0634eab41d0c5689c92c7d160a224f63da9e68608970344113e0755a0c96c97363145e0bb981c96697da07a96e64b41e668b3db0503aaccb11b404698d5224d5a1ff31dd97eacb3c892b31cd923644dde9967ebfc8155683119a6cf34d9ef4d53f5b0daadc7b3657e919f509e1138970369bd7967a846b3711a333daa929dbe5199b32483a7f5e25f5b174590c2b (by decide +kernel))
    (s 119 (s 99 (k 7 7 11 0x3b385ccf248a74bf5b44836e6291e6070a351a3cf003b0cc6a954d17085625ca99e3781ec71930872c9656bf4f9c4f41b57ea05db68174241b8d5e29fe702fe9f3ab71620c79b8d22206398c066a991a68761a54f839743 (by decide +kernel))
    (s 121 (k 7 7 11 0xc921e0b2c5aded7a28c17aa63544b444a86d5a0eb22484a485167eb42473d522e2565d64487988c958bdacd229abd48f06b2c911698b01b2eaa1c86c4a58800a350a5e659a3800a2265900154106c371de62fa39aeb7b242e0362f1e635ee7ef43ca47b95312dcb (by decide +kernel))
    (k 7 9 15 0x6aa2d020bf0e6a14c3a2e32e7ede1519b5ecd3c373018d66afdf942ba23511a1593303c46810abd61901490115c2caf8c0ba2f066a8bb7bd7394205645eb359fbd0815a0d1436d901ca366a74e8b618a48b990676b1cad08d93dcbd4d570c062342b1ac4739aa16fca03a4ade1901e0c33c1cf8a9c99f17ed614358285ca44c0e0ed0215ee64806831ced000da15d16c3318289862244665a279407f9a2238570fe71489e1663406885765b0c334791d6b842e16190200d9416b0c8e15e0fd64acf0cf0f970b99e3c14f57c23730182158d6e319a3360a101aa5c802172924a0fabba599b8db99a817f4c1350041a13d0f3b5d522e0b7580c676b74d57a7e6237c604ed7d2c7b0d88d0bde9f9d6756abf1a0c46336a6d9ec701a8301b17b968ce10aa4c560b0c8be58bf144729131541b0c0663a1c2b4d95a45bf78a6ab4188e1050e43e5a8732c140c37188df6e19e18cdd26cdcb8519bf5f2c5eb5e662aaa4ba2fb367adfc9aa7d477b291a74238f3118ac26239ce649ab10e5de5a945e5cf7aef2034abfd6b4c5d17b5fa7ce8794a9dea388b56e5d0d71c2e1eac35d2b3b7cb7aaf188e87d97141b2c4f5e3986d0db2cdb2c4f4ecb0dbd96ad96ad0d63cf06f1ecff56ae49462b191ae8b0cfb7beebc6c81709970eab01e38a839cab196af4188f946807ca0f574585625f24419e391be2b458bc323582d1055eab82d31897b588d4ce0c522794c4d260882dc19635a255fd317987065f812c06334668172afe046db628c77915be312e8763 (by decide +kernel))))
    (s 121 (k 7 9 14 0x72b109e5973debe58bd8b17ae4f3acd6a6d0d0fca21c51d36f001c8c069676b01b439cb17049b3648970c06e58a5cf81cbd7a660e25ed60350e75e1bafaa86d4e15489397b7d2b94e47883a18a5cf14c8c07258d77943c3258a50b8227c0da9856c931abaa8cc89d4d1ee87a3e2e3b144a4bdf60899d3a4a14274e3c46b34cb7b3e0057d5a2d14e0a18270e336070eb22de4907b583070ac4b2182515cfcb7425a0f148bab24f8069cf030b15a598182c8c154a010e3221089221c663f374cbe76ac4b41d0c137b44e64858bc0bab8507c7004b41856592cf1c89ab252d902f15e285c734f8c0b4182618bdd1170556789a409a120e4603aacd46f7cc107bd0f11a94c9ec331fe58fe1afc6b974850312d0fcb19faaaa3c1eab71779f5b56832cc0c868c34931d81ae723c80259a5bbea62f020f33498c4a86e5ad3 (by decide +kernel))
    (s 123 (k 7 9 16 0xa573c4f451271a307829b5c783854591aa4cb12e8bec81f29812972d32e790d0e25fd6ca0b6793246635a9b36312e4b050502c150f8b61cb9192a3719b4cc66d911ec4560ac5dab12f868a19c0e702c56e2d872c73c3038e46f95a025c866d97f5a660a4b0564ab37499f034cddf21cbe18d785c3ab40bc524dc1825cbc69919a83faecb19bb49ef34058a021243fd62cc56c9d33e1cb95a51e621c18548968392c12279640f1db67c948d07c3a19a78e27c5aaf67e3896e913c6b8e44cb2accb345bed6ae3ded661179c0982d661179e2b31a0b44e24ccf1966ef2ca16238605a0cd2ca1402e0a3cf15942bf8b188f158b98c488982e1978096acfb22912e6bba6d316669d0c7394aa222302629449b893132cdd685a0d0689c3689ec68344e3913d8c6b2512e8b91c25928ffd3b88189966eba58499894d3c5a0992c6b2c8177602342563a2ccb2579ae05285e2b1733ba6c64ce46e9a192e1733cf6f0826e72bc28e3cef6c908c6bbdabc84d3a5c570c4b72c062b5b2273083844e0b8e11393302c324106bb001b7e260b609f2e0d0260b4871582d10e00bc19e5b3178120c809d56f9e28c743c41304ebfa02ffbd5f3853f5223259826998e62b3674b51ba938635b6482b785f0890f004f948788adb2cce005a0f1ce2f78447039486d6ad194ee447d590e8b12c2b (by decide +kernel))
    (s 125 (k 7 8 14 0x524059e54ef5a18c94970b01278e795ea4fb2c05172386b315d2533e2b28392cebf4f52a6b315ed6993ac86d9ec99d073de55a9c2c91f26741f80264a622b5a74305f56267b511165c16098c59af04fd62b49b23e1821931c299fd48d85a604c52a5e2bdad12afa1c55f698b2e0b45070fd784325f8e8659d21e966bbdb922fbc86489e3622b5a749401921fff782c1d241e30cf0e4b018d779d04b17a272350eb447acd662b6a4ca1c87f592f37fa75af7fb32125d1673416ad21ba0d89c21b6c036c3e824fea64cf19cde10bc77da47068bf1973ea2531d1375b0bf5a2d1087f1458133cee5ef1a96669acd16e4da9eaa45a715ed72943a4df3a650e7b7c7b590db27b5791cdb2d5ad3a1ddf5c80914f81ae4b2534c974580c4b (by decide +kernel))
    (s 129 (k 7 7 12 0x24d1db024f3acb3b7e32a272ef25b5ad6e0860b031a416932b563c18e7962be96a49a9997ae1fc10c4b2cdf75a2cade67c572403a2cd4b345aadc5b2dc2ad638314c04b81838704c30e5254440b886ac4ba2da99ab8800d1665fe536d9619b3dc60b871da640f56c31c9115221798974590c2b (by decide +kernel))
    (k 7 9 14 0x19414ebf548d14506e187f9e3c30cde6f8e19af6b15fab1deb626258a8acb3159e6d475aa5afc562ff50313d69c2c7ace0e96e1c56c568b244689968312d53652785862b4d9222f91a273241897f5a2c70cd97811696c568883241b281711e312d6bcca2d119909e872c89fc725d17d903c94c2a6cb2648c162f6182ade9606758660fc1eb67c560a08244d59ad06607c31af956f80b4f0b9c89e27acf813e0699b2812427d163b5ea8ac5ada98fb317d8ccb349a6c6b4f17946bead1536c57998a45a618683afea1eaff2910ecc99e312d6b45038df5b2cb23cc47089f0322ff3001237c56046b60e09100912de46ff2d7c644699818fed1b1897c3dac94ebf524d23ff1c52d5f06299e4334fd5a9f8c4b050ac0263303d99d04ef591f19138a7c5178a81897b58edac9d3eac5166d4911675824529982f8bc3b2c89b65eba4d1ee201226833a7d435c6454ce83863288928d6b6ae33e9b025c0d69d0cb269fafcc73ccf2a17659e44a3b92d22e442565ab311bcd6a36d92367b95efb982645ee50872379b36da45d963933893562d9e237a7b96bcd688cd9c3eb419e711bcd9d9ee373365bd30c9b7167d6e33c89e8f4936e271af1ceebdcd2bc402312e0653459b99a69b772d5c57ca5962fb96ae2b6676a8897e79b3a2c2b (by decide +kernel))))))))
    (s 121 (s 91 (s 116 (k 7 9 17 0x8717182f0d36ad2013e3d7b8d878b1dc2d2a54f41b178a54bbf112daf12a0d70305e09962f94a84923c354381b5334c5f0f0d32d7c235b0e92c746594315b1725e38c56c31caf1752a543e542e5dbe1e1d0ec37d5f2ede07c2d7a130d95afcaca69dfd07672bd481e8de28e992d8abae55a9c75743226ca3484e3d69372ae849ce5349e1158150cc9e38ae50947227899302d9797ab61b2b2d0f2b018355f94e981e0376fe00543c4ebaf0440c4b2af173e2c5e83e10b1729c4cb8160340f12cabaae56a15ae53566944c3179540d8623040f2bc76c0c4b35952ae8455a735a6ca34491be934302e25b95cb551c89e264c112f723424b4c0b2ad5265caf03c4994af1af865962f143b8c514d0cab61f160ae955a836b8180d80870552d8be5700ac38443862e4ba4ea74a576a2f42586fabc602ad822100b2272ae9223570d0fb28783d39925c664c13b789655f2a1c728771e2e0cb8915755c53 (by decide +kernel))
    (k 7 9 18 0xa901b0a059d321a57af7cbf0b2c81705cbce9c2404743474688c29964142bc9e5514f46c9f8d77faf2498f132ea5e32ad0689a108af4c6a5850877b57909dad8f49a3897c5da90d32784592cf332c88dae87a3429bd38e64903ed71a8bcd325fa5084e4305cac10da030dae3e2c92c0162b85792d686993d06f346a4f5a656a973cd754893d0d6431cf11f22ff367cab4ae7c5cb3868fa34c984bccd6f2c50c9e17330486b8c8fead5d26f16c58170a270014de9d9689454b0a02964098b15956d4e562b95ee5d068b9df257a37226ca45c4e74e5616ad17188ead33471a5a7889643c5698c968b893c29a296629b2c5f8006ca14718edc3d7be28c16e4c283b56805eb32cad1b6c53f9d6dd1b75c93dda6b779fdf2924c0844eb9956995bdafc5d6ea95a5736bcab470808d275c29b8c879596729e6b5eb4b2c96b290f2f3570c3058e2489a04b9185790caeb9dac73959aed7ad2cbb1d8295fc212c3827880711cb2c1c201c5e71820170c15872921eb3878fd5658d7c5a136522ecb14ea34ad321e6579e910bdcbbea4bb9b389be590c4b2c96418af40ebc44fb912d86e22b34c376511be44b6a60b0dc4628964341c0c86ab0d28a9f14dc78a07b2c532ac569660689974503c4b2ada992486a9f6cd94b23902ff9811aba5a079aad0c6f99212e8659f23a42f162f74c96392ae54099bc0e29a0c13090da2674f9317c51cfbde173c06acabab14c4d5e70712f125a57c01ac496990eab (by decide +kernel)))
    (s 85 (s 119 (k 7 8 13 0x3f37de596fabb8b2cfb544b1de9fd62b1d09b1365a4b599e377ffef25b1d9452e4c39a6ab5096aa56fab9fe508c4ff28416715b56592cdd629dac86a334ce5e85cf8c4ed6572bc718e6f4f1c44b39a0595a13c472c752c79b2aa5867cdab2ad9679a7f66c65f85965526089a061fa54ac38d8b4cdacb37a0e58ee5c095bbe5096b314d9684c92d7dbffdb92d6bc87ffcf5317d6d2afc713e03cdd6c9f5b5ab9794877c492cabb502e19f31afd26952f4f65c2e13798ae8e991adcb45129cc96b3799ba962715f02278a0f86c91ebf2c52133e15689d4d0dcb61ad3 (by decide +kernel))
    (k 7 9 15 0xad2583b0ceee10783486eb7b2627c24689b5e0e3cae9349d6f64c4ef2c29287819b379bb5c372d3259407c6c91102d656c5fe532d58edcbcf8bb506c59d6b94e4b725b15aed9af53658bb66990eff9c3278bd4fa5f1f1341b979f0d9aeda556682a6cd229cbe18d7258cd63bcd91a2a170da4cf2b457395a168b41150be56e34705045caec639df3fa6860db21cc4b25c00340a00964b05734984b83257278590d4cd9c8990d12c0bc9b8029e57b58e694cf4b632674a434f9e0d32c00b1647cae5a29f3a1fa7150993106d0b1a2a71c987d0fc853b7da24e84c41b42c761b21a15fb3404f78906ee889e5675e1f7a9095b75bc8e06a72f1e7cb252395864340fa1959f354a1336c8e0432293958f3c6430c72b3e761ba502802590d41b4079b2c83e664c6b2afb2498bc0b06d952e054359ad03c4b21a24d932f4791a54a581394ba50b34d8e2bc574e285b732511daf459404b24811bba1584e605a0e12e924ab341a55e1669b5b671bd0725a6dbac52aceb34d8fd32f355881abde64ae9a034a5cb371c8cd2a78171201a2457ce48b953264907c302cd2a7c1e49eac7274872a02e467ceab65f0890a18ef2144e709f2121b3de6bfd4968366bb97236c89cc124289cd8765cad285313a0d93b031aab949ec64cea6cf7fa1cc501302ade696f519f5caf82ae46d99ee996cb0e4156e5d0c1f4a9e3cd3b8e4739cd9679e2c341ca538ddf11e62351bb12c84723bcce58b824d998de1c562992f11ee55b964bd4a919b05a733e63580d0219b05aab941fe287a973fb34395e014cc6e3408744e6393a03e8052c795ad3 (by decide +kernel)))
    (s 82 (s 99 (k 7 8 13 0x2322509324043c285ec70c97c7735d9c38b72cf6ed43e0eb3da25c3942de33b5c3e0ebb1aad938b689961a1708f71281c278bcf2576e4cdacf6a172621709d4d87adaceb72e39c640bfa47ba0f523c2be32e5e56491e21f29eb7ca9e33606871ef6394997a534d56a5a1edbbb42346b11b6df3acab2596e6991a0d28d9cb084dcb31c1749b9ff0ecd7ec61082c93e3b5e3f1749e21eff9e231e53d6ab63483963ddb3247441d20e598db3c595d8ee7a8d9dcfe1dac36772fc67b4af63a2e5f1625b57292bf8309cb66ab02e16f9329d6c2070d5f07f072e29f06993d0f558165b6d50703460b85c74d253bb1e30a723d5b3b60a2ba5aa253be068344c970c860983c12821b2705e36b85302483872bc029b96298ef7b6cb1e71623 (by decide +kernel))
    (k 7 9 16 0x11aa256bdc1d60ad7f172a8b56e33ba1747388752c12e43dc6698cf9631ac53c793704fb95fc4e30db67f1f636bf94103c28e349af5a2f89ef633ac89925c0e5afb155a2b5ef5cb637075f65af7ab1c5924a3e3351ca4268a979cf973be10f719a63e48f0f9d8c6b326d9553e607a921d56c655446833e40f52d5e430ca72e547887049f3a26d9438e78b2be4f2493fc97664db953acf999386572b3bd950e279c9932b1adc7195522e237af2ae0123ce927791711a0d15268d7c47cdeb04d87e57c3654b6cc0d06336325990113cac6682689f295e07c02266952e744df1e170c99f3b19d311a3349b7541c824b99d4a55509b9705ca8715632334c9e56aa7cc976ec6adb2f5d9903609b9825066359507cad5eaa06e57cc47036a94ba17a9f4a920d0688de284ebbe65b4e88988cd395e4e75d0995827cdc775c27dcc857c07259aaae47ce0bf4e5e495c990af3a67cdab19bb79d524668d6a4d0b65cbe165cac069f3426035135db31b74cfba96e3eaf94421d32d7bd396034970b0668cd23ff9f07a439ddedd9ae7eb055db25b002ed5cb8799b5921c9930241be516adcb86ce84cac521c3e7b59562905c1ca4398375c102f32e503dac860904f0c182a160b2f071dd70b30f9250f1ee6e0c38e36aeabacc71cf2525b1457c9749e00457b0e66a02531b96d5f27c0108c5377da81356e3e2c4b (by decide +kernel)))
    (s 79 (k 7 8 14 0xb5ca8cc1fc9b26ac6b33c66723c319f20f1be296329ae7a2db13ce105a7304826c3609566bb4399a4881c7ac10e3d0cd19b44cc835a738cc7704b914d1ee9c82a272a9dcc98d7ca37c51ebb19d3053bdd7a9cbe1b0c57c5752d396b95142bd49a35ab42c66c044fa8f7439bcd48e5c165bd42f6f0a43bf98e708e6ad396d4e130352e5ce8e5f0dab1afabe563da95ef4e73e3aa27212a972f94afe4f872ce999334af73ee57be50fd79ad2ee74dabf488c0b05cf3e7ab5331b80d6b03e655d6439c0bbf2479f510e0625acd4e1cd19a14f2f3182538f5c64c59d38e7fa47bd9fa8c2939c8f0cf1973cf9638c9f139c1663428e78f215ca067c118d6d9aa271b2e79d7327ca200b862f20e79f20625ad3 (by decide +kernel))
    (k 7 9 14 0x4b5cf6399735b97f566774f5216b98aee30514cf72a8499dc2332260e539ce98298eac875993c1e95cb25115972e4b04181a0dcbdcb218cd46f790a193ea42b08351b8365e78c4e5444534e6559d6092572f76d91332371aed838ad72e332b446e3256571d133a7e9bef2a1cc56c124d92be69364a89b8eeba5cbfd4a9afe5c2231cb31d89586e7dc52ade0879ce70ba30c6e3326290e41025bbbb3841071abc553cce0340b2b45aa79f371f5635ecd4619f148b88c769902bc9c8681e1422ebb4c9c532acd2f5cd2f5c8703dc91dd2f35af42227e9ba56723659ae14bbf0689f0cbb24f975a2493e7d58d78bf4d4649f2eb6a649f06b8a6e3aac928b8c39246b8ad148b9900bd4b5e346942caf54a1ef96bcd28599731b964348bf2d90d756e3618ed2bc768138f2be2fb207aa99c130f58a538858cd33d678e9c42ecb41a672672321a87824bba71ebf513b8d26e5582e435b8b1ccc9d650bc80a6e598d872a299ef0467b0e5dadab93020a32c8d2e6cb05c0c4635ad3 (by decide +kernel))))))
    (s 124 (s 91 (k 7 8 15 0x566b3c3361a59bf046e44d66eadf127adfea85dc61360635d17f503d8651133a739a129d213a700bacb9d0bd130eb35c4db65b9d0ba3bb668e3a2f2b22c1237f258733639004f35954371beac3ca31fafa9569cd69ce68912135433c91c0b05a0b1de891ba3659135afbfd515ab2c4e8d923f5b8cf303ec971c7679865c891b98e8b6a60b48b82d139d305a4590d87e99a73c2f26ebeb73d972aaa8dc018d727471d1795b16134d48fe2026080ad2a9ae865b46b026c94e11e4702eab0daac5a93ea84f390dbf5c9f54e3468bf55e1b1e6d370e38c8f05fbda68708b2ac13f92ae888faae6bd4d70af1c95356e93109ae61b6cbfbdc70973d1795c53 (by decide +kernel))
    (k 7 9 17 0x348246f0e761380b6c27089dadac268b2bf660b72f3a6459a411bf28c669cab1ea4af4e6b4c16b5720c784ca98b145e56c5f2672634e10d21af348b99149a83a799925a52f2b625539a8d698d7a9b09c23cd29dce9dd02d5029b1ea75361469cd69e56e580dba69a1c2be888b8a64a7429838d6291bc899a6b2e26fa26ab496ab65644ce9be5459db2277afdb9d117c1d645faa39594e938304f0c5204f57a62706c18fc6b4c7255e92221b17495ae4b6df06bb64b55fca319295eb4926034ce57ad1c9c16690e709200351b9d2e86b25aac679a1ca9e4656b4f86e5ce7ef9205ce55236cfd59e2ce0435cd936d1672535d562366f44afcae0f11b833495f978738a74359a740b05473be4f4b87b8da39a9c923af2b2ad564e9b72f3187166d8e8b5521bc086f09a635a34714c107096a73cac94c7372665fb5a2c09b90d46e4ccae81d72b271acab9c9d490e4aba2c86a24cd842da190d2ae35a6de10427ecf3309cbb1d8bc152f0cc6b36546b4e644d66a7792e5782285f2f4e655ad372c7681e4921b3dfce2b609f0c6b748d2e70f4db8df3821d643486e031b8c89833de083b701d7254596d5a4172ae46aa8813a3c4d82e35c264735d5603 (by decide +kernel)))
    (s 91 (s 130 (k 7 9 14 0xa895ae2389a808f84a376aebc12ef84b4e2ba194d361d7ccad756b41acf3c3324544cf349aefb30ab8266b4d85de2b12d95e8828e39b1a5cc6b13e22712fc66b7cf6af25eb0fa4b6a052c41f3a18e44b8acd689e0a596a724832ce50eba4dc0242332c0bbc9adc2c67797a7795ee204b65ea1383d789683e4d648b80a1aadbaf778071f244b456be8212d7567cd86c5c289e16140bc19a9dee0090e27cca30d549ba5a9f515cd74365ad78337d0f9384a43610c6bcdbd79ad65f3d0799f67d4d74309b8f96858a4a68b10979977f2fc9a7866cc8625d56ca1ded59439b2dba71c3311a44c522c87f2b61b11e2391cb0fab12d720b0cca7a8c36e791663b48ba90b11ee4bbe6447c9f242c4b21d2483f45e93738b9f2ead3a6aa84c0be49d71ca961cd972bf260fd5a059d39552dc74942097c91205aa765d3a7b993e0b45ae7ccc9e74e0e98e60b85cae84c2c0b8536f25b588ccb2c9ad05b3c366b9719160b4eff57196f56a88d9e2ef76a5ac2e2bc571c9a3e361beada68708b557065f8d1af3c4b2ac169b7e52a166a91242c870944b37f246725ff3e79b3e50c891562ccb2d4210baae6b05895224c5f59257b9b0bbae446172b088e88eb0db779eda2dc71582279a4cbcc8b3a4ad6a913c88818b92c179249a1aad44af752d9bc5586fabc59dac5913c5c19309a0b242332f9343a97bc2d5ef24c3eb54d0dac4b2acf9c53 (by decide +kernel))
    (s 133 (k 7 8 13 0xd225f7a13c02fdf958291132b5957ab1e398ed4476e56b5d97f7a2adec9c1414f2ae2f95a5cc54bab61fac54325956567cd8b65018b8c8b9a568ace868003f296b059cb1e44d031f112c77b755dec88bd7d6cb62f9402d3cafeb09a80a6ad14d82635a24c8d29cc0b653afcab4a18968b840cb681ab57b96be69b6d42cab61a1325af58c171ad1308d6f43b4869932ac0b35652ac4b2da01c117c40f41d0da3a123764b31ab2ad867cf8bc5040fc5d2cf9b278b2ce16375ce996499e560a70d27cd972b719adcbf0fd292c40846c93201a6438a5fd3978b371ab305a39012c59e1b735d2f171f2aeda1c9605bcd6be849ecad7d071e5683c44fc5d3cb2b40399106059a8935e536868942f2b2aeab (by decide +kernel))
    (k 7 9 14 0x4cd1c6bef54e0a2f161f7bad35b571fd765c2ca8739531aab8c1c5e0a05a2c3a2e193c069574705b2a1cd38abcbcaecdc69cc1a2b31050e2b05a8b5c7d7b0cf9b168c17012993ce906398233d170b9c16f260839c253993302e1ebcc1ad71c3d7b8aa6790dbc4cd609c161b5d345c4c16c138acd68b92e3c1b044e605e0fb28dc062ad38a4399e122b69695604d143c5735829561ebbb1404833e74305bef8c25af466397395293926d902e40a6d0cd98d755b2655c68c26af9acf9f9b2aa11b3582b1f547cc09d0f52b7ea414aaab3e413bdb24abcf804c6bd9a834fa188d073ecb246b4e7c94e38c0b1dba9c5387ccab4499d129cd527cdc689d28b61f16892dbaeb17d5aed9bf3337fdeb931558e7898f5cd567cd061363bd522579253555d79f32ae0b1cf12debb593f7a22c92eab41def788db64b0ac37d7aed63ea8c9956d5f27958bcb61c90dbe5d530c8666b558ee80f99d35582d16977fcf9ef9aa674ead76dd7ea82c39daf5eaa67c1663a2d52644754ded0232c8f2decb5491d52ac313592d62ebcc473466f5490ecbfadf3d786d54cd754c325dce9a2c7a335c1745f0de245926eb438db4a766cdd334a932e73cbd5973302ceab54b1e56efddb2360a19c73c6b37c2fab3262d13d7994d6cb4d9c9167559f371c53 (by decide +kernel))))
    (k 7 7 11 0x253bd54f947122acb2b7951564f804ac745e67abd9fc5277bf5dad5453337845635c96591a2cd9f46b8acd325d178d81bc1b38de08df438ac5237c96b4dcb6c89e69fe51d0b112b1c56593af62ef4234d1d0ac08c0bfce09511671ac72e2ce259978b77c5f474cb372582635e6649c09735e2ddf17e3f992b18e609e662b1ac33e04b72eab (by decide +kernel)))))))
    (s 99 (s 119 (s 118 (k 7 9 13 0x4389edc18a866c745e24c789d76596d0cc7eaadc598322c06596be899406cac00e45a1649200b7101f8f43373522debb5c3c24cf058674eb7daa0ca9abdcd7732c3a16a7192e84c3d06301f0db388a8968b17bb32c91f65ad64b05f861982eb4674ce0e3262864b478d603bca5f4dcce593129c5eb98d09bedf3eabe67122a64582daaf99c48ab82d03a519763d1b966903ca5db8aa1c00d62a877ae87ca018fca01c8099a74b4acd633a455de4a9cbacd1cd20cd06759a63207a1a166af9422bdca1201ea2ba1c260fb4b9635e2e2913d4da4b9a0f16c907b9ad7ae84d28ab61aad426ed2a6e7e8cc6f9c52859b642818cbf7a816687254a063af96ea2cd08ab6ac9632d5e12b06396258d3c48d703e252bd485ef46347803c18cd858fd923f463434ceb85ec816891ad868f761a1759f0336c745a53 (by decide +kernel))
    (s 100 (k 7 9 14 0x3728933d1227f180e123d28d1970d1c699323f1a166933db36592f801b97b9a5220182dc391e17c3f7758ac8b052bcf67a24598091a160a151417fa16e0f9c0614f58168b444489b12303a24324598daa2247999f2342f17ad4b35b543992171e066cf65c58378091e0f5756b9ced1be478744855801e28921bd62364c9e9506c21cbebb65dd9327d5a591a3cec795ab364a0ca02d164e2346bcce5665a17c325a38d1d1a42b86aaa5f802d070b5ad56460305b84c0d3870067d8dcb8524df346f0b0b63af845b9293c40b281c2c8f5521851b344a276b9d66c7291bd7a324bdec9ca565af96a62f63b96ecdf984031dac7acb1dcb59be5a5759421abd365efae723d52501d976b94f78f3a1a05f498f95e12b11da633a38ce57292129638333db97d8cb9acdb393324bd4254ac63dddbc247d1e336f843b0feb2488faeec82f7205c400dcad2ba1e6d90b352b1aceb6c8cd52fca578ecb2649d56b9fc973d06a40f8e8709e4a139035e2d43ddebdb7ecbd7dae5cc1f1b0d92adc56a03da95a59560e9eadf87d91ad3c872b4b8c3a513d84af1e56858d3 (by decide +kernel))
    (s 121 (s 116 (k 7 7 12 0xe4bde342719ae463c254b31e295ee49cc86930af84b913791c246b2499d38c344ade274e01ea4c3460335ec90d0b5d4d5a4709044ce540081ac48abec8d09157bca3acee659e2674d0c372d2bc53526634f903c4b2bc11bc48870af90055b0c56ad68c2be502228956e45cd8fa1b695f0982ca6b1dcb003589033 (by decide +kernel))
    (s 98 (k 7 7 10 0x2722729a8795759d3f8c5c5727d943cc9b0dcb1513aad2ac2b84f658ee58339495066c9e55498765dab92655559ad39233b572b2f466b7cf3a6195d2a37952a7e78254c3b5f0e58d603 (by decide +kernel))
    (k 7 9 17 0x25bce9ec6b0e7234e4e72f435a40588f130905cb61e24a9e35325dcf61b93c52bd16b1eabfca84c77a7a4e5993f56bed4ab52cc6aa8c557e7e78b092cbb4d32c342e142f62f9cdc5752ab63b2ddf1d9a225c3bdbcdcb265d0e4b586eccb28352c3e1c7372e1b3c6466bd6758ab9e37b97b5a64d0bd8857c8d6a598e0b2559aedece75aac1714b1ed5cb2ac94ef24d8e1f96a092f598d5752edd1b95ec385dbc285ec70dcb12dab8cb920f39bc3021652fd50d7270d55fbe101685c65126159a014b96f588e86f953c93b484b0e52e5e150e11e426bb8132ba39d699ca6ca1e11e76b95d0ec2172a33686e347985b29d782c251a24e6d0ec623c4834ae5b9319a64ef233499b1fb3a3c2e338a4de46c34297536974616cb4eb050a488317b9242ad878942e80161b97433180e1673b5d860e24c62963e56b348980d93ca0313e047e58385ad779ca29a6901e97ca252a2079de72f01a363f2e949808d785ea6a6e291ef595dbcef8a078ad112d6f659ab61a2bdc0b2f6582f5ff0789d0c11af72d4204b3acab84f064c8e56c14ad56d232e8431953c409a525c7bb2447437af12cb388eeedff79d11dcf19266361964af90991bc4987e372d2b359659f2b42386b65a13353a329773561c1784a344b04acd6cfb5c252acd0d09a518c126e0d0e175aefe776a2ad870b6a9795795a17b9c50b755ef0961b56eaa1084625856c9ac91dc98177a03483c4b08ee8b46680dea466a4dd2bc4b05198e95285bee4a98ed5daf853b9625833 (by decide +kernel))))
    (k 7 9 16 0x21aca85ade895e3022e954ec9b522ed64603c5eb0675942451422260304480f44e948d6b24809ce9f97a1655a2648951926432e4669d3d86e5b2e2a3742e94c32543fabd18d3905e2278ae56bdf49699265cb28565a0d15d6a11290b2adabb5dccb2cfdcad213e4e155783e4b0e5fe30c2d470b958539c3d0d290b15a81eb11e2e12cd47cbc25e78b5790d1afd395e963b507dea086a0c546ed455a136180c2b35352536ed45cd83920e6866a1e4f097203b0cc7cae425d2ad35ee4a77ab501a73067c3c6c7f79c459a8b1c43498ab68724c8b2db3563f46f385b0927c3b4d65b69de0ce47a97ce1056bdf874b8de6b0fa531bdecaf7dc77e9efc2c2b118a6c7e6b71ba920f35b4333f964378fb97a93ed3ac91e43786bcf0bc48ffcc8ceb01ab3d513a2646a744cb0faabdf09ab454a4553e1e1588f87b9e04b53598bcc4f635494128c7e5a3e7e0a9abc13aed31fe7bb812374e6c4d952b6b90d2aebcc598653813579f0f0b01ad7ea4bb97ada7eabcfcb4523e41d6c0a68b1d69d48f73e7ad7cb95b912deb4aed4ab905591a9c0033a2ef20e0d40a8968c2d51bd6478387e551957455135d8f144d3333ca60f13a701319571561e33591689a064b19f006597271ccf60169164a59a6f6016d9e4598ca9a2479f187d91232e0369999cd69865ec665a56eb5421a64c0847d83c9f761d6497d9df715b2f82dc3df323f99f09ac19b97a3 (by decide +kernel)))))
    (s 121 (s 116 (k 7 9 16 0x13287a64bbbdf0aa1086b118cdc57ab2717d656f100b1d7bb96c4ca6f6492c3f2e0b31a22559bac9448eb65ac5c12097a6092a715924cf620b046f4190cb275ccbf299ec416997231ccf85d66c0940dcbdaf17af300989264b89c3cc6e4cb6f976e152c09d96c931c92c3460e566382c137982c4fd963e53975231cad8d06032cb5165cbe9b9463dd7119a44f6df17ab1cb1f28c6b34684eb34ce03e5107461cb926c4d126eaae435f2e5e7798ca68a3a304c237caf126726789139d0d724e0b25865adcfe69033da57aac0e0b59a59867052dd98f4d5c64b22cd08b2f588d96810a8c7472b80aa6316ad68526f484c4e12d7d2609498ad42c17ac79e28d62c0f2ac6e5c56959ab1ccfcb60af12cb3ca07b1f97472b5a98fa0c60912d49b33e504f90b199dd65b6d60bb3379acdae62c2ded714789ca7ac4e89522da9594df2de8c6f92bc14ad94bbf540c4b21a240f2dbe401864df28944e07d57752be075625a1615f258e5b60fccb963598d4ce8ff287f6e04f923c17e92a7223b0f41737c91e12ae042e5a9731af9723ae8721c16359d7caeb05e16a549b9dad2e6c79573d185c5219ac3d1be60f2be172c6b31a2d72f1354b8b22b7c91caf80158960ceb696d90a4f54190a745342bb5f48d60ce0b41e2e2856aa2dc19e2aaed78a15d2833526ab22d3e5ed36cec797690a167059576b09d732f84a47ca882f6bb5066e5fe4aad457ac491d96ab2952d868ef275ec6565364f6972c6b01a73 (by decide +kernel))
    (s 122 (s 100 (k 7 8 11 0x466849f590afa91591e76cfc6ea8537af0a4b235665ccc6a9c2855eb15f2f412b82ca6b37ac9177566775bab963956fa54c2541e2c391f8e3341f322f2a31ac54987b46b358bc798307f8a1a572a004e0d0deb06949820b98f216243e3a1d8ceba5e02b78f8f8feb149a63295758530dd5f8eb65eebb1238ac56d922f15a8315bc3750ac952bc6558adb23ab138bf93a7ab7e18510d0b (by decide +kernel))
    (k 7 9 15 0x10913eb3592277582f9fbd090592a70af0a6758ad13a0d2ac86592c9d7326734ce85e0bac89ce69cd9e685d418c553985372db367eda473a7aeb360efd4c87beeab245ce6c8cc69b7878551676311ab34555ab34c9db3200b11a0e1614ce24d920fdd1d7e5929ded912c59a658f6a2342cab25848f7d49d663844bd49d0a4798a42923338a497c625f970f026f60944b51cac71b92a1462fa0c62485e9478e35f99811bd7a984931091ce1e38504685b974325f3d0933e0ebc1aca470a1d3a15929fc9f2b2a63f2f13ad5988e1633a58edbbe4b2ca162916cb2859cd878bc7a542f1f967b728db6bbbb22b2534af334d0026c3c675956d36e9441fd58f8ca6a8ca41f19b127a922b8cd0f19d72aa1e853e359dcf9613e5bd713953bfc940ed7ae87598bf4663b9bddf5b8ad8bf8713a085a36a3c8ad53ca63e1b8d32fe312dcb4adf297a120654429a295c15aa5e87b5655a0da0396084f16cb41a5de78834bbab340a3748ad21c9e9b4a9869588c2b71a4be37cb052333c428397e6a2c48c53478485375950a741f99a64fd0a3b0e583b3440f12bb0d91ee97a33052ac133650429a15b832741b931331a3c69a2382d944fe3a19d6aae5d96bc08e4cc96b273aa562e552ba372e878b555cb899ad73e2ff1a34aed4aa13233a9563f08a85b424b2a72c2998db2aded68e8385bf7da9d0ad72d89c578f9c28ab42fd2220f84f9f252a758164b2722e4a87c82ae94eb88b0e58534e603 (by decide +kernel)))
    (s 125 (s 98 (k 7 6 9 0x2b3678579382f7e8d069dfd98bca8859ad10f5b0e54459f09971e76ba20f51ed60c242b89ec98739e630d1ca8a8531ac06e3516da933518a93791833 (by decide +kernel))
    (s 92 (k 7 8 13 0x36bba5dfc43d5c0e153c2420629ce233c943d4738cc0d645e9941f85268f772e4935624cabb6443ea6c70c97c6abe744484be32adaae8b271ce76a1d52610bc26c7c325f1b5622860358e24458f0078534abc012715d24ce99127c3c40694ff69a8d666e34cb98fc695ba7690fe219ef493a8e6aa57e3c3b235684dc6b65ab4aef2878be18bc870339b4955b260986715c2482179179210341d2c04af1a936c8a63ba13bcd72392385d1036ca57e5fa91d0ee3692d5f0f948925e351833 (by decide +kernel))
    (s 89 (k 7 7 10 0xd456850ce95cadeee5c4a6d94ae6b835692b4a5968340e94ab52993391b6414a6ea946e5662faccd35aecb35452b55b6dcb894c99b0d11499e798a7c08e46a2672232e694c6b1481132810baabb70a0136e77b5071d0ba50f38ca1784c734da29f05580cc76afc6ce1661071d2912622fe014c4743 (by decide +kernel))
    (k 7 9 14 0x9ca576ce1fe5c307f525751d258f654963dd0d6d929fde589b278fe079f97391a51a5709aee0491a233e78d6694aea3b18ad41c0d36dfa989ea64766815781a344b0d06ba851098134105a64d32325b14c3f180e57c4a8129317bd3d18270f4a1738cbcd91b0d0ebdb4a915ea58bc8f43f3c2a1bd699f0978f7061ad8357a4a7178f795af5d5823d1be41b95f083761c6db00cd19738da954ba2c64ceb35941ca831a6bd685e3bc3041491b73954aeede142e94f2b1ca80e92f58f36cd9e542803c4e25f9e13d623a1c295e0252a67bbabb306eea099e70ba1d9a5352719024825aea049054cab75218307e8fcbc4a8c6b3ac954b8df6ba395952e7eb6594d42ea06b0a7a9d3d2b9389acc327d99383652a4cd8614c06f91bf47cd10c3c48d217727ebd92eec76ae96ab69153327eae442ec755f200f5230a785ccd42e0d96a3b215c12630c89ca753d961dd3ecc3633263cd33e39beed42fc3ada3507f0727892a19365ae5e2b805391c65b91c2638d71a41b84afce70b55ad82fcb4dba1ebc480d09be4058ceba19a857f5748572672374b8dd3f59d67696bb24ce901099b0c96d92178bcabb2d8bd87a35514f8f2d4625eba1a56ab529d2544c91d25d6efd4a56d715c2d2ad9285cb9cadd795227c099b0ce6c374ca139561e8c76c285ceb14c8e86e952ee952face43ad461cd83ca9a8c6b066896bdd549c2407334ea18ad560949f2c09d0ca6aaf9291098f2154635c25092b0439be58172a7a312663 (by decide +kernel)))))
    (k 7 9 17 0x36600a7d204b1e36adb3f7f014f802c47895bdb255c04af950f8b562d42cdb2a4cabbc9deeac3818332c8edbaceb1580d00c959979bad082b29acdef3759d0339c89fb2a5d0f2aea6fd20d2aef3a7bcdae2924b41aa4c3b2ca6c91d68c5478208ba39abecbea5263580ca6caa0dc6a972af123403067234e76a2a778b376a5cf142fc961e3315ac9def12a4c09ca9df2547550229fa3ace24ef789526b5b566906e2b2de43e6aba3a9fd952a3893151bc19c163912ec7248371250dab41d668f4356f63d04aed682b2b277948b585311eac1763d7784d317cb355638d413767291be436d46ed4c3f2cab55a0956695d12140a5361c24ce978207b00acf6f085ebaaab391aad124176630d29933d581b93a9ef0b1e95f875b137c956234cb173bf92c34a7431489f0f444f43041aa67b781733da77d0d298d685a6429f3b7850977cc1019ca76fd5bac1be2e20cfaf6ae849b5683655a414765d55ad2b11a65941b9ad523509341ea6ab1609ee52aabcb0acab7da847cbd177dbf14450df269b3ddd03341da4d824e1b6d6632f0d7b977363a50bcb4c9574024c2b8189769dda04539ded5ec8d03341da8d0b0ab82e932b841453856234e643 (by decide +kernel)))))
    (s 123 (s 125 (k 7 7 11 0xd3ea25c834c8127e28e94061945c9e393b4d3219c4810085e56596cc1334c8c19f0c182e37da44b819ab664be1276cc9fc201d211ad1635aad179ec62f0f2b4a61903aaa1fcf33817a1b24c8c12d5147c130c90464b02635c2d8152552604c545639d0c560b8112b1506625893 (by decide +kernel))
    (k 7 9 16 0x6551a25e8ca04d1252c7609114494de60c0a24a328968cab4d826892809a24a606c134494b4dd13fa609a24a026892963b04d1253798302892809a24a5a6c13449404d125303609a24a5a6e89fd3eac13449404d1253798302892963b060512501344942adb28968ca6512d1943db6512d19455b8e757b04d1250134494de6ca25a32ac760c0a24a0302892855b6512d194ca25a3287b6ca25a328ab71ceaf684c181449404d125303609a24a5d6c1814494b1d82689280c0a24a606c134494b1d8f6c13449404d12501344940fd826892987bbad826892963b24d8302892809a24a606c134494bad8302892963bde74cdf9da6d29441b478377c8df47a5305a0dd283dbb4a5119d3305a0dd28fcd4723d551b1dc8f07d511897ab08334ef07fa91c2f11e0c1227e5029ccb29c04884a0f6c1221288ce999653994fcd47c3c49f766e13473a73e745acd5db951cdc68df63bda6c6fb1de89f5789be29725a3c59ad75365d19cc16aedd1e1e9994d66e13707b93afb389c1d16fcc8b45e1fad853f803759b475dab590d03dbbd83ee55b2b7755b1d17a3068f34ad151a68b4e614c94ea1f145a539180e1596070a24f548f8cd615d282402e8a1791cf805ad6835291dd46f573941a24c1f5341a94126735da078965533c4481224450bc867c02f29f99166bea0129c8e36890ed33c80171b6466a1599f24a795f0d0b (by decide +kernel)))
    (s 125 (s 118 (k 7 9 16 0x6daa715766378e62fdac336765b17e0e800c55b83c154bc8e2b6332f46db64f55a190a2560335d4e67b9c240f24f520cda2e715e0e66cf7620f73a6c93622e6b0474b53cb1e64b4eb026abeac42a01a6d7ae2ba18ad1c72a5c198e54b92c17b58d709948f73aa3d822c528ae5c8bb084dd64bb52324a954ce7264eab6ab07bed21248273995b084fcb02654e540f2925b6951db6e55ebf9c337dbc9753bcd4aadda52809916ea43526eaa0eb0a62bfc154a92ea4e569b901e60364b9d665e8cc6d90200a3ce52badf0b6825112edd2bc13e18d685d248febb7ca99f6701c562a0dd28b7c90e4cace031acd2a004ad3333a6636e0c872a6b07e0c667467a64c763d1d170bb085853a365d19877aaca8e3982568d32de04968e8d49c2f93d22a36af13234798385f0f59cd41e1474592c1c53e1468af775a04d16c71cc548fe9f1825458daba18a6829d3299d1c321ca62a334c02153ddb1c32cc63952ed505e2a9b813c695ce60251e4ce292192d6af1f960b706791cf8f96cb76a2a10d460cc4b (by decide +kernel))
    (s 100 (k 7 9 14 0x12c2d8d1f260829aa70852a314f8e7307f57270f51a5a2a8218a8ac892cd7862981f8c6b74f9009ca0d83f2b951ad4695b25569911639e0997ae65a321acd93e070f1bd7c982f009c1827cfc0358a514cfd1c1ea304db704997e00763119281cd4298a8ad8de8d39522183c6fca51bd4f329b97ed64a0392c19565a45a8f86b1304654799c3d43d6434c8abb7da1ee678330763d19d75fd23a6d9a70a35dab5379a47baf8ecb4da035bc96bb1778ce9266c68a3517e510ccb254a04e908cc926c9da6a5795f8f8685dac8bcf8c5a501d8e2b25f0d4c56b2c7dac86aaa700379abd12a8f2b92fd76fc392f8918d30818e54e39219a44f95630a74b2b3b5d9833db8792116a38cbb1f91983d169d5977660d462af590c10596996a383c183e960f1e19783b1e8e8b (by decide +kernel))
    (s 124 (k 7 9 17 0x15a3e15d345e272a1706f588c56b3a742feba186434e6e3473a44565acd4ca734684c9682d92e40b965a305b95c28d7e5cae250be178345ac79482db6da92e6cd7a315bcc8286f95a8cc68e1c553b8d60b70e43547a3d4d128caec62914e8c1d9de84e4a75c2a17a990e36460de946a7966b1cd779384dc3a159623a66b364fbccde73647a322e9245c96a173ac862909b1de460d458cc74321b07f552916162982a24e28c16937c0b7d2d29574371aa21241f91aad17a320ea1754d09ae550bcd373c259b29d19565d2e0f1327a188e99fae1756137f511946a5c2f4beca979a39ba77e10dd3bd684c26e9d46cb5cbe9e47d9a2c8b318347560edca7aeacb674a3579d1a7782c7255479382d9ef432b05a75a99af5323d198ec603349a74f22202349ba79094d3755a43d1ca74889802d2a392288fd1d972bc34f3b62f25626f4e9586966b17c14aadec4c09933154222efb6c1148cea866395ea953ac978e8592d179b6974761c6bf34b214922b2c83a034b366ba009933a5b12a4590a198f2b4ad928b35d254be9f5324d3d57f132423c801382f13ccf5d1fccd363a4e3a2c9c100f12f5c5783682d129a92c16458a90f478309a42c60d5ad2f86634c99d148745daff70067d3f3285e6b4e459a50b90d39833 (by decide +kernel))
    (s 127 (k 7 9 15 0x91ec433b975542f24a57266782c9426d82085e418f867921050ad5b8db29bc4667d48f1123dd0baf33240b1e0e94533599d15c6b570c4b51caa171055f2a68cfeb204f84a1541affe0e550b88727146322fd60f2ca17e1a285d4593daf551ea85d4593da5e6598190deb14d11cd3252e162b228603496e0c2e550b882af953543a66639513caa73c44e9cc2c86a8d158654a4a9b973da64d170b45b2cec8255a845e743319162abcc3cc82b22868b37c0ec6434ebe5197b9a04f56a7230f2a0b21ba9a1ab7af37230ed56f5ef35e160d8819f30192bd526692364b6ff2c95d9b4a32aeedfe79654664ef34dcceb36cf339162b4f9b93e1b35f868f1eb8ae19c2fb73a1a2cc70c9b5dab933b953cba53380d32473e3d6c4d66d65411cf82329aa0ebb5a662d5e10cf87b48f3e5966b60999cd50f5433192d1e766c779339f2c00dea8b82c54cf5e11c48d77695732a6760818f8695bab1c56c9d44d6435bbd07532167cf02654e018da1874e4d7846a518abd05190d6ef4272f932654dd5ef618ae015b65be6e436f9ed4d66322d3205e06673277b563d008674ce1f8097eaaa24a3457ad39a1321aa794a70c6c321d266f4cd57c09292a7a99acc76315b874e0adc3a73dbdf339aadf0fccd1539b58ad324a6e9ca5c9c168a9c46890bb920b61fa90a3fd363070321ad7d825c3a7114ce53fb1ecef9a6539b355903064354f82cb68df3e67eb559036b9acf9833 (by decide +kernel))
    (k 7 9 13 0x10df3bcd4ee7cecf93b64cf43a4d776a1d19d93e0c69f34e7a905aedee91990d02153f2f96cb79542f137c68cca8a30035aaa285d28f8ecf97cf65a2d33a174a3e6d673503acd78d39e5c2a1c26a578e72ece5dad39a8c4b6cb6406f56b94a34ca4d265091f2952c899a7b0e1717228ef36006f59598f94ceb37c66b72f21d2b0c7ce6b48795a8ed69247cadeb12e144fc5b225c569349940cf23c5b644c33b27c6c346c6a255d7990ec68ad5e763afe90f1e5685b6df58ac5529862b64d41a91b8d8584f8daba56bf070ad3639daeded96a6d5a8c4b45469e4297c69cc19f0ed4fbd2e12823f17c779423e62379a3427f3d0c109b8305b8791a6d13d0fd6809e886bb182df3bd734d060f5c474a3465e2f3739b144ce4e398a9035fed28ca9a2d867cd76f014936c53d59963558c8c0723cea3e7e312d2b359ae4cd516f9f5438af0c87f34eba578c4b349df45ebb780c18e5a883aad6259f306703 (by decide +kernel))))))
    (s 93 (k 7 8 17 0x553da4342b1636d0ad5e60f04831b6da143db21a473e05473519652f21aaa7cc19c8e17070d12b34818e8f4a39c221a56ea9c3e11f0f0ac4729461f794e56748f84efca7ce46035662a7df93ab4333a71d44b5da2497966862321d8f6d778639f7b485353e9aa246ebe7750add44e7cc4886a4c86a20c5da9c0adabc486fa6170b3e61588f06b5a241b82474a12097c9c0d409a5df0f2185e24594ad54199f381a8d59b2be0c6134f88dc269f2cbca4e60359a7c86f17a2d16e4746cb82f72478ca371223da9f35ad76916cbb48592e47e34ae8b6c99f291129ca74975766fc8af9227f18a8f7b511e0c87aa6b7c7c929b2590c4e7b5411fc1d74a99f045d1795a53 (by decide +kernel))
    (k 7 9 16 0x37274f4123508f35947cc1a0b459a8d6a7d4c16cd651f016cd655a4f9f53a660b5280b5292ce36d15337e60b48f35aa95f2b2a6883e79d09679804361300f9c16093bdabdc893f7a2c199a494ebca4a60904b2b5aa8940d2b21b279d24d6bd6b7ce1129d67dc4a068cd22f812c722b63875a73a2c19caca9df83f0393a96e8aabe356795a5351c8e94121ab590d122411ca23cb91c86ea88cef6b5a5146a35112a3a242b1186538594e3576a9dc2f11ad65b728ab254a783e1b8d1e61f87a2b5c3a728a6bdc90d4da8cc98a4cc6984e61e636dfe8dda9878365be5c96b1ffba93cce339aa2cf9a2dae1d39b2d6661ceb441ba77a2db347f9ed98494fd39d1f25de4db90db38b33af2b45ea500b64fea68a4cce68b4cc168175a76eab872be89b9d87e67cc8b25a0d0d3937a3e7e56b35668f3d4b33c1f0c52295aca8ceaaf992251667505e0dc8664b25c075f8e8b8499e8bcf9245b392f8cebcad54951b92e0f0b45925ad170f59b80eb2ac96784aac5a92d14eba2d39da40bb77559ae046ad56c7b9daf8794d92d6b449d61d57c6aa0783139956aad7aad8e067ce4603 (by decide +kernel)))))))
    (s 117 (s 95 (s 100 (k 7 9 16 0x798c9131f4ea3d503e57aa1217d802d5200a94b62fd400529f55d4df3d52a78ed9a056cb63366c20683b5b3d6bf30736fa5696180e464a4413a73269102f2e64bf56790debc2bfced4e6080c0ae79eab6db2c185cf4bc546e179172261e2857276f648577cef6edec9c05dc2bead4b04154a0e79e2a1cb9c0c925dc8692a17b4953c3b336a79970d9a28171efaaf5c0823bded976da0c6669cd87a32188d11aa3b14a2a42c3d71e64a41eb88dd3d4a2c62df722dbc86838190dba10d7a647ec812e9411f2a05c7b884e10ca990d23c8690d87191103d1e27ebf1754830ef6a764d8c29b976af4a4805186d9522f75d8615c258ac70a5dcd83b4af625e1b3cb0439c9138202c6fcf4b02cd7ef53a6587e4abb062df2c0ab0ac36d8c29e561b42f84f257b165763b5fab3f688eb34f25df48879962e10539b0c2b02f3217e6486434dbf905e059e4088e4342b61e8d52c71ef89daf895e7135865ccd728536c0519363f4b548063df355a0d4be2c46825dbfdea7f5016391fe632094077ffac36b57d2d46c90488ec6e5baa3743c8bf26fbc1eef54ae50f22765fd609ea54a1e0e0cbe7b5bae1db6937dd6c988d1bb2646fd015f30702e50b22775c3e5f484fd58573b6c80f7502e3de52232a7a321893 (by decide +kernel))
    (s 118 (s 94 (k 7 6 11 0x8dd3d4f9cade00c6637afd3f1263e545b2ea38bfd6d7292afa37ca2e735ee040ac4b2186dd3ef3f5ca27e96635c952010dcb (by decide +kernel))
    (s 91 (k 7 9 17 0x1b6fd404cc02aaac76891b76da8500ab353be0b8270008ad56ce55b179976fb4276536e74276db012b926cb07a5f4cdd71b91049969d763d1b244813c5e08cce56e324bb2448d9c564b17cb2068f14abaaccb6481764a97c928c05d4a39fe54aeb92609e9f49b6c7483866a92ee87320e72a3b7ab69a3b7abc2695aa5952f75c2665b8dd364bcb173a667b48b6ef3a69bb5c9369bb79b365d3d8b9d316cb4d85b648c93668cdd9f2d970e28d52eaa369f9f29730cd9685d8d0c9137ee39d4a867436cb4bc188ebfb65dd6efba6ead7c13749d6d493a49b3bcaac13fa5499296c5ced921b11bbb345b65cb6dd78222d3a9270e9430d9a3324eb18bf2dd4ab917b6ebf769b04ecb4b42cc61b7f302eb6a5cb53b351821caf0dd93c44739af3b5ea3004d5295f9625ba74f74e802c4e24098ad2040b32ec643 (by decide +kernel))
    (k 7 9 14 0x2a62f8380d80b7d570984d570983d571384ad659c3d9f4665b24091baea5d97b4e89ec99af1405d7f6e8a5d53e48921c96c570354aa997079299e4a25e0d95f6b539ce961cf89ca9adeaef377a2db6dd5df33db44ef37486a9c30312feb4cdd252592a66554f3365c0d190ff2a73db17d97fce95966364e2a1e06b9d3d7227953e27236c90f03eb65a8c5055f464345b07ba60bd5d9965eb8ac120bf38205c783b1b968a9f578215fd6afd2d7262af52d06926abb1c8f134df48ce2a1c3157a960bf292638bc16522f9d1f9e0cabb45c080505d8ccb11aa77dba463c4a2d56c9476f33ee9d24cf42715d8dcb01c65f974c46b5599ff9b3fd4a98e145201a6d94b082ccb0cd37fa72cc66a15dc9170b9832ec65982e59818ed4c870cb1da9911cac518febb2d96cba6606598cb8c187389824b315873ebdaca6be4abae4cb82799b2cb26503d190d2b (by decide +kernel))))
    (s 124 (k 7 9 14 0x5b0c67ebf162f150e645a24ab582a8f46b9539e7d5468cc6ab8b15d8dcb49aa7f9bd7b6db222cc679b1e5623446ed3d24486d8ceb1dbf7b0d1b0c5c9355f9e99aad2d1b39d7358ac25cbad2ae8cc643656c108cc45f6372d92a739ab463b08d8b7ffb7fe5a917627f5c52360abcac064a22a69d7a81d86632535d08dc981b7ef22b2cc6e58cd3563b97d739b7fc51508b33a64af62b1e5695b24d66b19ba79ac9f52e5a7345b07e045a1cd729ce6b51e24920791e25abf9eb93ae6b9ced00fcae51ba822f46e598c198edb7fb17e2126abec83153d931e33a9abc4e7e5dd76f29cf4b71a670608dd0a3623afd5411f69c2e614b25ab4c455b8c2691ec56a45fb7dbb24abfed22e55d6986c4d8bfad927534c515fe7af21a443af6ae2ebc522ee99e7fb86d22765da9d00cabcac2b (by decide +kernel))
    (s 127 (s 94 (k 7 9 17 0x4556abe4346f79952ed7ef21a4582a96a35cf9e436d7e75b03182966aafced55aadd73ccf9e74e2abf640269c0ae6bf521b348ceb69d11ea3b5fbd550bb015b5f9369ac8b31b976b34e7a95ab9577adbc4ce9464960635531eb35a7253378960e669d28c0057c58cd19b65e49b2d0bcd9ced92f49b2f49b2efcd32fdfaacb8566cf07299a12ccb0b2efcdf277b031a93fc95795a6fbb6bb675b8e58ee4461de508e5a8c868aa38695fc36b8a5b5356bbb5369f96890ef3c13041cd723565cd264f065b58a5385fd60b81e5f566cf330dc0be66fb80426f9a6f07a56078ad2a15a5404da94921a9637db5fcad56e6b8501a55e648b7502e06758ac77d4816519649b8d72705cac0b2f8325ac48d776ad554613554e9f5615b0d1516e1ff9d24068174ad49d2408d42075bab0c06b30829f2a95c0cc6ca439cd6e3855583f030cb2b7b4d4bc8b8192d362d4aa8e6b72f529407c4d6a296f9a49d6e26baae1242f688d3bd9de058cd9ad963bc12179a61a7315a47cde79962b0ef954ccb35638d4b61c59f3 (by decide +kernel))
    (s 91 (k 7 9 14 0x16acae375c676a092af9b32276a75ed52b75f3e0625b2c09502b1a6481b4ddee444ae49ca8111f732ece061b7bba574cc56c03ae1b60b452b52ceb7cd924b82ce52f3aed6bb9d493467490ca9e595e2925700ab6594e773367334e94643b5f550434a9839382d5555c68ddd2ac3660aa352e5795d2641cd5225d8f2f76a83ac3221c7039ad9689e9cb5422a89eabf1c2a643669c9c167b768cf3ae4360b3260a20cb13b0dc55cf74df89cc0b55539906608c734a5aace4cfeac425f97812be2c921952802357986d452ad9b32e6cb54577aa95b8caef09aaf6992dbef2462fef54bcd95683b927b99b3f2df26dfb3e567f67cb6a499b119caa8c321952c115b16758aa2dbefdbf2adea2b9be5f28ce58c46cd94eb61cadaa56ea67f0d3a2ae06235530df0ffccea5307cd6a5b8c9528cf75f3d81d017f966297c59f3 (by decide +kernel))
    (k 7 9 14 0x1540f9581d9e326de54cf60eb52cf2e483d7227ba50f93ab1c0c326dd42973590d9a45c99920f2c872e9422e662bb1c0dcb15e2ef44a75d182cebe2d1d5b2455aa11ea549cb98c66d8e0b25eac1e667bce7d6abf2dc839ce4a691e75f175dd63dab9383cc95b7880b4e67cd152e3c44eb05bac18714f8c82e17ecc1c79e0ec6f97cd9f0117c8a766cd55c2ab86124db6c03668ccb6f919f07e00e29321be4b6c2f96f929d9b3049906649b6d23d895319b34668d85adcb2ca966548430c86584130dbe7d96aa033180d5233ec7c5fa9b25596ad2f39cd51b3f2c069a9a936cc8fcca6c16759aa324b829af77926a4cb69b36252d5554c99375502df2e014ebc1cab80e65936e0b15812d71665c0d49b5df3283f8a09fab179f07fab160f8acb55c1c40361cadeaf3e9373b2ac2b5c9d25d8a48ae1b8ad550c966f0864c9baa81679720130e0b5520252bd555bcce656b623279962bae727410f5e0ed7a1b59549dd6f41ce067cd2b (by decide +kernel))))
    (s 130 (s 94 (k 7 7 12 0xa8ab96b9da65a1590c4f4519a1ce28d4d5cbbf352cb3b790f76a13928fd554b3f55b2cfde595aeb9a105735ae60b81c8fd5b346a95ad7cbb4ec2c877b2ef57e5e6406b7eed9a07722feb759ad53bc0b9c84d72dac8b05521b19934a5c57ea449ab3fd5ebcd6d69b514eb6003c522e8a5dc08c980120acab3c877fa4cf5e25b59242b219f3 (by decide +kernel))
    (k 7 9 15 0x4d9584e988df2e41cd569909659fbeeb54cde234cb0eea5aa5cfe2ef907ef93b0c89be5caab51daae71609ad116a943c175a62e543b892e7abfad72a93ad52c32acf9864eba2933110d5339a13732e5c57093af830cd50e8837e7134cf3e03f455e5e662faa72e0bb1aad10253965dac4e24430449cb5cdd02bf2eaa94b5cede4335c2f2ab5d9c3ed63cec66586d5533e2b2ac58bd3687321f2db686f8c121db9921b9597f5a65d89970c08bb9596b5c2b9215ce5972e2b86f235c60d521cf6b39b078708f6219bf5aa956033e695b2ca9172ac58ed55bd4258ac1724b3acce8f4d72b9b2df5645fd6a93a6571ae5c02cd32e63b4dbb83a11e644b8af148f5491f5fb2cad755b2d7555b7fbf70e596c8b622c970dbb86da8c03cb6cf7366db58b3ae2b7cb83a2ac14148fc66db4dba83ae93994ac4baaccb55b3b2b8fb38b34501cc55c65cc768ed2e6d34bb9b3657ae81c65b54e7588c769b725a3b4d9a871be518db4d99e78904519d665f254ebdde6a9ceb3dae9f2f06e0cd98964315425cd883c960f35b3893f3ec897573ccd9b4d6a95c243039d854897e5cab6d23a8ceb89a6dd69438e6b95027ca56f9706c6526f97187f5c364822d1658e55d4beb62dd4ef6da77e65c77fbcce73652da6cd69d986dccad783428ade681ff48b6c9be40faac8ce4b82b05adf2748ae362dd7e9821655aa536f9ebcc92646cdf28c362a6094675e65438c867cc2b (by decide +kernel)))
    (k 7 9 16 0x12aedfe06436f2adf559f30cc1721e96f9656da43d2d87168b293622dd2e7988d23ecdfa027e5cd7d5f666f35cefa5e2973649f38f6198e17fb8674b9c867abcbe2dc68a7dfb33cfb3a7c3388b9a2d261160dbf5f96cb0bcd3e6f99afabc9a6587345e6f0c2efc98e3e619f56196bc39b8ec5530db545dd0fc932ecfb5dcca6b25ad4bcc9b3dd806d3ae399ad5ec5699067ce12ef0f900eac39a2d81a67973718299f633a6ab8433df21b4eb9adf274c0f99e432003259b3ef74d76aed2cd972cb7cf561ced5b6d93b33c99797a90198e26956b53e62366ad4f9c339c9737cce66f85e2d1998dc7c9b1c16aa05f8a7247aa3bc178b32df247f208d54b9c870cc14eb54997167cd2b0dbc790856e7aad4a2fd996e5417b73ab23d25542b63ea9c69972e66afddb9f17a5c0d22006315dbfb28b409d8694932f9857d7f6698aae0099adba6acdda54c8bec966aaff650bfce662fe2be64404c0735fafab53e235222af568bd25142beac870b67a64c9eaaa8cecbabdafd26425b6583ab0ad54af55e2c06c5aa40156649d76e7735cfe6f9802202735b25db9e7d59519f57b584d01e67d74b9a5490c2baacf9833 (by decide +kernel)))))))
    (s 93 (s 116 (k 7 8 13 0x880453a30e305000cf940ee38f0506699c00a4365402721a61d244d000e171f1615f0dd380369d71785e335c6e70029d6aa07d177491332118560c21c0d14d2cb3cd6846aa4921c0c9334e339b37c081ac372c54697207dd6756ae5b2b17d35e75c580f320e160aa582030fc5b44719963358bc6439c2b960e0619040b61a568960d7b2e1ecaacd695432438188c76b1ceb8f0182514425667c0dc3983a52dc6158ad61eb35c073d260e93586e5d2408eb24ad00b572cc66ae49cc19e8cd21b6032dc19d0563b4ef74a05581b573b68253a42b22e24231da0915b45d4bbac49c64355a07e01da7582b530493037043d18d3 (by decide +kernel))
    (s 119 (k 7 8 14 0x199e0e48b80dc16d3a71a94637573ee5170ff480a1c734503d469423c436db30da073bdc774a31b2d8eff7ee418e2b34260a53fadb24d469cf861582a9fe9b54e00dc70c19f254e4721a15a29c53833751562bdfd8615c3d39856891ec6e50bb2a8c2b566230dbaaa762227b91ca8d5980c96a90269851a9e49638acd6bce15af650ac898649335ab371a297fd5872f463348424b95f0f40add3f9483120d4b650669e82329595f1f52ab5b98f34783857293cd595d203a9c8c7895c32556e4736e04c346232532e3b616b5642ebe3a176acba5e1f89219ac7763fdfc9c3c42130ad39a53 (by decide +kernel))
    (k 7 9 15 0x4aa344b73d668d764c36373cd70f95a18d7cad39259d71b468e912e2dccf2b609058dcf551af95c6d4e7258d683532630da65f9c0149ad39ea5152b21a35d9977b0d3ae4bcac2b21b27acde1a571210d0ad129495dd44ee01424a795a706982692e30bc869d314c00be181abab2cd1da0ade6d4e31a68893bae89e4dfbd46831899d4ad97d3cdfaf2643589857aa35829462e17a33b483802f1a4a69dce98e486a57b2e1e282fb3b24af1b6594b3539a531a799b5ff0054a65eab5398d30aeeb2260905cbd381582eaa0c12838e85ba99e4f72c49996086607c93ae2c04edf434a1a60a0bbcd48e40bf7b57ca35badc0e7c65ab91a3c8cc0c46fb6c31921dc7b592edf4319b8c0d2b1262590fd6c05e9dccf2db25aa3b42f2a192b311b804ed0970768ea86094ac4b656556627657185e0c15022a66795463461a534e6432525a67ab0766ea5ea830860a29085b261c0ad155569ab06600c6890da3aa38966b5c9878502f062739ae9294279cd8a5c85393c7367840e4299533231824b2e5d14e6c3fad72a5ff32c34b33b4a173266f73b1666966e59dacd9d2707f642da2cd46432ca644b6b21a8ab5c28b31ac54ebb1b97a3 (by decide +kernel))))
    (s 91 (s 100 (k 7 9 16 0xb943a8d8608e19da07f011a3344977d3c77a5dd46c3326e1c41dd60914a371391325e02a24f4b22c152f2bdd6ef4491322e10922e34c86c945ba4cccd489ddeea57e0f93a7bab0dc19e66bc1ea32264311f0df2fc911be58a7cbe178cff25dc1b007bf3d2d0bcaf53a92efa5a09ca5656e946e2cdcbcdbae3fae8eb9a13d481f0b25dae8ecbb54acd77325a1f8f5588cf2473562d9223506a5fe5085dc469370e20cf2004679aee955595f0d0be2dd3810a7395d79a7b26ebc9ba40e9f7cfab34c91d3a99268cc1519d4a344a1644c76e911679fef0c54e973340f22ea51c962b54873c9e57be9684f862a45dd254dd2c9ead8634c548b92d5005a24a9ea61999226c3d190d1289115cfefc5921a11ecb65461111d470b55e57c984db6faf5671fd7462378ec5caec01a365ac4ec54910b34221817a969ba4f4f7325fe59284f87ca0bb301a361fe6c85355e57c5a73 (by decide +kernel))
    (s 98 (k 7 9 16 0x214fbdaf1653d6203ea4abaa65b97a37fcbe401f362c89da64bcde85d9325cf995f558309a3b5a80b43a25d2340588d1204e321a24fbc270f063561370f0600d0b15bd459039d7326b34abb09ab52265767296fb542735b931da646b9599382d76dcf54210f877b05218ad565605f2b816e0b8518084dde2c0cb851c263b9911b80cef7ea542df36f500ce9ba40ee0d5c0d6f73eb65b5763cb64d4d31c3589ab2ac970bbe6eb01a1785c2515bca9ab09a03067c5f0f52893a70ab5449344d9284258cc982b37baeab5554724c0b1c8a81ecaacc47b971aa303dc643fcd5029d39383e12acbce73bcdfff38bcd14067772785f28006735da609a8af008a8b0595e396ac94ef01816aae5d551727859a81709066c339b079ad72617ca0019cd67cc54bbc9610a54e2cc3e4852a05987c92d6d5dacaaf30bf502c462a77fe3ee64b1dac33a01a27f20a8c0b71f17a3bcb8357044d68b6af77169f3f737792e0f6be17293ad09aaa17aacab74a17ab88ad564b55a3b59977a17d7f969a00411684cabcac2988d83dcbaabd72bcc98e714e8948bd9655cb70da75de9d50168955b550457ce702822fa0464bb34e9bd786ab71816ab6a81990f1414872dde9678291d4795fa709538405aa40f600cd537477a1c76a29d655c16f965b831db27cae1328332aceb44d52160344b8cf98d3 (by decide +kernel))
    (k 7 9 16 0x11bc892f287b5090ab45a85d0f4ceb77e2f7e4a1e84e39ea753ace99e42efa942dab8189789050a7c983cf2e3010384c2e9dab0063e491daf010712cb2a9126ad06c001a1735f274f55429acd4c6a784d4235b2e5b501fd75463b503897c3159bce8d4c625a3e2e069a4abc4c0e0f84f3764cd711d36af1f4f563403c4c173053a782ea8661374f85b8fd3648dfaf85c105c2aad54936cebaf7528e6cbd784d21a382e07e9f3c96b11d7eac068b058982ea8676b02b69052e39871c675aac1fa72bf12d5c0d8ee0331aa517af6acaf5480dc6b561f0342c96b179fd48a85c457b57e9f4af78e6135ab81fa50858d58006259f304efc2557e7072a04d560955838670b825198931190cd4ebc1f9224c3225c4e0d1e064312cf6ed41cb6bb7dad186d2bc299af1e1214c32fdc190342e16f91d41c4b9af15c3a70a808c96e375ce5400dd4ef718534da8dc884b14068aca75b8c69e57c9e4b9ccb9a3509a5c719d61340e85a9e1360f0c80f1cbcc9c66b70f86862306d3840342c069ad0c4be19aaab8f111e8f8bc78848148f0b1fc5dd619b3cc80019c7e0c142f8e8b8a27c13ccdbe31dc41d6ab74e38bf72cdeef0ca0da110eb92f1555c753ce4b7dca14560b24f5c14c9b1655aa81f45c544e748444e5655c6658910e070340e1971ca97257cbb4cdee3c1e38c0c0065c6759a8963903e0f65a1fcd053a967820623d1c28964d01a09d1c3312c1da718ef031001c1d6aa858d33e763 (by decide +kernel))))
    (s 89 (k 7 9 18 0x1091ae6b491ae182800a6892bcd6ab81cd62361be012ee59ac1cd44b0e34d922c52e1b2d9a83ee469b24166be1ed6cb58bb0d8aceb14b5e3595f497380e500e387096bc52037034eab3e6292e606bce86baeddbd1449f022e52e200d76ef49e1079ad160381afc0f9f568a35c49a9507cdbd1469f2f9093870312c86a9dbcaf3cb8d111a579f30194d24b5657a27c35a671da547cd860324cd5ae9e7cdc7c3e2d369de0a0b35b95566b1923d519f0b48e7ce069584de3c0e6b491a71f0cd27de060ced2015469cb550395f9585311a24472c903a1acad54af21547cc699a827875799f8340f57e1dcb61a4b648c4f06ede34c1865cfc321893b1c260680c46a2579a5cb06614d527788d526e0188357692c8eab018d34e6c357235c069c9c897adb15c7bbd978e1401e57b5acdc219719bc0697590d1af7795635fe5eb8308ffc8023d0e24cf3638f959a95fc02835d39d562341224fbeaa16b5fc3466b9c28607b91268981c324af3145a35931124cb2f67f58ad1270d2869d281eb91262dc130c8bef23ddb82c83c3741d8dd2c1ed75dd2ee04c9127c364db0175bdb1e996f799c0b9ca748498d3be6a36af04d0c244c0b270d7fe04f3e1a6d04d570f0c69913badd3c7abc94141031228d9eea3418a4f87b59164374e10ed222182b7705603ce174ba4fde02af41a96c9bbc06d7785cabbc79d5576cbbb250f950a97779adcbf0b8596f4cb1ab3249002e95380cf87c5a53 (by decide +kernel))
    (s 100 (k 7 7 12 0xa5e380d938d32a148d0873350bacde3c8d2b8b860fea53c307a4c9093d04335d16344c922c374591d1054899d37ce1225d9f1e56f834eeb95a03cad53c7d10a93c4e0c8f0e558f8b11da85312d449bd5e5995106c9fa5a2d45a846e62299a8c56cf164e6eba94f25fa47375f570d16f245d47a3219ad942a8e7257bed5214d0175c964246fb64e14aac69a73 (by decide +kernel))
    (s 98 (k 7 6 11 0x16b65967653aecb5ddce72c6a82cf98a83630a6837d83c104bc75270dd7392afd40f0a557271a688d3d5ab5daeb4fbc17893eed59568b2073c59f701f2a173ef0a134f9e8c28e5833 (by decide +kernel))
    (s 96 (s 156 (s 48 (k 7 5 9 0x29be58066da60e343e7259678e432ccde8ae5da4f9e8c180e4bb40755da78b (by decide +kernel))
    (s 39 (k 7 7 13 0x1868cda54a0641c687ce4b2c8d71210d13512d968cd92ea31a1f3d1825c80025c80025c80066c12e4007b609720009720031bbad825c80025c800c6c12e4007b769b04b900aed825c80025c800f6c12e40012e4003360972003dbc0d825c80025c800c6eeb609720009720031b04b9001edda6e59ef304b900b6755ba8338b (by decide +kernel))
    (k 7 9 15 0x200727de07890a091cb1c904573f47c57bb0404041a2472ec76bb64f200972d1f10202d3279f781c3c4e5dbec3f60803593cfbc0e1e272ed36080b4c9e7de078972e59b0d3ef27905dba3b4f16e375838d0fbc9e41869f7d1da78ba51a0b305a448a4c042e8e285d1c419b85d1c455b71d8ee94682cc48b307c93a526021576e8f8a1576e8f8b0370abb747c569b85d1c563b855dba3e20cdc2aedd1f10e482edd1f164ee1576e8f8ad370ba38ac7655b71cb31c905dba3e29a7bcc180e400180e4034b70abb747c5bce14d747c4acc180e400180e402d370abb747c5bcc6360aed81b9000603900b4dc28cd3efa3e2de655b1c9035c1a3e25db2790049f347c455b718301c800301c80696e1514068f89598301c800301c805a6c6360c072000c0720169b2adc2a2e8f887240d459a3e22adb8ef760c072000c0720175b855dba3e2855dba3e2badc2e8e2aedef38519ba3e285d1c55db5660c072000c0720175b855dba3e285d1c55dbde70ba38ad3631b85d1c569f2adcd3fa633440b01c19654982240304040c48511449b9631b626c34fbc9ea3486336d200f9e8cd603955769e2d11059a0940c52659166c341824c180de66b071a1f793d8689087699bdc85401f3d1f17d35530ea0c5262c61a0c1260cb203b663db (by decide +kernel))))
    (s 165 (k 7 9 16 0x4523aedd1f12291f7203068f88d9ee7029001560a675222242cf000aaf72024f20593e68f13c5c2964f9a3e2852c9f347c593b852c9f347c587b852c9f347c569b366534b22cf0002ad1520b3000aaf298e48164f9a3e21c902c9f347c569b5db2790d169e2ebb6bb64f20593e68ed3c5e53855dba3e285d1c55db852c9f347c594cd9c2964d4f9e8f895983c93a52659167820680c1e49d2932c8b3c002d360aaa9316600194cab5505a094a4cb22cf00044eb14a526591678005a6d1100b41294996459e081a03aeda274eaa4cb22cf000ca755ef38535c1a3c4f16ab695262cc000ab852c9f34789e2e14b27cd1f142964f9a3e2c9dc2964f9a3e2c3d9b355b4a9316600055a2a416600155e53854501a3e25676cc724176e8f13c58e48164f9a3e2ca70abb747c43920bb747c594cab63921a38959a8e1745a78b85d169e2f798e4868b4f16a359b691a1f393d86890865961a7cf4649d3f1734e1576e8f8a174715b395e127905dba3e22672bc24f20934fbe8f8946acc181691239602174716f385d1c56cc724066e8f88724176e8f889363921a388ab70f093c81cde1a3e25db279019ba3e224d8e480cdd1f1156f33639208bc347c58db1c90d1c56fb51a138780b7b4e0c043c05bda7070340769b14c10b7c00329c3c05be0010f016f8005bee1e02df000b4dd13454829821678006f329a2cc000a68b2d383018db29a2cc002eb653459800653b660c07281a0326755f53a573cb2e3c446a35552b062938780b3c49f74bc127df4e0cc4983a5e205061f301e73 (by decide +kernel))
    (s 48 (k 7 8 13 0x202043c4e58202020d1239787b19b695270f0166a3528198300e30601ed16396001807b458e5c0d01e06c180a35cb81a03a260c081b81cb003db85d1c50f093c868c4f1781b85d1c544dc734d76c9e4066e8f88724347161ed76c9e40d7068f89c70ba38a1747161ee1747138e899b3040408789cb040408789cbb7d8202040d72eaf608080834182472f0f70ba38a1747161ee1747158ec180e400180e4030f60c0720163baaf798a609d418a4e1e02cd46a50330601c60c03da2c72c0030115482c72c00f6d76c9e4345a78bde70f093c82edd1e278b71cd30405a4fbc0f1387e272c1818972d7680c7b6080b49f781e25cbde68b60ad2a4e1e02cd46a50330601c66ce15112353e7a3e25675db (by decide +kernel))
    (k 7 9 14 0x10ba38a1747128c180e4021747128c6370ba38a174710c6e17471126f79c2e8e285d1c5f4e1747128e1747142e8e2fa70ba38bcb85d1c4a324db8e1747142e8e2b4dc2e8e285d1c4e324dc2e8e285d1c431b85d1c449b85d1c50ba38863769b85d1c50ba388936e351dbee1747142e8e224dc2e8e285d1c431b85d1c449b51c2e8e285d1c4a385d1c50ba38bcb85d1c4a324db8eaf60c072012bc24f21a389460c072000c072003db1c90d1c43921a3886363921a3887b6a385d1c44ced370ba38b798e4868e21c90d1c43921a3887b70ba388937f4e57849e4347128dc734c724176e8f8a57849e41269f7d1f164ee1747142e8e21edc2e8e224dc2e8e285d1c419b1c90d1c4e31c90d1c449bf2e1747113385d1c50ba3887b70ba3889370ba38899a8eaf70ba38a1747142e8e21edc2e8e224dfd385d1c44ce1747142e8e21edc2e8e224dc2e8e2266a39a6acc180e4037233706006370f016f800126eab (by decide +kernel)))))
    (k 7 7 14 0x26a9e6a6a42070981c354f2df7aa018d30556e550b0372d19f3c491d93c5c2e9e6b1c8d0ebb0deac570025c915c75df459679ce98090e7b9451a6d5e8cf99d62981aeb4387dcab83d76f12d229f72adabfc9009a7cdcbd198dd6870fbaed14977238e4f9a938182606ade546304901a6292bcf69d7ea819f36ad14fb80d15c90c12b9d19f372c4b (by decide +kernel)))))))))
    (s 119 (s 95 (s 118 (k 7 9 14 0x951bc4ace4a37a964a378978cf68ad81ac4aab34e8c554f215788d02f0f1b46b42db36b25ee676e1febfd6d6ea27c964315a471c91cb363dad289529e8cb3e7fcc90b700c36525f39092f46ccdeb69a47f179f3c06c933351a136d563644f41bd64b05c3365a299e85e260bcb1eb4ae53737e806893b351aa50b06789ace9fc669d3a13d58d29b24d2c2a94b4594c1e3589683da08d62555d8d9698d1e4644b027236cf4a22bf330a0f6c158c4685e301c8db3090ad1153094fae17e80597230c85e6a1504f57ebfced6e77bf90565cf17ef2385596c3658a00ca15df7352160923b4cb026015c13153275dca97e3af2532c86d923c56d348ea00b5af0619606af454cce8a6dfe8ab8572993f8e52273055df6990069175a02665d8f476acaabb40cfac828e122de1ba8f1d272bc375e0652b31864a94933ea8600763752a03d95f3f7b0d14dbfd68ca985625b163913f6f00abb40c13febfc83793e9799065a52b4fb2c06c9e85c1835de75265e8c328b76802553384cbeb12cc7ea55178e46bb4c501248a84b8db6374f4004ead1468066a05d1038310625c8fc63933f4e8957f4987cb8ccb12c3357e1e55bba281783c4635d0d31a55ea99812c06694acd32a67e8d29d8dcb (by decide +kernel))
    (s 100 (k 7 9 15 0xc90cf8cbfcf019299f1587e4c267d9f57c7e5e56c5b66c65eb3739a5acdaee19766c9cbc8b85d50e08aafe3c197359a178672fb1ba85f97f8fcb42cd49ba1cca2f4cd548fce8bb402c6e5da9ad62d55811f5923cc9d990d9e1e4b9e9ec1f990f1406575e1373ca1ef564ba62d96f97ee03119ac165e95f8e56bb08f7c9abf70e11685ca5685b80b6e5b7c85bb5679f523ccb06436da65ed48b0528cb0085b1615817ea17acd2291636c9ad8dcb6cbf166d8deb92fd6d48f5560fcb12301b27c9f2bc6045c2e9ec24685ee4049deb0c9afd5505e4cc0f3c92ff0c904d925df57cb5ae162b6485e05e0f7202466ba79aa737eea92efa7aa5525cf1499a730ad86c5a964a40dbe6488eb6cf299f9415ba9d19f636c856a99f63c1b1619b3b9733494ebd5fee4a75f96478d2ab16034cc9017e4b1e9c7eea5dab6d36f21d98e732c37e64321b75dbbb5666410fc62b64ea5e0d269b267b48233721c8091b11962b4cb2bb1bd7a3 (by decide +kernel))
    (k 7 9 17 0x3aa1eb7e29163b48a56cec9eae0992aa4c9c6b5b167984c98bc5648712938c59333cb258b4a718302f16093b91fb9dc9d41355fad8b61d4d13cf6c8cb2ca4dfb2c311b6c0212c8b9003a533aa46f34897e32c9f32ca8c56a84f1a01b96c9924c8161c690b5bed7b2634efc190d3e30c07f963a16459a8af5e43453bd878f150f8a634e5572364c2c926605ee4048f550fd501af293f487ce49803226c331a01942bbee6a41f7efd902e15c2a142c56c0f9c1305757520ddd6d4842162be4a1c0b5af06c5a960cef239519f2c4e7cf3cc96e4a9507c2c99f633a664c56f21cef2a431d64ce7c4e6d9b1b64f8fdd409ee6aab0c66a431d64ce7c4e639b1b935cde4c7e94e63972b199382c86ad7abf7f1be584928fd48f3e6058aaaf9497162822c9646634a8ab6362d4b3c92cb35a1c929d63403e52609064ce55d56c6d565fa8b35db39b1e0fd557cf33953b00362c94f8895722d32d5aed1adcb55a67e53e70be39be5603707b936e3364635f29e4ce54e948625bd69590dbaf24e483fd30464ee6d1158b405b2d9abcd84e6a5de58fe93ad54b22cfcbb55191e03650552cf207db305b6e0782996b5dab37f5f2c5bb565916fe7af775ee28f3cd99e57b9d7e9453905a530ca9aa80db283d2b06a0058d8b0aee3bf5f928d9571cb021a2249c91a9c73796191f7960a31a01f2a9e545a2c9f3079377274d5a8ed406c5a2a08fbcde48b618a91e7c9adcb067a3 (by decide +kernel))))
    (s 93 (s 100 (k 7 9 17 0x8585705cd8ec350bc2b0dd5ab6a928ce921c2e604e930a5cccbd1daf28d7b0a78132541d0cd46b9ed0ef0ba71a38e19aade6f412ba556fa7a3a558f2b6daeaa44a24f6b7553dd48e24c2bd56be85290e972ac7c325248176e64a05c79f290a54a83c796332e530de96c69595e8f563909776e21314b176a1e60af341bf571ae46b352b1a7833ca37d3e24694365b9f8b7850bcd9ea8cd52724d5d3eaa33521b3b594e8c69d734264b75892ef41ab35bee191270c6b2545bad132424d3977a0d5ba6cfa1d84a031afa9a2ddfc9a187c90934ed58d57391c225c8f0a67e8ed617465cf123444a330cf1c6819d1973cad1308adcaec7431e72b876ce9e86e923a8df194d0acd740d31ad2b11c2b8d10650af5cd4098cd32c79e8e943367d38d079c2b8f2b1ca25d9672034d86b5e418719b5a5c662345b4c52b004cc6bad21997a355b1de546b8f3c48d2479597361ac35ab61ba721d247b832c7836c8d0969931c9ed823da8cc699164a7b7e86980cc6928171e74a3c11c664657a3a1ccdd3e6d1a685cf6e9c97dbf2eb776634e46359d76b41468b33cb1295a8d093dac94cf34e55d70e55de3370f32e16b95de334cbfa7c4d92818e3444cd360cf44cf2eb6acf26443e1c2dc3a28d651a7099931db1589d645926161987015876993a560d73271ae529595dd634d0b5514a1f0bb7f2903ac930cc3dc2165cd866bb45b5b8c34099e78525d69d66ce40d0868cd566bb552a9e04edba142b7c30366ab231a10cb9e8d86aad8e7232b5cba42909c28e7478e5439d5f5834e4635a73 (by decide +kernel))
    (s 118 (k 7 9 15 0x648f0576a809659a4d0f56d6871cfef3c8d18fa1099a6856dfc90f6b1e6cb0463576bed11fa286342495b24d204791202e54c862945b60098142c9f1bd2d9c09953d1c64f3a71251a2686300923f1ab311826346a44f192cf8831d0f578e271af13c111aec312f135b44e0c771e18e863488f74a12c89b6766b334627c64fe712d5980fd347a5067e91ee1cd53cd0cc705e267f4833c44b6ac325dd8f8232259663b96479ed63b4ebd2f9f81162543b5fab5426a02b11a3471a61b29f18960341ee4768d323a102618e644746fa3d5b6350ab1c4e60f28384cb21da7690bc1a242a876aac0506e923fa5478ac71a7b5fa54f4344680312dc68ee4f234f0b4419aa91e35d86c562944a503069c8f078a3c69b60471931088e2b8cc22384c723a18e40bee472541a715ee4101da5d419ecc580069c8c6bc56a1529fed7c12941ed6c37d2a3302b20abd8e862a299180d11a19784ac4b55929079020f79488d5698d09a2240423d13512ec72913a28966069953fca2ede012ac665e8dcb (by decide +kernel))
    (s 121 (s 125 (k 7 8 14 0xc4ef4c8de2529c47be2637a7a392ee6a26482d2a47cb2527e1964cb80153250cd32019a0cd22405dd4c8ea4592d3a11e0287194a32e006bc528b8604b8aed38c1ee4f83a915cd83d2a2b32723556eeea05c798ad0208f5263444b44af732273d195331a27ba828f74e6b37a7897321a51f6e1576a8c88a1c178b878343e54acc7c96e0173a2503361a6476a1017a1896265c18837513e4b753483391da5bba65abb4d0e95425216c3f1d2f042f29c38d037b4d0d060376f01a95c5f8a548ca9bae6d7a65c05cbd04a31ca554e9a5033619f3 (by decide +kernel))
    (k 7 9 16 0x4674eb374505da1598d13ad3d8fd269baebba77c968c199285f6ddf04b87308cc55b8743c3a743349a4c74b83066590a23eed09f43f4fa58fe9c18d5d60cdab41acde561acd7264340bf4c660b21b85ed6cb1c42ecaa33e057db744771e59740f3e7437ce130c3fa7450d9597c625a57e982e1a74820ad66e9d66b9321ba9cacf805e170a39f223a5281fa3a1ab365650ad768150d0623453855c86811569e409a33d1de6f2c321a8c92d96c970f2b24b01efca3de4be035c8d3a01e29926530c34ac4b21ac5dbba247d0a4e763d96233d1924431ccf4375c447735afb140c6ab54273cadb327f2f2d3e3550d86259136cd2f8e0358ed24cb355aee8dd568645e277c8f464bc3c3ad93c72458e647a3cad59a20cb533917596c76843ae86340c1e0340a8795b2d012d060385d3a17c4a976923ed5a681d7a9238565bd8bf4b9285e4b276c9badea7ea4946d5b0f5566e8126ae26babac921186a405a31512c876942d79e250be3a90ac8e0e5e85f4605eed4e6a4f9e9d4bb4da405d6bb44fa1e26d3ecdd6d3eceebe9ac421b15ed6cb241590cb3b7a16caa4ab4550bc94b39a3110ed106586d112d665901b56c322649c3d0c40a14fba97a3d481f87ea68795ab3c6d589af5daa543fe788310bf4da70f75d17c4898910d06e3 (by decide +kernel)))
    (s 127 (k 7 9 14 0xab508b36466b786434c1ade1856caa73e58f55779c8f80339da4766fc18855892b0da6914a8d8af776b6f267c2ec3689ca1a4e6159edf3aa91e6b40887e30b71b20c7998c9b746722c78e32cc8f71db187e0c7345ec333c63ba1775aa451917f9b187c77506df8615ab311dae217917c055af04f943b0534ef442ba396d516322d12c02fe1d8ed1cad53aa1aa896c594db50ab1ec96a3e1abe7acda185a2a7d01261b1644c7363d52e2c50a5a242f65dad4d1d499d72445f0449ed82b3c967976ff479a1e2259d7235660309ae5d48fbf2a9e400dd295a29d1f739aa7a51f761aa9f79ac1990d3e29ecddd54ba822f5244d4e1857ca8a95b2b370258f6f9c189abdcf022e516e45c2c77a9366430ac104fb9d70a7c12e86bce930a158acd78aba6db7cb229750d5e36bd8210c2b6669340b86192db14a5b1644c5455548be049923a9180e150ba83e33771aa08bcca1721aa3e185613419ab371daa38535d2676a179a339d6458ad92bae55f32a26bb1aac8e08a1755a6179b918689725ab57ba7359f3253ae65c948fed42bb48cc6a0ba56a554663585aa91f60f94301a28d81c91654d81299695aad8056a111f7619e6b9f792a8ce6b575522cf9cd60cdcb (by decide +kernel))
    (k 7 8 11 0x1a78b9d0cf459e743408cfdad113ef22791301c2e1e838cb22c0127e533b0dcb6cb0b522d151a1b160abb444200c6bb44e05d0f73ac4a35c5067cc6b0da55dd4f94347122603c5c6ca8361cae109cd5c2734acaf861584da38d6234634e4ab521f121a3580ed686ae0dc6a5926efa2e64c1275da854a63a1fa66b101e2b8d174fadad47cdcb61c2e495aac2d5ab00e47cc6be1833 (by decide +kernel))))))
    (s 91 (s 100 (k 7 8 14 0x713949cc94ef9c88f66e9f2939a3721be5acdaac8b59a23407ea074e7eb5dc6fd0679aba6b988d0bee60b9912bc1f0d938b5525cccb0cda792e3b0ec24d833e0b96765e249709cab88666782e5695a2804aaa11acd167640605dd517ab0e3b384ce52b064335d3d8cebc4c77fbea939b17cb6352d7977d2f9285d060b649595e2656cb454ac46b3482cdb19d70ac78eea9e6f0565a731a6eac78d213e08790708f8562f66ed77a1023e16afe1865388083164cfb2fc0660c0b69aa5d985f98939ca53170d4d4e7c3e5bbc00d361c25d6a98b35a1b5d7c7e5f274bfcd955616b5f6708f35cd2aa6f9e4b76985d57c3b9b67a50d3cad0b (by decide +kernel))
    (k 7 9 17 0x2ca26b64f12c2688d26e63c48904b22c0679122162a7cc509a7c0274311a8702c1586bb5cfa384b8126c5bad43cd29c92646bcbbb803d0f55f2a1f94abe56380ed7438cf9e1d16d7400cc7093ef82150ea36bd97f389f3618900625aed5234d5eec04827b57f93e31c4689301a17c3c499d114b5e2580d08d4cf6ad781c4b3c8026e57a171dde9f25e8873a420da87b51200c4b51964af3a2f70201f88d20ed6af78409c24e9b0de6a8c581576ba18b35f4b5f833035a967cc69e24e84b12e04b88cb3a77ca8d3e244e2424c8b01ba910910b55b3d4551779ac38171513adee0068e122782813d024d8b0668f98704d419837552f87826359aa8d71ea66b3e61c368051a5994623d1e294e9a02335a9485e566a75ccbe66495bd0e13a0c849897c384ca5072943950f9a25c656b36554e034623c4e295959d7691265216d932022901d0c7681ca84989634ec7d90dac31a53f9384895a11b8151a5560e0970faef79166a322c060a6b87b85ad8bd182acd5bfeb051bd6f2cb02ad09f2950af3e62de140f8599b85e8f291397e81244e9c496b6ae56572f3bd8588f12d79274f940443b0e351a272f5bed54859ca6acab42f950b6ba287de50acb6186d46ec272e3d1ea6a8195b60bea10358e59418fcc40960365b9291317d64aa3aacac07c33571096382da44f2ade9c730523cd46b84c27cb351ae599a9d7c27a765acd4488ed513e5d6b24882a760064923d871a8cb36aa4cd2c20b2bcb24b07f50d603707cc69a73 (by decide +kernel)))
    (s 100 (k 7 9 16 0x6dd499e0e5785b6d0621c56e5647ca5d9846590ed287058ac3c8051accb84811019e8944b8c0795d8db68de8bb59911a874e2f32e6434cb0b11a8784cb72e2b359192af10eea64f2bf18648e3b4078e14d7c72335d3d14868903f8d8b69a8c2bdb2c5d8a0988ddae6c5652489fd64b58fc20562ec443f16792ddad6b21b94fc11b7dfeaeb55c2c06458170a72af058bc68cb11b17f9d0ecac139a299645f2fdf679e60bf2fd62cf9468cf5ac95af61e016cfaac072325a44ea6586459ed41731ba5d94e74a65fd7d903dd707416b65a1c7cb07e7856006c5a96d354f21629476b0e1496c8aaf2bbac56a2a139a5549c92c30ce961e40d55b8299763cadab24e1fb5f02063928f74a44a37aaf2bdaf36d17bbcc8ca658cdf5fa7136a212321a42132919563aac6be1c2d8bf0e1b76bb86182b1ecb19b17a65ab625c8d70b02bdebce7ebc784cc9ecdb5227194a63baf8debfd456eb6abcecfb14eccd6bb086f9c99fb34488f3e13b2e72f971437cfb3e4f9c1984ceb22e17552c0bc28cd20834552e86cd3c7159a41ba1d92adc18a5f8919a62f85cf8bef7e47b8ca1e1539d96fc6fd45ed4e361ca4c6ab72e78266d94af2bbac1f3da5d7c783058bd0e2f8cb5f23c47ba71eb90df18318709616dd92c0af7a709566aad35abf1e56031a7495bc8f238658b3cc2b1643d4a23f811a5cd9281f993369ae30605c2d5137c0193526781ab61a6a34266758648a0bb6406b47919ac5fd6f96a1a765c8e73758447d8f45905c8f21ce6421fc6d35a8f204c7b88352bda6916831a6c325a45cc90f1e9469dd70a08a4b9b8b199635893 (by decide +kernel))
    (k 7 9 14 0x1793395f979240027340f95e174a4dd1c1aa81f2b4ac699aa518decb70b86588f1b8116c9d9f001b4d33c32a44dcc695c8c322991a204dac6b05e5ac79371154700312c499a54f73ca6a807a900dd2e772b3dd2a4a4b1dcb2664b95e169ce72646cd523305eac042555800c56cdee322f96d407f90271c8d17950655f9b3c58bb76b71b27f245d86d36cfa07592b8c06c5b2f4db261d2b0b5b3cab526698e1a549b964a872caf3a51ad2d9646174ae5c25c986d5dad903b6cf63f72bb54b6ad86e4036560ddd4f6586f4b77b7353ec20ed66b3492646c953e69867cdc7c314b5e87e5221568a8114f9a9ee34ca82a551adcbbbf155521578b8d76952872c8b29aead7e0e10553cf9d0c15402a9e7cc6beaf728763b93add3531cc69915ad5e0d558bd0c06ab6ad5aab06bc0709752a7436123fb71f99f1876bd9b2c83f1b96258d315914a55b0da51a125acb255f67b2a5a0dabb594ab7eca920e46dddd4af4127756198d868960345a8771bad011a3598dd3c0698e526ad793341c8cf3791a6a92678c4b72c49833 (by decide +kernel))))))
    (s 121 (s 93 (s 116 (k 7 9 13 0x19a5981edf0ce4eb8940e92e5d0fd3470660aab093c0ed3cb44f19eeebe5dab326ea25b96aa24e9126acb22383f2448ebfa6d7769727e9a1b96d4c6b59a046ab57380d92783c44ee0eb14ba72f62d562f01a05c0da98560c03483772e9586538dd6c56dee75572b4e1ce9ab3a6096bed2e5ea58f94e3bae89eaeaa668e27dad19f2eaeab13daa388ce9d2ce586ca97e5775913048a4171b5cedc075d0d944e9589643256af21127443b55ae940f6561d24280f60b5bad50b807b2e1e9595ab31198d6a904a9dceb0198d03d48e88bea89c4b96eb15be5c78258325258e663446d475b537c9df23d5450a6ac56aa8162321c0c86ede15498bd384342bf2647e553f95a9c8b58139b497352c87759660ed5dd6462b66bf935f6942ec202d643c18241227a1ea548199d6e35555c1a2c8ed243b4a54d7d5af4daed2b5e20c42688308b6182aa0b13726aa9344fb5d9755dbd89c562b6db9715419e0ed21ce078a56295232195b97a3 (by decide +kernel))
    (s 98 (k 7 8 13 0xb35a82b97b963376818b35299aa52cf1292ceb8dae7d9e3c19a0c065759ae6cb4a72319a0c74c9d29b5319b678f236dde752392c6b05052ef040c63e52538c8310ee46b492aa74ed72aebdadc744c92e7062cdf6f8ac7cab2d29cab1c7395a573aff22093747471ed644dd275ecf50e712c86ab70f292ae95ceb050600054a29654354a78e460a2926eb6563a96d6e31590a7aad61a53218282ed6aa0305b6072ef1a95b6e1c3ad29e560a2414a6bcfd349b199335a218779cadcbd1c6d238395c2e8b523e9de9c73f4dde60e9ce894a64796f0ae74a3d3b2d669df81abacd461171da75a321a8c2b (by decide +kernel))
    (s 122 (k 7 9 15 0x62964c855f81a8930dcbbc997460f10e785355424a72374a5e45f0e7415d2b9f87a0d73d182543157a6cdba91a5301b1b6eb121acf2a7454ad8f154af1856d4c957b950b941cf0a75be623ddcf74c8c0635ba683a42b31a4d721a12f56f3630b25a3358b80c4a869355b9ad90d5072c299ad34c373c88e0b3c800a694ceb92f26b11d5ce746b4e847b7a3322eea277571e2a5ee5ba9d3aa172a234a79b52f7515a14dc6e544dd758eae70ac7294c89dd749a38cd4ac4b219ad6bf5294e3a586e956129a66cf75b054f14a4aa5723bcde4d98ad5ac86e5f2857f7154a8666b68250d40f42689a11cf5547494ac89a648f294245e1c72c79c2be649ab1cb9e35c8c47aae7855ee1c6cb90d40bb1e16ca0076b8d944ee002b3060f39bb5b97431c9ad93c97cf9291ab332787da05e544760a9a533af522155c86442e158ad23a17d4b93d4993c2e53a972664a1ba533e1abe51015a56631dae7056bf696b45cba3a5097a3 (by decide +kernel))
    (k 7 9 15 0x1a8deab476ca56d901e8c16ef4546266d3230561dd644f567254d4969afd52a3011925e8e3d1a6d8dac2cb9706b94ae35a28376bed38771d139cda5ce89f659253c1913bad0b05de5de34296ac525dc39a92efa554c57590dc54399d373f25ab92235c9775c816e381f2c8d148f3802355a9941b080e3127b5aa928f146c0ce847a911b79d38e76a1c178781aba1a2f2ed22ede34b588d9449034ac4b21a6768dc4027d262f3ca0d8ae8624d9fbe0ba6d1c29c8e726b67d11290a715fa53680e4743a4d1c4b92ceb466bae52ba175b4c5a52ba1744e3287dcd3199374ba66bed7d38ca55863bd80dd6f3b5897134ef3aeaa64d336575ba896d4dd2e91ee9403adac9c3e81de3274a0deeb31ba44bc69419ca6cf9094ceb92c6b8da87c5eab8b158d60b0f1951bce9dd5a6ef319a50ba26098be87aa1735ab515b0c899a414ca0ca9036b12eaaa376ba1a653254e00974ac4b21bac5ee456f492ef404995734fd76a5c90e078c1ec3b5c5c9e2ac01b7c66e86b8ac1371f7ced3131260de9d25d46b7556e8b5f899b18932a72ac3027692aec31127f9dabcb0026dce36a17b0997a793573e58131e62b5bba676f219cd1ce4d2ae436b8ade9c6d8da54d8013119d74a42bf61d5656472b25b939482438ad3327a2c8d0b89345ba3a4542e743567b39a1cf2c4153457259f44456c331bad2587004949b26eb0ce2f477255e0093c1a8d0e625e8dcb (by decide +kernel)))))
    (s 98 (k 7 9 14 0x62449942983c4f80a5960b84510e31294ecf6835c251e9a8e131b54bf08a3414eab1cda92da50b12cab7c9de8565fa52857f64af43ce929638338e7e9b9a94ecb7a61b40fb48812c6acfef4f5b125a8d16d88ab59a81e2485fa40f3503fc29763aad061b436a1709f2d1580915ee128f4e3bf24af34950b34296e83443e40f71a0d4a6f4ecbe1a4454a0e57082823a4912d7abd0e3bda4463f5f6ba34a6a384a2af771aa8901e0c4a20d15ce9452e1387451ac29d56434db17917a40f29a6a75af7c2c10014c1529956798546e55c295fe58d4b744dcd4a78979b672ac0b04af0a6f4ecbb3ebd1269d496a973a5087ea54216346a3cac76992d72b47e926e6006a9715227795490ceb82d06894521c47b08942c0b0612a15a44f9278b6089da6db952c353526034768b08651bd39799006ab0a84dd82960cb6669c16382cabbcd854a1f60ab25d19650faac068a8ab5da8ae8d4f21d8719f3 (by decide +kernel))
    (k 7 9 14 0x1a982456ad0e5577e884aa05dfd485b2e2a714bd108a196ab6ad078bbdc97be5e2ee77bc1325ef96f4d08f96aaacab15427cde5471cde6a9d26e77160d6a4d14b7bc0b9f92f7123570312d15c6a936a5ee578e6808c0f5503e06234a857c012627d8d162f6177a5344f268ee344b842e834eff65a8119e4afc42823d480dd42809d0b943719d608042db20d5702f53278275d0c4bc5c3dc724af11e29d15e402be2cb3c52bf9808537a765c2b64467484a305b583fc08f26da852c38ceb6cbf10b4ad29e57c935466e59bf9173d1f2b5397cf148b3218d65b493c31dbe9527e580a1a24d40bdaa39d649748d70a550952f465348bdd6800c3319aa17cad4aae52bd92a46be899d3e5717582c37e53a7d5e2d500d9582de0ad540abf4a940f4783b5c4a7fcc62f3f146ec41c1a527a95e01ec1ab2af12bf401fe96180ed781d749a85e921af3818966ae255cfe4f9689c371864ed3e7b8d1c33a49b0afa21d749a64c0293a4a8003983e801e0b03d188d162f83a37c54857b2d1e0674c171a365700c019d66a859a930722303eab820797345c4d1dd14008c0f2bd540f81d0c4bb19f3 (by decide +kernel))))
    (s 95 (s 123 (s 125 (k 7 8 10 0x1ac821ba7d2f8cf835d2541a45998d018964b87251ac944b2ca56694cede4712c19c0db32372010e35d2f9f2ba5251adb22a02c795c96b9dbd0e991ae0694e36cad9c97c2d7242cfd45bfaed60292c933c07678acd6cf23c192df7f201aede9459ad76b518c5c960b16f258374a3ce0d8c0635da6524ab58351b5a2c90532ec705e96050df381721ad62a8a1e97c7ecc6a4b1668e9e637c68d8c0625893 (by decide +kernel))
    (s 129 (k 7 8 14 0x95960974a46d92e15988352845a10671418490a73580cd52be92921d56ce95ccb7c85e144a10c0b6499ec05703c8c99a8d8543c00a090d691cc90016159289741bb5f6dfae456701f2d80c90e00902b826a90a09014190028248ae26f5e444702d6bc1a0db499d38a78a9a98ec05391eadd76bcb685e44027aaaa1780d8024f06a354ef95c389301d8ccbd502e647cf46f96bd68942f2532e064a67e8d9329450ab1997ab05d6a92db5b6af30ac0b322189312c94952b9595b66cab5b532d8c2b69a5cb3c27785607ead892f942f250192a8f4694f2b (by decide +kernel))
    (k 7 9 17 0x1aa0c4a0e4e839dac2f0625393a56966e179d76fbd50625299a33c483128fcf1217e2419a503996db396d5af47ab6d127a12b41b043daa7ad6d9d18332dafc2dad5b25c02853dc80d76624d6f01aedcd325c59adf2584d4e057d1833e516feb254dc6b1ce56f993c9428758934694d472334926068a2b606b9489712fc64a24041cc567b4136304d33d1cd6f92a6cc9694cad141999f3df2559666a4bd19f304eacf70a737c6d3e01683706b9f3f553925ae5f32415a7119ae5f2741593385a6dceb06536696fb07cf46197ef6783e812d95d805e5327ad6eb63f5b08dfd4736326694f2b22c86cd1694f84b67cf36e7524edd95b98134473e35aed6ad49eea75d8f46d94e237ca5ca9ee993fc64cc94db92c9635a532ca2b2a569763251bd4b9489fd74333064a05c96ebf525b1563118d6636c097e3126393af5d2fd4e849831cf6701d60e0f3893d190df3b66eb1cd3751ca8979a4e58c6b0a72301b2f130e17b25768166a1583ca22e18485306f994a6b37cf25e2e24c07237ce901e836464de46a532bac8c19c064b803c8f346b230a72348ed991a4302cf6f9ec01e4624f060352baa4598d6d9f3f2b5ad0b (by decide +kernel))))
    (s 100 (k 7 9 15 0xd2545cfdf27fcb0d3325853acd9f824e6b2435893bce5308be56c5f0304abfd7e2f494ef65fac57a355a65f2f92ff2c0d7ea2bfcc5e14d73c5e2b468372f92eeb22d73070a765875b4e86bcaf5da6a6f9ccf13fae77917aa08ebcc8774e7d643414e1570a717fa67b4eb22f46f35982dc14ee031bd724348bd1fa9502995c96a341a19126195be2bc3aa4c83204e286bb491e2a65aa48829b0d5691e2a65d664b3c853caf32ab60e8dc8b551ad56890183974cb322ca4edda92705e66f7f65cf2ccf06eb4d844a34a98735542e544e6a32db64a4bf7b2e6ce3397b0a4bf35ac86ade6360fb27b4a37af4643b523cd2c2148f0195ff359ba5f6d6a0662b91a646f31ab5236499735a835bc865725da6d8a99ae5cdb84dd0f8bf7e37a649d83d7fced45fc9fbe478ac34188e066a274a8bc6f071ba091893f1828dc12ddc400dd61818510b6dbb7803586628f35ae2fc1ee44e7463440b7004ccd707234cadeede55bbca930b98b3041aa6031aef2a34ab88d46a1795c2e204b9530263920a7922afabd715aad8d9105c2a9d2806c97a6103ac79e0ccbd19e6132e2fa490ef2bdd36d25ef8ac0983e75ee8392e86951f68107be1ccbd1de429e5763 (by decide +kernel))
    (s 118 (k 7 9 16 0x5277219dac870bebe3f5dbc19532c07638ac1849b0c67b4ebef55b64976364997ba338330418955907ef0a0045a0cc329598f4b07ef0651701e3b2c94afc1c8d3275c8ee79498d42719ce66374993779531d8c33b992baec2570a870e1776e2e5b86306619b3ae54787593d8e4b252ac0635ae5c5a7eb9497068ab85376810ab9953384997d66304c4ada7071404d16b52495b853757ae3dc440d5307e04ced6b94accb219a51a664294cfca6eb54e3524e0fd48c7d16b2d3ac976d435934e868068aa996f5c56082e4dc672292947599783b1e8cd6d978669e6d5647323f29a409f2aac37b1c8c964e558360cb0cbad024520c87f5f2b648fad5638ad140bc510d6b25e6e4bf59cd4507e31712bdf5fbf66a962e35c305e10264392ce692c5783461b40be8848e8b4c7633692f33f18b30523f805b1e0c7344d19485920270df1274ec28e1ba23f2a8c12ee3cf1d87af6ba1b65e08bb631ca84cd8ea9a654781e6634786301a2c0ebe723ddd9dd11c194c2dd63cdf375d5f8ce6c5464a9a6d32e53e331a568a0173d4871ce96a3bcfd22d0e69663450e2640b95381e98a0220c86a945a6302f294afc60cc4b (by decide +kernel))
    (s 94 (k 7 9 15 0x8db74e00474bb3e391c2487350e9dbd95ed45078a2689f3c193167134f699351ee40635fa90ee2350e9dbae697c765c27d58bdacd285e5254e1b9a4ce4107cbedc822d1afc62cfb6ad57fcf6c37f035ca6084351b24ab19d0e690e74be301897c99ae512e19a93b031b67ff212c73e7dd659f3d4645aa46f43b6d8a12c874adca4f9785f2c9ba5097e3f51c8d70aac56aad4d87ea39f2fe4d5baab7218967ce07cb6a996eed535fde6309a2a8db35af738138c202e66b94dd6b99bcc6dccd51b9af96f9bae57cf319aa8ca9916594cdc7c09c04c8aa734268a43546c321facaa724bfcdf05b95699154e64375c6f3b486c12178e675a2896c3f4a540e56d0ddc8136e6f923d42d68a2c50d5cd67cf468a1ca56efa4999ac8b21a4348b21ad5e4b4b51aa8176ee8a1cd2d3843353c9e6cb952672394c1e9c618d2e4868b35ca714643407a331853 (by decide +kernel))
    (k 7 9 14 0x173609b82c31a9c92bf31e096b91226f2a23f3cad43da6c160da69b712ff235d8e2becc9e566fb38d7e34684b92fb317c860f5ed5eb88c97b315f66cf2332d54695499c5f8bf791ec33e6a93eefb4c83c5dbd5f8c4b4add2a0f84a2a7cb074cc99e7298017b55adf6953bcd8da6a85523ebff79367394e6633e393ecbb733d83270596439743951966b21cd6f3e72b179a7076381aa56f2a4a957bacf367f9ef4e5e1b9e6e8abb51af2bd7659320b31824f30587116c5ee36ea0b1665983f28d3b32cdd783456f45166f590d17a86f17de4ce6505acd0499783b1b6df5b2c01e7cf6a7a5bd56ab0872b6381a2735599932b3e695e8e56cf17e1c86b514e7921a2de6f052a5cec8c6c364fa6ea898af56395386d31993c5b562fae156b5ca70545b6999e72591795ee5f24790d7ac5691eecee88709748b331b2dacad6eb7d679e01676349b243986e3c92e45cabd6a3d1cad9522c38a93bfd6dd190debe4b51d66b285f2b954e69c731c1195a33b9ac5fc6c160a73b2c1affc5f8bccd8bd7f7d90593331c8db6e27c4e2709889be26f334e9ce0b21ba7ece5663b180d3397eb7b592ead73679307ba288d160feacac8b94b09523f422f57958adcbc8f15b97e8dd9e247ba6447a9c62e7afd2c7247e81e795dd6436499722649d00ce6c5437acc17a3dca66398ad1e6e982f2bd5b07c25865687275fdb6108aecbc55502f1cd58c5d560b2666315af4d21ee6232e15bc649863caec695853 (by decide +kernel))))))
    (l0 7 (by decide +kernel)))))))))))))

end OMA.W315Endpoint114Case4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 :=
  OMA.W315Endpoint114Case4.closed_to_case OMA.W315Endpoint114Case4.closed_root
