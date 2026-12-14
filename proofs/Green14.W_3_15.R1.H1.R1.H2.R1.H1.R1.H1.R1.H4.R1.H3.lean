import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib
/-! The bit-parallel progression checker and finite-domain bridge are adapted from the landed W(3,15) proofs by Michael Siebert and contributors. The packet soundness specialization, search tree and closure rounds here are new. -/
namespace OMA.W315FirstRed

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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
def reject0 (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma reject0_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject0 N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject0 at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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

lemma packet (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject0 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  reject0_sound (by decide) ok

def rr : Nat := 0x2000000000000000000000000003000800000000000000000000000
def bb : Nat := 0x820820020000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 122
(br 127
(br 126
(br 138
(br 100
(packet 7 7 9 0x8522f2714d9ba5f1923a14eb8b164e998a6aa42a73349ecaad78d245882a5e31d2c62e18b3714978d0e6729033a9d2209736965a49e55a5242648f8b85908f37d9ccf63061569628b428458ad30d251b41)
(br 88
(packet 7 7 10 0x1272664ce7ab2d84a2c645c4fa556660a767a374b4de3b3123226258e6eb3a2d1ba5886cccb1ac317a1ca48991749cfa55448ab4265220be53d9c45de28b189f6ba5548b9327d6885926249c1c96493dc4625d2352b41)
(packet 7 6 10 0x1e2428942bb3398ab45488ecc4595e2ad9998729099cc424ea991745d24634156a3427e4e5544dc1f4a3554fb469213398a937b13398c36522c6a70ce19d4ebb296ad25e999033c893aeec611aad45a7e829926e2520b33d4fd8c9eaede22b646aee62e1)))
(br 103
(br 88
(packet 7 6 10 0x15d1e47470c5d0ba1a0c89aec45de227a20c8ba1c5e5298c0c4d62e25c56e6b17179a7965a1957aac76a215ba5ddd3798886d5ca1c5c8593655d2f3794ccc50d0615341d6d433394e56c4cd1734d0d2f27)
(packet 7 7 10 0x45d314ca3411742c7522c9046a45320993ea4440e4e436668d64a9c19d1a8e8a8a628d2ca16545d0e0620c9999ce71d55a749aa5209989a2f490969a6331d1332948842e4f3526e0e67725ca7a7c76624b4a7ca49ba86286972ee4f0d17699c4c46c5dc2ad))
(br 152
(packet 7 7 11 0x5c69699ab4aa9414b94196a672716b9b897a6f6b25e9bd3e96162e59997126ee52e32d93c3452e5e93c6453dc24a58e9a8c72f82fd3c4a58eabdfd2a18f4f18699aa42aee1a9ab46397e9252c63d3d4f1b14333856da691116419b44f8833d99eae2365f20d8e13f4914994cbcaaab7334b8a5ca431e9f1b129a7ccd4e12629f834a52f4b0abaecce6f1d)
(br 75
(br 173
(packet 7 6 10 0xa8c4c4cc7e1cae1a1c5c49ee2056ac5c3430a0dfe661e2e1a18fe2f2914b94a6e93c641a75da594393a660eb354cc9797c999a4418d33a94b4986e9e122a714e9d2a2282e950dca3c48bb0cb2b10a1ca6e229f515066aa12e894cbc34eae9790ca59299bccce71d)
(packet 7 8 11 0x4f62f4b12f8191d99d3c8e89334e962530d45d198182be1ac947667370e53a8999d499a791d2c3194f9c231c99c5c94933546fe712969989981cdc72a554221a9923b3357d0c53c5389ea3ee74b8b88eb4c478476168f5ad074b0e58ba4e8cc0e6e177175044761646606abcde261c3352af2d081dfe2e22f4b283039bca48c91978c9e8769))
(packet 6 6 8 0xb3b1c18f4f94a332f0a7c351d94ccca9899ada66266872714e344a7a4927a1887152c704cd3f49c3a9e9f1b)))))
(br 116
(br 103
(packet 7 6 10 0x45c8e97320e2f2d10e4667685aec8b858955ca0a190cd50b0b1217293b8cf438e850cd31d0ad22e8ed6d1a3b42d2e2ee5a45098eaf355dccc20c631f91d07e831ca93ad88bbc68623e8324c476b7335d852eb623b5b23b3799ab42675b4bac4e727)
(br 75
(br 173
(packet 6 7 8 0x42c4a65e8bc8425f4bb181fc5d1d1175abc687271638b89b8cf630ad50abe3a123172ba22f2750d35b1c75e333)
(packet 7 6 11 0x4f42169994cbc4be06085a64d72999d3c11d49cb696554a5a2d5121ae58190d21b5547667371638c9199691945c94c2e0642d1d999191e29993d0c9b815ad515ab19bc660696881c5e665ac86c0c11b4d86ccd0b1178c8a6c65e34393da493830e6f1942e962432f08f8bd3c099aec2f32a89cb378185ae1737476662a37f1759490372c5c94c2c9693799c768731))
(br 152
(packet 7 6 11 0x8d99c8f91d2431fa582ed274f8d854c6e66c723650c29dab6b21741a9a672705dd55326aa3a4ec4a6074341894ad44caec21e424a64e83ad8ad2a7270adaaaba15ae5a6c0e6e13a8b266121aaa36068d99c8c91b13ead275aa2074d4751ac71aa13ad524c9d4e6d117639439392714372c5d210e5628b2a2e871d998ad286338e5a0a344692145eea99819031264f0a999b1c78899a2e4fa4d0e365f)
(packet 6 6 9 0x11d63cbc23ac797cb447c4763eaf5391f25247e831d63ccc85919ad853d4427cbb41c7c8ea335ba988ec7e662670d2668727))))
(br 106
(br 124
(packet 7 7 10 0x151aa8c315743aecc796c7c245315691f4357642c4bc36d654d4ea0c9c9d84caeea647ca7dfc2af6556cde0626f0118e26ec54d606ad14156857d5ca74caee272115a24e965d834d774d0c38fcb53512da787725f4f5690eae9389ad554f1b)
(br 152
(br 93
(packet 6 6 10 0x1e3190ad909a69695709996d4cd33dc7d1716ba989969c9c5363a14c69ab41eca6a78f8534da9f117171a71dadccc31d2631c99a1c935694909dd469ec749d3e2354f1b)
(br 75
(packet 6 5 8 0x1171864de3a8bcb424da65acb5cec4ccbe97212b612d5698e8685c9c03f31d6d438ba1645c8bd6e3b33)
(packet 7 6 10 0x2b58e265a647d1e910adc766629e368b2663189992d8bb1c69c6c3988769c9c267278594f8dd55224cc69839c04a189ead9998d1b4597c4cd1620c28846d8a514893b550c94698d8e0833eb4c3e8de730c539893265a69113e0e66f438832675b106a7aa8c6c72664cd1e18cc20a31942c8ca3ad378a2d5a6d)))
(br 75
(br 173
(packet 6 6 10 0x1352861cc7e20a506d35d45e3b332861023ec5ca78e8a1c5e332708baeeae9792f15a27c1a632ad3e8ad50d8427c73b18829f5a6c59d93d1424f55593d8c82b4c20b552191d23b05628ee6721)
(packet 7 7 9 0x53cd4a1ccc4dca4cbe5a8189b0a140cf6671d15a4d44794556cde0650d4f96c64434c649886d5cd613e21a1c9c4cd1a26e8f50e6a25b3721a2034da7937338e93526a2b66f0328661a2f2d8c8a70a7319263b099dacce6b23286d0e4f69))
(packet 6 8 9 0x11da0d5c39d2e3f2d2ae23f57968c39ac6c14ef1a79412a24069f538ea1a11d4fd0455ce62b7538e9559ac063f3329254d4e27aa1c74399331fa08b4c74a1c366727))))
(br 141
(br 124
(packet 6 9 9 0x8711621c4a50e8b2188f9f58e12770a5a9544d6a1210c781cc58a2366b5553ab4628bb26b034684bd5f1f0472266769aec45850eab1f338bb25a2b4bb94d3d0e43ab896d0e4e99)
(br 138
(packet 7 7 11 0x89aec94916430a6536933313e11a874c899c7c99d0cea226bb09954b44c32a7333d99c1c31fa98525334d475a3272a6a495329b4956b1c68881cbcbe9d8466775308c9f692aadbc99d7e269389894d56b263ea714d09362d2cbe49cb4a2c163c7ca5274b08d70d7e8717)
(br 152
(packet 7 7 12 0x57c8ce36caad4f422d9222f359ea3a712ae08fcb69b3345d5a117574cc0421c8b6494f4cae6a722e45e4e34c8b8d340d8e6b0a7638c78bdcc4cd5645e9245c999654588b49dfe53435697c2a73317699d242e31f5095223f3356819d534d5c5330125a285a695ab854cccd3638d350e4e7b)
(packet 6 8 10 0x63a9c2e8d110ed35dd5c53830e535726a266977169a660bb4a93db8c1463c045164e53c66a71f1334580ead343d26ae1a6a915597a528563d3c4cd8f43))))
(br 151
(br 76
(br 75
(packet 6 6 10 0x16b07ccb66e93ca425ac549e530d13381c845689ac06b7131c215b3d90c86a4ec61f428733219ac58d553e4842f9615566729099ca6c278d34235f2908db4156838ca429e073164889be60315)
(packet 7 7 11 0x434999a71f15586c9c11f33cdc9aa9c26f0b9497e060ada7e16d393cc42024dd52af968ab9dca7121b1890a7eaa6781885a1b6393be413f5b69913227032aa4cdc2af2c6153aae1d63698d3141aec2e073707d4fc9cce13d6299cb1abd4f15))
(br 166
(packet 7 7 10 0x96d3d330e623c8aa2c7381a4ef903dc7da693b843b92e53e524544552f4b2de4bc0c9ac9df29309799a060af80cccf640c315278ad048a894c769f3339899a3c2a63a8cd3d16c90a0d5e3e2831f11e31e967b25e5a4d64e1018fa3a7b99857d04a9cce2a8d)
(packet 7 7 9 0x486b697454458a70be8b4b9192bb154c682b11192bb418a88aa3662c912625ca722d8e484a0c5606504a793be40c76324ed38ca2621b27485f249c938aac84adc9d3ed398b84a595b99933113ab85cd5eeb55a089999190849cb5f2974c69f29)))
(br 69
(packet 7 7 12 0x22e97b1ca5312634b1627888cceede12ec703f418a74b85cb44de163c5411e2a094b43cdca0ca55e10b96a635d4a44a6cb4163c5455c04f2fd266222e558a92f97358770ee4f09e129b1bc52e3f49815d339de636712f3785c0c5a65219258d962a58e2e252718e81e34da4855cce4fa0c545054d8b856d1a5f8ecc4aa26f292fe4de3b3102188727ca78363833ddd7f9bc561733)
(br 87
(packet 5 7 8 0x1630eb271412accc4a485cb6c6a58430e2939389399a5c50517469325948bbc4eb15)
(packet 7 8 12 0x11e23d4f13c5c395260aacf419dc4f841dbc9f11535cccfa58c8aa7d3267029a1e2e1f2a12743ca7c2c53a4f91f3d91533a0cfac712db18a0a2f9393896cdd2724e9bca411db8ad64e23b29283158b847cdee66310d3c92916a07f6b9badf0b9681a8fe4e83a59170e24de16832ee0d299479ac1327d4ea4e0625b7713243977819acbba4cb1826d8e8a18d2a81bc66697))))))))
(br 139
(br 89
(br 93
(br 106
(packet 7 6 9 0x46485ac4216b13acb43c831a0d6297078b250e1633095c42d1e10b094b9a43184f6a27f2b9cd629502d91caf478348fa2b20c41a3d2e27e8f27e4b58a46e4e4d0d61aca0941b6934623c4359a48f4f4350e99)
(br 141
(packet 6 6 9 0x47ac49921c0cb27499324797f43c9452e16950938e9620eeb142c9a1a2b12530b92843d2c47ac52b4f)
(br 111
(packet 6 6 8 0x3842e83bab4a170d041e286a455b1d04b08f3c89e82990e6042cece6958491d1f4ab95c3e8953f8933bbc4a186f161bb95e7eaba3e26b1)
(packet 7 7 11 0x4542c62b0d2262450e42d3227f1358bc4a0843932e10799dac5e28f252126e17882b5c2287410fbc53242c8589dac6c2b1cb423b57898ad254992c676f147c948e80ef5148a1c49caa57a4dc20ae910af5712d78955624344d61b512522330d58c250a14fa5c2c9694b85c344192a3ebc5320aeaf04195e87570de0a24ba18e61fc2661297a7d2d1efd))))
(br 111
(br 128
(packet 6 5 10 0x7723c186a0b5481ada5c285aa8e9fc23af1b191d3543b9353fbc69612a7f8d855bf482a3af115a255fad50a59fcbf1bc89740fe4723281091569414eade76730fda289ed2e36e1)
(packet 7 7 12 0x4bc30cc44ad9c49893dde1b431fa4240e65f58bf63298d6c03bd8e8a09558c96835b9195b1e294b868625cd51da958689f89fb86c22823c67ee1a18788f149d46fe5b89ab4358853f94b1436ae0d2e2821fb6346cef434653d4991f27e2af293ba7a43424e4f05bfd0d0654450d3b2746c2c4e1a5bf64a2a34347c2ef5178cfc2867f14378a829d21d5e271d))
(br 87
(packet 7 7 10 0x3ea64adcbc44d221272721afd0be3bc2d32216810faf10972fa26a16ab240b2813b4ba1421865d40a75aa0f149a74a947c74237234c87ed5c4a8814e9cdab010d542d1e14b8587935a5c7086a8ad1b358a592e16774c8f114b7095ca593f23f4b31a4ed50a1d2c9693a030b4387d1231d282611153a92e43c9d26ad)
(br 75
(br 165
(packet 7 7 11 0x15b0b186ba4b72920614843f2d0e62647da0a76e2ad012e5e5f4c886d0d5a25450e83516a8ad2b6d51436a95b9682c5ab5b84bf47e21230dfa7f14921a455874307d84d3c970b47b2474a860db4f0e13292f2dce75b047a0ca3497e8a12c4524cb0b6a94386c74a290927a49084d6dfa3f6a90b47839b565f01)
(packet 7 8 10 0x18ae92871d085cbd320953fd5daac9021c5f5babab4ad84e8d75b42d5a0919dd6d0b8eadc919139785f0d52b4b657a185f0be8321c8083bad9ac17d0244cb191321d6e3a10a813549d809fcd5c2d6e13b5896c53e76476267f42d1f3f))
(br 63
(br 141
(packet 7 6 11 0x17d0a1fa5f10a95cbac40eaa142885488b12a4939fa82a744993a750772993b4794d5b81156f4b42a46921435113f7ed2e4b1d09109a7da48c34a8956a87d216a12c40e6a94781f48a2748d249ea0a9542b244e89eb244ee4a4ee7b1d42843d5dab01)
(packet 6 7 8 0x1622c5fa850524eafd94956b72122c506494414a654682aba55aac927e2c53a27e850732e8a69d749431059284d2ca75aa4941ccfa0f1549150a91091a88911224da497d92a756f1d))
(packet 5 8 10 0x4ee922742469323a7852522b7678156fd4e9dc871aa568778e94d2f25a122774e91d82adeb727))))))
(br 103
(br 151
(packet 7 7 14 0xad0939389d3993f061479ce9703011eb74bb194344d6e2745bdcc16a63a1a9f4b819fca195bab8575227f11e2d686a7d2e065cc1c28fa192e7e8b09527f1331850c5bbc6068b1135896a3c423eeeb106542ad63a8090d0593a92c23edb135698c933485bc0c38a4c6b3e809932d3d4e56a4d220a7c0d1e23b3374ac4a584ebc606b7163a595b9994f81ab4e697)
(br 91
(packet 7 6 12 0x1628348d8c3c6871d24615b0b2591d9d831a3d438981230b4192c20c1d506fd58a3a73a5a5c7286931a26286b52b427e72e2cd2b1418559728315b91b9455905a1c74fe2b74b12912f4d58c8ce72713d4ee9a24eab22e861574d417362860ad2ed0d076349e1626273252ad0739484a67a8f9ce96e55885664a14b34c9445d0d577d286020c8f2e92e87631ce97291279fa7627447c82b5a1bc63b03)
(br 116
(packet 6 7 8 0x2867f0e614d4327639b949e1628f0b129cbb1d9fa2c48845ac4e62b6862b418c3eab4eb1d24e15b3339ac47e09bac5074b4cd1e97)
(br 126
(br 88
(packet 7 7 10 0x1ac278a793a0c27a2c9393386a5c9f9131761cd1733b594c2ee4681820c7e97938954f42534f919ac41933299f44ac34e7570489ca835d94b24ef13f88c97d1644c26f1349cd23f4bd0c206775d9034b9330fe48cfe264d40ec22e53034bac74b4cce68f)
(packet 6 7 9 0x43440cd640d32c9048a02994680652ec750a9164aac4690d55a742329193c8f11dab9ce06297592335113546b94265224a50d708d72d5d92306b4cd0c7311d4ea1a398fc25a753086d4ca3d2ead))
(packet 7 7 10 0x1190eeb5157158950b14a9323f4184363b194982467f1947aec18cae18d3a0633cc3420cfa9d1f8ab9a4911f51e971c23c5135888b2ee16050a1420e969d2795739c0c1dc2c47e834a93212d299a526bb56850c7447696a1a164b626bb1195683c5a2b94e9424d47f13b3fbc447517195894b85c0d1f25)))))
(br 75
(br 111
(br 128
(packet 7 7 12 0x27481cc5131139a862d866e4dc9ba6b0335e0c4e8989cc4ca755a17c912767338542931aa0afafd341cd1f61087266826a8e14d55a5483550f6957d9cd611f5f55c28b6d629433f89ccc2a50e57862e5e43899134193510e2fa845095ae14984ea625906554b14194be2965f25a85860ad3cd8c35828b67a0cd55a1c4e126afd50ccce75b)
(br 142
(packet 7 7 11 0x1731e218d6b4329652e7ab985705b82b0d15a184f6765a66767082d467e3c56a4ce1b432fdb48193f0be9327e17d277fa1a0ca58fd07758e53434ed260fdacdad4d15d9f9418cd0e673716b9d8a8dae661fc86cceae1e3512a29ea4c5653dbb97fabcce7f13)
(packet 7 7 10 0x56c4df070315283074a3562730e2215622355e9328623483899434dcd61074311713ad89d0c52e91370d04388737ea26b126e44e1a8d4983b050e2a639ba4c11a4b9b89d49c0d5bb1839bf42dd075b07610e44e7e57318b7330b17893b399291fb414ea4efead)))
(br 91
(packet 7 8 12 0x149094d3d3791a873f043c0ee62970309d25ea5cf6077339880c8cd64fc9f92f8098e2625227b237ea86e5c19fc4a5ca2876382a26186355061dd8c4de866b0e18e8978a0a163b578990e7e05ee510a0be6572b0c8e843399aa83a5d6c21e0613b4102dcdd0b1d6186acfc6acb417ec729056ca6961e247aa4ad9f92c9b84de3b29a581a4598eac423cfaa92d67f6929e89c9d070b)
(br 71
(br 153
(packet 6 6 9 0x86abc318fd9b9cc0fd5893263578914bc26476af038ac51673b39ac326174306d0b631cbc5059216c6397dee7f13)
(br 93
(packet 5 7 8 0x26a2133b58d0ca18d51aa2829948cd531a7c0c129b4ab68713)
(packet 7 7 12 0x25b4b072ac4e63944cc04d7031cb1330c058ba4e63b81a26a187327a30e9f4b0c3a7d0c30e3b137e8af072c4cd261058bf6269d81d5fa61a5a0c203036a8176073f50c2589e9354a4ea8358d2dfac32b80e131bf67f430b14c93704cab60223348d139c0cd78304b9f901244a7a2e062d24b41852cef4308d648469dca21dc2bcee1d5092c8ea0d870b)))
(br 31
(br 106
(packet 7 7 10 0x42d331dd342c4e217c80880a847673998284e733085a84ef4b61d6c40cc61c41cd5a632ec7620c61906a708391a06bba78c9177010988bce72718641b149180ee9f233b8a139bf43c66248d5e2034b618a13998eb757123a581fb4b64c8eb69986490c1de3ac310356a0e1608318d3279041d3cd2b109531abd7743)
(br 116
(packet 7 6 10 0x18a930a149c2cb124e185260ada865e937681070b868eca5a7532106691165f13a1d5167358ab42829d40883039b0e5f5b1070309ad2d372b8b5add0d62e5097d8c56e5ec3a58fd49c49dfa7399830e970b2db4f09328c36871d)
(br 126
(br 66
(packet 6 6 9 0x126203094ca9c45817de28b2752611622dc34143ab41165f4c90e3c484b2586a1063b9479708c728263192c350872d361ab1)
(packet 7 7 10 0x25aa124f43063648e558cdc9d0b130e862a4fa32543291421cc85a4dc21c30d6487291562ad252203234e83ed3450da61a99106284656293a1d49b913abda44a69f23113a7a461f4e75b56e24474c954865508a1a756208b8acbc5d92785a1c42e1a2d30d2c8915066a93143229164cce686ac55a15e652029d15a3e90962c353251))
(packet 7 7 11 0x31444e1a18a935394b40c498ecbe1f4b6c90c5a69314ec04458396524de2a930be39c0d331d84d4c6930c733ad82fa4c4cd8a6389845d6c22643a2de33313218e6958aec2f9414e93307158da6262c478a4497c561a930664352640c96049ccde3413bc2e86ad))))
(br 161
(packet 7 7 12 0x38a4c8a87d57b245d84eb9491162bb0b622e462c5c22a4b12f94454932469621caaf4e9ace21861c491a88e52f82fa2d8eb142bf42c52613fb6d3e3a56cad9744692958a127172ba40e28d6492209515e5722b25622641c532630af31ac576d515107d2b96c9f88d278be8b8997f18ebb23a504709c44c97dfa6b0872295cc607d2b86d11a7d1de6e29057489c526ad)
(br 151
(packet 6 7 9 0x406676711a15b999ad62850b1498e6129b9d2d0d8e9732c75b72ba42c6b607358d6e6614f7361b5414f0d175264dc9ba9caf8080ba8153b1470c34468fa205520d6c529737538d59299)
(packet 7 7 12 0xf113a8715a789ceb7330099bed06b69d0bb4aab729a78b186c8c638996292d48e1b13056d26469988731c58858cce3a0bd5a73adba43993330ed291839ccc76819a6603233581763335c8cc3a78a7035c070723b980912bcd63315e630fc8c4053a24562569ceb6d5)))))))
(br 138
(br 47
(br 161
(packet 7 6 10 0xc708d63b24a09418e9923252a4356d4c8af12346aad227f05bc9cfe1231d0ff636f8e563a0c8685316aa92ae3a2a42c61ae97289faa4468e142bf43855257a659221ab12c66390d99ab68d18e18e538690f0b56a2c27e8b569ca22c325faaf708df0a4a46c656bf437d161936d57ca61a0c594ab56a93)
(br 173
(packet 5 7 9 0x1f499a7efd03c6633f4583e9d227578e72f0e6b711a2833756893046bf68270cce02df)
(br 185
(packet 6 5 8 0x91cfc989410ad86d2d5e1326b0fea781cbc14e8b298989fc85a1e061566b3063f95ce652c5890b4cb448ecfc9fa5e2930d9bbf5271b24615ac59fa7650449ceeb248c21a9356b169adf)
(packet 7 8 12 0x5fe66266df0fda0923101a29ac85ba69b7bb0cfc7294d0e9b4e0e3615f6197d2c9192360e3699d7c22d8a9f88ec6d5e2e4132c5a0d15bf631261cc394ff035b95e21a932ddbe1fa732161327f8184ccf6672f093b1855cde06244489271d0f257c0666df358a5c8c459414365e15e9315a876fccca767))))
(br 33
(br 76
(packet 7 6 10 0x50d567f2bc0d767aba9c234fe45adc49d23ab8af1e287a18af3c4ab92855d6c559e22ae83436f88b11a878daec9887088e8b328fd7884bd8a6b46d4e5595ec915e0d64b2be820cac56182bdc26f15eab16345c6d1b01)
(br 91
(packet 6 6 8 0x83428e518656ce71d3aaa4405721015c9fc3950e8b53858c750154a340ca7f4683688d38a1d1607f46c0c23687274188d2b68faa4e691)
(packet 7 7 11 0x58427d7d630933f864a350f43049ac4fa252b1234a20faa90ea64a4458a34d6236c918aa711a46ce6495371174370aa446cb3a86869fe4e59ce6b142bf41e2868969fe525d588b4a5a0e34d46ac5ca08dc2d625d0a4aa66e738eba41cce228691aed72808b50715dac526384769231174358aed2adf)))
(br 40
(br 76
(packet 7 6 11 0x21a4517429e1a236934d0b19894991d042764f4890e13b9b906916f846a1cb14582ebc55ead12758890d151a22ca1abc45a1dfa1627120dbe103439c636bb0d19786d4685bb0c2be6f23a0c0418a919788d93154b1586c9)
(br 86
(packet 7 6 9 0x24c2e25d78c2c1cd271d09397a16ed073428af1cd1e0fd39c750b45b2424418e068b5b86f18e830635da4e4e11eb709bda486d669616682fd39ac4399434de362467d123869ceb228a116e9a4ac53176901286c72871b15e5a8e7378e8a6d2481a86c717131369a6cdc7ed16828d)
(br 84
(packet 6 6 9 0x8f10f3311d45b0c929c2830ed0a7b9a871b4288d11ae55b8234637b1cd1f03039a3c5b90e8b42841d651afd)
(packet 7 7 12 0x3f5d21c5be30c7347a341c4838e88d9c5767d0822449b891748ec72c94ca2ecfa46c46b94c938872cec72c9506851671767d589725a8b93a4386868f48abc3a83f5931d4888f091328e28558837e834d3a41c50a50dd22e5376f8717eac4c546aac6289db16e6174a696246b951d748729fc468589fd06911095c93f58a2d6ea7))))
(br 142
(packet 6 6 8 0xe514e8d11b16e73558b753ae453ad4215c240439adce9468af08d999cd1ea9049d6ce61728f24ceaad)
(br 160
(packet 6 6 8 0x29c7e84ac955e8f176808536c68d55b7c40d4e102b972adc6287350cbaad10a21c859fad15d81fd4f2f6485d42d5a0d6fd3860299)
(packet 7 8 12 0xaecdc2c30d9492992d2cb09291611613ad8e534bacd0c43454aecad94878aecad4cd345488f5690115e2bc39d8e52914087295b29498930ba10d45bc69aad1c3014c873132a711e49ab456abd932f1022a5c24c89921592c31314f636011f8957d9e033d13331709da16a2e552e11fa2864ee7b738db26b22450114e2d33780b269a8d))))))
(br 145
(br 47
(packet 7 7 12 0x2b62b46ab167e8b0ab2827f72c9c0d57ea2e7e0e5559fe4f4305891afdad87ed6c9492986b94fe0404773fb99fe06b71321ab49828a97e80957e9fd63597296327a2e6b19fcb9ac6a7a785582745ac4c3a1bf65220aa99994f0d5929599ea84c54c6031b055cce6e464a0823542738cbf531ad88727e94894cdec66b15f3309116f41039d8d22ab7ed6d5adf)
(br 40
(br 111
(packet 7 6 10 0xaf99cdc15719849410e7197ed6c5898326f293589fd763e48450652fdad957089bf5175b2b733bf84a4d62be673710611a7739d6ec6ad1724242bf2984846c25720752ba1d077fa1857eeb3d2ba21c54a0caf43899090a0d0dfaab2120a17e90d56212ab284e7450834c9093f563292820e6774888b0cc3f916474cb56b6bb)
(br 141
(packet 6 7 10 0x20b3f07eac5ca5392250d77690a4d5ce61fac915739c0daa17d93d342d2a192bf69e2e4c18b15d8c0ac64afda1ca4afac73326e29aa192a9211a5dd36620c3b4a867b01)
(br 91
(packet 6 7 9 0x2b5011ca0e594bf6b62635b1fa20c5ca7652adb94ff2717320d160a0a7652e52826ac0418caf95d55d3a731ddccfe0c68713daf89dab9ce3f03)
(packet 7 7 11 0x56a85173f0fe10f5b0ee7f7ec9c2b4506fb35818569cab908b569cb290569ce4f0d749250bcabe83454341719a9c486a0e9e284aca8ab15064b297e8265764ea0c1ad4eaf1fa8b09d558734589aabc48ac6ab2b8adab57094bf59214b8fe4d5e0ef57010efd94b24573f4580aca0df6b6ab0ab9c5632908710d4398c5641ab4c692713f8993f41e15222bc9388eab4cb557743))))
(br 106
(packet 7 7 10 0xd615d565bca44c6ae4c5bf5b094cc61a22c98c3503bfab453838a3438a54939295ca455611337a2ca09fc5591c8da9d32bb14d388a715f2d4d44894335ca6c24a44ed570998853c9c2ac57570af7ea4f43a0b245767e116c50c34594e57cd426aad458aeae4c63701)
(br 97
(packet 5 7 8 0x508a14cca414e7f22d322850b1b01d652b74eb948d93708b50c6d3301)
(packet 7 7 12 0x459352273fb08649fc55aee862b14c45841b855a20aab5db7c5492755ca613780cd53d428e5748e55b83f6b73525a245564b4a6c661abb6f852d4f9edc49e93180d34808a7aec3f6d3019ee26368d15a235d26f8ad4042b5014c86fa451a6b24e192fdaba86122ad5b856ec6912b5beab080a1dc2176df2dd1ab9b085ba2c56b7c5b95e818ad6f9066e0a12ddfae11fa2c3579682de1281a69065341)))))
(br 54
(br 159
(br 90
(packet 6 7 11 0x93092a7526df1160a11c53a7f085c0d3a8b25846a9d06b7029c874e943035bb942649310e5051d78c4dbe0ae2630b43d0e36bb03e945262531b09321de31370897a168b103a086b85a1d32ad)
(br 112
(br 73
(packet 6 5 8 0x23d1b1e22ec63c6d1e31c27945fa4b444d7631e034130dbea101bd768f3491d1278ebc42c3135d95e8f1384ecb69111b808f189aec47abcaead)
(packet 7 8 10 0xbb11aaf08d5084b5d8b756a2c438d621eb61768723e0a631fa0c65fa1811b01549ac7e9016f98d0f33078ab5be096c7d5adf47847b1cfe0f156a1c2b50e264662c2df494a68f5d811db6d0de25cab4235be10246b1c8ebc6daa145c4c22d422a4af649cac3))
(br 167
(br 97
(packet 6 6 9 0x4788f57916a107fa585ba2de23f4d546e069d05ba74fea914e1faaf4789495ca750e36c920c236a78195ee5)
(br 73
(packet 6 7 8 0x3f4285fa2755b431762b50e283253f55e8f252274a12b63b1b142285fa4d4a5ca48eb1e862b45da1c2b6ba49576af479290a6dc60298973a8c76365d)
(packet 7 6 11 0x1726b02063af1359fc266162b42e616f18e9768b10e1e299928a7119a1a1c96a3daa1aa356028ed7442d1e42e86f1092a86f163aed1713236282993f8265e26ada541438a0a651e5043f682f110b43d0c11aa78ec6c46899138bb43a3cd60b90bd0c5464a42d518ea7b1b03323a3d170310b5482354ed52b4a611d92aa43486f43ab51e0d556a2d6e83)))
(br 46
(br 211
(packet 7 6 10 0x11631f2f0a75ba0eb76308b9bc0c52cfe4188b1feee1fc93938215428b1fcbe2962720a530ed2ba4d5f4327a12d9adc4b8a6b69ad896cec176b996dc45c6b735b083f593713b49bcd4116a11169d78c76a313045a848da9d922e454531b8a742bd1e45a863ac3)
(br 189
(packet 7 6 10 0x5694f4b2176311bc192558eb602fc06834b46ee6931aa3c4df5045794e6e022cbf4197d8c87adccc578a12bd92c31379990525b712c2b8cd44beda4963e18e8b50d06b623e9ed8447e5a92d06ae18a0be8b50a1492bc6a313)
(packet 7 7 10 0x13211ebb5c8d6af15d6a8d5172b78f884ae5d23a4b73558aa710b24e6ead86aaec6291e8b11eb9b0841cdc6a8f19dcc4b91aac50c55d86145a3cde42c4891e8763ab46491b5d85da3409e6661a14d605357ccc282df5dc4c64b0d1e15e61216990d68118e44c4e8d192c3458911765731d26a1)))
(packet 7 8 10 0x8d1635ba9cad1be2daf19b85dd44a61165f21eb73309ed2d92c3083ad822daaad1416adb525788990c5ab95747b557648443916d508fb8aec2da9ea3d1b016fc4c4788b21eb606ac7d8e8f1aa13ad5809be8b132505be6aaee2610edf05f4590f5b0b71be6b4385b96c8d88da350e6b11a21cd68bb9c0c3551a11b055488f2dd425044960af1282d54cc4f2247)))))
(br 129
(packet 7 8 12 0x15d02b63a794d6bb4f094a9ec74d07f4ed442de3a56da4a7894ba68614faec745ba369b191bea1894ab5565b8b746845cbd9216f711e25cd4394d8c9ac05334115a11b632a258551b1ad2ad9a9da2c69925ec9ae95d2ee63d469b37)
(packet 7 7 10 0x10b96d8c156d5ae886cee5ac710184909a1b7c4bc5ba0ec618e15a8386c6541a1c9c2034f4dcd611db1cdc6f90e23b0d42cbf734985a56178d3d8626b0b0c785cdd5fa1c6c18f3786872c25d22175d5344dd8e29d770d0c91224694d564055a736a95f18f378d829b77a1cdc6293770c05bf33)))
(br 129
(packet 7 7 12 0x48a9ca90a98e9dadf0918e9da1fc7346adc5ba523149ba36020a7a697432a35929908b648536c69932420e9e5acfc8e93c538a0c2c4f4ca2de21325b0f24193ca19be8b558459ac9339899b7d4346d8ead)
(packet 7 8 10 0x939388ebc6367f1425688e95b3346e521844b5aaa13c4235d2a90789f4c7298f141ab67e8b0ada1878ccc50e66d563858cff0b11963d0e4e2dca1c9c13d5a3f96ef18d84766ead094a4e6e18b3735a45bf0d0216ad78a2e7e1176b998a90fef18d89991d9fa4426b3f48bc40f2c599d05bf01))))))))
(br 133
(br 155
(br 128
(br 141
(packet 7 6 10 0xc31254c492be50e8b31caf08f4a8fd4b5422ab05385524c47ccb5322068709194d0e8b08b98b0f066503f5528ba7931818a6d3c7cdcd26534a6cfe66910d617c2a4cec34f8c30d157cfc30c4ef92d616f6f5ae9aeb4781a2579f9b430cae57be5265241437352df32514f218d519ca6c305371a439884396a650ed3)
(packet 7 7 11 0x96a2c91bac51633030eb4c91d4b51a4750ad329a476625345363b5d23e999f8bdc7c25e9f198196b09899e474d99b545ae6a708d331c9715d509534d15ee115acf8e8af2ba534ce8b0cf9fade46fd1a611e15e8fa5b4e9a31c52e6267b4dfa0ce5d14d69cb5d6031ca6a169dfc31e628f99837b1ca295110ed3a699e072522653467c4d237584bb0e9624b45141a8d36072f))
(br 142
(br 141
(packet 7 8 10 0x2a4a66da6cfd3518623e9a708a7b84d3310c39884f95e7e48c2dde33f82822d5369061ceef129c369b59524ac813ea1a6b4ed6048a74ea27d23acba448d1649d35a214b98b4c578a945c8e9e0ce9f2dec3d0c3a53e2bd1e13f42a7cb628657498f413a8f6983a5529f3394d8771)
(br 91
(packet 7 7 12 0xa1ac4968b11ac324689820ed65b6186f29a30e5275186454ad3aa0a6d0c3a6a869709b91891a6e86cf45cfd2704e9d5360bb6f0f1c3cb4575e22d5533f459274fe464fc61e5a2bb719fa2e2627e4fd528b12da684b46a5d86eb12e117770eb9fa4f6b748938989d74b49ede12e759fdad259488b13f4ebf493c959e18649e9e812345c88b27cf154861a5c8f509d69ad3)
(br 161
(packet 7 7 11 0x3b444e2a8b30e33d5a2d65aeb04995d5e08d5695dd64b84fd746199eaea5c588c34f99d173f0936383adda5746861a5c4b83aab506eb2bcee30e27bac5aa5d9f4b0c3ca69aaa9651814680eaf1ccd96ef595567e19f651837889fc393f13f87c0d66ce465311d6a69dc748fd4db3ebb33)
(br 71
(packet 6 6 10 0xad2bcbb3f133a782bda6d6971a6578eb2bb4d8a80eaeb2bb4c19c46a5cbac39f89304babed66b0606d64d7594e66e913fa788b998cf0549b67f7f34bf40eb29d2c33e335d067c66baa59de6725)
(packet 7 7 10 0x18f3349c53d5399c94c383e95da604fcfd0b412a68b63bf44893192899a6c832528b7e8a6a7c8b1a62a68b9fa4e837499c7581067d4bc9d33083699273b94dd220c4ecc49fa5c5685a5e25f9894daa126c72666718e6984fe528b04f94d42d32fcc41a6662b6a11f83f45a5dfb6b)))))
(br 100
(br 141
(packet 4 6 5 0x57a3c7594f4f9ac8a8af63a4c2b48ab0cce8b)
(br 126
(packet 6 5 9 0x29249c54a6e52671299fb1c23c4a55291504fa25a5f20640cbe6b0a93aa06834ca5c45497998a2cccd60fb2924e9949abc11e4f4b8acbc5414c89fc8c9725eaf12f4bd3e5225d9e8b)
(packet 7 7 11 0x3c6272d267290af99e0c4c5322be671522aae894ccd1f4108aca68222b414582076f50a2c4b5d6af2ba25a8aabdd66710335945a09315062a974ccbc4ba4625ee213733948c713363a2cb584d9f5229750831f068b568618f986cb5271439fa473357b541274fd4e5a1f275db493d042635335c555b25)))
(br 170
(br 65
(br 126
(packet 4 6 6 0x70c5416f419fc8c5b85356ea0a652f27)
(packet 7 7 12 0x115a5a5c94c0c868b596a46eb25a4b67e1517cca53f456064549392d24f159fa5c0818aa6e0696830e2b239fa2c3c6521024cca531939293b65a0e2ed0d1949d48d05495c2e8112e49d3e5aa662ad3a6adc8fa522bb234a60696b5481a7e3ac13b5975d2e52045dfe7eed0195337f54ddb3116dc3ca62a2df230cf1da3b4be4a4ea3f69dac2633f81840a7cb569ade4ee9))
(br 86
(br 73
(packet 6 6 6 0x76b50852fb4c8985cad50e8b0518a87c8f4da3e45ac54aeaf2264c42fba64e0be77a18819de5e97)
(br 69
(packet 7 6 11 0x6775b4c8d8772369fbac97a36439188d90e060169353246bada66b0eb13f7587757c8c661dc3bbac1fabc9982d69b1548e7e8701f9dd324548dcfd0e4f97c8743115258789de9e2a45b931919d450c960a0bc49b155b8ee997594d2b31b4a475876ae48d8accc33a7f234394ca192d1db15c18d522aed25b7125a48d33c194d0e4fc2d67f2d2823e56550687154bd324b4b7cce5313)
(packet 6 7 11 0x9f05b9a5324fa3c4fd2e3ad1b14f8dad73321846a1c7688799b1c5c9152367143baca62340bec74692e2e4a797c869f25229b4f8da1c8f8183851a4bcb73e92f11ab74ca5c8a846e6a3b4ca3da66b)))
(br 72
(br 69
(packet 7 6 10 0x11a22a8d29ba423552990f95095ed50e9206a12c6de07e5340c81a364b2783793d5e771aac70f10fa5f29923898651fa7d0fd264ca8d5499c22b0d7583162b3f46e46152596991b4a4123ae934469b818a925eeb14191cfe26b7)
(packet 7 6 11 0x14d206fd075a3cd60ceaf7e9234c5aa20a6b8dccc4289b5b8e1505fa1058da1424d4258b54b72f8384ae394a446df22be534f389f4409f208f27add360e2e921526d1093a7c9b3388d4b91308d9ae4e9f07ea148d35a1c9b06523cd697548499f48d23623477979d48d88d1de5ef957896d354125b2912323e50647039fa6d6e99))
(packet 7 8 12 0x11533b4c4548ac0e861029b02650b6f8ab4c9684ce062b3f1a727a6adc3593130e5153176b0e2a0d7030276636b2db4e4ee9035d3d3a40c98aa4b18aa5a3844ced66b14e4efd069b456b938142f9c3ad482ccd0e3e440c9e3e5a731a791511e42a476f0f99a8f98acfc11a5fb787c9dca62a515a199d871b))))
(br 86
(br 184
(br 141
(packet 4 5 6 0x15905ba65a76b11e48e321a68f4fc9fd16634f)
(br 161
(packet 6 6 10 0x16a2d6333f05aabb3f4598e296972bca591345d75232d27e13476a3ca64b4464465e2675b8f143cfd164b443423e5b5d4ca445a932e950506eb21a29b41576325065303)
(packet 7 6 11 0x1274ba0c4fc8f41c0c23dda22af14cb4c4b53225361a781bd332d12727b594f2642665b31116478b7b5a5da6d50d340e628a915949150d58ccfe9a3ac54e7ea5c65291db15141758f10fa20d17038c8ed8ad351e049d32d32d8ec3b5a60cf15546064a64e22c6995d45adc81aa6679fa0efe12969cfc69bac4990d1073169c9ed6e9)))
(br 65
(packet 6 7 11 0x872622644c6c36f8ab4c7692323217da74dae876a4b4da8c0c2983b632d30a614fa6c652925a2d6e4650e0be759448733cfc14dd614c76932b76996b1494ca74cf27)
(packet 7 7 12 0x21a8570a7c708b713e774ca3c2dca8a667727e6044ff0694d455d99a1c861fb832a24ce52438989fd3ca8c4c2eeeb8c89f9993f08f33bae2b4d16f292de4ccee9f89f33a6427f419188da678354898bade215394933a6859a0e1c2dcfe2a8729a2c1dda644c8a85c94e7e8da1d1646c1d62a3696c7c9298a95d5e93)))
(packet 7 7 11 0x8cc0c30c455864652311a2e7e1168109e8f01b5378b8c88f8acfe0623c12ec350974435da850f19388f8aa629969d3410247bb62a26b1911e102ed61c567e48ca6c548aa3ca98a999e9a2338bbf919a1cfe060835ba5c670455325b5b931b5b4e4ee90f99387ca2b6f6184569ad122a9acff0e02669b2721ca6d30548a97ca7ed329b0ed6034f166da6cfc1a76f7cc34b29038682c51f6f11f45a6cc69f1b))))))
(br 147
(br 141
(br 167
(packet 7 8 12 0x94cfe0b5308727e7ca4c76163313e4d70328a132bb7c83dab45c8a4a7cb73dc767e296ad0d5b4aed5598b4c1a7612e210ad32c349c6d142dc9f6995f69c5ac64a54514d161a284fcfed371c5d24d65dc8c5c69abf97f25228456ca6e3452d634ee234eff314383fcc44c6a6a6a3b690586e34507769c5c8d4ba48a5cc64ab3)
(packet 5 7 8 0x16115581ae4b085da55674b131b5ac20a143898de56ab3b893f5c859dae4b53))
(br 151
(br 100
(packet 6 7 9 0xa4d542661b2314c42443496a1a334cd552f1329e21b311a840a1a3594a4c129aacb5020afa7a661a1fdaab3)
(br 170
(packet 7 8 10 0x4cacc868b931d1a3c5327b1a62dcbe0c73db4c1dd32b3ad8772d61f4e1789ec5b89a5c2b6d3166af238ad9c43d8b7132b644e1a5f4ba4c4a572899c244ca6a4e6625349093b7c4c4a6934153cfa4d48687f5bca5a22cc434f6af2461ee261d6775999c436465aeb621b614a464d665f89a5c1dd66b74ca4434efe1a6531a60d367c3666c5d2463ae6ce2cc3b4e224de263cc6b69f)
(packet 6 7 9 0x29f29133a6df4698a4ae4f72310a45498bc52931cf6598af49d0429b41928bed04a0afb4da78536832514148d734f358988f74f063c954f3db4c53c9fab529a589f96a4eb763)))
(br 91
(br 65
(packet 6 6 12 0x141067a6cfc56894cc51fad8b903ea469e5aaa4409e29f15a12d549f50299a6a4ad3082b452225af14c9fc4241b45f699092dd369e0d3a7ca45abc6b697)
(packet 7 7 11 0x14c9889110286d369292a7c3f87f068a7f71a6d26ce25eb625da66b0fe3ae264b81d50aa125c1f54291078a1542505224bab409b4d409e29f699ec2653a2c5fa4c41f502add269a0f1a6d6ca6827e85a6ac429a8a86a6693714f84e92d4c9dc09d489dd326ab4c97568a6d243fb45414963ab3))
(br 61
(br 126
(packet 6 7 10 0x267495ac2eea61065bc582ed0723c18afb184bca44257695b5d3d2523ab5891a5ca7abdaa12f4f78892ac58f5b25a9f878cfc525e2a0946e21330925af128aa4c36ab13)
(br 116
(br 169
(packet 6 6 8 0x3aa642b6839314f498bb5091f3382e5a7671db5bc9d34093a7d3572414419055a933711335543dac1318fe35765063b25)
(packet 7 9 11 0x919676711da4849d3469a1d734f123bd83b4875513e2b55e056936e34f1fa5c544839aa8a6769d6c25cc58b0dc706d3a789704ca452e09948a5f06d3ad82535b4b93f4fb188681fca74d5c91d92d9c1e29f9a8b19e555a6d6f2621cada5cebb59331267f07737b4c91ac6998989727769d3c2cd5e4d44c5264769d6efe3b))
(packet 7 6 12 0x96b24498958f85053f5363ab453c98826b4eb69703adf52f23b08af1422b74f57b4c169a9b4c82d8e9e93a68972670d15e50c146995b4b8972ec8e9912d929094960a27bb94f14f8685d91d62930a4abd225115586848c2533a68a7a44284ad4992a2db5ca409fc4d9291578af50c145692d51454e46ad3255e2b48e5d85d9f45991c536ff2333a64de264246260829959aec25b3f898a60a2bb59ab50ed5)))
(br 51
(packet 6 7 10 0x7d648ad4ea6454c23b53a4acece1e2d3ad827da65b2cc4c8d341d6efee9040ee331b38a9ace265249197b59a7456d06f1bfbf42ee0a12b253a8971f84aaccde1ac26566bb15574ab50ed5)
(packet 7 7 11 0xad034d3a4c9dd664fc99a45262b50ed506f21cfe5dbf4324ee27431e62d318e21dd74156821e0609d81d3d262c6425774f41cc456d2640c4269f1341a5dfa12569a7441bac928996997616c8375a1c0832fb4eb697748fd1420a17c9bdaa930955d8e9698f929ebb4984cb4cbb598b91d2d34f9dc2b62b731aaba4d569856906e975a1ca76b))))))
(br 151
(br 99
(packet 6 8 9 0x12509fb1b4c5687b1413dab5a640526af1658081276392a3d3e9b1aa12ad5b18506c6b15688ac4c15b439fabc1f6ca86a6d932908ac951e324505931334dfae1)
(br 91
(br 128
(packet 5 6 7 0x554a4cb44e9e34125acf12548ece5263648e7e2129108bb3d06074d)
(br 86
(packet 7 7 11 0x8f5bd162b74d69c5491c0c47847b4d661a6b93c5293d891bad1345cfc48d1b989599681631576ddc265e23b5728dbad4fa68b511347a1a996791353e53550ebb3811f25a6a5343818214bf67047a669a2d652a913f23e9a67d75a763)
(packet 7 7 10 0x50c07bb3d3c5cdcd5b94b4c29b3153ecf231a2a78f96789d2c64db448dd3e5210d46be423cf1435a34d05f98d048d87d1e29db290386ca533552869284fe629d3c50d46eaa3ad0316775cb51b02a516b9a1cfc3c6ba49606125479e299b3d8e9a9f)))
(br 75
(br 179
(packet 7 6 11 0x26c4dc0c91bac4d877618d330c918cf4d840a7d87492692334c3564681a6d4f0774fb0ce240d3321a6aa34bf5515594899ca63222b1915a534ef292f8910f645ab49b4a853632d30bf3fadd8c4cd5a30c48b564701)
(br 187
(packet 6 6 10 0xb0db4988d59a955a4848b56032327e3ad3faac4c434ad4690929eb1ab46ac04356b6a79d6334d149898699868f15a149a5d54be89c351a50ca1a27333bb842b52a34e322032d0869ed325ad5626cf)
(packet 7 6 9 0xf920755a1ca51904cc56e68c8266c30d2824b6aa40c96c34ef29a197c6a822da70d10da6b56c6951ab012aa192f1708f126a9f8f14a50d48d5499819dbe7f014c8f11e3014344fde2679c29492919ed386d555b13)))
(packet 6 7 8 0x5bc266df231319495d17c49be68218729aa8506df6391c0c40e02235d22cc81a355a2668f08f33ab59e40c92a4696d842ce3f453c532eb))))
(br 143
(br 91
(packet 7 6 9 0x4cd4e02b326215a5acfc264ad4899d0e23b3f6184ed4c48d224ecfd370326214189cb6b625b1da58b30d19891b08d25a86fa7fa788329ef10c3818569d5296ad84618b9172c396d3417329a7c6e7ed3)
(packet 7 7 12 0x2036f206c328a4c4534ff25a5bac84a5a1322d55b2da189a823d5abb96d0dd6534a8cd492d0e06207192d72d101598f981857c2425aad7ca6576d51723c5235dba67e01f9edaab32b60ff4b92bac15b512473f338338e99f88d1f03b3a36871da40c2beb6a1c25aa4fe361374310f3123640e9696be64ac7))
(br 99
(packet 6 8 10 0x44eba8b087aa876a1d3f3305265a5d8e91d76894d0c96c4e12087b394c50e536599b54588e11c31d988589ec948569eeb6d325b13a092984bf4165aaa1e671b)
(packet 7 8 10 0x2671523303a1ab48cba44a60615b1945456ca5d22b5fb6710623e06056cce924334ca1a0dd22261ec8fa79f447a64bb9234d88f89ac5fa972322b49d53c3c69efd1e211e81d74e3438e82334d69d9d132c63463a2756b439694f12345105849498ea7453612a7ae646136d142425d0620c474f09b688b10a1a7496f1a7c741b6d6a7ab652b7))))))
(br 137
(br 151
(br 114
(packet 7 6 11 0x58429e6b5f38445bac4dd55589335491d4a54f150b30c359ca4e1338e19b91563822a7cc7ebe670a170b1e4a8f152479422844bd44a88972a335509459211f5912e12f3f47d456209164a9c4b88fa8ac59e4fc9fb1c10a4158846c8f96e455359086a354e23d1b54d25c2fd05aa5dc22d52619f3511b19e4bc369223c8b96b851a18e8f18f2512e31c97aaa9c18f439d93370a2d62ad)
(br 128
(br 112
(packet 5 7 8 0x2ce5a2aa96c56a6df1726392d085aaae496b1dbf3f01eeab3f5cccc9e9199f9f31b)
(br 103
(packet 4 5 5 0xa184d148489b4cbac06346a9eab03)
(br 157
(packet 6 5 10 0x1fd6e5b45b58a596aaa736cfc153573388b539558e8afc0e8315141099bcc6e2a2826715aa781be421345818997c8a0d84b6859db57fb089916761bd91c504a0d86da5d15a8ed967e97)
(br 175
(packet 7 7 11 0x1fc236b313d6adbcfe12da0ded538f93f9999c2bcb5a82678f9273713f6f9455063e27459b54819a2f9023cbb4131a64feb722a2668da3491a741ec4d99dbe3fb142f7599eaaa37c96a19f91b7ca9c3468a5ecfd2b4c6454b091b3f26f494c862a04bda3d922642650247c55f24b418adf4683ad54b34ca744c97799a3e6a97)
(packet 6 8 8 0x5f63e67026ec2678fcdc40cc3cfd26970a9204f98a8a19e8aacfe6aa71619fade282c511b7c9418ae1d4e4f411ef19fd056e2ab3d068bc56e255fb414b6af95)))))
(br 142
(packet 7 7 12 0x13f237492662deb6c645b8c3d9575abd567e15b1b7cd442c499d450a0b949a9e0618cd32a2fd06369cdc99c352ecf2de33e661e3819f8bacf5431fa1e2fdae8575fac70adb28fd096ad4bbc67f5515ba99431be4bab6bb2da89f218e9fd54568c74bcb454c6e92e1266546062df49ad8b71575bd542af3d4b56f534dc8da5b49758a8c0df240c5d6aa162c7a19579bd4e2b29)
(br 100
(br 170
(br 76
(packet 6 6 10 0x10328294929a499c7595e1531f33cdc266af3d83eabd272715222a45636a933846c552357a9c40822af1c3d65419f929a49339a81f5c25b0939397e1a97)
(packet 7 6 10 0x15f151299eaa41433323a14216fa149b29f4338f14352ec33a853a5d9e0a74684346b2d3ea5c63886a354e99a2dc2fd0ce3c55e43442c64a23e4b329e7694b54129abccd1608b629c4679c28d5393f11649c973dd3c25d26458cf94a9cfa11b3b38682ad))
(br 191
(packet 6 6 9 0x15e931876f048d46060f186a6b87998f11414794378e1e7e97077ad8af21b333d84cabc78a1a9749c9c3e4a6454454473322a434588d4346aa848aca526c7)
(packet 7 8 12 0x9309a9ed5f2716f1aa24d5a5157a9c7888f84a6a293274ce1a9710d8a9662373d75ca426dd6266770fd289ec9b4bb3c5995115f3c4f73327b3f4b91563b84127afabcc712624d5e9722cfa19c33cdc86a5c7e942436b251236e14a5860d558849cfa515792f5f0d56392f3b33e120a915f3d8f99c4995f271658ab1e4a2927d21acf026ca2afafa76d51ec2bd2611946cece145ab54f8d)))
(br 86
(br 191
(packet 7 6 10 0xd30eb08d8ab1d1631d2e4545466b2724f3f21d6c08b58c558e1628b0be31e7e632c22831578a1a949ed2f3303d99d6e1194a4d2630466673f232d347933869ed2ecf1293b9152335d4d449cf68ac352e93)
(br 112
(packet 6 6 8 0x122b324e0fa915b8b333d1e53b4c49d9e56c78c9c96cfc8611e9921a15cf67d29da627ef143666972b612f5b968431e2a79f85ccfe668b)
(packet 7 7 12 0x12d0ed8ccfcf90f1ac973a0c540cf1f25c37cee4bac56623c9711e29d2eb1067478b94354e4352e8d318b9141abc7c9a87d58ccc19d1aa73d88aa9c868da9749d7c4365a57496a1af1b0856e46b1a489f9fb35a0a6424cb622a8f758b716e8f6987ca3d351630d4bb3c456ca7c838d245b8f154a92993e56a1a658b3c58c561b29)))
(packet 7 8 12 0x21aa89517ecd4d550424e4e266465fab1354fa464a8cd4d56f9d43e61a2c4d5b2cec1fa7d589f2cf096d4d5286853cfa753890d429ab291419f83e9ee4e115ae9f48aa350d6f878d049ad25fae11658aa1a0e17e8e196cd42152758c36921aafd2c315a09151f34f5248ac365299))))))
(br 111
(br 142
(br 171
(br 91
(packet 6 5 7 0x454a0c8c1673bb4a47ab13f8190508e9b27e91a74871f041aa67e26d3a2771522b2318b23cfd16a7)
(packet 7 6 11 0xc729c4cd4e12c86a352f050b153870ac4c39ea5a12353a2e761334e9dca0a7618b414f53bbca9f1e3f091a444cea29d3b9330bb15639bc545c29d87f1d6831ed52101758bb58ab51e38414d5e7508f1fd773b16670886bacb3aad452208f36cfc20c7731bac7eacd3a0fe38ac481234349159493370924bb983a1860f326399878b867f5125a3ae6e0d28190e7e3065defe63999d481ced2e57))
(br 155
(packet 6 7 12 0x2bb333f44b6e21dc99d042430d4295b5912194ae355b5aa6eb48c5de4227743ae8c3d0ea7152aaac955709598d85c6ab2117782965c1d66873f)
(packet 7 6 11 0x27775b7d4c40d6f4315d8accc9da5a5de660b76f236b759829e436f91d3c0a913da1ac4ae1c33d49ddde2093236ab752aa1525cdd5c29d95d4e2e3592b32d5042e54e1c2855895b5510146552505195c870a82b9232a9469266d2aa0adaadd42dd0f064b45495b752aa24d1b43bba5d8e27615142aa6eb5520ac52061c35313a385377721c7d6f3f)))
(br 128
(packet 7 7 12 0x27b1b237151724dcabacea655d3746cb45767e26f332363227f379e8eb2cc4ddd659e24142e14baa659dbc5867e59cee5b0514256c829214b6d612d2edad3337759662de9708dbd84c88f46aa41b5aa4b51ab9276aa1ec548c70a92b50f77369d53b8f89d59d867f35)
(br 93
(br 147
(packet 7 7 10 0x5092ab91438698e27f1baf850b1e83052f6496822ab61153b0ae49ec6cf621b61758a9c344cb55673507babab64b475e350e4f44f61b5737961143c3cb4284c3d8543b4d54aa961a0a8771a98aa9d49e92db0bac2ab2d328936aacebf29077bb886d844693f418b921d0d0e03fbdabc8ad04586f729a98af9fc2e50d22a1c7723)
(br 171
(packet 7 7 10 0x4844b52146a1c9692d45572e12be70846ae453b862a59cec4b58e1c24d4382aaf121896873d8f10a146cb5d7051c20a743b1421d5ea9758990e2878aca40af3f419165053f15cf63f40865758d0c25ab970d04ee4fd2d0a090d555c9350f23)
(packet 7 7 12 0x25aad11dbc4366a4252d91c7c23ca19c3230e21c26d5c8929b51f35568909554b66ab941496a4af154cfc1099ae5ede4ec506465466b778fabe0574190520a83b0a368d12a46c1437591b846ac151a121199435f4c9ec1263e6282e64375a884d636c50d582c7f1a584ed27646e6b87aaa1e7ea70b1096a354225a92aa438526a1828a11ab19087386c3419a9b67ec7)))
(br 170
(br 65
(br 145
(packet 7 6 10 0x9d2ae03f57a0c243b52e25f062763e1ab5f07d3d92f7d051a2add4f3f1c229ec216f41ab88f9c5219f8bba9c13b1fab8ef2643071768ea51456d05322a448c34318eab92751aeb16e1ab292df43506ae9fa6e4dc3e8b984a045ba354e8b)
(packet 7 6 13 0x4dc3cc9c0b0d667b3f8f8992a2a916675a764f0513f49c4dc93d85d61da29d1f46933619fdec6225c234ae4c85f544c1c644ea5d0f3fa7846d461a096a3e9e9770cd418737109b8d3ed2169086b7a7e1cbdd5ca995baf8995bc9d66484a0943a9c9c22c49d4f0e96cde2a1c4a0a65d729))
(br 86
(packet 7 7 12 0x49c164f315046d062a12f2d70cec5ecc6282634c82194e0a7b0cfcc6314352e1732124e4846365435d6434354ef2759cd42c6d25056923eb72f757021d6c48a4cef27598ed1da572c62b2913215d2e157438abca52e2744a6ae97b795c9688ad050f1f0714380fb61bbcfcafe4c86a73184b8875b0d55b8d52e51a58a9d1723)
(packet 7 8 12 0x166828cc54868a99eca8a34d59e8b0c9e320c59e9b493881b6a3424d329da0c141c4285262f68d2328b189b447d33b0a367b9f82751a7113a99133652a30d75824ebf2759cd449cb889936da4b2bae7a0570d9fc16699b2bad3a0b34ed84993561b2913215d2e05e16f1f12959d5cae2ef1f0a1a0d5c4256e4263f3f09dec4fe3eeb3d8ab9fc4250255c709543544e19d6f3f46a9d1723)))
(br 191
(packet 7 8 11 0x49c5089fa2b3747c6459c95210b7928932829790850e8315484b376cec90843b5632314a1a094113b21e7e4cd1f194b92759cd4628f1ab9031354347733b495b12713d0c5bd142af5b9089d93d056650457cdc1c4b2b18aca408b5bd5c4851643ad9412333f0236ae639bdecaf23)
(br 145
(packet 6 7 10 0x992b6971370879f846d86af6f2b8abcb4506eeaba1e3e23e86d85375398c8a8869724396876d0e7e133414ea0c4c84dd4f0d46821a75628b)
(packet 7 9 10 0x22a50e4f194848ca420932ce7e4bc8425cae2af6f30cb5c33b02f9a50e2c3414c88b16531a1ca0975aa48496cdc23ec2246873f4b89ba3c2ec7d43435d64844ecfc586832759cd413781a5a5db4921121bda36b72f757056d6f1f3b9272759849c9c30643abcde2b29)))))))
(br 147
(br 86
(br 145
(packet 6 7 10 0xaaa9c3b43ba64bed5643450bbd6eaa5dd245dd04504c6132a73d84311aa76986f099ae99c1d6a67b5dd842ae82fd0865bdd6096871dc728992192d418fc2bdaa7b0755c99d7743)
(packet 7 7 11 0xaf908a8c7c93a1cdc13aeba18a19280939bd95ab210486cb7dbfc95f3410b5d169e2e369a0853d419bd95f24542a74f5ad67458d90d097aad3cb284396efab516eed060d667da791576e345b85c52e934ced2ad8a0d4e2af1a1ca43d8a1132b32f9417c84cabc6729e5fe82f9b587b053cfecb417e89fdfc2aebf1f0504ba7b6a956b3928a9ca49baaaa7049acd1fafc963735))
(br 126
(packet 6 6 8 0x67c34929a2b314f64859ac4a1aac244fc7b508bb1766759d046a819edf3f50e120d53169b90d4f55a08d5287090a155d057723)
(br 106
(packet 7 7 12 0x416831f189ec424f7230f98f94e3e6060a746be58e04359830cf5f2a101c4da4796a1a2b67b91a644265a1f30d504aa9121207bafcd5417c87b91a355ec9099928b0a4b35504f612958a54a18551213491cf64d492d050e99598a08aba9d8a8d27a86a4482961a093d11a36d06e2997c941094d3f4e7b0ea129484df4f3b68a55683570f615677bbd0e46bb)
(packet 7 7 10 0x50d777f28a514eb24b3fa982d75775cf6521a3531a22750da4bac4f4e1a8cfe6a4f484cd44f6ca21e9f290a9ace6a2e25262b2d9490d7caec4b6a62a6b34fe6a2aaa7d4e52c94cc6c47e52539290f67d0eb25d6699246252cf81a0e86b7))))
(br 155
(br 141
(packet 6 7 9 0x708e180cf4b88a1c16b22e35516b59c1c75350aadc44ecb7d970f498ec5416f29aac8bb589913380a360a4cc15657b7dae3aeb26a86853d5b2181828b6db5cd429d5a47c7552344554adc3c762af9)
(br 126
(packet 6 6 10 0xcf1014c9a2970a49f5c215c47a5ca08504d27d4bb867e5242c682e12ae99aae2a0faa1cfc1c28f56b4d9f1d183a0860d06975ec8b9f93f0cfaea9ea0dfc8ed5da723)
(packet 7 8 13 0x97c3bad0304756b873b67e0f943a4d1613aab0486df354191d5a890db5dacf07ca666a5c63a456831f7582de877c95f4ba7e930ed9aa5220e831f8197f10db499f2909767915558accff071d99ab45560a23e6a25b05476aea183c6e32d23e476af412e845a3431d5a30d7424e422ae9d157a0901ae9763f037c89f833abcd3aba9e46d5)))
(br 143
(br 141
(packet 6 7 10 0x13b0997099c4ec64c94c185dd5ea73d82892b1e6b3f02c67a15345b8d5e52eb27b15135538c9193354a60a18f3f0a7aee533b10d53cd6aaf9)
(br 146
(packet 7 7 12 0xc71513c55a95075ca4ea3c5aa7c9154b5c28f13527b5133a7e15b03538f96380fabb4a90b3d4b42ed2ad513fb0a8a4d6a2adc6b24129aba3ebe91b942a6cfa893d286f9506ae3c6661c3572a76d0bb8297250505a9d467f1d)
(br 106
(packet 7 7 12 0x5042b3578e9d44d58f3b105475a6b70acc150e0b796c1421d4335b08ae85dcb53dac92da0c1414f77a7c76ae7b099828ad2856e25b1d0d3c1ca6aeb30bba0846aec638ad286506ae995dd56424a425357aacf453eab3516b5d6baa7a8617baaca6ae9fd0606f905dca6ae28b5f202d32ee1323)
(packet 6 8 12 0x16a0c6b58e9fc9f8ce1f3350ab33d05d6283234d57612d8ea82eb0fa558b546aecaf0bba98f94a6be156bb282eb9199c4b64629ebb9492d1e355a0a1eae22a08fa7d55f27d6396ead))))
(br 99
(packet 7 8 10 0xa7a34eb1d08c9751735135a184644ea4e3a6d22af947c944e82ecdf258e9152e88b06f4786f45cec7ca1d5a47415b25a98286a30508f558e9b50b1b0ac89770d3e5a1268f093708eaa1109a1a5e6afd0bb96a329289d2b63a1842b58a8708fb0cee6a5746292156aedf2d5)
(packet 6 7 8 0x13a465db350e21333547a5c575d681adc5466a2ab518e82652f352dd1efd0176b99a8a8cd45dc16a7774393b48ca4903a9c756f25)))))))
(br 129
(br 155
(br 124
(br 143
(br 114
(packet 6 5 8 0x4d9bd620e66f1f5532514e2d51a5353e0a94788dc9c53662a935c950ead05ad36628a943287610e62b5234da0839ab427cb6b52c22ba512ea764ab7)
(packet 7 7 10 0x4f94ec724a48b542d64248490a7c9fd356e252912525053e9d6a83b88325ddc5b9cdbe16d8ad3637710b5a18a0c55214686fded43a885ab7c5ad355716b439f93526b8710e8d8dd54488772367318a5da6848d7435cfc29751419dd5a262a0a451a37c2bb4130daa2a226ea77b156736fcd49a85baad5fa9c953b01))
(br 141
(packet 7 6 11 0x4ecb63986fd0d5649455adcdf15661a3f06570790bea109dd3e62910de7d13f92a76872d810d6e2345a9c2b90e21c34f1f4f2188704f89edb3ba1a4c5490126a2d4693513538ab5011354555a536028dd882df23aaab56d2ca2ab23be95112791d955a155c6dee9b31a79430989c6c7653061534d69c064a6b)
(br 144
(packet 7 6 11 0x2dc545525ab7c33867538a703bd8cd681978abaadaa29d6e9f0d536858499aab7d1a2af252aed524ab74ec04544a1857ce357a8dc4ab88d33d8c08da0a7e8608b62d74ce0ee8b6fdbcd6116df2745ad0d261353cd9455b7c2fcbd4ead)
(packet 7 8 11 0x157193251290fb61aab7c2c35faa854d061b5cb4d0b5aab7c29d6e283652d686ad948aa9cb4d2de2b4809ca63a68ad9489f29a5f0d6eb18780a6c27d03634cd842d5be1f4b54c83036fa6a355b419790115a2b4df3587295c80a4d1f670e21a27149d0e4b15))))
(br 145
(br 53
(br 141
(packet 6 7 9 0x26a98d5419d1653ab4356021fb597489ad9663252e209946dc4b197eca59427ee280acb8b1fb735384150e8d35422cb29f08b6a82453e4f378a6c9d625113e1bc9f538d34397edf4f)
(br 111
(packet 7 6 9 0x53ae4378afccc5051a235064be653a535619fd54236c2a087311a2362a67181af961c1a5c4c5414c89ad051a3ad62a75682f99c1ccceab06f1993565cce8b0eb8c8b145a9c314a94c88ad854146a5d2363)
(packet 7 7 11 0x9f09d6a90a0e6514f95c15b35459a605e8b34ca27597b0275fb8345a7c868713a3553655876ba4d54f81a78345d8c92a7cee1a6990a9728e569ba4698d32893145486fd43892e64d3538fc65ec60874ec7e0231b1f5684692756b4daa2b49f93f4fbb4afd8c26a878fb94be981998bda7ddb55748cbd8dfa6714e4040cca3633395d4b86999c69c7c7e8d3a0dbe9a24280861a753e6725ebf2f)))
(br 65
(packet 7 9 11 0xed0fd72d5c68941282e539adc3a55613a73aab7c748fd4b87ed3ec61d693ba4fd0929f5fa13b93bb52574dfcce3a41574148953630c65153621a2d6e15d5507e157552bbadbea71257294127e728e5bdabf253385dec34112992a9ae55b8133314ed55bf1f)
(br 77
(packet 7 7 9 0x1f469b541f54e4a6664cc949f62afd0649f47e2026533931141b1c55fa0565726634e3e3e99dab5723e34e9a0a747cca674ccbc80843458a0d54575aaa0c067e09d30ccf6f116234119f4cea7b19410fda0d342c51f94c95cab7)
(packet 7 7 15 0x1be9fa360e69f2ac55845682aeadd2f37d1b39946de570df0e53bade9b1f1be324c6404c927c27ede6745a9c338e53783963eb74392e1faab21cc35383a43963eb746d0e7311a0b74893c6772aaf463b09712e8731816e47d41339be913784d56394e613e4f25c21e3673046d2273558a09ce036f06fcfcae33839a7c2746743994a31f033c04c618c6f97c6745a9c4773))))
(br 138
(br 148
(packet 7 7 10 0x434b29830d6a7ab8fda9b7d410a93e8b4d3449bb6a61dab7a086f18a7921b6348d542a65e162857eb244c97158cba16eed398b7d54435336314e13363698865e0713592c254ce0dfb8c652e5b9cd62ad2822dc92977022c533868a0add5ae5)
(packet 7 7 11 0x2862af659093116e9758ab4102b56f8b74f8b0963a1a34a18733e90ab756d0450c11aad9094312f3b98ac6ca06790d7c3177f908d305ef1b63b2cee62ad76973297553946070f01a683028f8fb945bd8c4c97b80aaa5ec5b845a355a4b72d34ae84069b87b3b161376762ef6234b387d53adcd3becee832f))
(br 117
(packet 7 7 11 0x26ae914eb7026ea6916f85354ee55bca42c6ba4054e14147ba4568a714d8095d1adfb780a16fa44d7638283a5cb0d53653190bdd85bea1818aa746b7e0249543023573652de736fcd4b7cbd5b21090dc55a1cae92021ca5da1af7779a82c5d38f9483383199dca5d08d3b9cc2037b33a6e5f1f)
(br 75
(packet 7 8 10 0x29e763f2dc6f9fa2c74b97973116c9554e5a6850b54b70df499da99d7ed3292663269a0c6a35bf4d2ba2c4aed0ed3659a933504a59fa57e87690b1b7d33504bb3f187bfd3653190b1d945697f76cee5e1dadf25e08d809949db2a646f8df4984ed8e6953ab66b21)
(br 152
(packet 7 7 11 0xa0cec53e368fd3447ebaa087ed3d1a2ba56892d95a7211522b64b1b0c65049fc04ba28419ee7254fc7d3335266648a6d063e928536a62b6cb3386ca4a689f92faac7c55c853eed0799081fa9b4fa9c3b525bbd0c90932df15192c6e6a28237e1b6530e524851b15553e374d0dfacca65e5f)
(packet 7 7 11 0x3066b4fcf492892bc551c1cd42822dd1b157cbd06e29f3260a54ca1ddcb8a3611e82dcea6bba7e6a50ca985bd0702871cab594c7ca08a124a58e8281ae86a8e92dc49a3cd5b8a7e9a2b45095154d5b6d1934d282b594853a1c2b98347d3c22d1ea1a4a8da7e6b19)))))))
(br 143
(br 103
(packet 7 7 11 0x539ac788418f143aec9d3884faeda617611d4293af19a87369d5d1f250586fb57918476af4f698324cf35939550d69f07311e6bab9dca797833cd4a79d60e35533890cd438ca50f5710e33c9e86ad10654c2d5f34d0994199d0e316a71f2871322aa5b5a82ae9a5d48a0e4e12f47922ad1292e71d92a74e6b7)
(br 117
(br 111
(packet 6 6 9 0xae040c753ab52b5075726a4a42347c8714690eae83aa9312a34117339cd602870fe4fc245022065210a912b50e133584384c674d91d0b521d047c90224709468234af6b48c87574fd06a7)
(packet 7 7 10 0x202771579187d648789414ecd6022828711d3992f09d3bc75e227433a6e835747c944381aeaf419393f2c3419a88f08f469de5e24a9a9dd5f0ab4f8f9476ef2724a4968213b779aa1e86ad1354f853662a0d5c30cea236a33504c99d6329b892308d97d0446cd45887d2d53a2835753ca5cae9))
(br 124
(br 91
(packet 7 6 9 0x11d11572839aae3b4b0ed97a7f551299f8ab4a53a4f4438e74b1295a8514ed05cb2527e39682122ad1577298d0e27d860fa674da9c21d52152df506a21325ad561221c47941494a3530ab9854bbeca5ca21c4399c48b548f07d7288f56ca67e8301ce5e98a36aa28498a442fb5792a768301)
(br 111
(packet 6 6 10 0x504a0a9c468912355a544a9a976d41848a34252a9418ab56a1c4fd069b53d5413a83ab8a5c958e2345aa6d4f1d0a8cd53f468536a3314be960eea9cd455d468301)
(br 106
(packet 6 6 11 0x143aaca5350324cf41558274deab13576ab6da83282132bbc6a5415b8d64c9431e4a0275324b1ccc33b8a0d4d0f5731e6b01)
(packet 7 7 10 0x10f050fac713f54872d4c21e0b3fab87d63c94338abd3c9b8088f27e0cea0cd53b019290120213543d551b7d26a57caacd6ae4d64f4d8da643389ac95561775725e4be36a713e1f6be24556c71252787d6392e9e0e592d064e4bc3586b5590643398c71ca274c73589ac8cb08e593d04cf571528f131a787354853d54d71b03893f21bb6da92d0d0ead))))
(br 54
(br 145
(packet 7 7 12 0x1612c3250b9aab7c15392a1ccf6724a2aa876fa5e09933cbecea70d62c335132495566f4d869d041ada63966a314d311d3c849a6469ccc33b869c942ad329b30d4e16192d7c6f8a0cfe4b3543d5c19d5619d063943094143ae4a589f84a0ce6619251094293a674fd36b7)
(br 159
(packet 7 8 10 0x24a494d69f04164aa94fa6c4fa3615a831722d72535a7ccf270c34c84d9bc9f74892a7c4fdac395d29b338576f82ab355353f2730e36a70839283f98c8292956a0e4e11e3b6186f0914f99d36b708dd4cd516eb5997a9cf45ae4f412a3258289d236c90a7a9aec5694ba983969aa7277225d11b5d9cab5948c30b97495aa70aaae5be2e5d237d5a751326068282c966a87)
(packet 7 6 11 0xb94ce3a92d0476a8211a4cd04edaf82dc9f53b0c4f9cc8ea029ba6cbc1332f8d9be5448ea52b74191d151a6cbe0212f64ab41bf6794a3a1329b30e5e49186a113e5365e24e999484eb0e3ab7538a9cd434e3a4c9db4b04ca3cb769854e3ad3396ae93d064b31)))
(br 138
(packet 7 6 10 0x2b456b243261a990ab5b9be23484c35414c92f64c8c2b68216e9b23446a66aaed2861d4a0a35be11aab5bc742e28d5683a5728724a9fa8357053c66aadf13fa69710b540a6441880d9e9a8da0ade46286b711e7307613f4d53b0c908a720375aa9929b9794313f62b7e3a51)
(packet 7 9 12 0x7492541a1c749aa9b0a1496eedf019ece9953cbc125549fcd623417309406bad53a5362ac53e6a699ac39935a7a0cee4c430e8b5f171a79014a6e62532572cd50e4d4d30aacd5be8730c1a75311a674ca6d4f5701da3415a99a098c1728d33a0d0e092a74ca8712f5ce2c72a0215fa2b944ec04fe3b072d4e8a1fe96426ae833982346fabc24425224e99d36b7))))))
(br 147
(br 161
(packet 7 7 12 0x64d8efb0d0d18dca4a6aa24a551bec744fe3a909693ae522431d4a50643425e1b2f16a2d565c6ca43b55a5de7f1da4876bac768ed56b3d735509718e913e8b594c642edaa091a884fbe49738b544f97727d06e92defe4745bbad72236d14846a8d5bb8eb33ea75192c148e848456c75d61ab4d7cd2490ae4aa2f3214764b41)
(br 179
(br 53
(packet 6 7 9 0x638cf539bc6a8e584a468711d928cf1d691a1eae3f1562128ee4e922931d7e88ea764a67013aa7a0a46c616148a46a712348d5491b961a5442b6a230353a4d546ac8e3b2f)
(br 29
(packet 7 7 10 0x33886a1c9199c86bb2121aa811f82b6ab57438fe0594e8b54bb3c5253d50646b19fd6e7319e0ad4bd344cbe65e930994e9511095dd05d26a839a5c2b6622659e93978ad12f8ebb4994247491d97a9cce02d4e6970e687a4b3c1161213a50c25ca142ed293418e9fc428439234d558ad31a9d6f8b)
(packet 6 7 8 0x1bc21acf5ba1c0c6b73c59e970677ea5e950b5cfd0eb9033aec8612e3f0c98488d8e99cc625f0913a13a7d67adcb6a7)))
(br 141
(packet 6 8 12 0x2ec2da9c9188ecfc98be523c58ec2de9f829559891d5153d2c658cbf4902b49fc58b1b7a669a09d4ca7e0a8ea9e460adb2cc51d495f26b)
(packet 7 9 10 0xa0ba429dd34d084d55419acc4555facf053aecde26a9f14ef913543b3c505f221d9f830474f90e0a143ba573233594114e9712ecf0679cd2e98e0ca09aa11d21341289aefa25c9f20ceb231fd5c1f363109999f291dfc7cdac678a8dad278b1d85cd8c58d3267a9c7c97ba699e4ca7c678919cd3e10da68f127d9e5b538fcd72f))))
(br 151
(br 161
(packet 7 7 12 0x4a43f59f878ebc54112123b29aa8489271d7884a6aa49a4423b77b2a6c52e3a0baa12b5262d4bbb7cae5fb69330ebaac842d6526ac769252c11eada5a83154aa5c2aaeb2ff3b4584fa6c4a499259151722fc74c67fb783ad3a7f25c4756a02e525349953b1d7889080d24b5a9c63a9d266aa8b67adc27c3e59248a4e7642445502a91730d043aa8456aa713591e0289ac276f33a7d36c7)
(br 185
(br 103
(packet 6 7 9 0x22c22c6b92d8c4ea123f5167308f8e84355ad314f56bf49653c1f51ead39a5c459632fa9c8e89d84822c8f8e8bbd54fa4b2461e31dab92327b1db19cc46b7)
(br 83
(packet 7 6 10 0x3968a8131c1531592949a98aac558e788d313db197e3651090a75862b4c612e2713e13a46944cec31e258e365f35827da6324fe814da649e8aac56ce2044b8b740b94263154cb25860675bc747eb253729)
(packet 7 7 11 0x12339a7c80880c248e99d6e63a6c11d33adcc74dca4173154f82828f8aa7d363f64623b3d23a4851d33d252e1520ea6d4dc044787d37d36c7b79ac2a52361847101b7c8d362469d11d91aa4da1366d6383a850b5438d34a2731425f5b94b2ef23069bc5fa2de531d0760b7a4a8a9ec8c5067a2c61b15af8c394e5d2e7f)))
(br 179
(br 77
(packet 6 6 10 0x2e4e71514153886a9e9b231499185cd04f921b298ad5457e4a3f62a86b24a69317eaa25342db294c69b634cc4565298ceeaa3f6471d)
(br 53
(packet 7 7 10 0x2022c5ab232aa25ca791c3421b4d1333d918538a77ed8c2b5fb01a081cd526709980a5c253876285ca5286d8c252c542cecbea7aac54568cf0cfa7e1dfa11adf1319da52c513194d444c6c62b59efdaa8a6bf6471d)
(packet 7 7 10 0x11539d7c1cd9e0cec353bf413faa96c849cd9e033b3d173b53adc29d868a829e3a29e2a5f498cf067c74ee8aa4c4ed633fadc53499c8e1a26691a826137e2a973984c54d6184c67757546ab1d0e613f6fd54afd0677150738ac8f163b)))
(packet 7 7 12 0x11a9707745a9c29c976788f23625c50c0643557c8a79187307349b1c638a5bb47c99f2148ce661a5c3f526a7c58ec495334c87f0ad8ed54c9c8d9e11baa91b2f8aac851b7c88dd5c649fe469908dd56ae237557c99391d3469b3d4e1758ed549091d2374daaabef9638d115f13b49c76aa2c69991b7d2e6b))))
(br 111
(br 167
(br 145
(packet 6 7 11 0x831ac9f88cae6aa870ae15a950ae834b8aacd50f5703f8ed561028509e23684a350a21d335503fcbd8cd62ee43a2c5593263ec6439ad5a0ab2ba349927e1fa49aaa1d06a7)
(packet 7 8 9 0x4895c0b9bbcd63292a1c7685694e9313a5691953aae3a242ed12226aa749c74bf31029cf2ad9081274b6395e3a13b1d9f8244af55053aa429e3b519d8931535598b1e36f91331016acfe6a18f3b90827e8d35ccc588a763cee3a97))
(packet 7 7 12 0x11d31e0c24692a1eee6b23646e622a2811f2874164a08741d848ec9646a72aa4748ca3b774b96f430f9125afd062a1621626b0976ada55b298c8a709b53ade3b670d629ed61364a6ab1516e14eb79e8404c635a9edb1d9d85062b5540425cc631cdf1d99880c94b6c744764aaa8083a6dfd6e43dbe632352ee64945063b6f1154feaa25c25eee9b8ecce8757))
(packet 7 8 9 0x4a44bc741f51f190ce52e8629c21e86b956868a744fc14a19a6406ce8747c9447445d8e4a23c8e88fa792d2e5384a51ead43bf44a523a6841894a46e592c2420c2864b7725c76e624421e531502c98c6745892a7449516eb045a764b7725c7686b7))))))
(br 117
(br 143
(br 128
(packet 7 8 11 0xa6d5c4d66691a6e2cc23cc278cd4ee991519aa5e09d3bc74f9a5827f3543d9e763e4c90b0cce46a0cd49bb4d5a26ca909d78b4c15d78cfe6a5d0ee26abdd5e6e55c8d33252420a99bb0df31b1662cf1d15e43b0d7b2382365af90a8a74ee14f372ad1b1d0870eeb330eb699cd4ba16199a1d2f050a369a13356cd50f5726661cdce6df)
(br 134
(packet 7 6 11 0x122870ed3bae4768ed419563b4244a6833b83e6af7143cdc14f7158893ac4c39495724f719a95914f274ce3ae926a91929246f92962873546821d074b48df3715d85451b353b461ca450c5695e6e53be6aa49c5a95a4ccaf370ab99a9e3adf2aa9689908553df437d1ead069cdd22568a8cccc353d566b1b)
(packet 7 7 11 0x50c76961929272af436faac2a64a37d863964616b5515ae5a1cdc9d89bdc69b1b0b9a09259194d978536aa910e9a5b946f84cb7e522e34391a0c282734694169a7c24767287254c823682e5748b8d7e3667ab8aaca448c83488ab5db7cabba4286f9a595d91c950e0506af7db8ba47c894b1646df0d394c6d4f09)))
(br 147
(br 134
(br 161
(packet 7 6 11 0x96aec2e4a8ab576b510a4ddd2d101dcf35156bb44a93e4758a0a6873f8ed03ad4e528e9356e4845bca420ae95dad4475d2d120a348a8a763adf2a2ed10e3437d0609d4bcde3af1056d45da13a5cd54286a2bb828a8aec5b8955d9514b55b717c81fefe830ad76d263a55)
(packet 7 7 9 0x123155539dad3053d46a69189aa3b4905f21a9f464d51d16ab901d9ee6669a9ca6e91720a79ad551d99b7c0a78eba67610e35a9e36594abba455d4edf1bf1b9184ca1c10a6b69a9c2b59e16d4ee937ea625287303575fc23a6b53b7e6737))
(packet 7 7 11 0x6fcf49d8e5a9c94a58a4d4d29968b769d6c62835add0e37e460fab769cdca69498d8910d1a49563a13f2572d0c3a6663a6464ec48d733f14ee9266df8c8c92664cd0b1d928a74cca288d6f8a9d445363a8174c6425aab5d89fbc5518ec96b621c57494a43554ea7f23055b7e3a3a6a3339b827e3a91ba42ccee48c55aed0edf06fc8cada7eaa19f3756c9fc963ab7166c189fb7c6e8705))
(br 145
(br 155
(br 128
(packet 6 6 8 0xa79fa844d60a4555b5714106b4ba662b2f092e0454d54a6b162a2335d23246543259fadc4c89fa864a5a434eb2a6dbd6357e671b)
(packet 7 7 11 0xad04bd7eaa55686df4948d8a1b7cad4b88dab56e07148adc46ce655ab4af6f05bb7eaa15546b7caac6cfa62a9c18eba162635556e2aed3060652d3abccdd2474af8b7cc69b338d890a349488d8cec69112146899235213c899cc4c6ad0d1b8a9a2dead9091999c75bf0d19208cc76bab73a42dcd65845bc748353b7e7e60416f4594e6b48b7e3629c2a5bf1d90929252574a4c6e33814866705))
(packet 7 7 11 0x435092621573128246a0e136f18b151722e425cc64745cc35094195f061dc4257257b7896898a561a82a1d77432ce4243a66b25aba86474aec14ab84e8cee7095b8508b0be67b0508720eaa1777f82d0dbf3f05bb96122dc9989d8e85bd4e2b01141b1880a66de162e5162b75cc26cf2f))
(packet 6 9 10 0x45d0c495a641439b7c9d843ad5a639847c744552b4d6195ede10d4290e3950129dac57df29d8c321e6ad35382d73186d3423b65ab88e9dede16d43aa6d6080e051a6bafc166737))))
(br 128
(packet 7 8 10 0x2e8629767e0c59fe1e9e93097a62f9a783e5424e8eea654c3d89d1dd3d8665c2765e54e771f4fd66b72a61ac4398f8ea5e53a78a11056295f7084ebe50f4f49b1c29d268e8c5384978e18e97e6223b718a8b71164311e24448ab5c29316e54b0df337)
(br 142
(packet 7 8 10 0x5b40e1b7d36e3370b9090c8d72b716e2dd56a7a78b4aa34f9396f26a70dac1e55a24cc307324d5a5fb7be4578aadc53a1222dd3a57558b753c8e6f0d059adc5bd0e7e29ca689d9294eb731e9e16f5928616facaca8d90c8c24e93378aa9266fb7be66f05)
(br 93
(packet 5 7 7 0x15f35c8c2534f298a10f984d3d26c71662bf2927f2308791c369e5fc8285c6765fbfa4e8727)
(br 86
(packet 6 8 8 0x25b1f29b371294895516f2358d0c0bf659b961127319796612299242245721226b53a345383ba6490a366e7991898a9c234e6091708852611a7991cddf30d)
(packet 7 8 10 0x26286cbc14591a76521567129df21272729e1a27b272de0b4f0d598837a65f20d6ab07ccbda2932f82161b4f91cdc4692726b6d0e61353fc9e46b907cd3d26a78488d2534f26a24c1ee4727bf9c417e463e526a713d919f337828d51670508f9ee9b351aa3554e9bc8c6a85b94ed14cbe61b55)))))))))))
(br 128
(br 114
(br 139
(br 91
(packet 7 7 12 0x8db1646510d6970e63144d468244a2ab27497a0af4122515586b0d6974eb540ad28c5458e462767e2051f415e8454de9118222c2987939ccc1e646439fd22ab08b8aa9c0c6c142860a153186a85aab911b10aa107f50aa64610aa98a92e46c53cce5ee108d48905035d349a4c54532a355221e43c7e9acfe730a29655b3fa5d3ac3)
(br 71
(br 97
(packet 5 6 7 0x13522256d2e0a21deb6730e1448e148c54ada5d7aaf)
(br 137
(packet 6 6 9 0x2334f2332f4dc2ee7a97a63570fe9b897a7aaf0311115e1aac731d6d120bb5795b1117621e7ad50535da3583330a2a36226a86ad14b0cd4a8cbe3257c2852f770c73ab566f3f)
(br 129
(packet 5 7 7 0x1fd7aab26aa100e715a0a2d7a22c9fc64b19fdaab9)
(br 153
(packet 6 8 9 0x3550e46583450c72ed0e112a139c244de2a08d2994145d6eae0549a6565b56c9a9527387bfc08d849ce2a0e735075434c2053468ea5139d15821a41c5264698512af)
(packet 7 6 11 0x43ce68d11a1cc2366936aed5ae106343ae414192b84adcd696af1355d89ac250e23413fa09b576ad7089d0ad70aec609fd7256c172ab87cad5e4dc11b3708b7fcd425e122b377cecbeb74b08d5085792c6088d5093556a4cc208d1baecdf2b3982b5aa505c3250cf399c209d8491a5c974e1cecd443d7221ead7081c3151baecde0feab84cad0763)))))
(br 141
(packet 6 7 9 0xa6a148a891bf5d2bd1315584c6da8d4eb544e97328b2b29b3146853d7731a0bfc17e822f450843aed4ed569ae408da0a154248c2ee6248c919ce828705da1e7e9356b8414f43ba5523f54ec3)
(br 41
(br 151
(packet 4 6 7 0x2123a62b7349d2c56e7e67c4c18b3b3862b33)
(br 171
(packet 6 6 9 0x1c2a727463886b848744d0afd048bfe224348d91848926bd3699ead1fe98857c34ffc482e50a6da08af61ba45695e5c89dabc9a882ccc2b52735c4bfd1ac1)
(packet 7 8 11 0x514a782a3316a9fe7691b4c2fb4143854da498a6b5da7810ea13fb54a8c46770f176262b96987f918bb2ba21d42d589cfc1ff0fad888d454dc4843bf6820a784d9c284474590f43d6dab3324211360a7eab9a91326207357d153144d8333cd8fd20a2be22c173841d2c57c7c5a53339cc42463e1fa915583f61a28aaf3fce73350b05ab6b)))
(br 31
(packet 7 7 12 0xafada24106ad88b047f972455234284bb8425cd23f5c2872f55a1fabd113118446268b10a6b21906877382a5fee96189d15a20620d128713ac3be9427108b09d919aece8691350bf42268b918a72ed2ed36ad5c508af0b981ab64c6268b056a328bb1933112e9579cd7a44c2e552e912ed54082257ae913a53b55860609d55e61c442bd8e5caf5272f)
(br 151
(packet 6 6 8 0x5c85ca149bba5163a52ea91fa216266a84d626857089faf42ee26d55c82fa5c7f61a9c0c36ad9c25d3a5eba4e221a8fa3582af)
(packet 7 7 10 0x152e108b54bfc3858e2761a44462b1ce2fd0975784bd8424d727f9768210d43a9caf468a915eff61ba425d7a30ca29133fae4955388525c1ad2eaf4eb540ff4b9a4d60d311034a5d5ed512e45bfd1a08b8988c22d3a384da31d1221b234b98d0e2fa4517d37b85351727fd04e71137fa3526ad)))))))
(br 127
(br 141
(packet 7 7 11 0x1131522ec8b1bdbc4592627b135486199c61bacf962e1c618568569a522612668569842b851615a5490c99aec9982a7133389a2c10d5244e6610aa184b4d0e10e45ccc14c5db4e3e9f1d69d0f603ac7cc27b9991661aa4cf570a14282628ad04c33329d8a11598d044fccda6c7)
(br 136
(br 153
(br 83
(packet 6 6 8 0x2ec5d870a56d71f056abc56b1e3e7b0b794ca0dae3eeb07916da9ade532c32f8fc542de89b583cd04ce0ce2b58f9322cf731)
(br 69
(packet 5 6 8 0x60cb4384b6cc62a13121d5b1573d6c2bf4598983130bdd2e624b62b37)
(packet 7 7 13 0x915eabc18a7bab9cea91d6608ad8ad8fa442f48fa1cab6d25a55e3f7125a1d72d23523610bd488e756de66a10f7d11e3b04f9155aeba093708754bac26e3ec1a285797108d48de42a49f3adb63ea7d5c54c56a7e3e1c35d95b1c23e2a2a68b37a6846b1426e8d60aacbd0ce87887cdd57a5a3e34d8ead0226bb5f73896d366e07b96dc434cce2550f5dabaa66261)))
(packet 6 5 10 0x2af679da6f151570cfabd9e769b8235834f89cb4306272f12f20cbf8bb8fa6e97d4e2aa7024e570f4e84ba342360a2971f4ae9a7b5493523c979530f08f57cb57ac3))
(br 116
(packet 7 7 11 0x4ce0b5f05e9ab51849771334d93354a2e5b0f2a606746d36120694e9c4a129a86d7ca68639ec97a5a6daa29a8d0a14697b4b9ac84296c714b5381ba3682eb0bb53d4d062a457952eb61810e73759134d063a6e96d515746cd44c5aa2ba4dce6eb46d0415f510a1bb98e7ba689b08a8d60c16671f)
(br 106
(br 105
(packet 6 6 8 0x55c43486d345866e8f99c5489825e13579d8adb0e6e2af3115abb29b1599c849b909283378a80cf339ba3c639ee9a2660674acccf74d13a14291309335dcc6af1f)
(packet 7 8 10 0x61c3c1833357c7c4f8694e8a6cc4a6c24e24c5432114e0cf3b1871f2972b5784c62aad5d8288f6ad22a416268b0738a915338739cd0d3dabe675f14e11f2b44d5e0a9a9e3e89cc58e10d8fabc45a14305167308b5c82361aaf08f55d16b9afc56669b25eaa8b8984aab054d8fa120b95d8bb999871f262aac26420c349d5c30ee62365699d361e07936ae445a82ad2f41958222ca0a66550d69156a362b35))
(packet 7 7 11 0x26a9325a0cec5a0843d27411225054f33a6a344554e47c8ab1487915629498fcd666bd11396a1e1431f282a799b8425f539092f8989ba6315ae8e70a11232d8fd5c428afcb41a577514695505da7ca71f9a80a321b6cd4121456af6d2a88fd45228da6c1666c1)))))
(br 135
(br 97
(br 91
(packet 7 6 10 0x14d4441c5c211b4d386229120a105489d53eb90fd9194d828829951aa9038a5daa0ca87098944e2d5918506467593753e62870b23889b40d3622091cc63f5d09e9cd2212e819e6634d7c85307f75ae448d660a9d)
(packet 7 6 11 0x15511f54c6c2ccc213e59d366e4dc26e9b2624dd669d5ecd64a1744b93159af457875a1ce68192b4ba76228f0a98d8a94e89d09db3c441eeee1ec275527fb7a672343849833c8d2fb7a750d4bbf421e9623d2e1cc498fe97598919fd190e60fe894ba749582466b4b4cd0e4566e24d2eaf5e972d5))
(br 132
(br 154
(packet 6 5 8 0x2257b7d18e31d7a0a191dbcb796f4b86542af53afd0ab27cda24423662ab25c44acd7a1663d08d5e889439cc318e25bcce47a5d3ad5)
(packet 7 7 10 0x2f69ab70515b8b7add565be362dc505fa4356ea17088d08d7ea9b314943a4b716f5b9369a2ac55a3455a449d7ed057a2bca08af4bd5c25572d307346848d3448af682fd13e122ab5e8a0a66262719d9cd3ab76ac8c8d85b84babc9089fb39cd3b4d6a87e94d8d95910a535fa5bd261aa1709192960917ed6d2eaf05bbad0a1faaf4b96f0b3d35aa97256b739a757b2f))
(br 69
(br 137
(packet 5 7 7 0x1263f49dccf1e3f1f2415356a8abc8dfa3e49dcce368722b2f)
(br 112
(packet 6 6 10 0x21acf9192f52d359289f2361fe4687a7925add5c54c8f9a9331422b61b237e891a668726a4566753888a0c8d534ce5f67050bf6b626246e9f4b49862c4666c717a136c54895256854eb64333d0ab7)
(packet 7 9 10 0x1ab574dc748bd63a1a222fd3066e0bd88839c451b37091d6d2e9d5bcc4aa8b1cbc54c8e820ff356a931133a6b548d88360c141feae63829b056f23a78d32462f6b68712f39cdc4e84fb5582b79dae409ad5e475346d9e097b3d0a3066b23b382f56e4d64acf9b85beaf3b54c7c919a0a5e92cdeb6eb)))
(br 146
(br 48
(packet 7 6 10 0x5bd0415944a3ca16acd42a57a504a0b557331047efb235e94b25a2deb75388bac10f79a9886bf53617ac7069ab69b370adaeab353888bcdf423d727b29a172c74de969f079466f3539a8a9a3c99a7e5e0ada5a541757218a9b5e91b52d5a852a682e1)
(packet 7 7 11 0x3043a57a6ac8c2a6824d5aa26f414dcc42a7230b3d043fcbdd25ba757a152add4e22eb0755490aa08b6cfcacb3ceba982155a9f115b6a9e75d4e2254c2e4f6c72dcac8572ea3f6ce87a0a544ceb20ae236ad43a14b7a08b3aa687152b73da864608fa9bae5ee1))
(packet 6 7 9 0x73ad8d514d96c146acd69eb905b98ebd14d4b66e63c4537312363f66a9da5f131135594d23e23556bd2a62213798aa5fa156fd4bca6cdd5a21446cadd363e9118a428b93da6d6ee1)))))
(br 115
(br 137
(packet 7 8 10 0x2422860a8b0f945823e6a8d29e3148f99af55b2f04bd175f8a92326b1522b0963845ced2f16b9d91597c643091615650985821168f8acd666122a113356c5606d514e0eb30a2e5a263374be0608b9ab04449d75108faf8a7dc48fd7583454c66711)
(br 143
(packet 6 5 9 0x7b5393ed541572bb017b4b98a6e4a48e12c715a26ef92f64a0c2ad047aa50e4cd5b451869d43622eb)
(br 129
(packet 7 7 10 0x75d9c2668d88cc49f823cd767998fd4466f190eb8893513b112228499c1fee6b79f95d1458cd04f9187119b89a9364d47f570d66713a4d9096aade77250c1445d62229d204d545875ab461bf42ab359db5456424ac909aad5d31276494c32b29dd5cd698cdcce444bd054a0eaf670929869b2ba67375bc8c848ad8aa222dc2b5d7159d823e4a9d15a53c557b2f)
(packet 6 7 9 0xa121a27f1992abc27e354bda7c9632b9141978a0a2e2220486c44bd92bac13afd4397ac324a2842153abd7e89d15e2153b570ababd3f4d8579acb34eaf5ab09))))
(br 137
(br 151
(packet 7 6 11 0xbd3bd5d370975eb1c708d5384ce11e4555e4eaf58f330c79a8a4d5daa17ac78cc2457888aa49d3391f9b91140d2ec30e13554208a2367b5ea1a4ec449a8c35e8c770bf45db56aa2bc4edf21f31bb5a2c8db0e6ea7)
(br 155
(packet 7 6 11 0xf9166206c34cd1e5bcaecced614530abc91a2c4589ec560a9b12191b4eaed50a79abf45bc98d5d034fd4e15e8f618516dec10a9a2cc6671110a13a47b0c215154688554a2ebe3541aad343a9c4e91ec32de2bf3153a2e220d3438852325345a9e771b)
(packet 6 8 9 0x11b0f642636a7111143356a8aac44aaa0b572a71b538abc8e12c7098be498c8d3b05eae6aa4cd03b5cd5aa15396c1421d773b8d818f3582ccc9f83dcfe6a2b47ba2a9e231f)))
(br 129
(br 155
(packet 7 8 10 0xf923e2764ab7304fd17a4357b3f6660caa92dd161fab753c4492854d062a26c42a2e4622c6993b45c8daa0d229e5ead3a46091545b566ab923e47c50646b7a6853c7ca0c8dd215b15978a092f8faf48fbe64aeb0a6b14bd53840d34438ce8d11a1ad164baf552033c8d36b96a8136bd9aae51e0e68d246b90eaa91236a8a6cc4abc7df248d4d062c95f34511a0a246dee9b3188a756ec3)
(br 143
(packet 7 7 10 0x14e1aac3aad3416f098a84ea35d741084ba53a29a9b0abd35d2872124dadd7a30c27eae2749b5bc25ab23152495d618757061d053a46adcad98be43acb9308b91d62f5732511e12554a3dd66f08f3550ec3ab843ae54f35)
(packet 7 7 11 0x15b4588c945ec241874d359114b85e8e2c32e54e12384a3448e1229d86b7172266eb0b791c24e658d8642453c440a1849fd6f23c58ec1fabd888b98a854c5429d8711aa8a10a961830dab4d3ba2c84a5e466bb385b9fc4554e5baf4538afa3453af5d26a82c67f39c8d6f0905e99cd6204445d2bd53b0ee72f)))
(br 143
(br 83
(packet 5 7 8 0x9db84f992ab4e9056b4cc31f3578d85151b4b86887046cc4d632aa53b11)
(br 155
(packet 5 7 9 0x42acd2324648e5e10a2157a40aa6822b42b5c2b32af237cc95330734e95e245d2c3)
(br 171
(packet 7 7 12 0x3e444646d304461a1a55ad33c89f2b49aa3d224d4bd282e15798448e664965e5566a09f99ddd1ba0a1448c8f9284794e66bb12f96a36919238494915a276c335445239985ca6c5da7c10a9f234c2ad2129da099c92854c6e82266a09845ae96a0b0e22234e151492a766a3a42937799c364687)
(packet 7 7 10 0xa0857cce6ae910d91a6b2518623c9f99c449292396a8a28ae199cbc5168217b4127e224361221b6b14547acc9da6b3348e4a2bc5491f1115e54ba5864d4125a0acd1f5b4fc4e91e0a930d1447847aa4c34188a4733bba3687))))
(packet 7 8 11 0x7cc94abcbc398ac8e1a0abf332cc5396f4e95514ee954b0e0a24ab309d5bb4c13154a756ec37c8599874197cdca991b84892d4c2b32542892c453a0a15bb845b89d84af57367979810274d76f5bb0c09797ade2a2ac0335bded166b8dd0427f5367c94ac931a69630d6e9536fe09b8ad8d31ab8c12df31117638dcce6f23))))))))
(br 115
(br 129
(br 137
(packet 7 7 12 0x4dc9a93b1573547810f3d99d7d4fb5b049d93b043cf5aa18aad8accebe127354ed33a7847b566edf29e465319b848b5453d82c599c4418283489363e48a9833b90a6e21a8aab4bd23a4461ac5988554d544c741aab7a0a771599d5c11aeb3e498c5c98af66a117356a847ab4a2d24498c598c5c7895198af63a18b578684ca3cb7a668b15a1335694f8145a44548bd16f094cb0c18a99538bd5ba6e2b2f)
(br 185
(br 151
(packet 6 7 10 0x17a4d6468a8d50febd8ea4413abd5b82faf54eb90fe53b0c454fe0c5619fc3c5faa74c90904f456c33f88b53c8c53c5429dfa2a4a0bf4ce2a6fd4c88b5bcc57a9b)
(br 145
(packet 7 6 13 0x4266b5512598cdc5651da089ac25d223a47683513f474cd6aa474136e95ecd49bbf6622644948e9fb31a7a7e24b513f68221c22edebd45e6a6d0399866b459352b50e2e53e2646aaf536512a221c9b92bac57570fd17b253568215d7e853a2e4b312aeeb9b85ec24172a75ec767eb7)
(packet 7 7 11 0x9eb7d4f12514f1561842e4a2a71510ba8c96fe671fa2229b6295adf55e624841bf215384c57a6785c95d737135055c4537159891114f6a97ab9262eb4264a27c3ae4a3060d783bfc96aa0ad78a2e62672821e2fd5387584da754eab92adc2acd60aeabb78b9045cc55a5553aab53b7e3b3f)))
(br 155
(packet 7 7 10 0x8690d88845c364ac51154c84ca2e4abd13f8891a16ec504ad8e8315117255ebf445892a84538b78aa34888a145c358a045cc5d2a95e9250b7acc8d3ac314e0a7d46471186853c8c4e833a366ae910a16f234ec957a106a2cfc5591737e76c16aae428b1909156c55576f85e84dd8e2b6f978a742c1f2df53aac20d4f3b053a6c569ad1621ab74eaf64aeb)
(br 179
(br 65
(packet 6 7 8 0x2af31055a4455b7e3a92cfc426ae4fc4e89d6ad5e3a55c3fa3c29d72b792cec8688e9faa9a0a923167611d39d04435221cd733b0a75ccfd6f23)
(br 53
(packet 7 7 11 0x21b113544452261b1417a918ebf4998c7988ad0c392a9c61bf6ae3f06ac7462c967605b48d3c873ac732ae638be668f16b9f82b6332509156856cfe331d9d8c31aa3ad5a3ad3a8f0d55caac1b55a5388d11955b557218c8aa1ca77584e66df21a8a90917b1d0a75e9fea20a2a36765e8516769d75c7447542c3628bd09991b0dfb2f)
(packet 6 7 10 0x6fcfc0df8aab6da859fb3122a116a72fcbc29e5f23123142738489db545bc8d7248d862669790c1f9cdd627eb905cc767e8bcc407f6fae4be11db59fdd72f0274e67f5bc8f163b)))
(packet 7 8 12 0x4d4a8ad33b0aaae66a2c69dd563b3f48c18b259da5e4bdf2136df1fa05f4ddfca9dddbf259f82b45c942d58e88d8683563a9b6284fc53af5371d7ed5e4642c14b92c7572ad09b888ad8ebf41ad162a43ab7c8d08b8688b7ea6536c5989242129f11d4d6de247211ab1d368ac4999391cbc31e3a8887331c1cc7e9f60a3c5395623423556d55cb7cd733)))))
(br 137
(br 111
(br 138
(packet 7 7 10 0x23c57a55830512f21aaf6490d28a9e8b327a4691c9ec36be9b4cb54a08bac7d3620a9521a995994121b7513b97a6e8b53b14378af13d86b565e3163a3542eb14992de8208d48dec4690e5d0afa368a11a8ba9c366aad)
(br 117
(packet 6 6 10 0x11a44dc46482b4a9a29d63a043a3d5a4eb242748697a366ac50c59b945888afa6e8d9ac344488f1eeae232a74ce6f05)
(packet 7 6 12 0x13a10e4382ccc53d1e12aaf0911ed4257cce0a12f4d51b451320b93ba3543210af4781669eaf1359ea84f623c48a842f49ccdaa0d53d8114f6a143ccd2d62b044152a102af6a85165e26e76d58490d0994db56420814db150d2b424c869d96acc42d929a92d26b1d5696b1924cc84075b2c45525691126f0d4ccb58a2b443533210915bccc86c25ab31)))
(br 117
(packet 6 6 7 0x25b0520a8ea1457e5a47cbec1667112664ccd16282b68aa0c553218a8b12d3fa66b71538aa657b2f)
(br 153
(packet 7 8 9 0xbd08f15b1544a1c14ed6ab11d508b94ea4c47842b0531889151828aa465e454479ec8a915979bc4565ec3182a7a1eae11162aa4ab2224c4c548ab4306df0b33a2c5e89aa54ae89ad769ed560897a262aaf)
(packet 7 6 11 0x25ac125e25f0d45c544b495c557a26482897a66db156aa229b54459859cb456c565ea909ac25156a8f142456c565e08ba98a7a2e6a42e6ed50a2a5b6b4ccbede0fe21e460af3fa653607cabcfe6322a93bd8ac3553610f156284565e995490c428c58aa2eaec7))))
(br 145
(br 117
(packet 6 7 10 0x1ad6ec54ec743382e55a47d7b619f9532e496896b16769ac36ae2dc4757b3f4566f2508fa755a86c444966e3153a2a45cab42e484a76ce9badd7b2f)
(br 87
(packet 7 8 11 0x869519785ed464a993044469e22e3a0f71d24a5d9ae6618f1d8aab42f44ab1cb2868bd17ac70bd244f70d1a88d2664dede67046dc41d4e3558eaa53afd046aed4e4c873135ad9644d5224c9ae667e81951940af4952644d4b214e1a8d84839c840fd8aa457b1d115bf84af1335abcec4089dae4bd48860a34bd4a90b4cc246a2132f04da06122041457b09379cd3ad5)
(packet 7 9 13 0x17b378a94f0532334f42b54b88c55ecdd361fb610bd74b561204f9ac5758a88d3ce6d506b5ecdc7e892d9d6f3993516f1505ed3d3a736ac2422a995b8b70a12a58a81276b6c399a2c1829f6a864bf44f83f52ab339b561214e4b51aad14e4fc9a89f90d5e76d55caec9697a18aa92f5fa054cb55abd083136e95ea1b4f5c91124a459d4244de45af63a1fa6aa54bd27612c7)))
(br 133
(br 89
(packet 5 6 8 0x6ac240579ba3c7ba588921287256449ee7eaf0a2a145070f4b17b3792a7eeb)
(br 73
(packet 6 7 10 0x3558e8f37c3f4856397608f8bcd52da59be11eff1bf67035abd1f3729615f1d6fd3e66c1117b1827d8ac7999176fcc45c89ba1e6620a4cb542e4be57cccf62846a8ad8ea4490a6c99abdbf3f)
(packet 7 8 10 0x4fc6ad3d5f2b13f578eb0af2de7f6b9b837d728726eebb381aab943876dfa79ac2d6ff459d611687082ae50e2d73f759742b58e9fb38ad08756ae44788edbe629fa2cbba794c13245ec731b590915a274ada2b0425b6ba982669f2bb1cc5be2228b1beb91312b69b5b8b39ed761731905fb393615e9f1d6fd8e7e26b4505d9aa3b3f4ddd683)))
(br 143
(br 153
(packet 7 8 12 0x4ac958273056a24c6870677f853399ec4f8d50d54fb15fe23ac508e91ad54f84699d56c139dad2f07b23d2217ab9424e61ccb5829a66229f7f85e98456889318ad29905b5bfd0943b1c23c771ee9e2ace629f1d036a350e4fcc611955b04e6d55c882a8443aa49d61b7cbe8274cf5d8e8ad2f66a4542658b4113b350a73bc75be073b7d9c56cd65e09298492a2a4344ab622eb)
(br 169
(packet 6 7 7 0x9299d2f044a0edeff0bd297314d8b58bd4dcc532c70c53690d354989cd7211b5116e166c554cb47ca7586df)
(packet 7 9 14 0x5327f2b014e7e1733f9dc96d615119d9c0874ec96825ee6b5b6fbac8485bb5452d3b8ea449d90d30a229b6f89f88f11f4ba0812a670ce8fbd98676c527f3514b8ea7615a6155862d0532df062a651e264ef2f12556a1b1175acc2cce63e42ce5ac5a5823e5e9913b1126a284a9628516cf2b11ac54eb7dd6c3)))
(br 127
(br 153
(packet 7 7 12 0x3541ccc9d5d83050e61719ad6c2ba1d51a6f62a6ac1ab94f18eabb142e35babcd5d253e5f1d15e18ac1ab88ea6a8d2ae23cb6d5d5a57b545f66b2fadc54829310c196c14adc56be1d68aa3c96cc55201cceaeb47cac5dc45512af5e51e545d35b9a84b65699043b06b623ac123b5b2a32b2aaed8b11)
(packet 6 7 9 0x30eaf350c3abc7696af1538a88c8b5dce42bb6a93174cec908c17492d23a889ee96296c375cac4542ed8a3ad874bbe9111770d062be6a715ca82bec6739d88b0c38aabc4cbad7b2f))
(br 153
(br 173
(packet 6 6 9 0x11d2ae6fc1437d86c50879f884cfd1642462c758e152c36f974af0515aac1579877b061a2eae22a8763882b0dbe10c6fa4c3f5266f05f62a719a9ad5e89)
(packet 7 8 11 0x2bcd7772b207eabeef5915f5f888454e745b0b7c057a4dbf3f35dac829198e91d28b19088d151a28adf6a9fa7329909046b7d569b8d511e95054ba4a68d39abe2a55c8eb14476a26294e63670ab6a847a34fd5788f24c37d1ab9082a34e6af8e85a54548c748e84ab7ca2a3ce6af8a9511aab930c6a9ce632b))
(packet 7 8 12 0x5d86f97ce7630e621b095d8ab85747a245d86aaeec66f9cd5eb31be15adf3556611abb0f111ed5b1846cd6ae11a730c986ace8aaf0996f8e6c37e82d2236aebb156df8ea44132fd5984d61b454eec64743550539d149aceeaeaf8acac849097e85dcbe2a056c555f45089305fa8ac244d55a0514a28d50a45fa4558b1d4985ec55861269121c9a8869de3a23c4353a9361b7c224868891554abd674b))))))))
(br 117
(br 94
(br 91
(br 151
(packet 6 6 12 0x18a13a9b15316739a353a59de28baa91b84c74266aa2b689ccd094bcb4b391b62898c0e82262b984c5415b5cdd4ca20532455030919ad7222e6e854d81ce669fc8c918e605e6545aa44dc0d3b25)
(br 155
(packet 7 6 10 0x474de48c85c74cb550978eb144b61e11dabcce470515d85810b8199c364643469855a167f238e835c8d1d8ad342ce1642c0d26b458cc184d6739994e08562c742656639c1455a2715a0c6c46cde21c42ccf0321e15cde734e8a9a162d06b91a066f0859ac919ceba8a8c581a6d162af810d31e8352e4ce0af57172c0a3a6710d54aba068798c0ae464758a59cfd0b25)
(packet 6 7 11 0x11b0ea246b9828918ed750905cd464681c944b67e2631191826e635ba08f12929da83054c42bb23a9cb50d4c93b13b86b161254d5b3032b2560ff4da9cfe4b0f)))
(br 116
(br 155
(packet 7 7 10 0x11baac348da47052ca1234b9a60b5123697814e36b982a3aa908b8e899c754182898a645788754a764b0b082a2c08273ac8388f6629d9296b968a724a53a7461a5c1cc9787f2342a2e3ac508fd454b6183ba6442d8697aa91f23f5d4948ea475524681cfeae4fc9f95f1f22ed735)
(br 83
(packet 5 6 6 0x11b92c8c8daceff24a3c66a1fc9a8dd063145055b354967f1f)
(br 75
(packet 5 6 6 0xc5abc7431875bbcac52d32316130f25a0eb2daa9090c37fc758a474aabfe6b2f)
(packet 7 6 10 0x54e7f0f099bc4f64cc61839cd66653b5c7c7f8b31e22671f9aabd3210ba5a570f2664ced71f24a8588562cbd3a04ec2e470f3fc2669198d324cc399419998653b58f71f43d9c0718fcd55e42887b153a112af20c8b15e4bd8a45a742ab5b978b3166638789aa4ab98fa6cce46c8dbfc4364654e5a20654d464b0f18a48e4a21aaf1e2a99ac7d0f57))))
(br 86
(packet 7 7 10 0x161033bfebe69c542661e045cc6bb577f9411fe9929e3f3511f22b414c8ff9994d10b45d042b85343cce6e5448b11f549416294d4f1b0953b9354b98a095579dc788c599a5d3215335113ab9150eeb9b3835c5489cd66f41019d736735ccd172f12b9f90d22a87069c34ca46d92854a8a908754c6d0d4c8772b70f172324874be6a172a910f0d192c542cdd1725)
(br 76
(br 151
(packet 5 6 7 0x4d4b38aabc48935428ff1258fd2cf1579dc628c52a62a18c2687b32aa444ace6a97)
(packet 7 8 10 0x59c3c214ee2cea69d159919039a89ad2ca5a468787c34ab8774e8d308fc3e6a77103ab8cec5ac8a90c58182ea1d529d98cdc8583baccac8859ac7d3a5461a4c455d525d12b99c35ff111661e2af3b90d34c9188f94cd6a92cd0e098c2d66770d335a3e48c22a4d299ad52125c0c2d66879b91f2466b054cde4647cf65323e7fb0d4f1b))
(packet 7 7 13 0x12f59a7423f3f35aa485809191d54d687548344aa9d59818a8b89ccd1f55cdc47e4a3fd1f4dca6a711a2342c98d360c69b598ab047ebab94e88b55c3c1730f0835cb4d3b573b899bfc166462ce4b0f0a0d864a68c7d0e4b899bfcaa820e77554d51a0ce7f2ad1ba0c7d4e4bc0c33f4892eaf15543aa4898850feb922b1b8fa9cf711)))))
(br 98
(br 155
(br 70
(br 91
(packet 7 7 10 0x1f29b0974d9561566911333a4429e264b458cc53886c6c13a87abc8cd6206a737c17cea156673c915361ac359bc37cd6774590c25c8f2590506b21a6516c32b64d84d944d60774113348c1445533576471d2691e73)
(packet 7 8 9 0x10d09947ba489c6c37c2c9ad1630c4b479571333983990b0db7c6d0ea110b33841a442452f35a5d3211d6098c2b8d69710a0e6514884895e3a836f84d4cf5f0770865f3286b39cbc398738da1d16ad20622a8e974ce48c11648d7e2a4330e3626c17d37130ae5de8b032be384ae25a0dbea7))
(br 59
(br 152
(packet 7 6 11 0x4eaac25d5a285227501aeaea12ae4a0e69d5b8970799aa2d5af90276af254781e66a8b56b24e111622d5a03d7c9753a47c25e5f4b92223c8fd14f2ad12f8fa824be469d9a8e196892a066f9bc7cd2c92cd61a99)
(br 47
(packet 5 8 7 0x9516387d6d3308b4c887106995696e10a9925d670b20691a36a7)
(br 32
(packet 6 6 8 0x4148190b0d021d353237e0a9d102237054e9451c32d274359358fa170d4cacc1be215325da694d247054e90512382a763aa71233185b9ceb647d66ab)
(packet 7 7 12 0x8d91b6fc142930d4c88ca5b4d82ddc25ea212297969354948da4b0d0df4bcb6c6e10512660a25f25132558ab2b61f35348a9cccb370e0427642156a10da7ca42ad046df34d2670539a764a0ab819b66a0aed35330310a29b87b79bf1b86d64ac896b865ea08e11a242df3251fe4ad1b7cc369a2648fb7d2f9ad144592e22c975086fadc4adbe814e86fa0418d03250816f9cd0b1d))))
(br 169
(packet 7 6 9 0xce12267073b5a1e1f5b08723ae97f83ca1c474e623b3f25cd6b791ccc0e940d74265162cd0ead3384c96c2a50e4c9ac9684299c971dacd1e494475d22670d48d356f0b01ac8699206e9ab84ea64475fee93380d35721c8c22df3035b845c4dbea7)
(br 180
(packet 7 6 11 0x9d25a42e4a8f152df1159192597ab42de8a534a2b02a6c6e1a4ec81d6465d1e42d3a42e1b4592be425e9196846e46b737e1a37c539bf0d56b8448dd297a4a6f88b14e4596636116b70df408815ba7439a844294b6192f6fa5c4ece15b82888550d1502a7042a8491a74de44c1cd6f2345aac6a11ec31860e3136fa044b89b6f94e0594dd353b45adc3f1d)
(br 191
(packet 7 7 11 0x2b489aac998b30de734790b14122a99919ad16b71324766661a5c103559bc76237414148e9c22b5327935a9c92a823044cd3f43c9469c54215c24568a989769a099458b747c955a1326b22c42d1e4c47cd15820437ce34858da1c97869842368725cd608b81d761610e68c6d4e4b)
(packet 6 7 11 0xc11054550e8f20a34c46df287398ab7082049542b844ca37312664ce3642d2f206f992d14bb4d099a0890952993864aad0b78299226c4be929170cb4a284951e8da1e1649460c6df30d))))))
(br 151
(br 91
(packet 6 6 8 0x9911b15132585c32d13625c85508adcb53b1d0ad709230975093ac38ed2448c1cd3b5ba6c84234ada091540e4af9)
(packet 7 7 12 0x9931889ccd5b45ab44e84cc7c4088992d32bb47acc878ffad839cccc313a4d52d4cace3e24a8f10245839c94c347a84b311a9d04a90345928a9a3d5a59b8440d1e25a812756699b39dc30d022743865a2a63a816f91a0f73337c11735999be8d568504bb4d2346181e522ad2351e48d3b3521e426463fc8170cb53297))
(br 143
(br 59
(packet 7 7 10 0x5056f56cd47c9419280e73356cd5bf5b1be2d7350a0dacdf29dde66a725a245322474108799cd47f8c3a6c75d2193a0d1448ec2a2ccc23a8f5591d4c485d169b4b92810d41d350f4b0a0a747f1d059d16b60e129dde67356fd9c5064a28299ab5fe0832513392a9b0d9190d0df46ab421b2547a842dadf408ad2ccc69d8e84b4a6611be2832505343b7d1e1be914cab4a719246821e1e5d14f234ca766b57)
(br 70
(packet 6 6 10 0x22ab421adf9aac20c39ad6c96cce9a48c14d56e921a0c7335693adfb3a3612396a846f8df22ab6ae870ab9aa3a4742e8839aa7499c35be3e636a7)
(packet 7 6 13 0x69cec4766228b5b9a93120735af89d13a8791d5c5055a4945064a46c516ce5167e8dc94bb4d2770d099708e1132709369a14237a0cb50e29b2314192b8486be54e26b454543e5430d020d3341568a11f30d43d5c7087915651503414c9238689156a9f2a61)))
(br 127
(packet 5 5 7 0x1564ad3367037d763b5704caee5a2b7359083ad5cb3cae3ae9131aba571b)
(br 135
(packet 7 7 10 0x4cd4dd224b350a689cfd2343ddc2570548dd24adbe48c4d6970d123709352174bb6d4c08fa0d2efa04edb6834ba9a1e4b6709721c1cd0e8f06fa04ee3e460ab50f0d5dab6092d4d1b43aa443895cd5bead2bd5c4ad3648c55e472d2a72ba4892d4e7e1bf13125a9cae82109399667f0633fcac4cd6e76b7)
(packet 6 8 8 0x54e27770818e9058988ec4e36a723a9690b4768a42c10345c8c753a11d3dc4cb38dadc2dd738e8b6cb42a6a79f90d99c762757))))))
(br 86
(br 146
(br 143
(br 83
(packet 5 5 7 0x4ddc21ee466994c91878ccc9fc8d0e429ac55efa27c87549c227da683)
(br 155
(packet 5 7 7 0x12f709dc4751ecf0a8d04c6505c2ab15e14181a7448e5eaf3ba6491878abca094cee87)
(packet 7 7 10 0xe164a3c708b99a98423e6a70a645365aa2878a8b410cf27d1ed3ad8e107b91a5b519985051f1119e33caa5cc2e960429d646a098c4c89f91b4c1ec9f42976e1ab9dc88848ec3119f8a0d8545ad90d23c998275f34b859339a9dc86833acd1e1f285d2c3dc8c4ea474129c46ce48c5068b110a0acdf24ce46e10a8c3646a0cd6ae87)))
(br 155
(packet 7 6 11 0x4d415e568ad344788f42952e142c1cc8547b3c4788b19e694288f05145d35f223c47a15c2b70cf3191d8c848cd285116f95b88da3d0d70aac2632329903207352830b7c81a4755493f4294dc28710e4bd410a798be56e1ada6236a952dc24350f9a883296a2c0ca2d045783fa588f54b4e1699)
(packet 7 6 11 0x35cec27c7ca3d45b3a360b7b3c7459c6dbf3f1239a92b23229aa0d8545858e19ad9cee0a0d353af916611245d9c861c28b42aa56f2f1538888f708cf9a8a9c442550da6b841c30d2cee73527aa092b4bc864f541428a0c2e9623c70ae4679761768fa8d4c70c366b673b84366b4b4fc7090d9aa235742ca9d6c54c2ee6b0d9184caeccf0e1a0c2e97674389925e431662850d70a156f0f)))
(br 138
(br 111
(packet 6 5 11 0x2544de06f908d8e92b4bc8e923377cadc64c648f847ce2f9559532629706131a3d9221a634c887d64418e6552e423e89d6455e8a554392e15e559b98c16374cde0689a2d1b35)
(br 83
(packet 6 5 8 0x133035addf2246e90534587935c6d1b37054c44ba23644553414c87905399a4669c4434e767cc6d1b1f)
(br 76
(packet 7 7 9 0x47a544691f4cc99cbdff351a615e8f2668b46cdc34c82234d3a5897bfc4be6e8699448a3e6a972668d845c6e6e06531abc918f9232371f3fc99db5524dc4ce3e4c51f7fc466a870862829104348be66e5347cd065eb7)
(packet 6 6 9 0x7fa5cb726e2a52ec905798cce5b8b74dc8f2a9228d09acbc64a3eb646c3248db3cbc12e794690f373586b48c919e240dd337ae856e6a4d4899052e0eab0aa56f2f091a34c942cde668b))))
(br 142
(packet 7 7 11 0x1330e1bacbc9f82dce675043868d68da2cdc1ff579ba5f35054a35a63fc7fd2c4deaf1f2a82aa342a63e7fc466a23f11086944f222c9ac8424aa4aa3890d19474cd5228d11a4cc276cf1f1573f889378d9a50aa711b47d564fd372174b103a5a32850e62a50a1534b2151e4de1a25653924bbd5d2f8fd1444c18e27372b89995eae97cd51a25c85d141671b358386273786a156edf)
(packet 7 7 10 0x15f14b88c7d3721e9b93799a2c384b715d3acdeca47c3a66f0b4442672d88bfe8a5dc96c7c4b63e9bdae6a992560954cd34e14d66e25411ad3889c34511a88cd63ea708db852a0d64b6ee77095d8e1ef910f8f897077a8953b0a665ae121e3070f95881d5ca2cb4b5cde3e8d9aa16df))))
(br 78
(br 130
(br 155
(br 133
(packet 6 7 9 0xa923a525598da445bcaa88f78b0c851e2b38da4b4128216615f5d999be3a0b78e9ae46574a8aa64ae9)
(packet 7 9 10 0x123246e946c8db7c4588b33923749be10c35b7c439ce375f08d0ab999cd822bf136fa6c48d1d7489fa9e4a5044390a15e55c872335986a78daa455eba43e4a44dbf352462671323b23ab92392848cd76f13f91a26a724646d86242891339ec8c229cd1b5f1686fc4c2ae6bae8bba3b89171c4e066690c8efeb7))
(packet 6 7 9 0x5c6ab1d86d448d91d0872ecb6273f2421d31d99890d7c30d2e8f95854a9e36ff096ced2b0abd767e43ad8958df4bddc49478cfeee48ece870df469864949dc8d2bbfadcfe27f6756e170f))
(br 155
(packet 7 8 11 0xc328a8d0a2a4b59749230b06fcac29dbf1ba28a747d0b92be403adc6af5599a360e94698c21636749d446850a05d20f28d2962dd1b46e5e9b4514d5bc95a62ab1b24a468b746c74c9434d1b453ad36171d29655da23e447cc6999282acca9598c5c55fab92ba6a35bf35)
(packet 7 8 11 0x5bc742a31d99c4c099b3c467625e56ff0b73f8df7c88d0af5721c95b7d259ac3c37e561a71115195cd66625b451259983a88f31cce3ad30850356f98d1a2353335ab92512396be423667112d6122df57cd50e277250ab8e81a5367926b5526a55e8a8d88a1492888d551a9aa641371d99823667559ab7d4f1f)))
(br 74
(br 134
(packet 7 8 12 0x43c10ae19b870c3e629901cd3e23d0f0fab80a70b34cc28f3c4859bc6c43d1b7091314f1b82a16df15e2adbe2a70f1a72b20a2168f9bc6c215ff110446568d57b7ceeb913e2126f9151a2bd3213ed30993c916398414ab516fa36ae2231313b829f252c57d9c2629920d5e6b0f13bb3bfc29a9ad1532245f213388a6b454251b1f438b3302f90b9999068d10b50883a2a666ec1)
(packet 7 7 11 0x516335d4cc9993791a1f5714e27691a575d256c38792d2bb2b257337fc445095725b0b9b850d4c13f353bcac55ea73f08fa995d8599f3787c94186ff50823e4acf3feae4f4788999cd8242a8485acc30e162be7399a3e6f1b12d8784dd1f1910b26f65a2cb62644c57e6653cde36df))
(br 155
(br 96
(packet 6 7 8 0x10d1d2ab284338d261246732de246ba9928a2324667a6d0851ec37022171d10b8ea474d11d22d5ebb33035cce3610d4dcce26df)
(packet 7 7 10 0x21a25ca961c2c5bc2863b5d9fc8c4556e4554e57848d74459cc4752285509320864592353ae4910b8d5445c2d6f1d54ba40ceb75580d6b721a154e22c08713538b5cfd5799a142446f3088b216531167342dbd4229a8706b4384f48687458e6851455b8abaa3892a2e99e85150aa11648fa69bd531b08f89835ade3614e8b2d629ebf1b43d42df))
(packet 7 8 10 0x15f4744ac55e46c13a6ba2670b070a1d1e8dc4dbf3f088aee5a9094e12f2d486560a78899c1d62274ddc1831dabd6e66186a78dbfc509113a6ba8d886c852d1d250d747491350d05324ac95c451b618adcedbf0f)))))))
(br 124
(br 106
(br 127
(packet 7 8 12 0x25e046abd324e9a66b81155a681a54ebb15750b4d1a5d55a18f4b25d3b31053aed1a4e825e9e8d85d14ab8286634f9091397885cac5789acad2ea1618abcc412f49d8d2e167a0d36972b0aacd70214b43d341a6baa7cd663214cc3c3168a26abb15789abe3e08d62d065f1510e4c6be2636dab863d2d3a29f4502355abb0c38f90eae29e9363cc69a4be2b1b)
(br 137
(packet 7 7 11 0x23731485450c387cf40a157a366e2dc489a657cdc21c915095f5787d742663e21b2f21b4f0afa2d063621c55b1c0ad62d5d0e9987aec4e89d97a424dc9b96f2f9e9370c1d751eb5c7cafcbe6b0326e4dc4cc7eba1131fa08711419aa7a992ae0ce9928b370718fa9c5a8d5782368a9913da0cbd3627a86a658611a86a645b8b7a0ab52315)
(packet 7 7 10 0xdf13523e47e6a99879370df8d89ba4d1b0ba2abc2629d8d84e94d1674b85c6c2ff454e92513dabc844ec6d43039b89b821d3ab76fc6c9a84d6a69dacc0e3e0ea5723e8da1c9a90b4d522a1095a454241491cf53ab7021e6b0d508a0c1495cf447d0f354ed643184bcad1b868da4441cd7f25d344acc73d4ecc61ec3)))
(br 86
(packet 7 9 11 0x384a79354cbfc385be42c37e6ee14ac6c1c2954d69e1c295227354c8950ee11ea7356fc3c708e16f855bfd03206a737e6b1d1c24bd32132e18d89892f87bfc4cb866a3fe3ac513787823f2381a463a3144d55e57c9d89badc8dafc6d23418993708f9a93b26b1f88d740e644d1e2d54d05ff1515e116b724dc20176878fcc65ae185a0725)
(br 98
(br 141
(packet 6 7 10 0x991164549da08bc9b9134596e2cc8aa344dcc7a5844e5ec75da2b0d4cb845060a2af314ae3e0e6b31034eadc514ee4561a2077f4ea666ec3073978c329e3aff)
(packet 7 6 10 0x12521689b044badc5993f1414cb865e156990d39ba771114e282e15dcbdff1525e4dc8ecbd82132c725e1a66d23663374793f13a8ecbc98cdd6e04ccc53b250abc94ce478087574ec956f3761c0c1332b70a62435150959569aff60886b449a91522b0d4d91329b4170a665e2344adfe30c2a4d21c5869998a747fc56230f))
(br 78
(packet 6 7 8 0x1250979bd149784cabe22ff057cde9626eaf26ec36fc6c6989712ec10a161b7e6b0f0918791360a4a16f1f09957986a944e36043d4e3f0f26e167375793761c6dbf05)
(packet 7 9 11 0x21e0af8ac4eaec1021e82a19691f85b7c9b9371be6f47d5e23e990936f933377085061f2b47c2a63b3789c6c21e89a3d5e070d352d8fc3dbe928ab8e1216c32ce6f4d0b39b93761cb63630c2be972523621f2f2171ba597699186256e187823e3770cde36df1665388db0d254790f30dbec91be0509be45a7a1d221270b22b1305da665affa2b061a95)))))
(br 120
(br 106
(br 127
(br 152
(packet 7 6 9 0x43e97750a187d441268f87a7455eba13b4b3b98c2654217a1eca34d2369928a8756c2c29aa72d65366e8b99897a2c0db5544d175363a6c21d3e2654214d44d051723a4748bd36661331345e8a8da455ad3)
(packet 7 6 11 0x27b0f4595769839a058ea11178c8d348ab48b9458c8abccd2f8e89e8ada2c84348bd61c641437f9ac5c9ba5e8b95122e5ecd4d399c76b697034d3e6d4c853c754246c8ccac69ccd5a45d190e990d14858d38ba445690b90861b4c116a1a7a6e671d4b89109d9ac5d1b2372f15b1951427666286a24dc53e8b33858a5a86331d44d34135539b53226440c74915e847e7645c9957b4d5b15))
(br 137
(br 152
(packet 7 7 11 0x2d64fdfb0b13225efd4e8a10fd97a6e9d37b0c85822e5eb70d36545cab869aec7434d5a99d04ba4f42dd571d27a2ae3a055d76fa45569445162e08b56adcd399d0512911fa15d9989dab95d2746d9fa263a2f42652adf13a132956fcfe5e9b)
(packet 7 7 12 0x474a0c3c959a7452aa116b72ae674e9a73325648490ade16a091f8e84dc741a74182c7c4a93a475360a78ea6c8f553696d1fb194f4476a613b4125f3d16e97c76aa13a81265429b05ba76aa4148e9467a0fd4ec76829144cfc9982b58f3f2af378e899cfe5e0ad48adc5e86f90ea69b8fc548f91f09d6fcfd6e13b4eb7eae21e6fa37050c344c766e16b69aaf454844652143cfe2eb3))
(br 97
(packet 7 6 11 0x2e34f4eadc23a24d334bd365f0309799a6a236a19884eadc274bd90a5e5e17b190b5da6665ae9617ab38dc766f0b2aa42d3525691a6899adc50cbd4b42c12b57a3ca1a684fcad6735ac94b2b22ff77a6c2c9584eddc49cae7b3598c3c09747a057a1fa9711cb3166894c82452efd1122ce969ac7542135b6d3434a5c282b32ca6a25c285134d256a5acc96112b3099db6825908159d2ed31d169bbcc53b17)
(packet 7 7 11 0xa12746fc7c2dc282b79f9be0641428a242dd162b5bf4f8587e9cc3982de82ab44a74aea84698449bd6ead8b816e2de9f339ba2cdf16e2dcdf034dc7426a978ba1e09b9868b0b12f0f4992109acad2f176990f06fa04ae095b0af50f1723e10ead8bd1409da757a12b69a75031739c7566af))))
(br 94
(br 126
(packet 7 7 12 0x2562665f0f21b0b09785825e632f2622629795cd61e2644c91e8a967358bb0c989659b9758b825d8653d945062a2bcee8f4342548ac36b33197c4c56e6a061aa454a46ab0397857a2c539171346e6e0691b4ca31c61a5c33cd630dd28b3aaa429d360d28f4ba745399e8506f42823c9a973aa469e4ccc3095a6f4d26f418a859d2c2b68b4790b4110b519ac5ce71d)
(br 141
(packet 7 6 11 0x26f0b19eff089ade5e42d6667c345b8a961854a3cb71373a4da679d6aa034917239b5733f02e51648d3d52cf2cd0b1d0a996da0a1e2644c89c7cf60489fe26b71865463b175980934f54ae41cd52ff67c145b848d05538fa3a0b945a9c4895f54d16b79784c516a77f899a3c988ad499314cb4c97ade2f15)
(br 116
(packet 7 6 10 0x10f40c81b0c5c89ba7f0b8ea5a2164cd944dd3f85c750f32d54266ff1334feab0b8ea14a093f43e56173418fa5a27a153338bdb422e7f0b8ec1433dfe14e42d373f5c8b9263210c3ab93347bfc1d63a25d870b09733d161b4cf47c5d5218e6512f8588f8bb0c8babc4b861cc55257bfd3335)
(packet 7 7 12 0x13185ae41374f04da2ceb37858adc562f1d08ba073561842b1c4c6067f4d825d861534d88b61996633504586b23c9a5d48c555226a972264d61b155785361b0b25a07545c75522630d266176514189839c5c99bfc2e68313bd9338cc555a44c29e071d10f6890f2071d42d9419f0d5c89b07348937898e9332cb3f4c627550b9998214e6b987838cfc998b29c67e8b89c556f2f))))
(br 86
(packet 7 7 12 0x34c3691746cdf0da428e6161eda654822d53151167b2256eb9112093175cabc2630b43a2a21dfe5142ce8b251531557891092c5da62ce16afa6a64039c6e2aa97f87b1664762a712267524a11586c4e5e1666f8ebf44343bd162659c2d5ec9)
(br 78
(br 130
(packet 7 7 12 0x152b0b7c92885a45d26fc7487887bfdd2267136f88d899add865d21e21f2511f1b2eae43fd17216df998ff2a27310b478a0dc56ec38dc769a045a6842da6b723e9eb9091a0a3713136103178582e4bb335bc767e891178e88b9ff1d749570c39ac5c5462e4ce171d6fa5c878898b846d23374ad864dc46e6f0b1378d8af9fc5e3a186b702def71fa0a3a96b7e26b3)
(packet 7 7 11 0x13192b0c85b2443d1e0449569a19662c34ccd497842e6e97a5cb3aa9319a830d6e81034ae63681cc4102af8bace4b1d0710cb410b325e1e858b38bcd586216261d410daccbeab1364842a5c558ab57a24558ab24aaf8b9a4a8889b7c4fcdc33cfeaa27f711861336fd3e1630e27554b9d63afd))
(packet 6 8 11 0x12b12f4db24156691d4cf548194d2a948c7407f978a76fa6d9243c858914353d0ba2c33fa2cb626df19e06d348a7bdaa47fb4e7a2e485cde5b1b828af2cd3110b57cd5fa95)))))
(br 116
(br 127
(br 153
(br 173
(packet 7 6 10 0x55410ac725eaa5c422d0415e89aaaf66b1d22222497a88af22e9715e1cd7a90d469a2aa556db5731d3647c45e820c6c750a242aa8d5e88d5055a22f1d50a5e6ad513788860b1e3e039aa61e8909154a5e2e30446aa63b0513733856a1d7615ad510555b044151d549ed8e0c3ab99c234e6ad0c24151d54af52ec5)
(br 152
(packet 6 5 8 0x42e3abd23e47e825e831e8aa98895d22f930916392e758eb149b891122a0ab421d2e9d6281ce9a534684ba9d36d5)
(packet 7 7 11 0x5148b90b8e9ac15a5ec465a1167302baf53a85a6e3b4f2be57e7a2171db891da2cac2beee0758f9b41b45d54b143552211d0d4cab58e050a761b4517b3523a27aa94ec142831f9784dc7e8ad5448a2cb51d0d53ca121ec8f05ecb4e72f3584ea84509e4184e68f4dd3c09b6aa447a13b0da2cad2f4d1618690b21646ab41266f568274ee6923556c58e85c98a9d18a16f399be5a45d1f9aa360ac1)))
(br 141
(packet 5 7 7 0x54b3c8ec5d53117398afaf9170995dcc58a85a4c53952c3)
(br 135
(packet 7 6 10 0x55c3ddac4ec2467c5c4dc67cee42099a6d4656858486b68b1ab0925aa9314e76312e58d168b8994d8ad414608bb9dcb58a12f2185a4c42daa1533796a5e4ed3704dd36a285cac67cb42458a4da4d3353)
(packet 7 7 11 0x8e85dcedab410bd3555e116bd11e50c5c45ea250cad2f4b18618ac7a98abd6e6e04ed14bda6c3426484a358b350a6d965e17b374be6a858a9b1cab884af65e9762c74256c73d97715b9bd5c30cee2ab315e92b071adc269b2f4bb56972114f97821c998fb157611162aee7617ac32d6c709962aee5613745cd46781a59e8f4baf50d02a71f3da658e23c479772b29b2f4bb16972d))))
(br 139
(br 97
(packet 7 7 11 0xa913d5c8536b3379989ec554f8dc144de067e83face36172a909746bf41126557a3e6a23c54c6e0abd12b598a908b54b7c23e6a8a8469763a979b848eaea70a6264fe45aa636c50478b38ed5d425384cacd5e2434f0a13c846c85330791ea2a3f978a15b90c81921474f24c51f352e698a56264791f8c5d2e5e099a5abd1e5bc252ed5)
(br 92
(br 106
(packet 6 6 9 0x4d51ead1414593546a9c055c3cd328a46bb311353c8a6a44855584f50b3f5393f17c851032fd3d432310a16ead4785121a56add222660ff0d5393357d34458636985323e6b3b10f39cc51b15)
(packet 7 7 11 0x163075b8d2e431d0ea11e85a08266a99fa2caf10a47c0d1abd23a116b714e8504299516a90ca9d5ec9434c2a696699ce3a2449b8289cc146f2559dcd4564a5944e71d46c549189ec8e76474276a7a35a73d506365353d26a1a75d8eb066610b5d2a414d534d0e69bcd439c762b05))
(br 87
(packet 7 7 11 0x1150d32a60b4126e2673f039955120e75160e260a0919ba1a554be2a8d2ba46c408a1439cd66244d38ab5443443666bd9a822a8d99c341b51a26566bd1669d6ac243f49e8a7cfe370511b39b553a568b3092cddfa731fa97032a0a8939aa57a17990cdd0d06f91f4d8693f8dc142b52637c4dd5a5739c551b1d)
(packet 7 8 10 0x266d526a3163627ad5998c50ad7e98a518acdc37e76153571159dd24a493f9bd66360a940cf439d66670522a1aad39e862c54354c58d97d1379aa35fa51a4846c544351b35316b34b01430d46cd5fa4758a12346a9c4348d4caadaa1236293a990a13166a8aa3448d8a31d0d9aaf44c853e634d87a6a13326d3682d54382ae6abd2849d1022255611a283034cd6f4d4eb54e709))))
(br 135
(br 132
(packet 7 6 9 0x156525322469d123aa8ae9158a997ed04282b3b295b0994bc8c9688da142756699a0bf58a0869a537652370b032e04e62be972f92af49793109d39c8c9fa972f92890d442ce7e15f2f9289910e9d98c2c4685e8b74e904e648c8e9ad5)
(packet 7 7 11 0x8711f4ccdc4e8b712363a64275531162834cb42de4aab13a4b497a232554b1d7b3115d5680eb1154c957a0ad99a4439a35aa1375b05ea0a9b27e216bb57ad95d9ba2cdf9d90d01d6232daa84090a7b036aa6630b09dbb85ba2e172392af49e89f246a1929310bba6c2c5bc8d16d502ddab699e891af49d0b740952429864a16e639ec9ea5a1ed532345c169eb9))
(br 133
(br 155
(packet 7 7 10 0x2668b17a13b25698819b48dd14b98a910e2a56e539988781d3d16b90a106551516a9358a909750b5422e62bd818476df2315233cc636c31a62cc69cfe3661824b4d95a374f15222d2f1d09944886a655a6ad1666af)
(packet 7 8 12 0x12b2ce4c54daa82bd2e5bc751b82ccc2e45cc757a2aa9146dfa828fd0137335bd54eb1d0b78ec15bf3f1aa17b0940d7240cdf61835532af046abdaa26e4709081628a16a847b1415e6da692186b553215557b5434c357ac34b8fd20640d72434436434d61d54a689799886a2e07235bcbc618bd356122132324650607674390920adf054e4b5191c0d6f1f))
(br 129
(br 132
(packet 6 6 9 0x13f059e9b254545362a2fabd9288d86d5c86a2a5053f6aade3f2318a11a2dd36b92469d265aa0a0adce69d08d368234d67f61a9c10aa7a590d18f350b9bead32591a6d7b2f)
(br 97
(packet 7 6 10 0x13388b14a08d52f4535aab791c7c236222a66a11a11b235ca7c15646a16a824a6746e62a95ecdc5489aa64205334d6289709724a4cd664611a2dd36b98ad7c1168d50d35aa12e1366725e62a90ce21b6346cfe4ba9d7b2f)
(packet 7 7 10 0x274157354689d88b1418f2512f4f97852efaa0c963ebd091cd44c422e626fcd51b155693506d54846cdc19e426d9acc44284291aa724210aa79ba2e6a10aa906d5482f9150a9b0ca9d92c8d7a2dc50c948aa462229ac541ae9f239ba2daab9)))
(packet 5 9 7 0x20a23b0554a748a882cfd159ba342a58614f63a6e9130e3ac5))))))
(br 112
(br 126
(br 139
(br 134
(packet 6 7 9 0x1651f1529c4d6468a825e5e8925566bd04cacd2a9191aa108da97370b1cdd5e516d32f599131771b6781511ce6b57bb9a646ad)
(br 71
(packet 7 6 12 0x4f6c25068b4b27e19f45a5cd51b0adcd6261670ba2a372f0b08bfd068b6339a265154b8a826b41a2ab4091a29555a24b414a8dd672b0df2a91b5794202b4aa732beb6890735483557c54cfb189fcd62624aad125a0a544b89aabc91569456737)
(packet 7 8 12 0x25437d5e54cdc0a9bfd6e822a58e13348d0aa9246ad8d857af49908d8daa4679354bab66e16f4112e097569535ba0ccc34d0e12ead5784bab4a939cdece6b0911a74b568af37c4bd2e6e2443b8bb49922ad0ad2ba5636b313323a46a26b6296ad598a5b4caf126df16e97a5c52e3a14546abc971be931a8855b9ce6e06c3506a8563821da6852a454891a58734aacc095b1d064a9ec8e36a1)))
(br 135
(br 80
(packet 7 7 9 0x12b2ab3109fd94eb2d1264de63251be21a779283a9dd1a2130d27f25428536ea6d10a7b25d2b2f131ba846aad0daa84350b89237412ee25763a8810f0b4a976835392c8c4b84dc98b7cae618d6fe1bf2b1be4be27310c71ac8cee0ab91dd41ee9a0ae3d9de46850ae2ae4624499a1cf6187234ba56a735)
(br 134
(packet 6 7 8 0x57c549993357af44c69659692ad05596e7f0abb396f335e8a7cc422cbb4cc955b23045a141dcf6af5e94b2de4b6a32315392b3d5b35)
(packet 7 7 13 0xdf17a54b1c31d535512f8a8576660df2bb1d37b199c8b46d2a0fe45aac6188b448b7cd4619175532aa57a22ca5c6c26b376f8d55b31037e6f4d9582f4ea9796895dde6229f1327c12edf9b95c6194f4fe2624c4ccde577712da6a2b539a846e63252b72d057a4d8f2b2aa34c69cc64b3785816e7f39d8c2ed5ba0c4c5eb0e5e8f)))
(br 133
(packet 7 6 11 0x4aca5c340dadf968b344d2e28448d532b152bd0a18994191a558e8dcfc37d33868c30c39694d99973a5c352e2ab412972527e255431363cbc8d842b1caf15f33378d32bc9725a11e52e1b111531ba2ab425d42851a657842a858e954c819d0ad31a62a4bd98a46c72be4b37)
(br 137
(br 155
(packet 7 6 9 0x266ab02666aad4882355aa72650ad3050636ab498a9037d5d2f44a154ec713508f569a52f4c89195ca0d7c3ccbd4e97096c365e8e92f126955989aa56628a825b553aaa4b2969aac7541023d5a932dcd67edf)
(packet 7 6 10 0x13311d4bd3d35084a5c2b65a56c93a9b7d1e8d80bd53c8cb355075aa8715ecc44b864c750aa163cfc5d82169f57155ab96996b7d3386931262255666722a42ade360dea11422852a9908b1168553af58f2f))
(packet 0 2 0 0x0)))))
(br 141
(packet 5 8 9 0x56831e9a7b4cb1413345d3c4c85399c7c62b1e9a8bc145e854a644fccea6314bd63a2f15)
(packet 7 7 12 0x262a107b638c726221a818aa9d7644c3185398e265f4bb1444d2e12d89a661e086abe3f4d096b150d89a5e66ad2261273b44e9e16ba2ab4988934bb15322b497af44b8974ccb42665a8bc161e25f4b029ea6bd9dd749dc5e2a4550502a27b46d360a14d46c162b1f22b3109bab68a4141f8587037d544f71fa694b26f4598c345e85da9c4bd4e97a881cd2e48ab49ba9e1770d98a2a9996b166711)))
(br 137
(br 139
(packet 6 7 8 0xa09aaa109ba4ebeab8a1133a2976b69728a35457a26829bacc6a89aa3d5e1665766e6aa44ba24c26493a0a844c85748acd133f)
(br 67
(packet 5 8 9 0xad8c798a66833f11e0c59f8ba86a5e5a5042755213a6ad55133f98c4414f50aab3f96a6335)
(br 76
(packet 7 7 10 0xb7a085d96cfc5966e18f3fa085d4365a0a9cde1ac51869d98c44aa80b753bba3ca7c352e29f776392d0a8c3523319bcd49881958731093bdacd3a112950c3cdc37356a8a1638accf44d68a1933d556b3151459bcc61b2f)
(br 58
(packet 7 8 10 0x2744dcdeaf13f98a8ad52620c79fcb5930b05b5995227f2d4cc5b967372669884eade7f714d895cfc27e9796d5c96a5657e7f3757c44a78a2a5cc79f8aa854da6ca346b33f9b82a65b3f174aad3ee31d05d9f853e668f2bea7c36ee2858e032abd2e930236b31d9f9618ae0e6f35)
(packet 6 8 8 0x13a86b2486b544e89d57c4449846a452f350a0cceae15747d945566a236ca9b9f84355ac913ad513347897c561a8d09d16ed597b0ebe63)))))
(br 139
(packet 7 8 11 0x50512505672b26e164e64dcb391a734b8648690434e9aeee550862ca35133309d3989ad2e1a256af25e9981dcceb60e74152e56970754e89d2969995ace8ac3061a5cb3a59410b3add2e5e11a730c950439d6d869726a5153515b39d05aab395c2425e99c66ce12230c55d053ad5296151b3a24c3a6a2a1d567459582cd274b145b1a7f3305dd1e8d99abe6f1d)
(packet 7 8 10 0x21ac597c448884ec465e8ab0c618aacc69e5345baac4c51229e9e9b9f830d3aa997c746292d18ec50b7224d29d888aca62972624c542871aa2632b4ec44868a5c36624c69b2f61898cac15b59cad332f84c3c0b798c76aa16f6328ac39589acac95c244ad8e16ec36acc61e30ca08275874588cc443e574d9793309944cc42dc2756e9b266af3ac767f0b))))))))))
(br 137
(br 120
(br 135
(br 151
(br 112
(packet 7 7 13 0x284b584c9c4dfad949b7d547596907f50baeaa16a11eadb2d24045d6ceab7388b70fa9756d5632ed26e5749f8adaead66208b3895a2d33b4dceb5d0f915b699dd4c5d8c7ad8b64c476d6ce299cfeab1d05eadc4a8bd2a56eb9aa89d8bdbad743f6822dc5a93271aecfe631528216e8b054942b7768b756bac2b56f31a49930a13f9161431d292ed2b4e2b731e7f250aecc67616e973e6930d)
(br 157
(packet 6 6 7 0x25d171507daa856a5c4d8ad4bd5e3b5122a454df63818c6aad4bc6445414d727f4588a8972bccd36b7)
(br 94
(packet 7 7 9 0x11915149e7a7f232565418ade43f9199f8244accfef73d8aa3c8a91526e2cab4a4c66ca4545b92f195ad5493c344f5be1227b15dbb86363a2c1ed6e9bad95113a713f42a52e2664e2743da456f7726cfe25d2731)
(packet 7 7 11 0x125555273f09749d26455773d1599e8fd058cfddb512f34192a1a2dc2f67d9fb1e63950b53567a8a86acf5190d59e82eeaeeb928a4dbe339d47875cdd490af7691d16eed758d57ccf5425449eda475a2b6513d76949ac9195463ab5aa82eab42b5265b8994dcb74dad445b566329))))
(br 126
(br 160
(packet 7 6 11 0x49c266e19bc741c2ed1f6562af278ad248a937b6893a1c8aa66f226e93c151d59b4499834964549275997493d3c3f845492a9264fad109db291bb6a260b3d0894292b2ab3fbb93f0ada495256ef2893e85de7e8713a49cfb052af1d59c94ab95b7c831eb6f924a245aa31c4da66aaab4493f55437eb6ad2f5c331)
(packet 7 8 10 0x3e9772ef4f4acf42adf2067abc560a167519f9570bbc16af2b9e88ac148c94cdf9bd4c0a98addc5451e9895b638e11c35b5bc967e15c2767e17a9ba8adc2e35ba89de662cb593062f424f0769568e198d566f1d))
(br 146
(br 148
(packet 5 5 7 0x4cca9c5447ea6ad88dd4e9eb70e1a98c7d6ca9bae7a2cd4938682141b5c7e6357)
(packet 7 8 11 0x2ae6444f56d4398e999fd45491522dab31125a5738d9e87d4e85c8b9aacfc2dd7223c44add524ec14598ad4486892115a5544adeda15a895caac4d93f5884fd1e872dd521527d0a9cfd0b1f56b85db410ae505c226c0db65558ad7095cce2b58e2335308fb86a7414c41c2a1276ee386a61c3538f826dd645e3eb73f1160ce45dde7e131bbcfc558ad70db5124fc5de625de7ee13dccd6f1d))
(br 141
(packet 6 7 9 0x4344fe0a870ae0eb94a1e0aa91318e898a661ae121a47c86b860a15c49b863b370c35993b8696b1565986196b572774fcb9fe3a0eb50ca43393f3d87f59c7cbdcce0ab7)
(br 111
(packet 7 9 12 0xa090d6eed1777682b65254632ed41456c36d29724e127aac7e6eeb0ac937aae64aed463b3105bc566e9d95b4c47689b8e8b34c64e4311d31aa6475059e927a0bad3a0c350ca43ae7a9da631d1a286875d4d3305a8d5c2dd57153ab951a7c767a1c28f25216eb38fd4c90d3e821314bd5c5095ac707f0ae8f98ef645ade7775)
(packet 5 7 8 0x26ef95ba335523331098a1cce4f55e16a27476a7aa13fa1c2627f4eb0d6f57))))))
(br 149
(br 134
(packet 7 6 12 0x69c5c93d4c8aced3326e2ae75ace5a4b64e3ae67112161a755888b5c2d11938a2ace2efd13d9385396cb31fa939bc6cb4969a2804aabd32f9385fb3d0fd57c56ae1fa70cf6372f2d61fcafb0ea226eb327aeb888ab875d14ff51151aab863a11b9ecc429dc2afc565e25e516636b53e16df)
(br 126
(br 68
(packet 7 5 9 0x15e21457a767a0e1aa9bc3e863479d55ac90f9649170fa9746c8b9173aabd5a41445d76e150a4c2be4e2671747853c9e36ab13f978e128a4967b05b48f92562211792ab49f8adae8d54a8ad7cd56822541a64ed5e5eed04e9f6ae93be44a82edab93aad066299)
(br 112
(packet 7 6 10 0x13247aa49fa164a7d0f907cd7e7ea99e8505673f22e97955a0ac64a49cc755c57d419faa66295262166a934c8503dcbeaebbaa8f92b6283175dace4aad0959e90b27e2e675cacc5050c79fa6f1daa88bd245465e8ecfc93be64aa1)
(br 167
(packet 6 5 11 0x5a463dc47b18e60eab41292284a2c66f20b1b0ab42328eb0cea4ca845897a13f619d49950d540a97105688ad4951e03dc9eb725508495332f15b37aabe4223874b869c2e6e2bf5b938a4d5e2eb3)
(packet 7 7 11 0x75215429746c86216a169b0c4c67e2ed1b0f98ac9e92285314668a1f2d109782a867a910a8a62d14c92a3e4a8a8a2ee4a2667a955892709933a3c25486975485d9dc5da4c3d9264ca5d427d092abc913884764a489c44e927618bd3e522d159a6212e9d12f49cee8b885262754bb0c82a3a214d51c9057ca454205dc9526b104bcc6b14792ea925a3e64a98a64214ee2ed26414854ba84fb91))))
(br 130
(packet 7 7 10 0x11727aa0c9c57e4f3f0eb73a7e8f0f69d8eb968a0cb53315b93cfe4a55ceb11f334fe7b1127e4fd8e99abe29f3f8592d24a57caaa4e7aaf9388f0555133d539672745da6d509ed5dce29c939b8b5cf64f1b)
(packet 7 7 11 0x8e89ea5e228dccc2656a1519fcc51515fab9ce93c949282c4fb3d9fa4f117695b29c1d67d76a4a9912f8eb842b6b392a7b2756937099538992866ed3092c555a76a7b276abe48a977155bbc567e27f552661f4b59fc7499a4e5749bd84ad897e86ef559fbb62228b5b25a5ae2e97cc497c549398f3f6f92f0b5a5ed3a2e1c45ed7331538aa5a5c449dae8b270df6389bd3c88e0c53ec299ac97797cfdab0b))))
(br 142
(br 106
(br 68
(packet 7 7 11 0x27e4eea73108fdcd6f11fb6931b7d4c4bcd3699fd54262c9aa8a1916822da54e629d216ad2ce143e83a88b8ccfd4216da0c9482cf53a81021659b4a843eab6aa1fcbea749fa362455a4cd3f27f6d4e9667b7110b4082ad6e9156813f99db537699289b27e4fe2f0b3f6635d)
(packet 7 7 10 0x53c6427aa182c7c5a820b5538da64a16a29cfb558c9b42767e22f3f09ba7af4b58c89bb4c4dd26af5688bcfc45dfad346d42b31a71515a2441a67f5d1427f91f222873346c37d33a18acaa7439fc2d6b31))
(br 86
(br 146
(packet 6 6 9 0x3242b6778b9f4ad82cd775da8845cbe62e10b13682a4a275988931b43f527313e88faadd703157a2847d5757758abd95332e75198c3447ca1847eda9dab9f6068d855d0c3ebf4b71538fb867ef9)
(br 90
(packet 4 5 6 0x142e1129446ba173178587ca85c293)
(br 138
(packet 6 6 8 0xe35505ed0e1731023cf2edaa850ebaff9886c505fe574a1c2e625d0939d8b73f5561535d10b2890bb8d54ea89)
(br 66
(packet 6 7 8 0x206eb0de2e40b4f05bbae7a2aa7d649451be44573553aa24b88b4cbd379f899bac8c849cdeab3f85b842456e46cdf59899c7cac869c6d33aa845af4d3a2cddd70d)
(br 58
(br 170
(packet 7 7 10 0x49cbd12b91d627f4327f2f5c85bda53f133708595c9169e2ec63abc98a7eb9aea2c9f88913397a5dc24c42eee14b8b95bcfe160b79bbae1adf08f2a855d6f338680f6b745a25722255e25c4cd164baddc2ed07b4593a23c1669e975e844a2c22d12e727ea1a5d267d)
(packet 6 7 10 0xa9117ade2c575634302af43b8cddd70d098a257242c4ddd743099d0d1b9ba5f0d036ae68627f2faecc51614f47a63191377592f98c35bf65))
(packet 7 7 11 0x23c4789bac516eb1d617ab147942435267d01de9e86af566910ee14f55648ab2de3e63a243fda62d2b312eeb868bd1fadf0b9b8bb42c5227586c22cf6137599166f0dd3c4882ce6e9dc452f6993385c34b8845b7e421fad3999372e2fd968711424b9ec478939b8f95386fa4d2e7d9fb86aa65))))))
(br 126
(packet 7 8 12 0x9fdc454854b866f6926ef90ea26e75508b35e93ad102de9ea91559faf4ea4cc99d549ba7f4542c642bcbb8b95701f50b41abc5d667c838a8454917589f4508508c9142c30fda55285306089b99636556d5256e820b6c5f326da8a767f2503866e75aa8ab4e97b31)
(br 136
(packet 7 7 12 0x126754ec3aceadf0ea47d569dadc125a1d5dd659a141f3373e84fe7a894642de4a7510a08933d5e4a8c9f55207547e7e895c82aecaaac34156eb819f3254ebb45481d67f4f2d7458c8a2cdc4ce3eeb86af4276895c94316f3b3864a2675d40c4de173f8c899bac4cdd6bd4ee1ab5)
(br 146
(packet 7 7 10 0x117165aba6646e834326654eae2ce3e8b8a72ef1709bbbade7f512d22ae47e074323f33a8c342873fab96e5a48fa63338694f25ea7b9c3e5422ad521f2c324d3b571422850a544a8a14e227e8fd5455662a0d5c1fe7e4bdd7514eade06ed0b30938b94f3f13a415370d6f88fcfceb14e508754dc0c113054db7c828389fd556184ee5e8b4da756eb5)
(br 111
(packet 7 7 10 0x50c5d687172674f1315b84de746a4c6a609d5eadd175c8b70bd5bb451904bad49dbb88cdfe8731bacfc15e711538a81375938db67eb568c1416e9dba88bad45467a48acc4ceae08b4baf49d9bbad0b0d)
(br 141
(packet 6 8 8 0x6189337d5c8a93f38af429d1627f03388225528b2856a1172f4eadc0eab505ec0e7eb9aa8ff02ccfd7b9d9e84f5559bbae1a85)
(packet 7 8 12 0x1c2b50a1428ea042cfd73655e96b0313b1f3456989d99c342142328554c2c5748cc5e162f6a609e8bc2d729ee3d160f77f04feb2aecdc8bc14e204f5ce742e5059f9645c99d0a8b9993d031d55193885ad5490c350b371c32f7589ebad310999c6524c57b2f45c5c822eaabd97cfc2e33d368b57cc7e0743))))))))
(br 100
(br 86
(br 112
(packet 5 6 9 0x27f434c6c222c2ef0b6f8219f41670e8b97a5eab2d08bcc5170d2660a745cbdfb25)
(br 62
(packet 6 8 9 0x4bdfa47d2792be431df25152e14e494eb434589759814548aa22c47be64a6a9744391114f2531a163e44f5f3257ea242be2228b313e5552a88bacc9ebe5fa3e498d16170d)
(br 87
(packet 7 6 10 0xd545447c941fa651d471aaa2a3f447c5431e2a3111731c34835925a2262a4b490893d968315aa87ca2b5986a4a550166822b7e86522a75548928a70ae633c9653abf4a920822a59499d4991497ea4a86a24ab45)
(packet 6 7 9 0x25c50d2f85c5525022e8697c2e2a2ce4a550f98aa5a4c64a1f3311aa4461a263417c98c49606444f9869564e141a19f31505516d2e927b2cc5f32554945266ff1fe4ce2e572b24564e92be5fa87))))
(br 134
(packet 6 7 9 0x9915eb34541f3455391b49eaa236e14783cb1c8b4c84c64e22dc32f445be9527a25f6598892d5df29d)
(br 74
(packet 7 6 12 0x11b7f90b96af49994e152912c26914f5326e8f93347e7f111c21f54e0e1b0a23713488f2e22751e69b282a6872d021d4f7d9fc7ea6df9e9330a9d56d2b0cfc2a67d42cf4b6cb411f44e54d27ca764b050a73e8b396843a74156919e9c64e4b459cc61614e22e9e7d045a9d129d0f659cb536d5)
(packet 6 6 9 0xab088a6c93bf60a9d0913888b4d845d2493be5fad50df5e89127428b3d7ca25ab3102662b9ee7e7d54881a65aa093abdaa23e8fa7be44d94e2a31f24e2a29b9e9f60a0a2f97ea253b25))))
(br 93
(br 139
(packet 7 7 11 0x10d1bf0b12d82a1a4cdfa88a544b5fa86894da53fa2ab4525199f858a549959b548292f7e87ecbc97871abd6d2e0afb0f25a1a76df0d50e1a0c95fb575985ab846f92f56bb6638d1fa41456bf6a2086a2e23331da34e1b2f1337ea0b5b4b9290a0d0ea269c9566434a292f42ea2ed216d598885bb4a8c94b694192c167f7f)
(br 99
(packet 6 5 10 0xdf494446864be170d07d97a5a98bf43f54e2331558b54454e211e4fe32553f5620aacbd3f45c2c7121623c7ea5c967d4c94f2663f6aeff0d598838a63557cc7c928b2c95522a6df0e2d585cfd0ead)
(br 171
(br 111
(packet 5 7 9 0x2b470c449684b4eea170892a04928a8cf42aa432ac967e8754c145691582a222bcaed565efd)
(br 151
(packet 7 6 10 0x1fa7b112d50e18695f386ba9904ca9da60ce997ee3c08699338a7bb4b5a88096674cb54ed698ad2d5c22935f3844f532709bdfa7102b5c35baa856b861a2543f6be7b1fad5bc83b5f2810977ea4ce38d)
(packet 7 7 11 0x12d13122aad43856890aa6435aa1cf71b07d4a8894c90ed51159987cd0662fd17788833a6413d889ec9954a1e0a4f4afd5486a5443622995a86f0494df5faaa64286f98a8446aaf99299c3e4e23e56277125a08ff3d854c5454d52096387035faac95f287568f904b43abe7f15a1129514144a64ce53b4dab1f)))
(br 83
(packet 7 7 10 0xa992cfc94845bf511999872635353e36ff13f3e60a13f3e6227b5a92922b4115270be55a11b7cd0daa3fc3856a3e4385f32556df46f84fcf7110879fb7d2b0503e67a7fa1b56ef1f08dad4df355021dae116fae870e2e7e99047d6a6f9ecd54091521a1ed5a225aa450f99493f9283eab62a714ce1eab2f)
(packet 7 9 11 0x9511f25548aac843b46aab6e32d0ad76cc6173f092cfea611f0504967aa982b7c15554c167f114a92d11e125a9a6686f915186c455a2cc889c496c2dab1f20a085ab6ef337e9550d3768918a8ad15a7d7ed7c1327510d3b4eaadaaa2a4556ae10b17e8e14c91943407556ac5c24b49f85f88ab499c3533558583843d9f5daa107d8a9da0fb554cab40fb1519886b538e1e5e97)))))
(br 170
(br 65
(br 111
(packet 7 7 9 0x85a8c9c5463f3d0e12dd673713f9296b9389b9199fcb486c9e22fd0a9cfd1527ea0951b5c9d299e93f27e7d24e2d3535067ea992c14969775be625164ea7876cc52d25a1db314b6ee9712d2184c9bc3a87d16b717213267378435b82f5525dcb75316a1d5537b43c9e7f0b)
(br 126
(packet 6 7 10 0xa0cc4a996582c9498bfc8885be9f119f9590b0cfd6bbdaaf4198a07370b356e22a089315b21cea1fd6f1127f05a98b729e2625bb592d5ba5e1727)
(br 106
(packet 6 5 9 0x56be48929e09b4ca263e12d598a77c86c98a266ed326e24a798fc0c54e4a29da6262a725b0b11185b4d039b856be58f3f)
(br 146
(packet 6 6 9 0xfaad20610d42ab47f2069dabb9c10ea956a0a0b7a0c15a61db414a5d655c2a5f22760a4fddb41105bbd4e071f0ad7687d2d654e870d889531db412a62cb7776cfe0b27)
(packet 7 7 10 0x10b45cfc3e54f030eb858ae9d5658a88fc2cf98689bbac94c0c94c9ddaad09bded2a47c3e85baf64eb98282b66ed340c3ae3f3f01d55a7d4b85de07437588fadc2dc7b5ca33779fc9dda4dc75cb43ae8b1f09759853dbcb7cb68634c8faa2b30a8d0ed6eba2c9e1b11)))))
(br 86
(br 134
(packet 7 7 10 0x69bb453e4e9988ad15be47c4b5d64566737a1c2c1c33d4c807dc4d15db6105baf5be22d6b598acbc1276f9391b26ed32a22be3e1325f85c9d662172d05ad467b1f10bb5897a88a7698b5c7c10a533da9e8696c9dd71125e47c63cbe2a4dc48a2c97bf636f9)
(br 112
(packet 7 7 11 0xdf3e88b12f54a5ceb0b02ef2f4bcfe32ed11f9fc9425f254496649496a45a64fc388504499fbb4ca10e5b12fa89534be7e433acc42e299b286fd6c4ce7ea4cbceb2d4b92f15d97b7c2ef2d8581ed6ea742e5f3f4cd16fd)
(br 90
(packet 6 7 8 0xeb294444391f54be4988a9152f9264eb150593a933262554c8455330b578595c83e62a3e653432523ae3e93c450eed04c8b4f64992706744adc42e62714382ca4e63075439c4fad5)
(br 68
(br 106
(packet 4 6 6 0x3c98c98a742228b8c899699f407b5bd162291)
(packet 7 7 10 0x2ba4abf51512622c4aa65fb1103ea665e07b9fa374113275989418a897a2c29d52870fd2aabc2282dcbdfa7d92be45595713fa0e0c45c54859f31f2a82bcaaf915e954c83daa40f6b98885ca2c9d98a542bd262de7622d560f65b09f96e069d0deaf43c948a1a612a997ecbc456e297c2c15f579288b98be4549278c842cb327157aecbc49cf71fa2c44eaed))
(br 24
(br 178
(packet 6 7 9 0xbd2c41c57a31d325895485885ddcaa1d493c552157831d1f3f24e7edac968b37e9db3743d642ac97af4992f876c0c458a8cfdbf0b24a8dbe50f3111585831d172d0e3155e962b9)
(br 189
(br 62
(packet 7 7 10 0x8f053bf516b102dac4714592e751ce266e74592e7b0c60ff53cc485accee16d2e29c49cb649e3eaf25cf69913b3a836a763e22b410f954c7c861520f6ed7ed049e84554be54e1167514c1ecea6a90e168712149d5e368df4b827b7c7c85b43abc2630b9ba2c8aa5efe93)
(packet 7 6 12 0xf69526e9710b9ba2c42cf623d3a26f0b459543c88b13dac9c53249888a5cf93a88fcf53f13285c9cf6af1115e850a6422e5a36af41c4b2ed2a875c2c90a5a216b393876be63e4dac876888a2d527519411715169e68a504045cdd7afda09596ac2c1968250616ed08b31dfa6aa4af998a1c8a888cb57a0eb88c2ddab9))
(packet 5 6 8 0x22285acca083dbf62207b88bb4fd85cfc4c84bc452543814f2f7e9ab110a98fc94faf9)))
(packet 7 7 12 0x24446dfa92a2c1dc0fc8687579beb311b9ba4e355221417f8951666e8b24c4de16870872c516498ffb48244b2fd9397e2a0593bbb40758acdd170b759153f47ea2a76cddf210b7592d2555e993b4266172737d6765))))))
(br 134
(packet 6 7 9 0x27482a5e2de5abd10525ea4af6368517a20a0be395e9f6c29917a26f270a9c9d2f5ec561646df2fd0eb8fa5e162952f68a25493bae5b11)
(packet 7 8 12 0xe1509367a3e89924eb327a285674f06988a253b0525e7f810aeb8da560a0df4a9d411e755ca149916e2cdbe4c9c62a0e25cc169e1c46fc549570af450850be436038cfe229d44b54456327c8053229650f3d27f1910e4c92f7c86e9e22a1bea0cfe4e95709051d40d4ea950aecc5aaa110e5585bd060a88a7512fd))))
(br 191
(br 134
(packet 6 6 11 0x24a496764c62e0d376cdcdf4bede571be4bd5e24f1122a5752257cbd177e91b22dc293034c69821a1ea2eb3dc9e228b82752f6997ccc50e421bf5105957b37a8d0e630b)
(br 146
(packet 6 8 8 0xe1236f913f97898a64639f4af7cd6c4585caae073328224e45c9e7d81850e7e98c5ce7458a08f97eacd5e93)
(br 138
(packet 7 8 9 0xf66727ea0c2c2bb190fda0cf66e9315e4fe1628b190f9a0cf73a8f07c8f96aa26823b5654a632b6d0c49df227af910b93d06c2b307d979290a943d05fe4dc4be8775137a9821d8f43b2ab217528a64176c2bda0cfe1731)
(packet 7 8 10 0x11911998bfc888d3233317f88b116b712229e7157c9df33d05b888cdc868b9983e9c52615f210aa16e8b6acf4818eb5b96593cc5f2167610b5709332873f43cc4909518c9372a3271d690cfe636585bb4515662cc266cb2f9e84bd940ae8988d163226421ea642cdee112faea83751331da89a0d1662fd))))
(br 134
(packet 6 7 9 0x9993785bacf927649c88cf521b2a149d90b9684466ee1143a4c9c26f0b75cb6ca95043c9e221a624f115ee156649d371338f84b9ec42d864f1175d149e8df85a7715)
(packet 7 7 12 0x5868a4fd1f6f854dd7451339b843cce7f65a1c2c1459fd86423e442e8b212cb19a189e93d42d9423f6185d1622ed27e8c842ceb119385967e3e8c49fb865afd23227b1104cd232d486c28cc2e7e223452322647b69abd6647d49045a1d6f3d7cb540d393b56c2506367e85067f0b2c29f8ff42e662af699be751e5847e88d9f6924dc54e1727b0d041f66eed37d6646c236b0d064e5bbe63f15)))))))))
(br 124
(br 106
(br 147
(br 67
(br 135
(packet 5 5 8 0x14f9acf54154c53e1a18bbba3f4104887da0ca531c1b0e7b57)
(br 114
(packet 6 7 10 0x29e4315aa75746c9ea924def62b49d09ed5cc71f192b33382558249543492b47ecc6363f53d142d33dd7c3387b14357586bf05)
(packet 7 7 10 0x9ec0c86abd1b21614d277f13115f3d01663e518dac315b8d04292c54370214f312cebe24b4351422525afcf60a1fb492935758484d0c2355e048ab6bf498de349293d2b5664f58a3b6637fa0aec57829abe9e09da1c953d8285ecc6af0fd5d9254c4b71b11b0a2435383ea855e7b13a4c6129e85d93a959299ebe2e31f2be49492d3e3e9e85de1c98a76ca3704e8faa192c8682c9)))
(br 72
(packet 7 7 11 0x14e55a7446c55e831f50e2a9aab414e512ae6aa11762e2a72c95d177a0d5c226821ca89aedae3e0de1c4224de9d82dc4b581ba4c7bc5d04fa15e6f1fc7b053b8b942bcde15d3dc7c57ed61ecb66f829f5433d26a9e818537a9dcb5fa28fd848596fb353f4b8cf68207d878e29d2825067e72ab434e1e57dcaa1aecc4a1a925254f8590513d3eabc82a9cab648ab0d3619dc14eaf37a4e6f0d)
(br 87
(packet 7 7 12 0x2cc4152a50b945d83ea7418d1aad254ce2b4bb8d9dc0fea101922b2698edf595384f4a32b282ad4c9ec1272b4e819e5664a74993e83886795d85414a9294d407d469c6c29ec841f4a341568afcf61a2165908d3bab42826346b24918a7298f6e5509bc49887a647f24d66216539dc55e1e7f50887a6464d7e1b2f)
(packet 7 8 11 0x86849c3d42b5034d12a737a744c56e09520a279c56653a75ca7f09d3f84c99c34d6a3053210f4099c85b4d3a7713a2de1e7f5989d05b98d054e88d1029d72b4c264729929d31b1c7f53813da1aaf41b898c3a95a991258d850b258e3f9bc15b29a0cbd267d))))
(br 129
(br 91
(packet 5 6 7 0x61a1f37050cbe1e7f14207d9ea7f57878911570f0ab4eab4cf1f)
(packet 7 7 13 0x13faa827f559aa3457431fe274419565dd0e3e3f65e0fa488459f58aad2acce0d37fc85250c1aa82d6aabba1c7d0f57026e4b1f558499f44963ec90fb0f509410629f63f2525e113814ccd55ac709d0fd4891f9ea54c555855e5208723eab0f12fbba7494a46de570949f51bbf94f648bdcbc61a3e1e9306316d0e0b6872451e11f434bd371f5084d5da50c48a36825ac7c46e6a57447a373543a4d5b37))
(br 93
(br 67
(packet 7 7 11 0x67262224996292513222c6267aaab4262ad908556bf350a7b7cc636ff11a2822bca73967b578a85bd5a4c67b5514e2635d5055a8d90862cf5250ad496424ee135501854e8d1258aab58b419f89dc14a789962a82ad0a7b1e7655ebe16a25682ad30ea721a36371f0c526aad8d862c85294c6af0f)
(packet 6 6 9 0x13dabab44c6360219bd1b1b3f6aaa712a56890ab43f5da92a54ce2644c88f9a51aad0534ca554eaf09909938a16ad6391f1099fd0c264de3f89940cbc569314343f61a6f64c6d4e91))
(br 138
(packet 7 7 11 0x10f1169905bb4e5664c9455cabc3cc9608abcdc08d639954e57b24aec3d230d0205373f53853b4e560c159a661ec501e67e8b3e83ecdd5e2374908dd251a629f68208d38d644dec2586b27d90848e938123e22d6e16f0f9ed0522ad)
(br 174
(packet 7 9 12 0x98ad44dd8e0af3ecf434e6f319fa8411ab8cc498c3532112ab628a7c3412d165c5233d05b1fe7e1869109921eee7f6987727e49b1caba1d173150c3c4f642435fa24337698ad0ad0ab314af09aa9cb1f0a77285be475590cdd8e55c458919182ae6aaf4c5cb379f850adc9bcc434e7612949a3e7d0b794a62919bdac2469998823f3d4e99d8a13d94a424fe627f5bd5e1e4f)
(packet 6 10 7 0x5b45666f0d07d57cf4112fd08769bb5422bc43b4e7ae529e2a6a7cd61a55e624bc34d8298d5e7b0f))))))
(br 126
(br 147
(br 78
(packet 7 6 12 0x9ad3ced4944b8a7a1e174113d50647710978483aa84fa2845064a53a1c6288dd7e4a7d568ba2249e94192d0c88b14cec909153931768ed918a733c27a6315c8c49c14e231407d31d7d4f37123050514fe4398c8ccee52be56d572d6156a7af96cce5b8a294f57e827f8dcac416829894f19f6b2a667091a4cbe6a16f4f2af371573394f2ddbe7b0f)
(br 99
(packet 6 7 7 0x237351454ccc421d9287c340998daed0ec50e1a492329e629292560b9409953906633e8a4a6299217414950ead)
(br 85
(packet 6 6 9 0x5b10d469fc1c55a21a4546aec2f85f67829aed0633868a34fe2dcad16e2ee473115b0d37a445393542433b94fe0911224b60d0c2f85688c971b19d768708d9fd42af)
(packet 7 7 11 0x2927296c60d4e2b5270312616e5633e1e33ca772a5c5166e4960a0ad598fb15a094907d2e9c36912b6118a264a73846f5f0992446f6526254c30d93499adbccb1b0678ed2e2bc42ca74bb24244874c9438487b57aee46216c126a14ec9b7abe6e25f491825de5f3d2921836b4bea6a7cd61f0d))))
(br 155
(br 129
(packet 6 8 9 0xb6d5682ad2843462222aada09f472824c8da0e0eaa68a4424d0f555332f0aad442aa71acdbd560879abb49fd070731)
(br 138
(packet 6 6 9 0xea8b56ac49e89595b441453eb46561f55b6115d488ed60862826566653ecac62c75a3492c2224ad64957045dfe7e29eaf2312657d1b1baaa1f41)
(br 84
(packet 6 6 10 0x23a9d14e2566315591ded5e45d5c7693d67a630f2229e83b66a18b11a0d5429c8645cf64619e1db69b288f22359b7d563a0aadbcb645d76633f0cf10ea7aa8572aedf1b)
(br 75
(packet 7 6 11 0x47497dec14e954886711a8f72a561324759f7330667dac5ae6215c5399dcb7b0cf4d867a3dca33e3b6fa2b4c435a227b2f47456e06d20e597b3eba2a32f0ce554e19796edf0f016cfb1d47a8616f59686262cf5b994678e122e628faecfc131a0846c75a3832b84355e6315e328ae675383fc8732a0a2b4bd2757)
(packet 6 6 11 0x31c63850bb431a9da6e5159978346374953e6b0f26a13f69dbe620e567cbe1e1779f93f85aae546df5539454eaa2aa99638e56982b66b5187cc4578ad05ba9e92a1b290f156af142d3b7c749f5d)))))
(br 151
(br 112
(packet 6 5 10 0x9fa5f0f55056aecce42c2f8ad4caed2e53bfc29355ab8a712e9569884d261f0d0e5456af1b0989c5422841423fceb5d5066242e1b554551ac7)
(br 103
(packet 5 6 8 0x7d0fb0d0d30ad44d551e34e1b8704bb4d3a554d3126918da9c54d0d46eaa11586d561eb7)
(packet 7 7 12 0x5bc2cd1ebb2de23d76670e5b78ed5da5c818ad5d95e1ecb7a44ce1236f050913871d55ebb4b95b5b944869034e84ea9c2754f575798c0c75492e51a085044e25a5d76169c3b4c5bc6ca2945436475795857a245b862aed2e2169715ead2ed128f14e5452e15a6715ea70d3bba5d12ff12e244196ae975dc340fb251033e95f9556b1eaa04998c67aba5cc72b6282c56396e4d4aaa62c79195386e561e99)))
(br 135
(packet 6 7 10 0x18f1d2ae157628c58aaaeab410a9dfca615da7c356f3d05dd5c122bbabcf6a62a697a0cac19c598ed4ad1e97bb8a7854cfca7dbeaaa14358f3517f91862a36b70a9adb1e7e27f1d2374148eaf31)
(packet 7 9 12 0x972ab1b16e206a7a185bb0416f53b0aa6ab2514e09747ddeab3111baa9351ca1ca8710e4cd0d8a33845a5c8ed75152af4156d564622442d1e38441d0553559888e8b12654e5044180fb4143a0f1e43adaa42835356c564ac70adaa95f8d9032aa556df1b98a56ff)))))
(br 136
(br 114
(br 86
(packet 6 6 10 0x9f93f08b468a733cdd2f55236043cdd3b27555da157272df3faecc45d897d76068d8439e4468e291155b7831e7f55aecc54e08934d548d8ffaecc56b352c2143bec9d3fad826a8faacfc63c9e3f25)
(packet 7 8 10 0x186a9b6c6c9a85893b09162edaf8b11527d3b6aa2c458bb66e8f137aba42262a929e8a21216a89a2d5423d576d468a94e839e069fa6c262b52a4ea9d9f49fb0e3ac519e1f495608a1c24add1447eae63cfd1f25))
(br 98
(packet 7 7 13 0x8d8b52638d0b58dd550ebb3245169e5bd0355db446d2795a74a080d2a9a0c6cafc9d0ead2063253a40c5058e31e4e8756c945d84945aa5d5a0bfd3e8b235da1e4f0d09d97864cdc5166ed31febb9089b15f266427d12124b8d3eab4bb81cf40ea8b9f93f3e96a618ab0c39aaa6364bd3f13630ca72d5fe9fd540a755bfe869785aa4c4daac8fa7b9e071d)
(br 118
(packet 7 7 10 0x9723e2a67eeb13f92c0c4964216b3f4852e26f6526f0d93cac9793107192aa67e14597d5415757a1a5ee781a431d12e12525502eb97892a62ab01650f4591c364ebb2aa2ed565053a595259092527ea1cc45388f9f867a765eeb093478a0c953a7d8185ad9447d572513798c364ead)
(packet 7 8 11 0x9b95d53cd47f823606653e8ab1160a79aa26df03486bb55047cd4b7ae821d1f6154831d324ec7e42574a19619fd9606089759e443b1c24d66055c6d066257cfa9d93c941313e8819419398ec2ad4e89711ba1b9d3711b97cec24c4bbfeaa46e6ecf8ead48e847eaabb8d8c911ba1cc55113115b81584539562372b48da6a613aa715a4acf64ead46193291a8cd416a8791842cfac164d164f0d))))
(br 141
(br 86
(br 146
(packet 6 7 9 0x16150443956034aa56f5567d94628499f40513ed058b15abb9c28369a98e7049b8457f0687c6d06cb270479e50e5f431682b0e359272890db5751773507d4783396abb43b14b71839f8c73aaa6ab1f)
(packet 7 8 12 0x13f17554cc42ecb562953290ac98daa9166233c49b84758c1152a143824c8732a85c3875a86924ee10bb329537fa1c132a975dac132a97593770834aa447ea6a193f26327afaed0f4162cd44de6a62822d8ec5252b7921a1875a8d569e2428b0a73d88d22cdea914ebb5ac741671da784de9f49151b5cd64f0d08d4385d2aa9105d4693711611375ac9713ed24a22341bcab4948e368315))
(br 134
(packet 7 8 10 0x3144ee62524a7b04999bc3c578a2a4a9d0829fc6e9909bb066b5195c9c0559714cb9ea74526b37958c564c5450925ab892a1d2f25e4960b276092f12f62b1d272629388d9d887cec87a4f5317a1d32bb)
(br 142
(packet 6 7 8 0xb494f5716b2f24a4c5255aaa462c5418abb50873c0d8618b3f92a3c3e96a1f450ad58a274276a25926f3568a4ac1)
(packet 7 9 11 0x8f024d831595ad41327099e2a5061ec51c24955245492a8582e51922ac5da64d243c5594ebb4393526ac1729271cb37099a0d562a0b543aec5ddbc9a93560b9443c10ebb9dc7e8210f411ca2658b75038b95ce6066f6f9ac146096a176c162c56da8d093cad0f6292712593e360a30c43a8492aa5ca9d))))
(br 146
(br 147
(packet 7 6 12 0x76b94588509b5563e98e86a4c64882aecc986a542860a16a6795a743167a76a1a059a76c33d28b0d95a6407f59a75d641adc3e89d57859a744c9614e90c2c2e5bec7c3e90d57a4dce21c8fd4c47dd647d815daac4391f55b1e82ad)
(br 159
(packet 7 8 11 0x1551760e1b0d562b531414782aaeb9aa3ec20b68fa9c7cb0870d86462065de36a62aa9915b45a7418ac95dab68f1325051e1c323b08a0c0cbba9c7ccf57014ea6a943819d771f5583b5762a6bb55d5532a705a9db5541898aa42ace24ec0e3a11e7d13a55bac53a2d5ab703ed4eaa8e8e122ac17293a282a9394b6832a82673ec555ac7)
(br 151
(packet 7 6 11 0x23ab71335714231d770909b9da822dcc7698a0d6c56addd6504a0a7ae128aa08ad639f41768fafabeaf151322d65698d6e2eeae29c15ac7538556af1f1ca7f4798c2b54e47a2caa8c7608479fc62b1e86933e85b929aec753703)
(packet 7 6 11 0xe50ad09f3d1268f81d3c1bd8a0dec51cb094849e2b45b916eb2be2a08631e76c507f21d4e18e0ae63e3c86bb9f5274381d5ca18a9d560650481a76f655472c2443686eb1538e847cd42b58f43aac0eba394a0c841cb23a183e9c38da0c542871d828e5129afd0eaa13aa90afd0cef55a0c0eaf1f))))
(br 151
(br 86
(br 138
(packet 6 7 10 0x1550fa09ee45167d2aa91aeac45a8c7acb0411ac15799501db6da99766f293ed8457e6e4a4afa36aa1f6c341)
(br 147
(packet 5 5 8 0x13106fbd8afa752998b942658a1f4246fae594cf425c4cabc932453b35070dae6a15ea14c56b0d)
(packet 7 6 12 0x16eeb1d69d31c18f5b4791638445b1d76169b7c34b7935a8ad431576498e107fcd4bec54c82937798dbd515ad741f67b4114134893578a896f553ebb52f0f1ca314919e87d5a9551293893b5d07fa36ba47b94aa99e554faed98833d1e6322c67a44ff9a824d6b2907d629295ac3c14ec79d89394d563b03)))
(br 76
(packet 7 7 10 0x2522bc86ad42124b70b152e63875a3425dd6ed27b15436aabb048eaf457681f5da86a5e12155699d65db14ed0e15dc362b2b0bbb7898d453a0937f9a42ef31ae894c247a7d9e816ab74dca45766e4ecd5da4a42bb413eb14a0cf62a4c470b14ae8b74d876897b9da66b53109988b531692454c59ed5c292c1b6a6a70d561b0f)
(br 96
(packet 7 8 12 0x4541f53a16b1d1555a8979ac3cbb08f8ea5275768a2a7f491233572a8428b2b2a22760612e8112981a76db1d5a91d0cb35455dad104da366a21eb510f5aa362a102b310938a8415784ca61e9d9e84a4e1aea2c4d8a194b441f50240d3ab58eb1424eae55d920f7875d8abcacc90e1abaee2a11a26aeda9da47082d71a434265357878e119ec916916b57a4c3e4f0d)
(packet 6 6 9 0x8ab4c19e97768c58abac868c5274b51375b94886ad45ac559f0f244285da4e850dd56a2074507b75ad5156789726ebaad5c31d))))
(br 161
(br 86
(br 147
(packet 6 6 9 0x39c087559413ad3b6598bb472862d05563b6533d0b2b96a610f5d9197fa0c547584a6e25b9b8bb0bb3ad46470d)
(br 159
(packet 7 6 10 0x15d53cd43b63a9aa3cc78f84388e9f58f4f90d542baab758b7c8415c878ad758f231619a8e545422ca71d328bf860662a772cd48f8c7c7c9f1d165a4c56ba1493ec5498a6b0316a45898cd6062436154baddb37)
(packet 7 6 10 0xe513aeb13d396aabb10e1cb510a744dbdd6abcdca089b9554484c90e89abd758e14f3550425c8ea2f0e121b6bb5cb3775c5426f31475d653d22438a0d5c2a29373c75154847693da79215ac7caa15173c75310afd5eaa243552bb419ac7ca093113bc3c54e5ae84d4e58fdb53176cdd1303)))
(br 96
(br 147
(packet 5 5 9 0x42410f239e821d1b5d11a2368b3d828a17692904aacd0f2386aec5095d5a9dae5)
(packet 7 6 11 0x1210878ad5c3fd164348e91d55b16dec7123a2957ae8c521a9ec263e10ba2d766eeb0d176855b9e3a2dc43b9e7a3241cab59b8a9d5e7a76c7c558ab27a937385aa86ab1d2a89bc8455e7a5aa6f1facc0c2ee55ea7059e9550edaa9cb619a85ad5454c9adb6aac59094f031d43559a8a4b162b5d08750bb53d9188b0faed0fab505bd75162756ac51235593a156eb9bb463b3f))
(packet 5 7 8 0x284455162521f63ec581a0c54d160bfe1f13372aa9bcfdd62eee720a94c7e071d)))
(br 134
(packet 6 7 8 0x23e15ac79bc5509050ca6aa1c3290b3519d88a8ed47ca45ac76922a3530d182c7468ca67b0f049df66e2575f9e82eee32357e8b27)
(br 98
(packet 7 9 10 0x675adb4a2863ab6ab291559493b05179a08830ceab2d423516ad43840d6e99033c3d2b4bad4127492e831d175d137a4d051aad3ec549b84ea0c8f22dd62d5c224c2d6069d10f9f8939b859aa93f0ad2b9d529a4a5cfb1d11f84845a74ad348bb09955c9d3770887c1446c8529068d7c5f1f05d87c250e18c1fd169d03d4a887c9d3a0aed310d2eb30874ea520cf1f47ab4fb3d)
(packet 7 7 11 0x16b1512772847abe0b3d0fa4748e97745769ca2828d25616ab794bb4e50ed2d56f1daa87d0f60635bc253a46c14e59ea8412b3d12221ccaa18293d3b45aade2a0a182a349d0b79489d13aa12cedab58eb4494876cf49e93d21f5570ca5ca0b5a8d563a05593ccf1f23c27b59aec9e2aad))))))))))
(br 118
(br 126
(br 71
(br 155
(br 112
(packet 6 8 7 0x10b5992c98b7c97c3c33cc611db795dbe10a4bede578796c21d422144bcc68d5688e89798d2ead678972622167ead28616d3)
(packet 7 7 11 0x2b4162ad4295eb3097a88b31869212f1d28a4fe8355509350a941a5c69b3c4d692b356857d7424d0a1d55eb310ecf0dd3c525ca2544752ea15784aac42c61e45aa4fa5d09a8a2cd532c1586924fc27e934cedb0f0879a9618aab457c76824fc516c21d4e5aaab4568ad54cf62250425e75a49f4679334dc74509164bb966289))
(br 139
(packet 6 6 8 0x4ae6a142bb9ea344cd770b14f5d857a5d424ace5109b0a567a3942c42c5cac1abaee4b2d28622666a782855ee50b16ac767f19)
(br 171
(packet 7 7 11 0x495530579fc74a4a4aa9d0415abb5992b2ab1d1c3419887f2575f2de9995d2e2b498aed0edf12bad8aa99d761099ec3c8892a98d572a1767724a292b34c5ca959745566649a26be151a9c9434e57312b57a2eca4c3dc32f)
(packet 7 7 11 0x1fc2b59f3f050a26922aa2b44dd5582a0a2430d3aa1a288c96f33eab3f0f681aeea72f097a627d259361c21ed9f3fb083861667cfc2d9770fa98275bf3f1356a9839f8c1135a7e76670f43ddc22a7d5990e056b3ca7ccd3b879795b23250b54207253fd4e1eb7))))
(br 85
(packet 6 7 11 0x676881dd625d4a8e544abc92b845d88b030a3577274383051223576e11acc45b891aec0ff315896e4e9b9374d899cdca905b3fc9cbb5788b12311653468516ab94b58d53068291c3d0ea110eb3)
(br 106
(packet 7 7 10 0x13225aa0ac52b3d087a4c9b3e95f27b174ac64093afac42aadf91a7436a64fa2c495b7c3fc9c3a90ebb4a829eaa9905b945be9d44cc4a287d87a3a305352e240e2f1da485250a57cfc5061e45d23729f4a0c76320eadf091c9dca7f13772a2e62a1)
(br 78
(br 152
(packet 7 7 10 0x2ab4915a72d149a89b21edf374cc25586087264ca7d44cfc137559785070755135c1b966f031559a92ba296915b7b09910687aaa267e12395d151d0ad475122df7191d56ae0adaf9f66edf155506061cb2f4483aa0e4637c60c4d70645a0891a5e16ad11ae5438a097472c8d8727)
(br 80
(packet 6 7 11 0x919d53621d5a72d143a858d846fd4e4a7d0aadc4ea4962f1d015b179ad149a87d8bc76e239443ab44ace5a2c94b887d8bc74a349105a2824ebf2556a1e8ed0443d45288df1630f396ab09)
(packet 7 7 10 0x49ea7252b440da21419aa1d5a05068b1143ab6aa5912e0d15ea5cb7878b76f87f2dc23b0f68a5d862243bc4425e1ed157acc598752aa1d58349504a092725ee52a6ab11568a88b187cb41623a99e8b1d688b150496aaaa0d84a08a8cfccf819be20b4193d4e4a7d)))
(packet 7 8 13 0x3092eb307922c53b9513311835b8b31f4469cb3144b0422b494c897a644bace1e8eb4424d5e1c349045a5e2260891c44c1438c170d54b208710f3f4bb844cabd6612eb71418ad24e53e893182870e53ec8c17f9f8446df3fb0d54e513f3acd52ee198ab45693f7090f82a3a25a970fac11ca12f4bb866a12f6f8eda442d41828af3863b3fa4843cd422d23438d370d5413f3ad552f1d08b46b9662a1)))))
(br 129
(br 135
(br 151
(packet 7 7 10 0x2dc5cb3c27b57a9973510b4a64b48eb478cf50d46a66ac949b9559dc54678472db5355d830d0b5aaa1a127499f4c35091516ba0d5475d445aeaa2d755a0955a8e34b224ea11418ab0c2d33daba9214268da6b211f25a89f50a15586b04b7bac4de1a16ac1aac553729)
(br 146
(packet 6 7 10 0x4cc9ab7c559290ab67d46662e71d19e5b683539fadc5069e2f3210ab5bd06a72723aa9850d467e94855b0429eb94e94f5e9577d4a43045ede6f6c8d4e8357)
(packet 7 6 10 0x10d16f5514f21b33bb84f63f535b82a7554366b770639da66b7b5a6edf155436521371f7584eeea45ade2a15b156a812755a0c1410e54d3705a0c7c354b6c56772124226c679d96f1d126434a0a1c5b9f50a8f886a935302bd4e1a8f4dca58357)))
(br 142
(br 115
(packet 6 8 11 0x1332a22864f60ae424e6216f75d0e5216baa9f498a6e772f0ebc593d999290ab759833d04c512b7319314dceeda49499bacc1a88b786349b04998a74dbae87571424d49aa35734f)
(packet 7 6 11 0xd513b4d925182d5434fb2f4fc4d65e9f83aea2df4454e284b593f5399f2f5b84c6bb1f019d9f43538cf1255caad6f3f0935ca1b2fbb929113312f22e6a298860ad6532f05ba6d825b6224a6624944b8eb869d6a2dfabd549d8b913ba1a26ae26e9e50c94b7c18325bb92969d5cb58c1948b955ade3f41))
(br 114
(br 71
(packet 6 7 10 0xb60b67d67cbc9489f92e75d54284a92f6aa7197d5d1725e22b2f3f84bd12c14c6661fc88863c5e63abccc0ff5f31cbdd6e710d7590526311252eb9993125297bae3f37)
(packet 7 8 12 0xbbc9c45d830512775a62e714e13d360ef335bd17370eb92844ced2910e24e8775c455a24a4962289253156ad5c86849cfdaa24d832f0eb928446ab313ac4b8eb2257212eeb12faacc64e63094ae4b2274fa252a9c9c3ad6243cde627134d5a1629b6a827c9c3ea5c15c6a98e6e9b608fca1889173156a8b12ad822749284ec9e22ab22a25556b91aa7d24a23f259a8e794849c5a4a4b35524b3188a1d5a67))
(br 93
(packet 7 7 10 0x88ab6ee870fa26a8d82c5caf8d38884cbac505d6aac444bb4c172933b8872accec1ab9770bba9e22235830503aecaab0ab33a1eef41a1c9c0972b916d21ab3b09747d7f1a2e422379ab94e29d733b15749ca68223c479aa54c23d8325a78a12642355ac1869f4af8ce1fe4e53ae6ab2f)
(br 86
(br 170
(br 62
(packet 6 7 10 0x25f3111fa18bd97d045e9521454ed24a0aa6a7251521779bb4e6225c8b15425d3a47aa4939796508354ae4d52a219e3d54a764f114a497a5211b7f609374bc33e5f45544514f21277f4ec9e230d)
(packet 7 7 10 0x4dd16ab43498898a2e5e23f2523682494449272cd1531889544bd2e2870d23d066924a544436a3259a94516e28b1f93c96820cf508e260ad65227f254dc4e89fd14b2bbc9e220e7abca43493f9a8b5d064f2509bdde4f1198a1c24a8306344a2a2d09d449355acc4a22744c62a593884993153cfc2ad4eeb262143bba9e4e0ce6397b3e220ee93049cbc2264ae79a98c2c9c48891198a3582b9))
(packet 7 7 12 0x1370ab22e94a2e6609ec14989373ae419e6622ecf4192e06aadcc7334588b11a9725245b9d267d22239e1a544486bf43131a2c448ad04aa4c42228f223452a91126ac198cdc8ab542232775915434aa30662e743890d944c6429484599498b9e23450df9da831527a1268b8ab54fa354a29aa3053173c443acc19bc357371))
(packet 7 7 8 0x449c443652c104de1b2960b5422ab9a093713760c365216f3f135a9cdd6b98b7c9b853adca2c364e4fc9faa6b5c9e63110cfa7a3e2a637ecaa715237d4e26454d72895bdde7e21c39d3ac10874cade4f25))))))
(br 133
(br 142
(packet 6 6 11 0x515d71f22243667374fc555772674f1822a445a767e8faddbe28aeb0df99d3dce26333131999d74314599c466f71262868c115596c466ee10df968a2dac5666e8cd0e6717)
(br 149
(packet 6 7 9 0x14f4dc56e5ea7b7c24e2e4de9f33115bb8bd266df5b85dd2f119bcfc0d59fcb6628695356c2de7f77aa9651a75b9292d5544947e434f649b0444682aacc6d727)
(br 93
(packet 7 7 12 0x48c5555a2aaa95ccfc8690dbb93f2670d70cbc868a0dfe6250404aae4f77b43cfc3dd4eaa2d2aa8a0c15bf539285be66c5d545261ae197c9c6a882b86c25a56d06d6f9199791947d86f627f19a793318221ac199c168717)
(br 86
(br 170
(packet 6 6 8 0x16b5b2d72f4dc4bd6e2de233f04bcff0e9bccc47822d72bd979ce283439bc545ae1a56c54ccf650e121b51758d398dae4a21c21e7e8306527506d312624c993dabc5b8699d53a25f2386a5e2327)
(packet 7 8 10 0xaecdc21adfa7c8422b199788cd043aecb519ba9f33115486c245415da1a2e2b37989612c341153b6ac335069449c35d8ccfc15db5d049bd46624dc576474f86c9c93a4246521021e628b9bc56c22a731098d85072322b41133a788a91747d84b99fc65be4dcaeccc3d96126f6557667190d56fa2f21a184fe664fe4f31484988eb4cdce098dae1b279bd162371))
(packet 6 7 9 0x8acdc2874588bac9189894375d1492cb63edf16e12f113566e0fa262b50494eae50f77172b76fcfc75a6216e971be9d1d628a7517a9d6fae4b5aa70d888a2d6c5b89d6fd4e4b27)))))
(br 130
(br 111
(packet 7 7 11 0x479fc2054e8b086a356ec111f93aa4938a9c9e4a9d14229d27053cfc508fb27a9c9519408578a943d5c3051b17478236af33050e46a1a88a160c9e1abb10e3068218245082751f6524a48f9e85064f5392826eeb508a160ca4b584eddd279aa7a9bd461b0f)
(br 136
(packet 7 8 12 0x8fcfc9fbac2645c9c4fe29d2e1725947cd35490d21ac14ec9c2beeb9680f6386cb61bba6ecf9f93729f0d9994128379153a0a6f554364f2b07da88a99ecab9383ea049ba3c47d567e0f660c9c93893e248fa35824ed161ae504b5727b43847ae4a292e47855ae5828d8b84cd0ca9829cf6b92ae87791413e8aad1541ab93313fbbae4f61725451a151b7e5ecb2304a9ed7377a1a1e4ebb)
(br 146
(packet 6 6 8 0x1514c89927583272662835393a7f2b0a48b3b0a1e7e21b5113242942c193aeca494f868bb9dc9ea7ea0a1eae4d44d61b515064e434166853dca4a4d056f0f)
(packet 7 7 11 0x49c758a8bae4e2242361a5caac9b28aa172815f8346c5c3448a08346aad0f275d9092830f39439e5242682574e59ea842ad0e1574108aa187a56d10aaccdd6384506aa9ec9e1e08ad86a72972855a34a15dae40ef45938e124f4572a1e21f6b24f5394c36aec1))))
(br 135
(packet 7 8 10 0x1411265561ac10d512f3548e9e1aab79d890a4e4648c97259a0d3c4bceed6df0b99d93b0a142ca67a1412ccf49e9722773d86ad44b64694927a0891c35274a56b5560891c9c91c35ab570adae6323044d582b9a49272dc576d217395a6d27adca67a05bacc5e56ac1abcf41c25942891ac4e14c8b560d261b2f)
(br 93
(packet 7 9 12 0x49c1668f13f91d0e2ed5069a871749e6225b170b5256ab275cc4432f6f1aa2327d1550b28791a6a8d5ccfd4e11aa1172508a191b04588996aace2e12ab90c150d0e4edf077499321413f8dd4226422da6c1143c3a7eb38b84ad4249e63292325092a8f0599f5a70d4b848d7221542510116715c945aa145be8d2527b2654f2f)
(br 114
(packet 6 8 9 0x8fa2a2d3b11599a8a9f899c35192928c84c56aa769e4c920b9464c22c62aaf09b58b4e760a769d5c8a93145666e7053b4eae99c5d16d5)
(packet 7 8 12 0x1a68ac7c458b74bcfc04bdf67f312d49588c9c5387d1aa86add8227e9711198a9d3a39c4686345a9c95029ebe63468469250e9d5cb7c5556e14e4b906d38b945157ad96eeb0a7abb0ed30a299da629e2a14f871575bbac5068b3f4b9665e0b711222d59381674f55c83d59fc1ecb326eae93d6c2e6be10a232a0af4a1219ec1519190eaeaf98cb227f8749c4fe235f41a9dbf2b))))))))
(br 117
(br 130
(br 111
(br 135
(packet 4 6 7 0x5dc93aec9497755ea6adcf424b5393d0537)
(br 142
(packet 6 6 9 0x119a2adc4cc5dd4e4a12553d4c624b329628a7037dac2dc3f77a8ccd4586d5c2bc9710d28265b5a6e6618b412741170d42a054f37)
(packet 7 7 11 0x71086992224442465988a748a70aa44393246886d953aa709999a161d46290687264142a79ba1a8d328a926687478b30ea1d5ce4cdf44690e23446994678889ac3532454ea444fd27286b626c5dc546e37f9eaa493aae7b9992785b242332321d4e47840abc948c515f8d40a9c8f07e2a4765148687ab8c1042cfcc1ae92596a04bb89e9eeae2ab3510f43a9c364ebb)))
(br 136
(packet 7 6 10 0x24a9d24aa712b5b85b539ec2bb2541a364b5ca998b7958b7c6c50e1329043ccc949f5524b61ae52668dcaebee7095a9cfa13a1ed6ea7aa810e47a183dcfcb93ed76324ac2f54eb917aab0fa16533d86561f5929d92829ebe2df552eea7351ca26454d4f6faad145384cb049d4187b2d460a35763049d72d0e1b27)
(br 146
(packet 6 8 8 0x40c4a6668dc752b0546a7774388dc756f3f1760e1a8d4e7e11b8ea833f5b92915327f2343aeeaf0f12b12b60d752dac935266a1c351b31a87d4ea22af610bba8d4e8327)
(br 141
(packet 7 7 12 0x7b0f6b72af0f060c8729538b91cb494ae6654c2148699b9472a5614253b943fcac867bafb9c9985ad0aa7159c7ad62b38f141566e2a4dad0b332988e86742a9cac941ab941af8a4e5ed73345967370fe21d6a54c59cae822d6ab0f72b13d50b954f27)
(packet 7 7 10 0x4cc2075794b9c4ce528acdc1fd563dc9c4b6b6999039f93f13f508e2aae2450516119bfd767e859bc7420e1215f33728b710eb59f95105bad61647472a3a9b99d74419458592999dbe6e13dacabaa121a5750daaa6450ad64e2ba93895b9d2721d6c21e4ebb1519ea822a37d4a5ce9f886ca551070a46ab419bcceaec1)))))
(br 132
(br 151
(packet 6 6 9 0x9767897879295dad4879922349493a994b894c3d6ec512e4556e157a8a5cb72c81deb75724a27492dacfeb78783b92e1bc774cacd92bd0a170859a14318d3949c28f33935444a1ca4bd7392ee5)
(br 135
(packet 4 7 8 0xb70aecfd41bea1b5713dabca535)
(packet 7 8 12 0x64c54e51cb110e5889295096f430c981a1a43408daeb154e8318ac991841883a2a9e560b794c342c61a8309b5eb248d894d0caecc622e573d5c2df439189d8895f111afd0ca08a1c96237753850e530d2d45eb248d850e532588a46e57390d5048682658adf4950729444316e2c91259492588b96af1f0e5918a2a831f0e58fc44192a14e95777438e11558d88db15bf3517a1edcb11538928b588cad6f3f)))
(br 136
(packet 7 7 13 0x1410e53f8a2891a1c666603f41a9c3951e39418f3ed0dca8f3191733abb9c2328353823e3a635b91d0bbc96aa98af5bf3f067ab4bb9282d418d12bd4ed563a2ae57d16e717b5572cbc4beaa2eca0af4ad92815725beb9c3e843ab557190abab53a55d55ca1fca98e52bf51a2965041c94d37739c2357753a1d561b27)
(packet 7 10 11 0x23d1b4324b29014271a8a06ae25255d5d831d252253370afd06677515553a2dbe053dd57b292be5063b1f02dd16bd949cb37a1810d364bd0c5ed0423d5a4d847ab4cf7515ae50728e5a9b9cfe16f2923e668b97c54a989bac531a19372669bd45be24f3326e2eeae09b72d5d62c123e87c94738328ea9d4895387b7e5237c468ad305be29dcf5743e3b0d))))
(br 126
(br 112
(br 134
(br 86
(br 75
(packet 7 7 11 0x1172de5d45ae6755c4846b94d3b2cbc889550d23da352a25f5924f6572cf47285451ae5ae9be99cc499893d64446cb4f37d33219112c8889a4accbc6f94929249978d3553a88d10f2b847dccb27d2c49ec5dcb2d16f87897d646fdbe5a4dd170ae10cd2dfa8843b066735)
(packet 7 6 10 0x11ed308bacda62cdbe91135218a769823e5e9a88323e6ed367a148b90b3090b4285454f236fa2c37ea20a8d4e6b0f1bf5743897c8d4e12f72d5472c8ca9a2224c8767cb64e55cab951163572358267cb4a19439ec8e2ebb))
(br 80
(packet 6 6 9 0x10922f2d0e59e84de1e85a4cbc2130f42cd493848b7c974aacc5a66a10f1703aaee8653d539ab7c9acdea3230a8cad2a24b234bdcb31)
(packet 7 8 10 0x2cc45897b96928aa3455826cfab344899212999951a032d54ff2734d2ac126626b1548d5618723212246dfa8cac8ab254e155479e41be83aa992892126f86fd552a9159af498887a6f318a85dc950a10fcac54e51550c391a2ee54d52f512c95124f6116424e839e89bb950f98a352ab1)))
(br 86
(br 71
(packet 7 6 12 0x49455e4a2645888549cdcb70f2168b26e42c4d66f5d30867cdd0b42b4c428d30ea394752ccb52fa7867cd44d5a6754c90b4587296c9ad862e9712f43c59e1d2e54c4c5fe87ab82ce5b618baec10a9311697bbaae25a24c96c2e7f7755c4fe5a42c5ec22622145466a952d95e6edf)
(br 85
(packet 5 5 7 0x2ec3384388d7621d173110a0e3275d88745a84b3)
(br 127
(packet 6 5 10 0x2368715599899a5d43490a92ec55576c1133aa9339aa5e932d27a25a4b67b33a1821d772daac44116aa4dc698235ca7d45d5eba538aad5cabd6d0ba0845d7c5492e5745091757aad066731)
(packet 7 7 13 0x33ca7dbd33042a4e7edf08d4888342b4c9396542ea62cb579f89eacb3f1319ac3c29edee512da781a67e434c93f539bf55bd8306df0f05666a9996c9c24dbe33cfcb65bcb7d3c556935745d3f6993f11d9fd56669709126449d322832f2b9ed662644944c532bb93cd50e4c45064ebb49898cbcb704c5772fab995171b))))
(br 80
(br 152
(packet 6 7 10 0x7f0a0aee921ed526523693854a343f98e75aa89725e75053a8cd4a0db61e950879291d093c94da494eab121c25ebb45a34e22372f49cff29cf6e5)
(br 164
(packet 6 6 12 0x5ba4f1b07f54821e367b72892c9c0fac98eb950a1d421cfe8d08b1767731d9285ada2418e713e90510f1a645d565e9fc74e526693887cbc9799527b4cd50a24e871d52a9708ea5f1b3e8a925d2ab3)
(packet 7 7 11 0x2360feb39aa54bb0979a88dcd50584b949e92731e6a414235cb2d10fb8c7431c3da5d2a2acff14e6fcdc3a84c95512162e526b1d0b35a8854a2407b82cfd52651529a899cbd2e2a44bea3359183dcd454a44234fe3d9667e8511e4295b0f64b8ca598792707926cd52295a0d5446e6a4fd2a127bccd52f728c70bb47b9472a6a2ee116df9ab1e463246fd4ca9b967e85a89272460f6a964a168325)))
(br 74
(br 170
(packet 7 7 10 0x20c971322833f6facca711512e45cc562ff0bd4b8976f8c10d29707f25e628d5886707d4bc3c4ba2d528f2a2097ad81a9c4339651a25c3e89338d74df1ecc56210f3f54b1c4c4b60792dcc58e22516ab)
(packet 7 6 9 0x46c49d67350df1568daccbf3d141638c11d51e45cab0ff1b59c946f95ba0863cbda73100f74954c167a1e64a1624fd5369137ae9a68d98b9407b47c1552282c722a306f28f9288b12f7292f9f897b96dea90df1a951468c7063c56b637a0ac6630f))
(br 146
(packet 6 6 9 0x8f18e1e57a42867a1426b0facaf51eb12642ad82063a6e86a9428c71525591b2aac71acc455acc6385baac5baa5166fa3d7a8901e58f5d5885258eb0cfca093f82c6d520476925d47aa5ca7d)
(packet 7 8 11 0x60aac1ec56cf6a9829f425d9264d528d08b3a855532c14688eaaca0cd42a66653b941e68225cc75381954e796f88f045559e517555e8590bea9041cdc1170b9fd05335499421eff063c2ee25958843d8e9bcfc8b46d531504bbfc1ee365bd337f99c8f54b94fb31))))))
(br 114
(br 168
(br 129
(packet 7 5 9 0xff2b3372329bc5c92a3a4951d3691d98d5c538cf0a79899e714ecbc2c5fe25ea71ff1767855a1a8b1f58226f352331d988fc325054dd4e18a5d14e8924a1f54ecf2ab314e882a544db1556670cf97931262ff2225ecbeae22298cce6e061d7e67190b199cde2e8f)
(br 93
(packet 6 6 10 0x9294f4252e67a3c2858e478a1182182b1586ae8f12358c355e1564351b5743c5c97a2e23aa12c69e06760a63570c1ab92d1835f47c5c0f689ada9e66ff)
(br 75
(packet 7 7 12 0x8b8f72325a55e6f112ae1c458a4d861a71710d58b0ca72bbfc6185b109b7cbe7e2c43b8d29fa148e853abcc331923829c6ae0c67125627b1716337ab86397b4c61c3c7e48c315876f33a742d8599d47b3e917069135be97706571a67f6186945a3c4350e21e1212c45eae3fd0f1fa5e4310e9345807149b24aea13e8710a1499f54ec7)
(packet 7 6 10 0x33e669fc5c50847a242be6645a457a46cdc48d5e60b1c3fc8bcd6664d52312f48f0357117378783e9234bede9d13d8bc3467bfc588ad2866a4662337698c94748ea2e2e87d44cfc10f17c1957136d33fc8d8e85))))
(br 136
(br 153
(packet 6 6 10 0xcf13f96d0c33e9ea189b13613f6adbec343a2c643065a3044dc668ac5067d3d762e35f4de8b0d24e116ffa1a7e2db5f2de10f7bafd84b6d666f31)
(br 183
(packet 7 8 10 0x7d1872d155978af5864f45089ac94f8ccfc10e7f93a5e24f7114f5fa195d4267f312aa30ca762a1a13f8c82ea5d8aa743497c24677d0bb4384d5134307197897a6393a1d744d6874f5384bbfd865f0b0c9cb0cde8a25c5dabe5a75)
(packet 7 7 9 0x5162e97d5c4bd4e25b198bcfc588875d861d554521248d2d3fcc5aa2624928a98898926aa434ec9caa90349d220cf8dc9c2ce9f37548912c413b6947d161a2343c8ab10dae97d1aa70a7c8d1a8b56893d54458a93a88761cb43d8fa22444c64ba1ec84a24d23ad158b65)))
(br 152
(packet 7 7 14 0x12ec328b230de4f562678895e83567ac3496475916f9f8bb6385382851a65274d543d564e9b8c7187274dd0f918ba494aab5475234356121ab094394418eab45a4a6944cd4ae844d26ae29cc79f923112a7b793721e1175d9ba26671d)
(br 140
(packet 7 7 11 0x3041ab5ba4949b28c167b24b2af4494afd149edc5920faa127a57e8ac16ac5c9eaca145b2a858e5143a93d8bb05aa5ec8c648891338ba6e8f4888b08f57c5d8222e5142bd1e63cff0e8d09fa9d33428439555ed550c1426f4525b7147856e2eaf08b44aad8222f4f097ade84146ba2df37a2e0496dc5431d)
(packet 7 7 12 0x5645be464362e21ab197d14588a10a1b2ac65e244a182cf492845e878150cd42560a9a92d137479673504fe373d44c144751286e0433c1bcbb2d82a3a9aa4f714889709164acb2f064a26b6425673500a74f3ee0cea0a79ba25571d21e4ac95c3d33ad82e27da7c767f055092d2b25f450c959267cbc9692799a4b3502e2a13a9f69e92c758349)))))
(br 134
(br 136
(packet 6 7 9 0x8653b245466b2b0993e92f488a7a6f839583ecb576b30326bf932aa62d467a18e9908d4ea4455d1614e8b15719d855ec9064d3d4e4a8a8a1532bba2c8c96896d4e5731)
(packet 7 9 10 0x68cd45e887af4999aa2eb3091a1848af499284661432d14f50a1f35b7c8c4ac46a46464ac3aa8445d221269745d32b314e2755e1863b11743f028d5095f53d3748c8e6b5121e16fa2c8ee243ca1c8d5342daa16fafaa6a8c8c87cde6b31))
(br 99
(packet 7 7 12 0x18c8d256991314caa446898c3d324ac9acc52f3aa848298a92846c8c3260aa1091a2f3fb8ac63220a4165a710466e2ad6485dc154212b192e28e8d455d165158c8c89a88918aab553359476627d09f85dd158b110594a90f2ed8b41141ad92d5da1f31549230b222533554943e825e5a92d0ea29a9c491885d545d93f859468248d0b5ecc55a0868d1319aa470f12e91b254287)
(br 106
(br 152
(packet 7 8 9 0x4dc2de167d4cc24e5f0f15553aec4ac5dacd2a2327d5888b50871282289b53a5d1325088b2dc834e95515daaa575f3e8a72561645d927ad946ab5f16ebd48c8c878509235d2f4a28e9274fc88850945222750f5f0a21d5429909d43af6aa89)
(packet 7 7 12 0x9124735043c3c91a454248d2a12d8bac44ea26233d0475122253ab7095a54f6a7155a2a7a126714e8b74dace22454aac9d2d045cb295126995992350b0c256b7288c950a6c9988505e99d567e2262a264bd91a4682c5116117b89c55e27f11628af5e88727e1f5671112b88af52a454458ea117234aabc2eebeb88afcfd71aa92322295a29f56224c166af95a554319))
(br 78
(br 68
(packet 6 7 11 0x4ac8c20d7a64c94a2848d560b0908b97cc412582d4e1e4c5259585150f052349906f4895ebdaa90b4109b0a924a1d062345ed445eade5664c44369055b91a0b762a457b1d)
(br 89
(packet 6 8 8 0x82893c16a620ac32574f4a8abcac4c57a49e0b533f8419fc444eb4f1a220c7dc19554aeb745c990c4b820e475526a5edbcae15c9326a26a9158ab4577b)
(br 75
(packet 7 8 9 0x872d353050a4cfa771a25083aa84c52c8d24b10e04ad565b111a23157b1d9f95c878a2c254210550a220a1b6d1682c3628ab93587a3ac3989743f8670a94c82bd5d0e43418262ada8d5c538a70c956d54b2af318672624b53142cea7d21d1723)
(packet 7 8 12 0x4307d2c9522ef6f31a1c216572784c55a8721a0c2e27d5b87f42c3e89f88eeeabd4d0e8b0b78292d2e8928795098a370a1b2892a4c1b96e2ba449b24a8718d568227eb7cb535125316a61426290c6e2a7810a1b2cfc9bd5eab419183bcd4246aabd15787a3a5d10e10f6f31821af5064b55745c8e626d))))
(br 71
(packet 7 8 11 0x2d20bd2de0e7e570324f6a10939aab67e10b3d96cbba9818e668902bd3e5a22663534bddc25d8a2b75598a5627f2525d338282b576b32a6978ed5c2845d8bb49accba22c850a92167f334ad120c93ea26c3170a8c5c4b87559a442f4b6afc18549bc26d0a2826d5792e639982cea27d0ad0bd6495b3f2babd2737)
(packet 6 8 10 0x8ec1420b15c3905062d76ab1518a314a149cce7e910b356853d551629d0550abc5541f51a895488e9f5a2132a909968899549f4283559fa458b1109fcd5414c97b31))))))))
(br 127
(br 112
(br 141
(packet 5 6 7 0x1051415dcc42a50f1509ec4662828bb08b54a1e2a7b105609570c596d062ac7)
(br 136
(packet 7 8 11 0x27a9db4c53d5a2aebb9ed544bcdc6092e2a2e50994bd55a60aaad70ea7a5cc745c2d2ad4b93b98d5d772d12d096a2e86adb093512d2b58225aad4bdb58a112ad0875d896ab52ecf12d559355755ac18684bb144a92b5ab3e7a19225c4bb165a054dde5a8b72d0c116c9ba95796cf66333)
(packet 7 9 12 0x27a2c8c88b969172ba2535586b1c9a90d85a5e66117498b7ab4b7cc52f2d0c596c14699762534f878395176f16f56a5c4ee9e2c62ebb9687b1498bddc126c772ac6670d2aa1cb3b162bbae929038d55633b9985dd7490862aeeba8da0c56aec12de2ec25d6ac19685dab409756a2e92c11330f08b568ad0ad5dd2583338682670d4aac49aad443d6a43d55ae8556bac5a0a662b2f)))
(br 114
(br 136
(br 152
(packet 7 7 10 0x972875704bad6776f25e8ba6e54caacecb7d0eba27769277554deaf0317a26b5315f4b6df43bc9552ae54ecb45b5c6cafa5a31cb58a718ae7b7da469cdc34eba116e717b116e733a1d5245d775fa290d056dc516a91135d2ba2cb579bc0e8733)
(packet 7 7 10 0x28b5f8fccc4de86971453d962cf04bd0c60a2e9e4d494c0d1b5389a9a6691820b4fa8d5ad54516ae2668745d761a75f2528e838ad4c396da52e21c43a4c514234faadb6ccd171364bad582c50875691e2867b0c543ab65a16a2745dd1666d36785dd3c5bf2612f17638c55dcb494c0c1372dae8aeae261a288b117030f6bba8ccd830d))
(br 96
(packet 7 6 11 0x9346a8464a6c8691d41426e63154485461a2ed428d26e9e8b13626daa979315463a1770d13ba4a62d5046c35431d2a846896cd62b4921b2930869023a4d5e7118e9b45ccc9a85761b334168621a82d7c14ea24758b2dabc5c21b29308a1c74458c5498874dca6061292435b21d5cabc0d2eb5)
(packet 7 7 11 0x4a44d57a2c65299c549489bcc44d52938cce2b431498293317b99d5414e85618aa88b73dbcb8d5e67498aa4247447666e72ca2a421e2a45563651555eca666ad98c6c0d386cf40b9999c6c225b3315b4315a8d14e4dd729b4893b2773358d262a4d44eda6a1c344b536116ad2d42b5a66186d749a89569aec1d44dd3733589371c469ccd5a13757e668b2ecc753c5662d5)))
(br 138
(packet 7 8 10 0x4145595ac5133b78ad23a9b08363b16aed526a1525b26c13729b6a2e06056c65228b26d8e5051957cbc1655566749b7828aad54dc55515a098aa6e33345ceebe5142bd522a517490c5498a94590eae504890a745b241534145ab6a71b)
(packet 7 8 10 0x16f57c4496853916ad8189686adc517331534589a98ec5475531b27a55e3a25f6b50cbf0388cc42e32d5692d25ac713195cceba0c590b1c4c88d45c6d0a266ad17212645ccd5a22d571d81881a2c2235d99cac11ad1a1894c0d8a8cc760ac1))))
(br 115
(br 129
(br 138
(br 151
(packet 6 6 10 0x5f94a9cad11e15a9a996622f58a12ab1126ad29e1a8b0e53f82b45f331fd1e0a9b7ccc2dd527f29d160e594b15267d1265391d5b9be47886b2532c308615794cee3a262c514ebd09953c35929b)
(packet 7 7 10 0xad1a255683290c96182b49e931fd233502c6131b72cec1f55a39494d56c22ab3b92cccbc8ad0ad48b05be2935f10da4cd4afd0637370936084f4e27f09929d1614e56b1526438d94902b5cb5521ca42456f412831d9990d14f554c43f86a9fd0629d167d0ce9b1824ceaa19272a6e4a1836d98e4e7757))
(br 96
(packet 7 7 10 0x87ab8a8d3d575582c5be4ee12d5396de570ad3091d394fa2b433b950e0ce8f0b687558271122b4fa3345ccc285ca64847c455a394287058b9355ac742d622ad5c8c915a324ad9289d8ec44222ad27b94fa0c588b5422e4fa1a36e51555594305105a89334bc10d421c55743448a8cd533a7c752293)
(packet 7 8 11 0x5dca2893cced6156e5a1c44948526fb6b5ce5e264aeab66f0d17a24aab2848dab5ca4744ab7cb70abad63b2526404cd965f1ba9894c9cc5ab8874dea2ad869b411d4f636c5135476d6ad8883fcbc9a855c76ae3265f691165755a88cde1a1578ec9497854c466e27047d0d7a4cd6f88ab5ca89)))
(br 138
(packet 7 8 10 0x39455a4493abc3964e22c2263ac5abb545d58a608bd1326088f44b152209b628c5b8d5e3adf17a2dc46a9ef614147af5121293ad5d370f60af49a676d3ad7e5646446582ab1162250aa9729551a218f4962d5e3b1b)
(packet 7 8 12 0x1250e59e82766a2e5519e9fc8727048d5c6745ccc1ee2224c49b95aa09d41a4c275071f0a92d888a74fa09d3b8ce3dc7c4ea4d232709368c75beb32364f6664245c847848c2c7063a3d5e4f5cb33ae824c8c9758f3313a0bb81ab845d7f271b42899850a336d2334f4691b4cd3a91057ccd231d6f8991324311218a6daea44142c7ae83fa857207b99d753d57cac2855e2bc53ca6a18b8579433d5ab964ec1)))
(br 96
(packet 7 8 11 0x56a46869321c588fc4690d23c44a34a1558d526e4164e35632ab2b5721568d10f254d9842aa6748855e9e934ce1e0acb560a94cce6e2871917255d45570a1c6572bb1720ef5744cce2e8b049b265e4663a0434688d47c455a4d9f497897888978e9aa22e93a4d7225d360d54dd5c45c6d0eb5)
(br 106
(packet 6 7 8 0x4941264d9c6c3191172bf3d82a3a15a40d844d8b543a86324ec5ad5421d37b7c652588a249a89b1054d99eae102c314394cce6f15)
(br 86
(packet 7 8 10 0xb90a798c35632f09bcbe621378da363292cd42a74398a2a10d8aae56329126232cf24e2e11a8324c9d11aab538ab25e894588f13a93099cc4ca8d3e833a5c2ae86cc56a27447aa5193e9a44788d97e624ba350f11)
(packet 7 9 11 0x12962a9c8c89b2c2ab4dc4e99d133f10e1f61acf153a789ec15358481565b82a9c5e9567f14e934491121a1fc8750c2525058b4cb655a9d9e1172f1173713b9fa6e4265ea78ac6c97858b0e6e47497854e1f3f8ea535733e4a14599cdc25e7d5493b3f03a95f065da5c849198bb3e228f)))))))))))
(br 140
(br 120
(br 126
(br 127
(packet 7 6 12 0x5489bd9445d275b569452629522a49d2aa904de975d45a2ead949d446d1233d2a5142a68a9b917ada5d5b112aaa18aed9495d166e51436a16d214e456782ce9b9f6bb298aac42534525e952f851552e90b145ab449d863a4671654e21d5a85171ada552e2444de8aaa9d455562956794915593d1487897abda249d86914c62abd0a74a847a55621d498a54b896542d5)
(br 142
(packet 7 7 11 0x49b7c6a89fd3d0a971262b6754b91225c44d8c56e8b27a1abc33c34d0b2913f4297b5ba2a44ad95b9f9250ed14d262f59f659b861cfc5b6636718e0939cec67548d6c9292337a58ad96d56eaa9107538867d966e9b99c3c12317a2a6225c4cd129126e7e4c499a4a8fa784fe8a2ab3f42a468703)
(packet 7 6 12 0x5352905eb569a12ab394cac4a44b837eb6b3a6cae2e09794892ca6670f40c8792b4bc5e9ec30d58784ac3c3a9522a57ac394cc43a88bb5542256a708349ac49f0596a9da94a850a2f43b54285548c328a37e571722e4bea645c95a6f5349c3d5e14e2b6ca4acbc46c87d965ebd0456ca6d2a50a5152a2b437e1f151458ba557a5943a47d8ac3ceb29155a294d15baacfd0a51429edf554ac452327)))
(br 134
(br 86
(br 112
(packet 7 6 10 0x1beb30af8f93737e164762e8912f8784bcdf8588b8dd96624ec43c7c99c9c50d2f37759d4979458b843ec65528ad346dd614eb725e5166f0b0872b9270f09bb7ecb1ba6a148b858c5d1b5984de174337c5563f1175887a2e97a2e6295)
(br 142
(packet 6 6 10 0x12704f9ae4f7f2222cc8bb4d0a9111243c75d3443c6fbae9a75b29170b1bcd356914f88abc22d62eba2cdc2f55e14d28ac5d6a721e079289d5122d662b9)
(packet 7 7 9 0x5ccbc8b8859ed7275d3497a2e1bf1521691578a290b3dd348589bc2ecb155caf44489dc54fa15193d0c5366f0b7590f0a28916b312861ee16eb29a23f439d89dc3e5f155cbb445d6607b58a169a1cf2713785a2f45578b8a2e895c92b0a1bb4d634c4ad2b5199951156b153c9ca29223b4b55c95f53c7dd711)))
(br 90
(packet 7 6 11 0x972665454e034a9cab5193bac08ea5e173745d161277591e36851377589bc2c4bcfa7ba683ed342bcb234a5d7a26ca2a143d84fc9dd67d0f626cea8988ba410b4babd7a14f4d22f512bdda49c25ceb2b1d6bb888a7136538a72ad442e4ea2169340912af8eb7c24e41b0cebaa8bd116ed8791f45d0f2663ad4e41a2e3ab7)
(br 74
(packet 6 7 8 0x53c4557a3ae6a4d5c2850eb76897dd475a15c25d45788342b857253c539668517110ae195923615eb7c5785a522bd598970bb5ca3d9e39d2737c29e3e0c67b93ac5d711)
(packet 7 7 11 0x8ea140f30f2a31d428709331033787a14879d5bea114d2ea2169b15ea1a6b7c24eeba5c44eab90df5391509b7484da2c97479d5622cc8ec448e8b357ba4116e937cb74b9d4a2a1e26f0b0fb0fa6c55022dc37d063501563aab1378d8c385abdbe1a3155bd34938754b967114892721e9b29c23b035390f5b88b1172ca9ed29713617c9bb45221a69141acc43d7229b0f42dbe2aca78dc550abd))))
(br 135
(br 106
(br 97
(packet 6 7 9 0xf5667149abc9b8be454b34f8891beb34c4aa93323921389f52eb51353d92e2cc99a048b92f3525610e59859179997eda2567b2ce4a1f4b8a533d031daeda4d5712ec74126b3b684395d366ea1)
(packet 7 6 11 0x25e7a9884792ead0e6a1a69371379ed6c4ed37569434d4c51629b518b88b0832b9769f12f5e841d3c3da5f5b458419f439d4cce972361069bd370e935abfc25e5e4741eeb6ed093cacfab54984f4875b47c938714b8973da4ea602c9f526b512645d7aad0f6a10bd9da5566af))
(br 118
(br 111
(packet 7 6 10 0x29ac314b12f2f61895d353b33dd4276ade0d268b126133a7b0d2e42dd6176eb30d67510eb4387330d2e0c32f9652653499a2b670b7b6cdd363aca7cd475cdd061870b4ce5609b979374190c2c4588f6a11f9cc0fdc293ad84ba4d6763)
(br 136
(packet 7 6 11 0x13724f2b23b3b10a5d6565b89316a2bd5b552ea7d4b893d6dd649c4765e56e7e93d549fc7cf7531520faa94297a2e56ac324a1f415a3ed452e8512e25e9e8fb3a3f3327e2b73f47d2b758b72be762b4ba93ba8a143dad63ab3)
(packet 7 8 11 0x454b50a1a9986143539db849bae48a854ca1219cc4dcceb64ac95a4c23a9390eb623a5907d58ae527530f68a82aa753dd6dc33356cbc04345d6eaa2b6163544e75b4cc86a142893a4c28aa494a544ad67a49527d1d60ea3170a3aa123ab35695b16661863a4ec72b2521873f8eccd1f25)))
(br 94
(br 138
(packet 5 5 7 0x2d458e562c676df2a6172a926eb60fa4aac5be12753172df07d93ccd5b2f)
(packet 7 8 10 0x679c426291389d2350732bd16ad0b24d93f4ed064c467c9c6f8a69b69eb75c8a9cbc74b4425c59d176997cceb755048ab52e37d6629f5313b41ab6970df9dacc2668ba79873faaa144d819e9a976f8b324e834dc2cd367188ad4598d147830d53312cc30d534d6f809a75a793f639ec8f94f6388ea1566679c47095327f554b99e59a562335))
(br 90
(br 142
(packet 7 8 10 0x9bdac3846daea4c126313acbc4d93f56c2b4eb310e2a1a689f08521a864ab709a99d2e5489ad55fe0832ba7538a7d5a5b83ecfcb31731f25e47e669fd6cf71103bd9caa10a47cceb74d93309ba6639b399d2edf)
(packet 7 7 11 0xb102a7373eca45bb8535aea7b2f059d27caca4fa5c842d36df70d3429a7d0e99bbae52588aaae45c84fcfb5d183b3cf702eb29b278884a9c456888a2b5d3a888a7c58e5293a69f4039caf135d9786fd74ad94a6a2c75b10a26f2b36ca535a6a85c325))
(packet 7 7 11 0x59d1611f37b281551765548989cc39b7c99816e7b45d6e5e88d56ba7515e25eeb173330b375972df58c548b95112b272b654ceaeb88a5223c4dc9fe0c7b3ad74302c1d2ceaa98e85769b371679fca41ece61cea65d91727f8349d6c1435d25f559fccdc325)))))
(br 129
(packet 7 7 12 0x93d54bb27e053d0dd64dcfd6f1d0a7d74a189593bae22588a7053d464e2d4e79f847a5d3fa7c445446b0eaebb3c9425d262e44588b49bfcea25c53bad63438eab413fa7c44e9aa891097b296a075aad3c53d955b43042a9e4e9f848add9f118eaf439e3a47440a84ad23a1031d5088e845a7ca2ff56d351224e27aad9b84de8b4f2d69aff30c7f8ff13e4fd6a569c6fe3fd3fb6c752ed5)
(br 127
(br 106
(br 138
(packet 5 6 8 0x28613745a1c7da9ab425f635d85957a3658c2eefe97d9d1fc3ad4c3)
(br 152
(packet 5 6 8 0x26aa12f424ea5d34a98d3a6c84bd5694427a8ea256a69)
(packet 7 7 12 0xa71178eb1c8b937698ad63d14399a7271439e88bc741d5427d0a24ac8334af414692ada289d9f49b93bb784eef22b62e63b1d143485555f21a287117b6b287178ec9eb697033a9d0207d8da9c49c9c24ca7c84fa40a5c1b63a0933ea9d02895a8204fa750958d3a5a4e8dd54793ea7c24e7bb88938f42bcf64b9dd2d40c75422574b095d3e434516a49cb8d6ce71d126524f62428dd3c22d06a7289f55b4d)))
(packet 7 8 11 0x22dd625e4e14ba1a9c54d71a8c9cf71d1a24551e34c2ab4542a5e222973528a51457d2d1b9acac4b95e2b69793c75d2bd0a7d56624c497875a875d9bd942ab6353850d26755ac9c5e89ba2d173a8711162bb2f15f43499d56b4b2220afa19d6ba0eb434f57b458e8b3abab52a6534b4ca65e0973c9172f2ca1465f7953af426f6597ac62aad))
(br 142
(br 106
(packet 6 7 8 0x1124d4e2b511627e751dd2e22c3aa5e2ea11ce26e935993f29e4feb6a1c5c29f6ba2869a3ca9d0e7f374babc3a89a90e9e4fc25e6e6fd3d620ea1b507635a82c51657d3c9bad57a9b)
(br 90
(packet 6 8 9 0x4dc27f6d6189bbac9ba1adc4b8b78f94515a3ea2caf9bc444cd2e103291374b058caec34ba2f3f41972df)
(br 86
(packet 7 6 10 0x22e56cf6bd0b99984b57275a2e6e4cc2de971f111768e7bf8931a645add733faa845a2454e86888c4458a1ac52ebd1377588b5caa68a750df4885ccfc458914bd3c6e4a445c5ccac45da7375ed15331117089108a935ccfcbe17faaccdd685)
(packet 6 7 10 0x3ac0eb3f548549d572df04b6aaa93ac4426d1645c22d3675a68a905a5534f9fa14418a95cd35be04bcfeaae109fb3d16579454bd3e222a49f89faa4ea9713f45a6c59abdd2bd))))
(br 118
(packet 7 8 11 0x1be13ea1b6a242f656aa850a14fa971119f8176879acfd336f95eb926a4d496c46e29793526b3f4dd0e50c30d732f2db37a6bac5353e0b5a6a6ca16f89b285aa12e22d725156cc49585de5f3faaa5a2d4588b550aec509372b6f92f50c97d2d371679794398ccc4c46fae94dba834e5e97aacfd5ae1)
(br 106
(packet 6 7 9 0x6fad46f98f2b29e45c2f5674f126b59587d22ed324c9556abc5e8af1362d62069a7d07d34af52eb500fcfb4d3aa8656c3)
(packet 7 7 11 0xb189892f4bb86aa4a812f4d95b7c2e6860ee976fab511a2861b7c9f8b96fd3c4fc5c8c35895edfa78618b930d312eb7ec6910dfa294f99cae6abd2363ac3865edf3a6ba257450e1b1cbc95cde9a0df75ac55a13356d0d1b2b629ae1bf856d3572df13156cdcb182ea44ad98cbd7b15)))))))))
(br 126
(br 127
(br 116
(packet 7 6 12 0x2f42871d4a69e4344dd9e7d12756da213768d2ecb1d4689bb3c4dd6297296818b14bd543450f455e9d4285418e8449c4b2cdc4bd274f17a24ebd58da52e850c1568ab15b489d5313063a05154913315eb1467830606add9c306fead809348c0efe7129c5b43938418c7add8d27958a9a872740e6f05)
(packet 7 7 13 0x95a5f511432710963909939378194104fa4d2a53d0e373105d812aa1829293ea4e83639588dd7c0aa95a0c1493846cd67daf8b7d060a73a9894c9c49d3c8d94993c268649c58e8250ca1a4ebb3781b0419ec6103bfcdd2fa9a3715))
(br 139
(br 132
(br 173
(packet 7 6 11 0x16658e5696b7c64ca0d8e562f4e799837e832b1cf33a2a3c9395e4cd2712b45159270af99974256667317f72c8ca612a4b21c4aabd1e12273af43250a7114224691a2a55beab0284e689b18af23aa6c9e8612a255624acc950b7e46c7099a1d1e0faaf2f439ac52e10a8b07172a5c895382ccb2df0876086958aed0f3952ad5)
(packet 6 7 9 0x1c52ab15dd342c58f830a6d0daa59d43177a1cfe464345263b692e2a0c8e575109586cf4305562c33f44a1a2bc72d1464c3454646d5b3a5733))
(br 142
(br 72
(packet 7 6 11 0x95a0c5784bd2dcb5b14d958a0d2eb6999cc394998cf54a2c72abeb643c3955ba095b0dfbfd9e8b3339cdc58e561133f0b5d7437e8a72dde6eb68c66614274a34e505f458e557a245b9ceb6ab055b24c1728e719e57b9416b4bd2e7e57a7869a140faa9adb94e729)
(packet 7 6 10 0xb750926851be0e2e51ca73948a16aa5c23ec637c6f872aed82a6d8ea20bb18e7347d8eb65ac396bb3f1777288fa28c1225cf5b9985dd4494a9c728755098225d6218238b95054697424e6e24d5663a2686af))
(br 97
(packet 7 6 10 0x9194aa4354e20a2965be73ada8434d4e57853b4c8b2bcfa22c14341ad98f95b7c54b968a5f0b70fad5435ca1c423eb615d5209142d0d4ee5a792320cada672b14e5b91ee5a2a5c1269557862a45d2878489dc9492916339b1f5b95d15beb3)
(br 147
(packet 7 7 11 0x37ca2c8c28ac1b38225bf45526b73314e4a89556c14e875092e3b52a1f6a8e51768707568a4d560c1729929321d8f431ca4ce5e2542836717aad72ca4b5856e46530a1adaddca6fd14e628a56e0b4320a4cd2a20b63bf94d27f0508957d16b6df246282a15b8afa1b955691)
(packet 6 7 9 0x2d363099cace6256735db05230bb4788f047cace6c199a4608954cdc11f5f3eb9c23d53770955db5686e50999cd1256c448b348d0c63eb723b182cd2abb1664ccb3b3d6e56df)))))
(br 135
(br 142
(br 155
(packet 6 7 8 0x5ed8c576ca4c5be1175d72a44a08b5d6ece19e0e5a09cf1e31aeccc042d76b76548925125b48a1506bb5b129b2a83337293f15dada6c576832933ddb53)
(packet 7 8 10 0xdf2529398f4b1695364f532ee12e716a8b794ccc9f894aed6fa585dd042eccfa4cbea609794d44a98a794cef6d072b04ef2599d9c5b845d9d279489b5582f24a57d4d8e25e2a44da2e53631aa3543eca4e6b31364bd3f3e917532ee2acb2c9c92adc63337292f25263a6c4a65e9fd4c94857c9cb718ccddb5b))
(packet 7 7 11 0x133266b72cc4fe524ad2699a5c6f9371375598e951339b846aacbda0b96220df97b14953965216794ccc8d899d9e5297b95873126634450bb70212939ccc504aa4bd25cad4cfa4443d820ed697a7a4d861316194b6fca44b6221f4adb7d2d266678bd568c359b96527325224dbeab48c9c1ab5b998bd0953eb565646c25e5612ad5adaf4add365f09))
(br 129
(packet 7 6 12 0x37c37e2294cfc2f42ff7daea832927dce2f451682514a9db66711153aeca5cb371319f89712ec908791b9e9ec3091a08d51aadf9994f04da9d561129b6aa52df2821cb311be9b55a8a2876394b9e7f1d053b945153782a5211b64cddce48c24cde5bd045acd733729cc0a19b9ac067989acc33314264a9dcaab48872a5d8727)
(br 115
(br 145
(br 148
(packet 6 6 9 0x50c6fa8637c9bbfd3c9593f4cc2e27d508bf95d22dfa7b0c1766fd8d33a7cc43250e0ad43976af4a816f6faed0499895608b772d3d2327)
(packet 7 8 13 0x286adb1c09593d0e1a13608e9be8aa8cdce691c19d404fefa69a7b0745137312662555e4dd232788854b1dda04cce6c3a7b074514f7290b0913e489432764a1c0c739a24854d8a929c9b13651989270a78ed44619373138895b0c4aabc255873142562153331ad22bd))
(packet 6 7 9 0x4566e730b1c566e2a7159f953115398952a66f12a2564a7d49d064eaf17199931a0c249880e6a998a4e7b0e64fe5297c5656c3))
(packet 0 2 0 0x0))))))
(br 127
(br 116
(br 65
(br 161
(packet 7 6 9 0x15d8ecdc16a17bbc2412b6aa5c9ddbe12c712d3a8ad31461a24925141235b8eb158f270ce31e4e15a914266a2450908193a165449ad8e6f694b84d6eaad98c0c0baa7112a96282aeba8b0858e98a2234549caaa7569674b443a9d3712d88a0a25c1d61b1108705189256aeb)
(br 71
(packet 6 6 7 0x9709bcb52f4b0bb2ef2b0c335cdec6eb1376285055b377590b4bc0c2a62e5dd2e0b14ba142c52ed522e2c6eb42b166f0f)
(br 61
(packet 6 6 8 0x58c4b6a71f0492b763a5896a9b5125b1f56ea7271d630f4b2a2adc9ea641456e4e63d34eb0a96295a092695aa5ec72b)
(packet 7 7 12 0xddd619f2743ea62448197c81822e6f1d878ad086a793a245eb3c53952162a726d6a1630356baca990f0b1a8c9e5649d4b24e87d4c6285ed96d3639ba5c7f6b16353887a4e49ec73bad84c6e3538f8a2e0c47e4f5324eb1d6e56084cd512c7135a2d9c12f0920aebb1a1f2b2c642e1e2a35358e07372762a497b192b8e8b1aa4a782c9efe67))))
(br 83
(packet 7 7 11 0x97a589709757ab64e10b1d296475d70908510b55b7c6c5353e1230d27eaa8ec9ca74302c6d5adabd5a4bc25d8a9127e12224314d29f18a912123152256a5c2f63a22446ad44bb555aaf93893cc63693127062eb628eb4f8579d7091053569a06344d6d2e75c9e3ac30d61059d82c73562a0a6b9bdfcce3163608d33b144156a62a7c5ea2226288a3434af66a0b175a9b451161add62b86ab68703)
(br 155
(packet 7 6 12 0x60cb55b0a64d65e2b447a862bca14a5264759e9796d2c4d48ecb6a61a31d16b2da18c52d586eb023b5ba99cc4bb0c2bc9fa994ed631447c17d2e9314d6aad10549a7cae8bd315a20b6973ad871da1c9c45d1e23b5b15b5a65e93b188ed6c2d65e3051e93a9c3c6889f85824d5a3b18a0c526d755a12297186ebb19ad1e1d70508ba88c1b1a7c9a9356096512e93b1ab68703)
(br 173
(br 56
(packet 6 5 8 0x2be3abd26a4add61264fcec545d74393c142d662131a6ad52e23446d348eac61208627b4fa99cc142c7a7a4e1e5f484c748b850c75873d09784d364ed5)
(packet 7 8 12 0x25631e422433d4761e4764e12b4bb5535046a7d8e1f46b4bc243545f0f13d9db0727b19cc2449f8482d55e7b93850c244bc9c8e857ad64ead31d0c25685a2e97a59d622475a7c3195e9793b0c5689713b63a2e7322ec3908978d51787b49d8e1e1264762f4312e2769f3982aad51749d8e4e5f))
(packet 7 6 10 0xa9c3e3abd1099da5631e3624d2b2de16b4db489ea26baa8d0e4f0527a8e843d26b110f2ee7ab598825cfaa109f8484b9f472b5a6b544f93b6082a4eb0f5e89acb487ca56a4bc43d6a43d434d0b54f884aed0fb3cc5aa206b5ced0f2c72f0a5d8d2661a068dd3cbf6d)))))
(br 112
(br 86
(packet 7 7 11 0x121127a1d8d1b14e4be1e50c87a876317616a93879d6c162a3735022ed7435389711653cbe42093a7d361e15f4314357a9e4f0d097a87673a8287655ea5c106bd4bb1421f673b8bd4ba2e9e5de2e0e68715d609d693841ae6aa52d6f49ed69f0b9938afa1a36931062176b9b842ee337a1a5d6b2d)
(packet 7 7 12 0x28715a0854e3ea1d342e3618fc564e8519214f2746e0a45ca762887a242aca744a157a2374310f45a5c8d91b08dd0e9b278284ba040bb409f53e4dae65a7b5ac442450f5792715324ed397a450f5889acbd3e21ab911e8d85064e95d36c6a9884bad1b15d84c9e868d828526c709212ab62857a4c9b1262346987b49d362a34c5ca369396c3c5360a4bd1b0a743303054696b04d698e671126b996a7d6ac1))
(br 117
(br 86
(packet 7 8 11 0x72b507529e3a1226093785c76bb43161a180438148d0d4e4c56a131246ba40e6b4324f1ba089ad0c34e5e0ab3742e874158898d0c2aa634164c54103b3d0d1649d03538870afa194381a9e1a25c54a349f0621c48e75095b396724eb9a1cb41066131850eaa894383c8614ba0cea49c93a3f6b1a67b0b3c2e5b4334c356b11)
(br 96
(packet 6 7 10 0xb110f09064a2eba47427c90a84d65dd049da570946c1482843c241cd2341468d142556c50af878875084393733a35360ae11f3dd352f69d9c2371f39c9d3eb5)
(packet 7 8 10 0x10524257c54e4f438a850a9c6492761d0e0a8518625a8f2167b5888dcac4ae3693ae449d8650d4e9582895d0c26b55388633ec7449d1fb5945a1c3413f4b69821e57b7d9ca7a992d49c25d9e53cac25a7529ea29f093d450649d4f1da19ed6b11)))
(packet 7 8 10 0x5ec24a9909a1896d4d76282d54464e2eb11818a1b54153433d95a15b5f176a76ac4637312a642443d04a9cbdaa0a927ce7538dc548d941256732572f46ec62b48dd7c15f6d46c14578d58a868a360a73a996312784b1cafade5fd6f29c6e8649c53d1a8eb551b1098e8575731d08ea3556d182d0e06c1))))
(br 129
(br 117
(br 161
(br 155
(packet 6 6 10 0x16f82d746f8a12c6de53c3437e0ac910d15f23cd62ad4f639a85decb632670d58992ad14514ee70a1a8ba4c1828ad053aaeba8d9a933948ad11fafd7682e5)
(br 147
(packet 6 7 10 0x27d064f05ac4462a70915d8d6538c50e249496e57485aa7d823956e810ad3585a88d569ad3e0e31112588a82ad41ae4a08576d6e599821adc0e510f0db5c4486ad539a2ab)
(packet 7 7 10 0xc12b484aec558e523d7333037d2a91829052b448c7422d22cf5b8df0b982a4a9f0e58ea529a9334a421e666faae0a9173888c951d15a2de0ab91ca2ef25828e5314b58b1bbab66a37c41b9e3aab2c61cb539e8e78eca54f3f21a4d49addd4f1f)))
(br 155
(packet 7 7 10 0x10b60c942bb295396256ba48790f2665055250b94a08559aab5d216372ca50592a3c9490b252a7bf858ab69a9295316372c9536b7053ca58a4ec536768b26a648236c2ada0d8e2a21f4d86846a8461b260adf)
(packet 7 7 10 0x2b4d6df0506eab58c6630f09b5b82d6831d6f839536b737d7229c4dadc4cc99a360adf558283257284dcce0a8747cfc30d22538a2ced063a43a54e8110588ae429d2541aacce0cf39e8d6f2714b868316529adac8f7491d13586a1c9a935aa820e970d8ea9dbf1f)))
(br 114
(br 161
(br 92
(packet 7 6 11 0xd517b354a41233db896f10a489c6a31d13d829aa15a919a8d58ea247382f6c29114e585226d5b824d227d29c2266e8b56cc427e82252a0af427e833b9bc5413b45ce33d6a9278291f49d178e8932527d1124ee6e8b4893b8a84892a5d127b1849f276316e3ad502de4e7a47c22d57938ea0682c1)
(packet 7 8 11 0x141283171d22833d8d91e6ac146ac7423e7e14f3f45d6e11ea122eab608e720ae923c5097ab78488d835a9dd25bcfcc11098d829e22a09555a5b982ab93a44448b78f9330bd9490d88adc3e8ab46b066e9b))
(br 141
(packet 7 7 10 0xa095f94c9d0f1f04fd86e92150e4796f50cdc30e6e24727a78cf5384982b682875ac9c39d1f0913f8fb0f163b16b09fae60b53938cf14e19e9fdae0a424b2ac6b7a7c58c84dbd728791c9e9e53c516c34113ba48b2c8e9e2636159563a0ae66e6b)
(br 91
(packet 7 6 9 0x67e1c3e4bc5c21d9f3f19e24acf29c7624acf11148a9d0633c2359e538ef0727133828538ed8625241a448aa8ad5b09330b95ed0529929230a74cd2327133a994ba2cc6233713e4758212736cfcc1b0882a6e538ec16a9f84a0c4c4e22529133a6dd31f)
(br 71
(packet 6 6 9 0x16ba5c3c12f69a5c5c4450e67cfc474988978ec3ece122c173823b6b9fc94305aa0e2b927e6b92cf62f4f050c150e1433f8b84251738db5d31f015e7f4f135a7c95720794dc466337)
(packet 7 8 12 0xb3cc55b110a712993a0e62e90ab4888ed9d72c110e23b33878870c3548ad4b94e558ec558ab6791124b6b439ac408b9568e95384ab555631938a71274f936d58f82a60a516232712992ae427daa0d628b1140aa41ad02a774b0e6e67)))))
(br 116
(packet 7 9 11 0xeb29055cfefe18e8d53b1487af423410e5588d161a2a6a729e9f06b538a1a6f514f6c621ad110263a9eaa8d82c9c5082225140a9d8a0c553c7c988102c55499cd7374fb0c559276296a15638b0418e8d53b15221ab3f09dc6e0b27091b55ce48c48e370593d3c5360a91c7d3e1ab0d047b160a12eb50a2b16a9f57709)
(br 161
(packet 7 10 11 0x3560a27b0593ae42e2b98297b091be4d45755a19e0b6f5c85ea15ab1d16e0a74daacd58e88da1429d354950abd356126d0916297a1bebd14ebb1be28a8eab511b3a461b3111d13e672aa10aab8eb548eab5724f49382146d558894fae63ad523aada08c5109156267555ca36ba2e4c58ec1522c1)
(br 167
(packet 7 7 11 0x2a21729592b0410599d54ad1258b85cc96671d60a3c99a762e499c74ad609350ab82a446ab24ad1aa2f45ea0c9b5c911091829ac15a6b5c923554c5571d9f87322c21d4215a8518a91539ac2455a24abd53a0e46df)
(packet 7 8 11 0xbb10960ccc1bf1d99a4717011d4e81355161aac92b48ea76b186ab25630b95392256c77225d23a2f5722ac4da2daa896fcfc4ce2249daa24a37e1ab956861c44152c561b7c57d871b648608c38ad86c737))))))
(br 130
(br 117
(br 147
(br 66
(packet 7 7 11 0x2568abb1da515be53aaca6ae414e2ed2ab54085ba9d7267043d0cb6ad8adc45724313e27e9f5a92a2dd72d30815095607d509eca75c881166a1748576521f6aaa988b9473843cdc599330bb7d439cc72ae5424cc254f68113316f5b379cd3e1c499b9556c1072a1c959caa135821d2230d3f4310d61cad4f1b)
(br 96
(packet 6 6 9 0x2ab616fa3450e662666f4686b0d66f0b99fa056a9f16a0c9399be3a1750e1b443b1522176df2666f46a8437d22102e75986d24aa1ccc28b8195ad53e95)
(br 116
(packet 6 7 10 0x236430879988153b94283370a2dfcde8146cfa13746cdf3b46aa423a9153814e9137a051b54b1414f112861a05b9adca970eaa105feb745c0a7ce6b5)
(packet 7 8 11 0x267534fc3966609572ad5022c2e5868b7cfd736716a54829a9c594089f0a727cb73f5cd0c43850dca5334d4e1c434e7e39a053e14d2ea7c0eab976a3a89095c6e9a8d5484756a670b588b952e46c27f4da8861a9e36a114d50eba29cc38dae4aa85cd843e9c6861f622e50c3a6b1522b7040a9cab15b39a85764dc2349eab54862d742870d2ae9a554892310e53d0c23552107435daae7e32636df))))
(br 155
(packet 7 6 10 0x1252827485ad0ca09868f9f827f435b98274d76671d24a1235da18b51458ed0d337491d11db7b053f23a4755da191d928c56e54427a9134b24b1853d1533aec75bf230c39e846d846188fa19675f729339582a72e599accb8df2a4ab2188b61ccec71b)
(packet 6 7 8 0x4340fb3314199b0edb2b099d9dbe173092864a506df7388e973330b58eca56e63c538546ee87c7b7e4630c216ab3317d10b695484d522df84d0e373f)))
(br 115
(br 141
(packet 6 8 9 0x23e7323e9bd1509093ae509c2cf4938afcccafb0e3e524b1d166f151be54e4e8494316b8fc24a98a1c253b4f94e6621c254fa286c146abc9ec9d0949895925873f)
(br 133
(packet 6 6 9 0xa90a49ee7e17ad559895608d53057345137468d55c850d42910df46abd831d02ed73439a8a15045ccd67e0afa1cfc57d3e6709)
(br 143
(packet 7 7 10 0x54c0cf5388acc446ba5763ac111e4742e5831199b1c255aa2d6b9a98a70e76b99859983090c1a289db06128704fb04d54aa7e27709adc9e86bb083a195dad83551343848adc9c4f51309187330adace133baa93714e2ae4f4302aca6919fcce3adf)
(packet 7 7 10 0x1aabb1095db7c1bf5b998aeaac57b56861aabb1091222463b4355a6edf44cfc24d5e24f5b093a1c75be10d40b7cd55dacc474b0a7aafa181ab1d44d0c4fd27a1cf57650c5d88d9ac245d8b931d4221c26a455727ad89ba244ded6732ba0df2fa46b6089a1aed72ab16b0e767299459586305f44a4c8fa1abe66c1))))
(packet 7 7 12 0x2129badc548c75db7c50e562a3110e136b7d1a4246faee171714e49d3724e48cb694e87a7d551a06953d0d7623425cb799c742668f46e1211d2990941a0418687b3a3dbf3f09fcae131f2ba5142055230d2e5dd5f1d99a373785847b0c9ec745763b33256474579bf6155855a1495a66976a846aaca7046a3dcaa163c24a1899c754e2bc4cd5b39a8429d5b8e8a72875b72a5daa152df63c9e2ee9)))
(br 132
(br 117
(packet 7 7 11 0xc5478ed5c874b9429dda72ae453aae4629b438dcfc2cd8a0bb76d34729db235ca372f17219eb79592b0c3a5c352fb3c3c9194127f236f9d24742154b5ad3441ba42bca161b7c868a0a85be74a1ece192e53b5ce434435cb1d156868c54184ad0aed31646df46d4f1f)
(br 106
(packet 7 7 10 0x4bc112814184bc7f4d15b3194d618e943a5ce30f040abcda07e810e916f2b399c52f1717637c5dabe1615b45976ab17645a9e2e0874f9ec55a261eb913e5d82bc7ebb858b32b69709769897a5cac0c2734a88f4baee2e16f4b0b92835ba69ec4a88303bad9c41da54e69710a15b5dc5d2a20c953eace1eb1)
(packet 7 8 12 0x4fd0aa10a78ba1f0d22ab913e4ec5054247e1a8587d3429e2f43091ac4a1172714681268d5dac4bd8a89e9cc1c3611670f41af44d486c3cb20e2735da850a20431dc22cc2cd7a598bcac21cf60873dd36164362ebb21a1629721ab3ba847d8c9d8639ec97b19676f135b3c369b0f4ab7c10f55a7c39ce6bb4288bb1d0d0ab9fa17150e2166247511da0e1a855881630f4d506855e89dc3d6ae9)))
(br 112
(packet 7 8 11 0x15342c3c5796225ebbb1cb423d5e2ed7243c9710eb94dd6b1125e2ab2f9988bd2c87aed729b93715d88a4b0f47ab44965a8a8aaa8499ab61a50d3315a8784b48b87a6cadb3a1c9fa87175c93310f4a86f49ac58edf)
(br 142
(packet 7 8 11 0x11f37c2ee6613eb99fb9c9704fd2ed2a4cdc5784bc8d316f8df0df4db563e14225d5ed5111355766f88b5bae67e16b111115bae44b89799b561e1d33525aa4b566f7109facd33479bea1951142d5263434957317)
(br 152
(packet 7 7 11 0x4cc4ce56df31c0a13a92b2b4b88acbe1a097a5ec69fcadaa1168f9bb0ca684aa84b112e26f3f418874aab51eeb26e2849b6f8ad6384556e9f0df9f92f2c3378aab51626620d0edf09f9fb1cb289f9fb9c99c5d76b9)
(packet 7 9 11 0xdf6acac25d3f3315d47843a5c26f4d3ea85ab0f0b8b9e6a37cbb91822ebb6acfc1bf2bb18a9aecb79fd361eb90a12b50a24aa1092add1ead3e85bab5721730f05cc3ece8f8b108f5bc3e6f6d1f823e1f5322a050a3e1f4db6cdc9691612d8884aa0dbf3f738ad9b89f1524ce228b5bae4ea09a9674acfec28f22a056a3e1f4db6cdd0eeb))))))))))
(br 134
(br 155
(br 127
(br 71
(br 75
(packet 6 7 11 0xd30d37c8cc6309181a64235d222da6cf10315c0b5d2ea63f4cac50622da61065761c2c3192d0fb51252a6bf461c2dd333)
(br 117
(packet 6 6 10 0xb8c7d335d10ba6a3b3321e42e0623b692666626496b3c1ce071f0aa9a4b1948215a6778ecceae4ccae9498e95d9688e956665308d253338e98e86c108323aad8592d4d51ae9)
(packet 7 7 11 0xe57e8dc0fb332b88ab94f91bb4c58d337e874ccc99aa2c13e6ba45c88be4445ca3958333a58b8a24a5be62aaf29a3a66622469a4cee52c7e8e98b9869307ea6dcb332bc3c6087d729157383593c6083062efd72ccd0f4581aaa199986e5216f96989c26dca455330c1aed5da6cf)))
(br 151
(packet 7 7 10 0x455f2b50a7729630938aa63291cb4dabc0c486c622aa742e9630c386a6484c35d2434b1a6b18e19094b2978794c5486af04c5aa4cd75f30f094b04990af688ec949297e8d115b298a85c6888eaf51a4a5fae9498319c3150bbc56863a5861fae915ae11fd2c7e943729370353834cc3aad2c88c0e1697)
(br 161
(br 117
(packet 6 7 9 0x1426323b0b0e593d44a88476e32731ca449ed69988fd74556ba6894c26c2e2531d29ccd22156770ab3b9165372b049691f93896dc46096270d248ea2b31ae885d348596ba5cc666ad)
(br 129
(packet 5 6 7 0x1d3290a6c9d15a4853b96635d25225cc1568539177f57cafa9a57d4d448adcb33)
(packet 7 8 11 0x55c45d124f13603bddc9eabd2caae52523962a13160c54fd4991d0265f28396dae160a6ba6536b163ae8a590aa72976bb286aa9ea2899389f25afd09385ab45c616c111a24c630d55098222e222b569298eba66697077938632674b60a2a0b7271d25fc7f3314da484382f33a588d132e1063999de4ec1060cce9270c548624c3862b631298ad2c1c293aec9c4c8b4ab47e24418ed23f74ccd2eaf)))
(br 171
(br 41
(packet 7 7 10 0x3f5161825769e0c15aaf8f8fd127a68ad0ddf20dec18aabd27530e50734f9cb5122d8222c57b862b33060a1da615a870e9459fb0fa984ea1c4db4c72a2e66cf08da9927999531162b6a6cf47c2a28793894d5410e9b70962e513649d571d20ccd82eb)
(br 31
(packet 7 6 12 0x729ad1d153afae46a8e53564e0e599c463a34c6ac0c24e4e8fd4c396a66aa3b3360d34698d3a98ad14fc1b96061566b99cc410e9b9993370881b55cf1526621e93ba4e61f41dd0ae569b3c22da61d273098ac5fa83a9903162fd0ad4cb852613232536e199a5c688419564e22c9b2071f094b14d335858af2574dccd82eb)
(packet 6 8 10 0x21e4b90f23a8782665b711ddce969307c9a34b8889d9a5aad323e2b6623962a47dd7030877592e116ad097a6ba43951aeb3589f0e588a142bb553733)))
(br 181
(br 41
(packet 7 6 9 0x3ac7e8e9758ad2429f698dca997b52da639439516cf3ae664f2964852967894bf452702c114b72cc6670f129998ab14e1cac394ba5d63a4679555363f5360c6094d4444c5c29f3b8ad11aeb09f286fac143ccce61c2870ad418f94fc4443b55a727)
(packet 7 7 10 0x70b4c57527728ab70ccc70856b95a612ee19989d05f5699e0beab609cc30d4e14e8370a5e4f1129649c93b3c49d9e73a995322ee16989494b88d9494a62b110ba6860b9662e199bf44ae662f4b2ca5fa20c33d067314e29d06eb0c38593314ec331a5e4ee9))
(packet 5 7 9 0x4544ee4ef90d39392710f67b4e7643ea622b5399b049993b93c4434e1654e66fd))))))
(br 129
(br 117
(br 161
(packet 7 7 10 0x26d4e85a6442c7e29d0b4cba4486eedf0ee2363ec110b8fa4e1829b2a649e66b7948629bf29b1a4423f2e23458a0d4e54492dfca8dc6161631f4966aad02354ead2ddda3a60a055c95368f3a422d4e99ade52e5)
(br 171
(packet 7 7 10 0x73a0c5358a4c66aad26615ea626aad73a3c09793ac4c60d68723e8f46ba4568575885b536e52b6668f8ad4cc26cc53484d8dcaf2947d1ec12c647d0612356d9408b53af55ae762853d4c26522e74d92307515b4591d451adf021dca48a9c7641473ca44ce46266631621394b9439c3d36b7)
(packet 6 7 10 0x49e0a8d42c15337a9d0b1dadc4d6a242cb19493515b0b74847e1ec521e9b24648ea28d6f815a72aad4e858ec4c9297287387a6d6f4d216315ca39d0b56a1e58c56b1487a6dbe5cc29e52e543d6f25)))
(br 97
(packet 7 7 10 0x12f11116f274e9274bd345b9252c72f46d333114d6a84dd556e478788bd4bd351587bb41376397a3613226652df64b9c545639189192ea16a80b6a16990b4588c6b4fba40b153b4dd234daa1176f163538ee361628b25d1e14d949b41cc8bb7c8d1525d6ee5)
(br 92
(br 152
(packet 6 7 12 0xb192537c4d54e6fa448891ab556b9c16b716091e16ac124e22ea227cab9dd837f28648c21ce73c96b354bcc623d1b6356bb41b55a16f3b4bdda13ab72c44db0423ed22dcea58c9652e5)
(packet 7 7 13 0x49e6b7728610ba8c969e5a420ce6b726b5793bb49792794a0ae50ed4d5d21574bebb2926a49652253252fba4a1bb6771524a2442badce618c0ae8d4e83753a0dbe136c10a88acd6ad2232f11146b7dda0dfaa85b9ccaba2d3e230b1a79be1ab79aa88b24e0df4697d16a704345a1d5a29e8d4f9ac939255b845addbe837489b13643962d31053993345addcb23))
(br 147
(packet 7 7 12 0x931232650e4f94e6b0c5d4c72b542c5d2c1a6854d06ad306622a634de29329d2e14e8304f9f69e13ee59994e6b918fc398ab1cc4a485d35a216d4e23c584ba642da9d0699adc4d6622c64614dc5c2c088dc55fc59add323a78858eda31b2524a6aa416ba072d9569a6c466743)
(packet 6 8 10 0x9397c3c6480bec594b7c9a894a6522fdb1b9c16b254c96ef108f609630a7b189797d825b9e486ed04195c97ab85bc772324aed0b53a86558ca441827ad4912f92f115b83cca51ee5)))))
(br 126
(br 112
(br 135
(packet 7 7 13 0x1be2dc08f58d2e53250ad41b7c8ac5f06a995c25df20a8cd52942d4e4a8bb3c8a81d65b65456a60794a943510af25d5a2c4989a48ad4d2a9924e25d15a9b7e6a10b650b18a99e50a63251532bb7e522ee58d45158ba4c495150a6dac7eb10a1428bd8ad965333)
(packet 7 7 13 0x165494be1666f5784b8419228d4cd15154944986f2f69357dfd9225ed34ce56126919e450e6654449ed72d4ca5c21d0a13ea11234892f4bab48f3eb4c126c729b334cabeab0b10b4cda66fa364f4aeca49ad244cd821ce377f648af2eeb3237232bb151494491546b244bda62cdbe1bf232cd5eadb1885d149ac44a7ca45888d5a58291d465628458ea28d9cc33d23a892999d7456d2c67a5dcb17))
(packet 7 7 13 0x639be934ce970f42c4944c848b7ea25be232373899c44a89e211adfacd8cb1837ec6b3cd6a32b143a8b962e595170bd97ab35525f2b85abc2b4d610f5787a362474f858595be579ac16ba994cdf0f1329536fcd52699854d0e930a73394c3d1b123a78115324ced63f4bc2d2327))
(br 120
(br 133
(br 141
(packet 7 6 11 0x10e2b4aaa1edf33050a1d22c308721810d0e9956acc568a1bad860a14e92a9106fa7a2ead59abc23ad175898d3c43d0c1718eb3e9e15a877594e662bd260b69d159aa9a5868b0f93a97a23c85a68850d130e4e9d4f89310211eeb3a8c35ba763a14da7ccc49c5d5ad3)
(br 151
(packet 4 6 6 0x2aac3126c714508b29d2eaa51656d3)
(br 136
(packet 6 6 8 0x30c4768623c2b63aed69d141f2c3968b515eb38ed2ca295167822d3a29eada296b1da6ccc2b5a633c2d8c334d0697043a74ad6994ed654c30eaa5b15561b4d6f27)
(packet 7 8 10 0xad75c5421dd6166eb34c245a69fb882e5db49aac9c30c61a66eb4e94b2d333458a5ad355029b8a141d55b4569c74999d652d338e88710e28ab357d2c4584c516b943ccca283ad663a0ed5ed262aeb56d0c8a91569899a2cd3618ad2968f57856c55d6151274d3a6adc698d39adae4e5554503ad569682a745793303aae667554eda63ae9))))
(br 135
(br 91
(packet 6 6 9 0xa694d9dd448b23e136cf9d8eb8dacc29a9d46caec32a21cc2f5368b0f3510b52e51d544e69d67d4c19f255363a45c1732598c74a733)
(packet 7 7 10 0xc32623ad3147c942b88547dd6df23a21d3a475d215f831258eba6ae30dbe5349aa64a9868c15258eba430d2620c0ee9d48a4eeedf2ac9c4cc63861a1c8699928b9266976fa6c3ad2a2541d695a8c951e0cfa8c9426b51928af8da5532042d34f224d2aa16f841d544991b75a149723e4955349abd5ae1))
(br 139
(packet 7 8 10 0x1698a9253a6c6af31c2656a12e9d2d49557972df23a2369789761cac8dc750a25c8a9458ea4c5cac55ad316252cb4ccd1b8eadc699be143698e84ba23454548aa157a515335448dac4399a72f4a8a8c9499869ac56698d155ae1)
(br 141
(packet 7 7 13 0x10a7324a06f4ea9d8615a8759bac0ee6b578790ee5acafad7810f9b8d8d223704ad95f28ab9d2653b7c2cd2a10f254cd5a2cc544e659a5414e3a97ab5bee10b1277152d46f89d5a4cc2b5d6b314d3ad22c3aa86facc0772d95edec314375cce3ab70e92166a4d6565687729c30cb74ea3e3ad3)
(packet 7 7 10 0x29c82adce9143539354edd26fa0cbf953748a76fcac508a75e8bd6982aa5542dfc4194edf29a29eaa928a6a5c378d6a722add3b1d17f43ade14343ade6b106a77c89107eb10ed4b94eb78eab42ce3a14337d22f909ab7d22b3938a2d0c2d7439dd545696b0a7569274e95f43acc75d71f)))))
(br 124
(br 135
(br 141
(packet 6 8 9 0xa8b445988b0876ab4d86708b316667adc5aab4e76f0ae47d6615e8d173a7b85260994eb144eadd874b0eb0a1126adc1b84ae30d6edf)
(br 151
(packet 5 5 9 0x2ba6d5f3b0c59d94b04ddb6a7290b560ced263059f1d1bee1)
(br 166
(packet 7 7 11 0x34c6988b34d1ec32764eeae34c2bced1eaf093cec1f5daa78e1276c0c9ef3571d623a93d2ed36b29875bb54f47b04618e13ad9e47c76acc2d53a246a2c3a58b5039c7527a5c7ea6b718647c0790f29129c9f069304d64e93bbacc2b96e2dcb5a8b0e9622b271c25702ccef27608952ef27a8c7ea6df)
(packet 7 8 12 0x9904895c975089f25d6ec31359582dd064d5831d098cd4af29a585712760a5b1fa9b7c4982ce768757810d674b08367d4c5264e297279d84a965a8cd410ceb93d4c8e870a56520af49a1c5795e6b4b2094c5792e47dd68f60843049d4dc21076b7595dbf57))))
(br 141
(br 111
(packet 7 7 11 0x1beb371091559ac488a1891a5d955158dce9314e056b9d265f29e4e60ca8856d45ce930ab2bc8d5e50c5566aa2891a8c8dd68d060dbe3a2aa595691d618ab24f1f29d22b723a0b360a452a26a9129a24d222342370648a4f02370b30e6933ba3d5ae1)
(packet 7 6 10 0x30c256af9398a9923a48c9393ab4256c339adc415920ad4cdc5c211547a548a8b769a7cc961860b4c21d5ead126c993c2c53867d5c2d6b74ec9c5354e0b7a69829d39dbe3a058d552a2756e60d344ea652211a910b8a1e8691c9c315662af23929cd5aeb))
(br 117
(packet 7 7 14 0x5a8d129a0c95a3d1d04e85a9e429d42409229da6a4b278e8162d353d3656b71278e885d2c85d142763b27418ab8d193a749548b044b8c1b784ca34b7538d18a80d6b74ea56a79385aa0c5985adde871d8fb7c4d63e48c23e8614db8a35be918a94b42c4383c9cd6e6fd4c9a86b6fc8cb78439e54e29c53b14b50dfab9d6e247c9294e3aa74c105b96d3b5d8ed0e4ead)
(packet 6 7 10 0x12d24a494e627452d434ea45bf270ad578398832bdbe6b93c8c2bb6f4995d13f6f6992f22224a75acb0c5aee33112ee1a58d314b47abc60a4ae18a89334c618b5048ac69b2b69ade4f0b))))
(br 130
(br 117
(br 141
(packet 6 7 9 0x61dbc96861cf7028d09d8ec2c30ede85b840e6c3266b73a44cca76189d85a170349055702b73991d6f8b785a29ce72beb7d56cab72de6068a1cac1aaa350b212be0e735cd5be33e1f51)
(br 111
(packet 5 5 7 0x544948afa9d075515590c744e860ca491a87514882de529d8ec9d0f)
(packet 7 7 10 0x2154e8343c476168f2de28b1d8584ca44ac8b994b964e21f490235ca4d93d469a24e276567543e4ab710f92a4e24f3309b34ae6ae1cc11ab7368a9cd6ae4cd2327a890f15593d0e42c10975b8a892eb7998b787861c749495d8ecce163942653a910e5c0923b7a16a12aa30cc613b1d244c142d6f2908d4898212948ccd3bbfd464ee9)))
(packet 7 7 10 0x72a34496a224b5193c2c2ef536f95315160c9e4a57438667492a69dd469b0f030ea28d4893d2ef2d4ce2e26630572b72d60dfa9d66ee2a33b54d33a6c9e1e5352b4742471d42c6c30416add2f2785ba445dbe47e4e242df054686df8fc9eeee7))
(packet 7 7 11 0x1438fab51d2632528a14375ab6631524a456e2115a4bac92d3c28749446e34508fa6ad6a188adbeff31568a6d465652cb5b84a796ba5943aecc63b3330620c50a1da620c498c34b9d69d0974989741b0456870ab66221c9f88b4c498837581dc874ea0c21d829f6994ed6106275869709f25d8643b4d6f27)))))))
(br 143
(br 83
(br 145
(packet 6 8 9 0x1050a2a97096fb9c37d5e13b5503ca763a5dba4468c9d5cabddd6fa1b7e12eb08ea866a28a1fd6e6fdc5d20e94d88d6fd5dd703)
(br 117
(br 170
(packet 7 7 10 0x3c55e3c4fe2ec5da0cf34326a17a2f51ac304ea0e86f188a144e861a75065d94b1062f6a22ed5e1874b4ed0e2208d61a7e36990384d72599888dacb7ad71d0f18e92588ddca8911a687cc450e90a34535ca3c55ee1a19a6ad23a129c3848a1c7ca36ee533062369683a189aa3606df)
(br 165
(packet 6 6 11 0x13b41892844bc6a31da1ab41cb4d4a5fe30c20ca6b0c5bc18ff4334e3ae905864f6b298b5c9d8649e865144da755111d92d0c4eb4de3111ce544496a224b8f84d0c5467a46c0e3adf)
(packet 7 6 10 0x8dd0c4d6061114fcd42d6a31d999350b7b9e2371056aacb71da185dd0c2ee876b1331329d37ee21329d95cd4959519982268adf07f88a76871dc3bc44d63604ecd666f18883dcccd356844507431d2d37288326669c443e66aa6c6e575f)))
(packet 7 7 13 0x24e234234c23950a9b08524885a89566649c1ac5e6d6532accd762b4a5ba4e557bfc768e92365bb0d1d08ea6e5f4b12776a13558185d95f112b44cd7609f63d0f06e540c49d765785b2bcbba5ba5fe890a5b4e2e0e94dd2e0602eea67b72b54729c2356132f7f8e70ad578b770c5de31513382820d6e56d543feaa2dd0ee508eadd72f181b3c638bbaa884b7dce277090b7acb0e36f9)))
(br 92
(br 117
(packet 7 8 12 0x91a9b4b4d49193388a9b2b0ad6f8bd4e8950df70a844a933a68e16fddcf63053e04adbf09a2c8c40ea3354451b5700f64304e63bba5485a7430d0a5687fd0d2a3741876a34a191d564ed4d15b592661076b1f8f13dcd51b4fc9c37e562568f619099182d5e20ed3aa7cf71107f928ab2229d319868f252234ed156bdaaa56df096959939548d54506276f131ab686e7)
(br 145
(packet 6 6 9 0x4cc5baaf0f2524ceae978a4c2455dca26757b893517199d5ea34f09eadc6fd5ee34574c0c8190b0608c14ecd6af03a4a2204da7e0757060b1cafc9d0e12ed)
(br 138
(packet 5 5 8 0x394769555b90f9ac0c14da4a42d5385caff13545e922770f0df95c5eb2f1)
(packet 7 8 10 0x2bd5b33047b4daae5167a583861e8f828d584bb42674987815f4982c3dda15b3309182ba4e57f9ec23b494a494a0ae9818939ec1ed5f51136415d30315ad37f88bc2452e4e52e1e8312b999cc8e89a8ab21eab77a4a530376b0493847ab57609b2850a13f113053a5dc15d218284c3c3453a0b546d250960c0dda2d424a834eba426e3a0f6d349d06136e987a1455e068ba3c42840d1f1d4eadde2cf))))
(br 146
(br 117
(br 147
(packet 6 6 8 0x52c9ddec3e69761155a1a677717799a969dd9c5566a2aaf19d91d998255767f0f93ba0c88a1c446aa1fc30696778eaae876b)
(packet 7 7 13 0x8f8e93f331be78830355a8cd559444d252c2b5c3557c821566ab266a1a845595e2845e8dd8a69a763a3c4a1acc474f1c1b4d3f571234d6663967648c8894d12d91921859dd3528b11aad0eee3b467cd51126ae10acc2646304aaa1ef19addc9a83992d56b86aaf9aba1c46d8a1f32d4ee96223511510bdacd170e57413b093bd6488dae971d07fb9818d56509fd0b3b852de29d88d5494b9686e7))
(packet 7 7 14 0x37d1d2ec879274ce3ae93845b86a8d55bc265e28408fc0a869b0930426e9b518e9439485b80b739ac69b0997a52e543dd30321630e061c3051597094993cd61e162c3728252c14dc0e3aed11770a4e8e90f17623b516fa4f43bb81519ac3d0ae126d9e10f57bb4b0b862af126a0c3aad66862b2e11871b18d9ac9e1611b4b5bec31be37d6e37caaa542763a77a1c2413ac3648a5d6430e875d8ec9dcef9))
(br 74
(br 164
(br 96
(packet 6 6 9 0x1922770929b33aa89d955709aaa6ccdcaff1091094fd55c250c879767b1272a9c29f4c846ea26f58bac75a1ea5875a0c759ccbbab8c0a52eb15787a374f2469dc250e2964265b71153abc3e4ef9)
(packet 7 6 12 0xc7206c91cebb1223c55e266af708127acbc4aaeb08baf5e2af22e910b35790ae1a1ab482915789ce15a55666f175953286eb21232586e708adc533277cc6c488ed3d873a44849ee4639d6630c30d5e5dbfdf2d5))
(br 200
(br 136
(packet 6 6 8 0x5549d8ff1817fd0e4e2564adc230dcaff99d349d87f9253b998e78dcf4394a1b04cf19219e7572ccc26679a58c3aabadfe2bde345)
(packet 7 8 11 0x7f246c72bc3c4fabb0f1999f23acf984870bc478cbca6c150a276eb53493be5331b24e2133d76873d4d170e197c55e24b4285ce25b09abc8dd649c426aa109aaa66972d24e2123ed0d422ab4d489c33d7cb7c7f876c253b91884bb5663fd0912d61a7684a1c968578f5421427f48c9df2d50e1535fe3fe0a13b0739dbfe8ae1848a18eb9ed5c84aa612354dbf779ea76871be43e7a96c9df2c1))
(br 182
(br 115
(packet 5 5 6 0x4244c9096f9098dbe4589536f8c38dc543c686123356f93551622eb)
(br 99
(packet 5 5 9 0x39b96669abfc44426472b047b99b85fe384589eddb4d14d849e315)
(packet 7 6 12 0x4d49ab5475a67111c23e586579d6df1fe81cbc3b4a1be6122366fc3dc2182d32bdfe304305f29d2229ab7dd7570a9cd53ba68eb4ce2252c43ea735223336f903129758aad0df32d037ea70f708b57f8df286f943dd7351095469a4453575cceae1d743111619c21113ad0dd7350f182a2333bba1c19f117290913570cadda33c8ab7de317)))
(br 188
(packet 7 8 11 0x14d127b5cf48d88dcd5ce122df9386fd1415ad35795727b1b93955e222ef1019ab55edf0ad7c9d71b70d643e5823050f698c137e4e3e443d7adf0f98a967a2846996aac170c24829f221ef916aeba693b425aa385451ce3ad8270a343e49aa46eb439cf3d2a64f44adf335b584ae6af9a6c9dbe13b78bac1cf539abe637510a6d653b8d88d13d535fe78b866646c7fcccaa8f9a8cd64f11)
(br 80
(packet 6 6 9 0x78a0759073cedd626a8f7cc6c39ea63b6464269a49c27b0f43c8dd612d49e7b7124f597cb7c3fe9a3b5662b32d46cac8579f491b8c9df2d50a888794a65d643c245d77125309181a6c9df2c1)
(br 44
(packet 7 7 11 0xc1127385834d2aa3ae8a11772d1439493be6963960b4d08f578e149dbf55c0c444b50e38511aa875c0ca1943c0c9d09a6ca43fd5a3fc27b337fe041beeb9abc44cdfe2ec61935d745889291d7450ff93d361242421377a1cb450e4f4d25a1aac3939cf3d7cdc4306067889eb7cc311b09212e71356f8df6182b5cf71a1c9df21e3814244798217791a6b3d177116f88d56a1c588b56095a286ad6fc9dd751)
(packet 7 8 13 0x1c34d0e19e857b7c8bcee8a574395ff4d0eb72d149a9c230ced37e4f55c0c4437caf9e81f2ffc09547fb8450e668dcf4788555ff8193a3675cd40c7a1b964e33de275d16224ec75d16137102b4aaf9488bac6d4588856bb456be5c359048b9e0a0a9d5d5f777888793d70a768742459e6a37e7a2b2e7a1c9df24d42b4f65c5bf3d24616b119ed0cbb8789ecbd438aac445aeab1b9a905d751)))))))
(br 65
(br 164
(br 161
(packet 6 7 8 0x2362e7c87cd2dfec707cb850e93aec3b63a7fa1303087ab848b0cb593862acc7c8f9aba1c96aab27609551cf6b07b7c932b515552e4e73bb55aeb)
(packet 7 8 10 0x43e76ed40c54e4e2075f48e7a3ac87be67616a47612eb2965d862c8dd6f9abb04ab8f91ceff5d8b1216ed69852e3b3d81b54a5887d4ca648c3ae4f4b45c758b5a99099194eae277090d384b0485baccf4790324e2133d49ca31533c8487d2768d76b056e093bada63ae474b09e8794d93d4cf6e9))
(br 200
(br 161
(packet 7 6 10 0xb70b6096be532ffa5b1c9393622eb33e4b61e317a5b7c3c62e1f2e11f3274caec20b2760a2b031295993a4452d0516472db887cb7caec46ab57439571593c894e0eaf7104ec75e21fe99aaddc3fe96788c3c44c1aadae4e3949d14530b7dceeb)
(packet 7 8 11 0x70c8c8bbc449dd6ff060ad5be3fdaaf91be0e16fd869645c75c8d53ab90b23a29aed858264f7117fd2c3c566608a8d9e9b539396752c85855938c747882c9d6ee922e3c6a6212c13ad4db3b7c75d5e574511d5b9ce1718e9c2b71be3fe2f87a58ff1ceeb40c5ad8327af8f937c7cc24e108ab95aaff2224a4f96fbaeaf3d1d62ed0f298315d687a1c1861ec718f174785364f0f34d6f3b))
(packet 7 8 10 0xaad44424eb4c93b211da75c0c22b176f905a683fd8f4b1ce3e5e2a5b7c848df73bae872b2be37ea645c74bfc54dbe2a2ff6abe696384708f994b7cff1f2c70abaee52eba1cb4a98f10df709d70f0e96fc0eae1e311a28eb1f2d504ebc5d670b7ce996cd431e428783adcf6fa19111ff1513f0f1ceeb47878c3d6f3b)))
(br 38
(br 116
(packet 7 6 9 0x8ab0d091a6eb26a454eba59cf270877581ed02992c5aabb09191850c0daa2765219eff82b9493a122af27162eb15791c248285bb4e762de478b1d83b64709414a70f20a4264613ea167893b0dd61da50d15831d)
(br 106
(packet 6 6 8 0x8ea84c10a1a683eccd82ff1fee704258303aa8b118250c0dca40c91d2d278ebb44b64e49caf2edfef9)
(br 96
(packet 6 7 10 0x99aec8e85ddc2a6ccdfe5ab9448e9a9492914d99bfe4e8ebac31ae1030c8d4248d1b09628eb07759c3d6af90a2c8d0a8a84cbac9b5a88daa8a5aaa85d163a26dca54c9d8a1429ca15e775ad361eed)
(packet 7 7 10 0x8183e5c2c55de343e6965da07551f23e5d64cd09438f96383ad42c37390524ef124eeb428849275992761be450ce716b277cbad331b14d769f207b5abb4f90f94c90a91aa87cc9d038e91b21221d9e8ac0dca186f923a18684a8499b85da7cd361eb7))))
(br 116
(packet 6 6 10 0x1052670f1038784d90f7694517c9b042ed0e2129d26ce6cf093aee6a3c677151036183965f0384c8c2f67a7288ed2cee23a77ab8aba1c69a7e4eeb)
(br 106
(packet 5 7 8 0xb723aa10a144982304b18abfc91b9c2129b8189b2af238e93eed18630dfef9)
(packet 7 8 11 0x9172c0d231633b093d4ebe9d83ccec49df35387a460ff63d5407b2cb1ddb0f99838666e50ff4f9622d7098ebac9ea663ad091371d81bb421c62bad6626b4f18aeb91be6aec12161cb0930e060f9a5d547caed034c884be44263aed1fee560cbc30e5e455e27384256e4b64eb309d2865ac37c83e6bf27055666f19ad5dd71b)))))))))
(br 167
(br 127
(br 124
(packet 6 7 8 0x50a45832914b5dcac24c5dca65e296bb95bf4556522f3110975dcad2fb6a932d13b043ca52b57498546772d4c5aa5ac4bcadfb0f)
(br 115
(packet 4 5 5 0x95a4cb7a974312fb9aa6bb0ada185ed965f03)
(br 116
(packet 7 6 11 0x81a1f6745c3d8fd1ca8d60b1c40d4b09b8eccc4ddde5e2533345d0ba1a5c87899c3c99a5f694b84dac48e91d9aa3582094b965b3367d24309762ae6388731ca73308ba35162744fa358e5da4d03608bb67ae461dca40c4860755a694b088da6ab2f143116ad2451a1171d4dccd2ea7)
(br 114
(br 96
(packet 6 5 9 0x1772b4bec6730be0fa97173175d826d722b6393b22e8f12f5787a4c4ee5f0300fc533ba2eae286931cc889652c5c2a1815f27574d94d8f33)
(packet 7 7 10 0xcf25f0319f3325e9584e9629794bf4a4895a5f6929290850cb52fb48fd2e136b929c31ede5308725da6bb14d50bf662d522226669a1453aedc24ad294bca28e11aa70a4c7f4d4b929484266fd5dcb48bb4d9e126b909d53d0cb3911b2a5e6a845142e108ba0eaed3588fc5951196933878e14a49797e965398ab4aba1e2ec5db557209b6aae512094a56675767903256cf2ed2e8f))
(packet 7 8 12 0x1924f84fd350a0a75d214ef5715a2b50aa72564ce621172da4d830f2569786284fcccfd42a9cf614f11093b7a669998827c58a54a73317221f514aa4d82c7033ec72945dfa4cc45d2ab122ead60b4c27d824194e978a2d2499a9c34d42857e84cd830f0fd58c5c99a9d5abb13e21f29a4822d5b294a897a454e0c1abd2456a9d2625efd11748861d5b2f2fd24266ad94a55a625b1121e8bbf50697)))))
(br 129
(br 115
(packet 7 8 11 0x264ad172bb15a9112554686a5cec8884191148ab543bec9ca1822d5b6915aa75e8ad324a7212bb4ccbc9a9254c876c95794385caec928735bd3e15ab94950e6b183929729b2888718a3f6e24249b4ccc43546ad45373b4d47e2eca714ebd97820d730b18a3250e42ca71ad1641925bf23)
(br 147
(br 116
(packet 6 6 9 0xbd0ed97d2427d864bc82a44c353878cbc72a9d2f4d048d365e2a2930875cd566a2e60ac10872ec0c39ec6d0eb929c7613eb913e3f13e2e469a9c7f2f1492e351a28d520aa7105b8ab2b99ec6cd723)
(packet 7 7 11 0x534a6945aac446094588c14099d8511498eebf2f0b9358356926b11198a0c7e2934d133398d77f97843e2c9896558e926b8dc8c262b956842d162249413a772aae5822468733c4c45cb3ed61aab9919ac1cc871d860c25a63fab815aa7b5d5686053c26d26b169c584ec244fae4a735c8c63d565eed1a614ec314e275fa97a68274a78eae59e14f3110e29cd6c34c8d3058a15234d09948cc55af1))
(br 111
(packet 5 7 8 0x26b23091b06a2ad041ae64690c3c4d9315c93355c742e53a4d44d4f32356a1ee921e49586fd)
(packet 7 7 13 0x5c83a646b94393529a98cec5c937231fd5c54e6625c54582ed136f18ea3c3146e23abb47848dd3633f83b66b091e2b9ab878ae422f16069c25d3230d35cb3cd622d375724617b23428c30fd91a44bb4c9fd4e15a4ccc42ee462ab235cba48e97644456cc4c15c83aa7d36ed638c91761a6bb749cb090e65cd3e6491172b0c34d1e2db3b76833e228578c752f2f))))
(br 135
(br 124
(packet 7 7 12 0x4bcad3b46c1c24252f2b9a829ae147b067626a24efd263573f8df5dc8c123ab95e6b2b087abceefe830e19a84c6469595c257599adb6ae2ec2af231fb2b3f977770d5948c31868f37cea4ec6f8f7237095d2e2ec7083faccd39dca4bf9093849aa637fabc8c4ee631b43848ca75709ac8eae26357bfa1e4e9513b0b39a89aa527f91d5d822dc5f6534b7e8e12de3158e5bcc449cee3749)
(br 120
(packet 6 7 10 0x12b4cc8da5603f9e642839d8b94942e53b05023e0a7b92a4f4999d345d88ecf4a8917297597e9bf3523b3b3facc46c61c5dc215ab90ad55b072507792b863a4ac95bf4b3c966b31)
(br 126
(packet 7 7 10 0x5dd67092573126649448d2452666a8a558224f4b98b8420ee23a4e16093db48958950ee66e1a6824ab758b845f472c96976b98ca4a5892c9dd213526b4ba8b05c317127162e19a9270b193e16625c470ca44d5beabd4494837caf3570a637f4a81775170cd460eb22dd7d2ed8394cc4596eeb3cce4b23)
(packet 7 7 12 0xb3133b6a931d49c95a662676f918b8cf582b90a69292ef519ac8c93cac2decb3b3f860cac4a55160ced26060ae6fee925237e472524b4d99933135ab8df95a76b326a4adbe26658caba4d339adc57222f752d535a4b04183355ca9217599d25d2106976fc8c5243dae5822c5aa2af230a1589ab219d870c8cb70c9c8ca72799d3612ed))))
(br 139
(br 120
(packet 7 7 10 0x12752c0e156aee969392798e0c4765617d93d0c16eb58ec6e6209d96ac48d97392c7424aa18e89558b859e0fee124a2dd071d042c74b135ab44c8386d7255696a4aaed6751169a284bed345b18c30bd5acc6363f6960d14492ec31d25b93156b4cbf9455b9698dace4f0b)
(br 126
(packet 7 7 11 0xb6d2e12bb1635d888da64eaf0af49f0653841c9c5155f575dc8c0b1c8d4f354895195ba48492d25ad518711a88a689edfe469112348963090a7b48b19fe46c394b94306569ea5250d1baf92b26a49636bb25e5a1cb294bc2556225c11a83a494420d2ed356b044b8830615dc955a0fed325d2ab3a5850a1458d7fb0abab11351775758d4e059ac4eea192d442a345538ad4acf646e1)
(packet 7 8 11 0xa7272a2172e54ae5a257352d22d75972cf64ee9145959ce26297d8c4bed2a6a62d385a46098c9ebed307391d2c6394b6aa0c738d52dc35506b307f938c1dae92c1a5c7419ea76992918e48e4e29d2f316ab94a58d309569acc2ce97236a923156509354be934b60aee12ed)))
(br 133
(br 147
(br 92
(packet 6 6 9 0x94ba41c369a5955a68b4aec446e2274b1c951141d2e6215e5d9ec2eed32f0bb98965a8b7e46ed04396f674e85bab469a84f64f843906d3678122dfbeab662f1)
(br 164
(packet 6 5 10 0x169236596d34b17f92a9a978be8bb98c9696738b885dd7569bfd345dcbe46ed25e18da2ac71b1c32f9182cb8d3dc952f46e96f92b2237637cae21a69f16aadbe8a2bf6d2f1)
(packet 7 8 13 0x7e9bec30e758a4427de22d6d22ec6fd8e4731129998f9029b56df591057c9ce78a466a3c42fad5594fb690e74896b23988f91513c6b22a2f93c5233516978923257697cd145792315f55708306bb43dc427ee34b7c9512bc57cd5e276c445db9f46951517489ad6458e97317e89ad44a2da44ae0aaad34b198731769450a170965b19934b415f325)))
(packet 7 7 14 0x4cc7887e9e2913fadc4cd4b7ea42296445c2fd266f14a870d2c7c9e2c9a4a5c30c98ae68a20c45b0dfa3c666494768f198cccaa94b297319082ee96fd9181ae4678ab6677743899c8c61cac30e56256c325e2d3432c72b5dd8699abcbe485076d4b84183c50743495371d08b4185aa6c9d8ea56c31554e84eccc2f63b3178ae56edf0f15c8fd13629743789fb316f878d2c7ec8d5ee7))
(br 141
(packet 6 9 9 0x29ca1c744bc5a69a599fca793820a88d35235515a112b94e94f1d5bbc42568eadeda296426d3434c64a21c4388d29c8c97a4d4ef9)
(packet 7 9 11 0x26e7626c4d90532d509f93976e905da1d1adf135578af6f976043d0d356fa34b7848a49ac132958889121d5a0af24a55bebb93be4274e6458a2c2576222df25a4f44450f6f9383f37c15e7521ede4dbfaed2a2b4545bf83027d2e12bb9283ddbc325422629948b7c55d764dabd4efd)))))))
(br 149
(br 127
(br 151
(packet 5 6 7 0x85d36435530e18c7398e93121a6a9ecb4b135212c725d270f)
(br 161
(packet 7 8 11 0x1330438b87760d2c29b17094d7dca1f253c26ee93a5a66970e17e896d7429d2f09498b3a9c2ef177ea4e96131afd74307360b93a9e6eebfa4e66c7053c245e91153cceee14eafb3bac758ad418836787ea5c5cb448ec25265a4536cf4b21355538ad0e90e5a2853a742e89bba5ca6abe7a14f6b2d660697675fea25a429aa702bd039188d96ef4b5566727)
(br 71
(packet 5 7 9 0x1270f186af1d6e713327870852e66635cb055e09360d443f5d34d87c5c3998618abb42d0697)
(br 61
(br 153
(packet 7 8 10 0x29ab58b48e56ad36bf7f2d629aa5b1c75a5ebf8704cc46961c2952d2b9a68445cac706350abd4e4bddc29b55b8829e22e1536ca0a77090ea621e2cafd2234da5de561bb870a545dd764155f72a9ed603587d3414f4d82dac3945962305a6d7eff27)
(packet 7 7 12 0x2ef4b0a6b1e1e2ee96830e74a8bf9cc5cb1caf1ce4b98fa31ce2bdfaa7498c643cc71f2970bb93951638634bba449d760aaa7a6bf5076315e10b41ddd2e12e831065c874a0e16b5939271d624e4f1153d4c938c54b95e49c49df2973ad4ec3))
(packet 5 7 7 0x7eaec33e770f1863993b29a54e62fd2162b69a67ba5072722229d5a6082c52aab176a7709d333)))))
(br 135
(br 92
(packet 7 6 10 0x55d1b354a41627994adc2856e4d8eb3067a142df2aa24eaec19abb4496b2253354f5d616f3b02dc7bc0cf64f5974c1407b9ec15d26f93b11e6f892a3cdf8bcd46fc9cfe4cd363ac2162f1b13655b7c4eea299ab5c2f1)
(br 146
(packet 6 6 9 0x424565c25664e27c2a72370bf47584cb3dc2f1a8cd499899c9c24f81a8b85e34d165247517092f0a6d9ea335788c10b7978779abf6134b)
(br 74
(packet 7 7 12 0x46c4d5be8dc2448c2ee6adf162d584bb41d74d4bd76a592f6f8ad1274b1d6bb176dfab81d6a2df12257aec60b3d2e5dc6a9ecdf93be4455c2263178d9174bc3e5c2989d7356fbc41869f7c845e67292f22c74b8b94d544a8b4eff35708aeca425c2eed37f9ad442a2f99a95794cf6124d44d855e5297e446f4b2d69ad44097bae44f212ec31876d50d3662fd)
(br 65
(br 191
(packet 7 5 10 0x4a45aaeef93acf1157709170fd49b0c302ed5595ae1a6825cabb7caef91c2f10c745dc222f8384bf6a3352c6346ee3f62e0e7670df4bd8d8637cbbd5c49f07638484e8df4bd9d5775cf449dd21d697ab8571c31747839bb56f3b)
(packet 7 7 11 0x2dd8a6a85bd456af945e9b310e17c84bbe6ae425aa1776755dbf351576096f3b0baca409920ad5f278d366216f770bbd364f6354c45e4e3e61275d5e7a61c3862e8f060c25dab70e18b884bac93bc47e5bd5e7791))
(packet 5 7 7 0x1dc98c5c788f19888bcc6c61c32f0c7a8cc6cf4d2ee3e65f4b25f3b)))))
(br 139
(br 120
(br 168
(packet 7 6 10 0x4748e849bb51d56cc44e91b09d31b4d0a1fd1ecf0ad858956796215b254d458a5566e10938e93215aa72552e26a11f4d8ec9456a5566af0dfb18dfa58df07d6fa0c8e8a79aa5ed24d426a9d4286fe056b71099ac9721274ba19fcb398912f7fb1850d2efdc3d169a2642656a9ab7e62c3)
(br 138
(packet 7 7 10 0x11b0579d5874d25e4be96e11c22b5a615b4349430d0bb1b7c2545ed35032f57d142c44d533695786fcd42658658d364e2bca7171a5893e1e8ab170d842e5da0c397a64df9acc424cea2543852a5ca15be7485caf485a3657a551e46c74a0c5ea9c2c6361d55e954c90b0d353abc24eb185ae55b59)
(packet 6 7 9 0x263830dfb18c3d154bbcb844d69a1be69d9d43187979fa18f41cc4976fd8e8b0b131476861e496b7cfda2842b0c28522a730a3a482a26d298ae69b33)))
(br 126
(packet 7 7 9 0x11b3550b7c29e6a37e9aaf29a9a93588c9c246e59489ada494c8ea2354286a2df4a94f0904ada66a8a8df4544a6af23a189acf49ec445392a57561b1ca69614b4acf68a28aad14b61da49683965ab1171a2a36c6c11579a971a2935186dfb1c8ea2e1)
(packet 6 7 10 0x5ba4424ecfacae67a99ba41c25362327828951833d0a2d8dbe17253966af230b369891b7d2f07f9787f6f92ec64d515938a11432f106b739d2e12ed)))
(br 115
(packet 7 7 11 0x98bf4262fd618c35ec6c5c853be55e2bcb9399d60df9aabc88a4a1068d6f8df26b1553bac2e292d455efd91d5c1f3151be1fb35095a8be4ff316194375d7c186fd988c327c4982c4ff6561c95f20acda6ff4357c50ca1861e0d3a4cc956e7f1da132b58892d92943133536f8596871182aedd616e6fd4e1727)
(br 147
(br 133
(packet 7 6 10 0x1610b78289378d34126b978d45551a66186fbc6662d335a6830ccf1fdacb7186dfa2d9c78896be43e5bef19a83a60a78dfc3c6fe2670549882aed067b010d06f137b7e9b6305b9bf4da28e10ed709ec1bd06df4a8df1fa2ab333d9bee1928536aaed0f66fbc57353)
(br 117
(br 130
(packet 6 6 10 0x534acd0c92a4288de4ab8ed60a3630469ade7655c8889f2cd82bba1d941f2a75b982176b513e2ec50b0eb2b974cf47484cd36421ec5febe060a56d3770254e769bbdfeaf4d50e2333)
(packet 7 7 10 0x20c0b67927b5f53adc9d8a9d0cab977790cf5a9bf914a8b2d0d3b92cb437d665b87b37d774b2ceaf89dd7c13b4341e0cfe25ca1a0d9e444b4a6a24a2766a7988a7e660d73313d69c6c8313541951106798887f8da644188346d3ead1065fd5fa8a367b37d4ef1))
(packet 4 6 7 0x1667f29caf95f07f3c977659294ef9)))
(packet 6 7 9 0xa8a34a1a8a5b88d057468cc214867b286afa0e12a70a77c80c3b5d15a7872623c64237c5b5f278a5c385fa34de2c7a2d8e172f))))))
(br 161
(br 127
(br 147
(br 83
(packet 7 7 11 0x64945535cb1114513a3172a3ae922a25f4d5c8d513eb1b85314541f9330f76b98a2ae5638545063f063729c23850a47456b857b774b850dc4106b588d444a5d21dc5947e8329a7b88b95d74b109a69514252e0f6c92b55e4554d728ad24484848a86d34d13acf748e105ed24aae91293295da8c45d755)
(br 65
(packet 6 7 9 0x13a629311324ebac759ec97b79ac43a620f97ec248ac5d8e2b418dd2bd4ba4c758ad0b531af52ecf)
(br 92
(packet 6 7 10 0x8575ccc41431d8d820e599a44f6af0c11c27b99905082cccc315bac3a612c735a7c56888a35d22b5c287060a749e3a47293ac16387b15b15063238ad43b055e93)
(packet 7 7 10 0x1d6395639688ac255d14d84dbeaa6b22ecf129c192f17db7d36ab331559da9a12fbfade0eb60dfd634cd566625e2e5f07b06931a5d9e304b58c1dc69b114a44b9910eb3ad5ee22bc9f72d2c94a9a4a5d755998e51c21a47d72b1c0b64772abd2695))))
(br 153
(br 114
(packet 6 7 9 0x4d8c622b9757a9c172938e9558ab1c8a95d828545fa8b2be971723a4155f082a35162968aabcf7775395106164a9b112ab15638a6c14a68d514f11b498fa8d2e2e55)
(packet 7 7 9 0x105253551558aa7c2be223148aa553225582c90a625a611991713d1645c458f6950f645a9d2ead129b1917111a6982b90b8d3696a75685cb048594d84d55058eba48e88eba6aa30ebe10b88a54222a8d2e3aa7bb8172634ac4529476aeeb))
(packet 7 7 11 0x29ca49698ac2457e7a0e961d7e523a415ca5271725b0b049c5d824b6c61298bc2696193092524265e8bb962aaf04c54f4b97813f6d88c2e5a2174b14b98c544184ac46172dae8c906b60c5458e5b2f8492911594d2e2ec722a25d5d969152cf2d85bac0ad73c76621d6e72cf6b9481d2d1426ca3adcf299d92929a29d2ee509363b9e5f03)))
(br 139
(br 120
(br 142
(packet 6 6 9 0x56d6411b33d0b599ac2d330a69fd0a24e5cd35316f8a12f4106b5a6b0ca6ae56e166b55155a0af5999f772d652d4e0b9a5a74b7b6d364b51)
(packet 7 7 13 0x4989570af46f824d7b4d93bf41be5593853c55c3330dfa2945978971152ad166a266630b28a5362a444a288b0bd6f9176376cc4ac8833c885b7ec7155c824e2a85d8d5e24ab3041c2d173170ab4a48c39a89ac6e6237c29dc2953f4acab62a37c22d5ae114ec399b24254a6c942562b2fa290b156df444565daad5c849b7c58a6433d427525e9895192ab5c2bb))
(br 126
(packet 7 7 13 0x6fb9c55ea32324637cd604bb066629c304e5c0d36528ad2c28576163834194f2348c9c24ce7598af142df648094d650aa7a5a5dcac306fca696132b31516ac8c4c9624a646e75d9351cf2929d92029d8697a5d342acb194c8dcb091be30e522362a99885a84bb29c468911494683ed25225156b0449885b252e162835dacc2eec63244a57763acc56962a3710a79e872d44d37714ec30bb59ac646e1)
(packet 7 7 10 0x5d9235111d1ca58e3a7f23adf8d83967b1b93ba451417757d25771547696182bb182e10182875dd151a73c9e0a1062bab8ae493a0d834b045ae491abdaae5058b54a88df50acc5788d5c9672ab069649c93b540d541a671adf91aee12ed)))
(br 147
(br 129
(br 130
(packet 7 7 11 0x3443950a5ba9c72a5e9a3958291011b8e90eaa8578894bb4e960ae4122b7122106ab5da64864744c810d3e99aa8ac318a72222ee43bfa6429d56b7aa9153a1f41f93ee90a8a354e31addca176176434f9dc48a1c8ea0d82eb)
(br 170
(packet 7 7 12 0x222e910e3c4e5488872126894e9144d3413a1fd0b1d04eadc86ed5cb3c245ca20c2aec6b9032d94828776b042e2abbf815188954ee4a4429fd5643222666ca8e98c7385db9d3233e2645db9efe551fa0ed610e3f30294aac6ba98496a2b7242a8b04b88c11da2b2dede24b21a8c46eeeb)
(packet 6 7 9 0xbd0be91084973293685ecbed769111a896f15a2ec914cd44e5bebac978b7bac1d6b1bfc442c76548cbd5a5159212142b3ca694d92e1e3af1)))
(br 117
(br 120
(packet 7 7 10 0x7f0e94ec1429edf11037ecb6b4e84cd44c3dbc346a7a88a8d86df6b888b19da0c61cf2254b5b882fe83c19ac544aa122b7122154f28729a9c21c544f679bfcce2225c839dab44b8b29e43a4df3fdfd3a2b43a69a0b7218e6a29d9292114590c442d5124bd4461c6c6781dca6695ba754f1d)
(br 130
(br 114
(packet 6 6 7 0xe92d44fb042ba85888b560a544f69a2765209d61ade42b907b888b8ae446a75d22143f87bb594c214915cb0d6ea7)
(packet 7 7 11 0x304e90a7219ec5ab9c6f9d2156992448637c749254c8e76fe365a13eed09f3dd1428446aacee106ab438b34fdfd82bb03fa64bd21849576a12486fa46365c836a641db1121a34254ca5ca15820ee538c314e43438ac29cee546de9f069538c10d2a73f8ee1667710a1dd6e5b18629d77219ad3e4840d6434c9bf51419153b550b56093a1423053b5192821adcaac6c8509f7489f4285556f5122a754f1d))
(packet 7 8 10 0x2d26b11137ea2bb0516925560c8c2b4ea14ead62837d5a4caed2a3045456a7b29c3a8c14a8c119f512476f5aa7c255da5a867a0c9e53ab492154524aac10a75aadc6792253ab53b7124a0a7a8ddc1fd062ad4e9d919250df41e0c94848a0ea211a4893e7760aee971d)))
(packet 6 6 10 0xc1e1c7892354cb1aff5118358f2e48eff657ca1c1be9524a20a5330eff651091327f4adbdf21fa20dbe6b050b7cb7265f213daaa55fa7f05798d534a9722122b5be951fa2c6129941aee46e7)))
(br 151
(br 129
(packet 7 7 12 0x73a925f27616ef1a6a9c1174b729ce2df4b14d538e7191a59ce373fd8c8acecfb09155145aaad36f61d4e37dce116cf0cf538a75b97eee0a5cc529b78cf1ba9c60b1c94b9ec633c72a442de62f12c6e79dae43b62a0d6c70a7749314265291b180be9973cc592129aab0492925a6bc41bf753cb9e3a9b)
(packet 6 6 11 0x52c5d8af2ed4f6f16f52dfabd0f996a6632422d0ae11c2f93a44ceef4906fd6549708e17c9e2954b86f8f161d556e182e1030c954217af15ca6c555da78abd8f0b))
(br 115
(packet 7 8 11 0x1211be3e61292849b7e621633fbac43830a91b1cd58731b7c6c1518eab48f2ddd610f251039ac2452e12f9078ab50eeb8d8c9abcdf2361ca6b5b8831071d6fbac0f71b10edf848830ad5aa1c9d0a2a9cd629d06df0f22365abb75be4a8925988324ff1b053b26eedf1beaf84bf64757)
(packet 6 9 10 0x4adc413541c251a2541dd2aad0ad15a574388d53a0df35524a496131d1595468a08d5395c24824a34862b4c6877caec11b55759550a7c7bae3b03))))))
(br 179
(br 139
(br 153
(br 41
(packet 6 6 10 0xa8c9d1d0b96090b172df0c182dfd761ab09729578e9270e9a892fa4c261eed0394e6c148c91abe4e246e58488d21e9521ecf2fe1633553c8d1570bf4859921d31d2ed720e99aae4a2ac2e18aa62f1)
(packet 7 6 11 0x4740e15da5d5e631d273126127275d90e1766aa1d2e45449dfaad474e62b0fda492d1e3458acbc5d95e25c76a2aaf31884a5ce68f070a5dda789458ab7c9191d12f5dd2491ae5da25ea752416397da68aa4c545ccc5e26b))
(br 145
(packet 5 6 8 0x5344d460e1f0976829e4e739c3357ed5c93853cf5fab7)
(packet 7 7 12 0x78874b06a335069c9efe1a66b12234c9378d36c72f11d106df354b7849291a629d87357e858c2414f3584a4efd10b1873d939571e28f9aa269a34c55cabae66a94c2458c4d4a65bb4dc293bf46980f3355cabd5749bfd822127fa3c948ff9ad8c72b4e2b4b1ca3c447a5e93b182ee5ef129b096993133f0614da5a4e932fe5353172b4e7a2af4b15772bfc122e911e5bd25620ad2e6c75997bc62b3b)))
(br 135
(br 153
(br 41
(packet 7 6 11 0x24b2700eaa1bbd464a042b064b5193891ba4276472f84bb4176af8484d6f26fd4494a6a305934970867d455322b2948c9499e91c2494cc50e2d74b5549ac94a9a5f4993bf4135a8c959e08739b3e4e8e84dc9662f1)
(packet 6 6 10 0xf111570e3c8ea3ca985c87391c9e932f16ba890908d1423b70bf497ba6920b170bf4df4a82e63b7723ae9076b06d65ddbe292ed3dc9484cbd8e4c4bb87eca612989ec98a3c151bbcd55370b7d0e9b))
(br 165
(packet 7 8 12 0x3f41ff577c87cbfdfb290dfa6aaf271fe5343c64a1dc5cb7d81b583e6eec79de9b514f63a11ec51bef9206ff16f1f21ed637341a0628586fd948f9176b7bf45dadf5791cc42daed3ae127c884bac16b814a96ba4be44a53a18572edab858a5424f4d3daaeb909114d57c256d4abe5aa54c1f35393a1c2ed73776f8425f28748c42577270bb84ad7497e891aec12756aedc2fd3b4a8bc64b35)
(br 145
(packet 7 6 10 0x5c8fd9adbea67b1824242c606997589b425fa1d3054243e65331a4895181a8c945d82e6dec184bac52612f917219e4106184ae5826064aed9ad5c24afdac8f924eb99e8fd1cb311c22f29576c269a0cf72c0c18379848cf2ee4e70bb6932f)
(packet 7 8 11 0x1fe2f3839ed5c7f032ae3f5250928ece61faf141d5c3c57234452726c1496ae530ed2af49609fa544fd929ec2447ca0d0e1f2871e32549b7e6b5325298849c9d7225c4c8974dd8c30ced9489b92dce9a1fb8b0c347dcc2e5264ba6d27a4833e6b1d1f267b8430dc207f61b842bdf21c2edb4c769297169298b90f15cda66a12e30ce63b8ec7b1fa2d5f21cd9e53a4c9ea72f))))
(br 147
(br 117
(br 65
(packet 6 8 10 0x85bccec5393b8e9630322211142d94b181a176b088a9dfe08753d2c53ceda609ac150f579194c5385db0453aaf0591a167b13adf)
(br 41
(packet 7 7 10 0x20a56a4419e47a9892d444e922f1999333baac2753b5fd6e7f050b7d2a1be9549412b577cc8c1ee17335682ae230572a1c3d85bc7482b96a6222871ac1d25912335a8a2305998889118e95b51918b72223a60a87276e52b5a6a7)
(br 53
(packet 7 7 11 0x1f28727c13b5693e879293b53c4414e416a687628fca993313287ab83966691a9e22105b2ccd53929ec4769227c09f78d4e8a9da9e222b454da6919e448e7755a693b13b20a9f999cc8e8bebc6ab5392adc2aa8709d8ea9e66df)
(packet 7 7 10 0x1530a781dac1cea6b594e7b085ad4a6bb6922ff031ecd353adc5db7c08767ab56a0f956a1cc610e4f9cc4454e21ce631dac7e073a9986876f843b0c1fefe7323a635b827e667330c23a7367813f354ad466653d5cf7a3))))
(br 129
(br 91
(packet 6 6 9 0x25c871225f0ed43ae410ecf2da9c6784bb3c2d5093fdfce611d39c2487072aad22a708553872a7612b9c58ec5c83fae622a68b4d14b7848d354e85d55d221c29da6917884259e9724467a9dca83)
(packet 7 8 10 0x730789ce9a9307346a1c488e514f4d49cbc29d2217323439fe11a8767899172265222e5ca9319ea7979ac1d272d344469a4cea2c18281a54ecf3a44767699b06aa0914cd35317891d5a54d4ec534d5749cb0508ed35124b99ef10e53585db950723ab8c11da2667323ab45c89d789ca6b13234474c27169709d3189302de1cf284e2c7613267bc52335a9e5e3f))
(br 127
(packet 7 7 10 0x29b350e169896be5272f0bbab81c329aacbec61064f8de20d9e5369cec29b0905cc248e79498c35380837cc2ca6d3b587b094ad4f693abd2c3a4e1498438a2ba6d6835d84c58695524e60d1aba4c2394ebb0b56787cad52aa49cca61765445dbe52a176e95cad42bceec305551ac357a9cf753)
(br 65
(packet 7 9 10 0x7c9db351a605dbf4f6871761315ddc47f9fa9dac2452e245a612d2da5cd3a5adc30d6e1721d26d4382466a870fd8c21c534aa6f1b8872d878ae4254da8721d4d5a0f9a986fb18dc17b4b10ef15c90d3adf)
(packet 7 9 13 0x1bf5316b37ea61a658d865b04cd3ec7119ec6f945a684f8c75c9ec3050edf29b2f768a6cbde215ae10951b8bb2450edf4bdf293d18ec1c355568e14f891048a76ab2f23ab7a4856cbc69adc61b7c2aa7b998876f8feed5c9ac265537092311578ccd220ed86060aed3e27da62622b582ed49b84c392869a7c262eda8a4c176fd99a441db0d2a4cc98a460935da845da7d823a53aed23a24d5a4fbc57253)))))
(br 151
(br 129
(br 77
(packet 5 6 6 0x14529b2311573ca4a28a77f91530573550997388ab9dbec91ce4ccea48d8a3049db9edb1d)
(packet 7 7 10 0x29dfefd42c172cf4583b96c8b53adc29da6155b1d3457d2315498948e758c5484d352339955109a6da424e762aadf39d5c33e228ad17163b1720e55bc24e61a709216b9b19fe618cf0c3859fa33d6e73a2c5da5c477312e30c4c5ff291cb1da48e70fe515cec3928e70f1a2c2cd35c82767fa44c373b148a92361bf54e6b))
(packet 6 7 10 0x4c5091fabd12d14f15a98a9b9d76639a6ff04fb4dc22db33a487087ccb64b631fe0adb1b84ff6998699d568b0b))
(packet 7 7 12 0x88bac5c831addd71d16e163258aa623f484d2454ea20a7b8bf697311fa31c2986aabede41849d73504dc0d8a40daa7482c64a9889b4ec0d6f3b91a16e70c105ccf50f11968d3072a6d82e90f969d5e52ff)))))
(br 151
(br 164
(br 133
(packet 5 6 6 0x97619ff0310363a2e31d760fdbbacc31dc27fbe6ab4b)
(br 129
(packet 6 7 9 0x15f16f3d0b7ade625f07f7689b0fe5db9d322df570f1b7ade9a8906389ede5db048e88ec242c51e9b30cfe0d6ff212915da5c162e5398098adce69dabbb572cf)
(packet 7 8 12 0x55c3e52691c6c918386a6cf24777398c12cc3b5c2bb5783f6cb4b1261831da9a47574b8bb10a4b87ccc509b6a4d8e07376d4c2ce9617b0917750b85fa30de27f0f19d88b4d90907ccc6129d0652c8f13aa6ce6cf5bc3ca589ad2e1e1c31b7e9e3171a612ec3a9818e12bb1fa39d8643d1d84a4e96ff)))
(br 146
(packet 7 8 9 0x57c568b57135a99290f149b1c0ca9d61ade970f070bf4455c30f474455e293a5c5cb185bb94c9398b726b635c84e9fd8637c0be492971d739fd37030c381881931242ed1faf9a2b1ec630c64c5c3e55e58c2069fb1a6e6270b1e970b)
(br 92
(packet 7 7 10 0x29a26b6f87a2a24ca2ade16f111da58ed16fafc8ccfa2c0c639ceff23681878c3c678a2ba647035ba2e73cf45b856af5ce6f85dc24a2957918bda5c0dda39cc77f8e126a52e365d22e2f5be5156f4d06b5b88abb61616e8b70ab5e331)
(br 74
(br 152
(packet 7 7 11 0x1ceff21281b248186fbf58e1771b73a2f631157f8cf81a2ee516f4a69a456970f1297f8918e781a363714b54f2e1c329abe3592129a5bfd1746c3f99f037290b09b81d5c26e1626e06c72be46d231ba76e729b17b18acd5c40e7a252fd3e6c74d0e12af291bd2c8bcee1f910cf81881bb43fd761fe076f73856bb62e11ba2dad8f7f)
(packet 7 9 10 0x18f0f0bb7cd1442c42e074588b0c1e363a2915a5923638f91f3154a61ee10977c9951273b53652ff11784870c2c176af73c6df21334528ae17884b1ca971764a543098184269b29212212c14b85da65cf157fd8433ea681869aec9dc3d231fe84c0d2e13584c5457be461c8dce10f84bf62f3d))
(packet 6 8 9 0xf90f91f3634bc2c4450a4c56f032062ab0b1fb17b1d34738e77c9db3b18db48991770b988ff29a7c8e116699aac2f0e09bb7c0d0b5b83fd331573a2f4b)))))
(br 139
(br 157
(packet 6 7 9 0x27ad30d587dfc4245262aafb1893166f1a58d53a61e8f1093c478b3da6246e91235cd343c69acf87adca891d056c76637f15958c55e31b)
(packet 7 8 10 0x98d36c6df1fb1b0c96f9518d9fc1fa3f562e19aa621cf350e17ecf51526226b1d05ccd63acfa8bc63757072bf6127f92524a192c3385fb77125709497fb04385e2182e1aba3715968a6b067f42c43c87bf5825247091d78c951e070a3b5159c95bf7710621f152b870bf48ea127f59839ceb711fe1beb5bbc3c59a7b1d49d5e6b4b))
(br 135
(br 157
(packet 6 9 10 0xbfa4c4e42636c70ed428d50b1a4d345363a0b540c7428476b139847ac572eb8491d020cb9b79fe4298d3459c6de2b7)
(br 165
(packet 7 8 11 0x536a31d17218ad1426af290b7b044abe69a5bc354dfa8949aba5ca894db7ade3a2134d0eb2b90e0eb2badc87c187cbf4e17fd5e53311be1bf1d070bf662077a8c240bb3da66a2f1075b7de2ed43c96ee3ac24b4d7595c4f63b7712984bfc23cae1ff1db687cc24eda4a5c3e476b56523e6361c2ed92a1eaf35)
(packet 7 7 11 0x13d16fa982de957cd36620f15cc767a534426a2f92a6f10e61cd9eeb125709097c82b4e6cf5bdd6879ad5cbf93d1bebbbb838576eb42433cacbae067c89b16e4d85bac6125dbac4dbf69b3105dcb9d1d46aaa4837ec6e12bc70bac5450375a1e4a2ee8713623b55b7884bac75841bad0f51c195c3ad0e3ae36cf20cd6af23)))
(packet 7 9 12 0x76c251d11d76cc47c88e9acbb988236ab6f1726b0834950ebb9abac0689ace649d4e3608ec96a23f551a2cc421e060e6b96f842592c7142df3f88ab7ccad15764243aec298a54285beaaae6df350bb1098aa4c92848d456f84c8c91909b7bae6a1925acea438934f9cc47563a8c8c474e6eb98c6eaee711eff))))))))))
(br 116
(br 127
(br 152
(br 142
(br 153
(packet 7 7 11 0x1372b69bbf49b8a98592da1854e6f0b2e343568a796b9bc2c606a653ee2fdaa9d4a58c75a6b6234ada2cad97d5252ca0a9c3237faecddfa26ebd2ae18d8e14f3ba2cc727d2c2ad1aa0aa686e507139827af153a2686172e74de16d503a9bd561d52d54825d5a2ad536d53c1cd264d92f5b2f8b8aac54a5cb5c3e6e3954ec5)
(packet 7 7 11 0x21e2bb0fabd2d1b0689d65e1a32f5d84dd57a59f61e29d1716f739ee3613790bad5713a4dc9bc2c934b014d3b4b68c3d077325a31c63cbede47d37ab96f0eb1f16b9bc2e9618e53a4e375315b7292d9b8a72a49ab9454b15d645c8b9174f8db0c186eb9685593e7729c14f2f3eb1c8b06517ac51865396b0652ed6d16e57ea5e9659431ecb4f15253d1738d5e3743))
(br 126
(packet 7 7 11 0xb17298b41534b3cd425d5a2b5762349aac458c244987d4193781a764f0b18e1764d4eaa90ea4cab453d5a1574146831682e731d325fa4899b9452d8b29025f9536b0eff3538872ca41758a235cb4116fa1cd54f1b045aa440c3cc2d2d4bd8a99a68e524e9bcce8215642d2e99162a0b96530f)
(br 114
(br 136
(br 155
(packet 5 6 8 0x15ba99ced72722f0f253030be17143c9e8a17e5b33)
(br 83
(packet 6 7 8 0x319e40f259b68511033ca1d5a8d2be45c81a7773ae9f411767b792e07b8fccd8e5355d15dadace5f93d2c2f65e2ee362072915da9d6e4f55)
(packet 7 8 12 0x97dbc1e4b743093d0cc34ce9a24f3343d6c5969a2754d24e26d6abdaa893d54097a5ad58a136bdaad3493839c9e9614b99c9e1f5dada5a17a0e62d46ac4aea5aa92122f5163ea76da7123e4b67613bb9c252daf850676b2cb431e971fb6852e570940e6a55cb7cb50352e8629aaec7c95a877f0be306531b85eb0eaa87d6e4e83)))
(packet 7 7 11 0x117029a4e1e9a8c52ab358daf41279ead4fa07134ad53a2f49a94425eca6946b541c54e103aa9456a1f44cd0ec52768229a910289c51a0e28da6ad41a4e22249753a75aa4d42892146d342a283b288da6c3d7a1b447d3693a744e8cf0cfaacd4e28d58c2529))
(br 106
(br 132
(packet 6 6 10 0x11f46c56e9b2711b61846c6c13b4dadc9d2241d542ff27ae93349e5b2b24e0b8ccce2b52e69b0f12796853b142b73393d34fabb)
(packet 7 7 12 0xa4cac4ae6643d1643c93d14538895ea5d3a50c3154f4522f358d8878ad2e44534d765b1101373d22ce2510714b936695a89f29c4ad0f3892b43cd2b54684d5062a77d3e9448d8634b896a5d1a69568bb062c6c9999d764cc62cb52e45ab461a7c878556ff3330ce243e6e2ed0f41ad53212f16b71264e34d0fa132b5388879c4a734a5d3b21))
(br 98
(packet 7 7 11 0x43c5ad4438a7487cb429f0fa684ed36aa2665abd08daf6aa04cd46068dd551b3514ea4887a0c41cb53225c38840eff272571baaa366a25b0f5ec252912b99a0643c2970f418e2974e90f2562354ed184843ce36d0672fa9e36117388bf1b112041df56b554697b099a89710f55aa65b11)
(packet 6 6 9 0x58e141a573112a52111bb2a22136b58791b08ddb6df11aa92110390d4413781a2e428dab419d6a46e2284cae6abd))))))
(br 103
(br 130
(br 70
(packet 6 5 9 0x50c45d5622d42e52a30f11bafa4f2b08dd8c7348884bac97958a12cad1117a6d461f3d2561ca95cce2e8f95112b84972292b0aa25d48e263735256142d19e8b2c6e931d)
(packet 7 7 11 0x4dea32d1771f169ab85867ae553c6c4a5ca29d7a2673d019d172938d9494ae4a74e9a49388fa364244ba9e4ea11112ef6d99927102889f68aa9729ec4b8bd5492b2574514e22f57adcf537939297e88ba84d10a2dc66668ca6871d))
(br 114
(packet 7 6 11 0x1632926629c53a2e871b0a1a366a94c5c9b89d9489708d8da9d7b2117a4f41368395cd5630905892b4da0ee62c493cac5364e45cde6607d4b4c629d5a7b0a71c53a4b5536509b9994e0eb2d45ac687111174188dd3e9224eb126b692845d8a793c7c8ba9212e7b93cac20d4e1427d4b853ccd1745d0e96143272a61e29e22e675704d6c68b4b8fd99a3c5387d4b95d2baeb2533345d0e6f1d)
(br 126
(packet 6 6 10 0x4d44a50b0f26b17091a8929a7c6c25e2e2935729c2999e362373549c7894fa2ca63b4325228618268d2696974ce3a8b8a4c7455e3b654a61f37)
(packet 7 8 13 0x54cb45890b26f4588819eb7574dcdf33023e968dcd4e71708d2a5d64ba9c8784dc8511aa884cac88ab68a1730b09b7592f2b0738ba361070b88ab66a26f0b50c2428d3c67a85a8614e9b9c4a1ac4a18a1cce7af1b2a14938478399d5069d68867106293433aac51606745d0d2753d543e8974d841a5d37858999cca793d144993659d4e29c8f5492e286eb14399a36671722a66e7545cd63abd))))
(br 117
(br 130
(packet 7 7 12 0x12d177b8ccd0f1338ec9d1b2664ce52071abaef718e8c305b3d846b951d29dbc10f6f3596d23b7152667578d89f29c16a8327c574fa2768aa772827c8353a74bdaac4429e831d93d0c0c5a48bb41888ccd5b38ddd2e1875b2ed3393cac94a4e50c93b0c5061e93d6c576aa286833329e3b37)
(br 142
(br 94
(packet 7 6 10 0x10b2869729c274ee17c56a0d2e4cd4e29c6293331a5c15ac54b93a319bd9468820d3da28a19e66b4b10629d87558894b0ce2373549eab3d0c649c4bb16d656e5f3790a244e8adcbd1b4cc4b666274ef1faba4e0793eab52e2b753152c3096a5cab3acce6e73)
(packet 7 7 12 0x14d1459bccc157339a90b4ccaa8ab9ad06862c44cd568d9ba2c55a9c588a78f840cf455cdd520eb6d22223682a908f6193755ac66a1433312e2934b29b4154b0e4e57527136106a925d860509c53a7784820e4f8353d2c0652eac693372ce9394e2744cd568d2e8ab4fd0686e509712e5368281549415682828193d9c40ca54e1498f842d0c730eb3333d5c9993313a6768cdc2053a46a9d56c5))
(br 114
(packet 7 7 12 0xada348fc6c8d8a725f2109b9ec3d7a15d95841d763e8da0814f43b7c6e6b0904ec8f34e0d0610fbba5eb61072714db5a9c9aa7621c29b8729a9e6661d063e1164b8972fd6c4b92fb682bad449d1a58a744daf6aa969c452c4b67667ab92e29b5b16b554b54193a0c516528f9451874d17a46d554193a9e8711)
(packet 6 7 9 0x95c7c2ed275cc440b5a1c46aa46d1195a1e2871148446e7a9b846e875588ab48889784cae6abd21e5044b945aaaf48d9e85c63f459a91f030a0e7a8d21ebd0a78dcd612c5))))
(br 96
(br 130
(packet 7 7 12 0x26a7113517341729712b7418eccc9a88d5cc0c5765218e2f82858f0939d8c84c9c2adce26aab638a0c5c5a8ed2e93cceb62828d0c62151b3512246d264fc9d732b0914b893c5d1b2f849c8baa89f4ae6a96c2481ca4e211aaf10b1b2aa2368294c0c2ac9d73430e593935a8a3a21e8ea3e17a081ce4f1f09d18aab0ae994ce8da0cceee10b1d23a9706324d2f0f11d3991d4bc9eb737)
(br 142
(br 161
(packet 6 6 9 0x276e2fd22e346ca4ccaa8e5a58714be169f291ca038a44eafd68862d2e2e316134909708999a3685568499f463aad8a0fa311734f27dcb41)
(packet 7 7 13 0x6064f490a1a0ccc49c56e4f4d12d24ebba4884b1d1729727add8ce659c2e5ce68a12bb172c71099a92f12f4b98f5b7ed2c2158e8bc6cadc9d260719a84bc5ce77e8aac856993d6c2b66a93ae6672b12729647e4f4d129c187eabd27add8ce63f494cbc1555aaf157a58c5a0a2f0f15babc9d265142beab27252fd2e2505fab6b942e27556b166737))
(packet 7 7 10 0x12b11bb6b9443d8a2ac96a05cb2926e1733746cd41733546827c95aace33562c2449e122921a3498d9372a2518ba44329551432b38c266a13772cb4848a1c5eb645e6f355884de1f5b15b50ccd1725a2877dadac652fd)))
(br 75
(br 173
(br 161
(packet 7 7 10 0x2664ce5f11153153aac14a68a6dc696e588c9c4981a4c7113f55a1c44498dca4142ff3349e227eab4162bd225fa2534b93b947f1714128b37ab855e831763845e52a0b942866b09a586301a6ab718490c8b88b986e5426e34b2925c55d0bb4932d8e4e4dc49e52f102a51763a084ea2ca184a26671d)
(br 155
(packet 6 7 9 0x90d8c25e93b991d11d9ab0c729298ecbe434b0c347430ce76b1f8cf271164bc97d4c8615e2b03f318bf2f49c3c2bb0f4772e4445e8aac9cc5b8abb1dab9174a42f4a8b167a82a8b110d557c751f33)
(br 149
(packet 7 7 11 0x999cc8e8e53f61e7b07eac4f62128e9f4e72f21242e4225f211fb09a584d4eb11063a5a831d9985ec84911419ec250514184bf50b87ddc3981fa54dfc7e30cc615e6335ccd1f17067e3a639984163b7f02faf6666190ce626661821882cd54d39ccc21b0c7f7f338486d7530b5388414e6612d477330ea5357f49b0cf727)
(packet 6 8 9 0x90a4eae1352222b49d5e2e30c0e65147f8349d5e4f4b02eea335938c5116ad42642283718b882c9cbbc5e1e2e3630b16a909629c4c08898b8b4b1527b8a74286ae18781aa9e218a89a0c863b33))))
(br 180
(br 155
(packet 6 7 9 0x10f96bf4a6840d1a56a466a49d334be5a2ab272aa4d444b94c6d52ab71a2c44b196ba587ea1f531fb4bb2858a0c87a3e1655c39a3cb591e2f4c561cae671d)
(packet 7 6 10 0x40c4ce3a8bd3c20b3d81ae2151aa9552a22b54f45b8c9c968275caa75ecbe221faad3949e8ad998fc2b64e99c0e2f4300fb0599c469a267435466a4150f9e94311d93d1484888d464e87dfd064b487c144d64e395421fb7187c2442ec693c76932b))
(br 155
(packet 7 8 9 0x1fb290e581847cae67171779987ec0e5296c3ca596b93905999ca31493b94999518287a7db884eb140fb5193c1429d22e58194b085a7ee272c9e8b1116b93aae286a9c9d57218b8c9d5d51415a7588cceee4bca28394f383b8c46971d)
(packet 7 8 11 0x53c5c8ecbc243178191123a476ab2199d3c49c3ec3ee22c70f9785d8f454e4f45145b187d87dfd0621f052c71d21e416661ab1d1058ba3a939d70e3d4be932b25623a88d2d5599884d5505938a5cac5fe2e30c3da9e3b33296829094cc9c4e4ac2971d53ccc20aa5dc62327a2899c750b97929133a0c5c8895584c9e0743))))
(br 68
(br 173
(br 142
(packet 7 6 11 0x6741d4c29d8e398d53f5173326a9387d30e5626ab8cce7a49c93cdc127aaccf033d909570aecce877f03e9cd8e8d05fe6a8b9986787cf683630c3176a7a5a1e24e0c7579ed2c538cf3790b944f90f116e731d5630c489cd420ce8b2ed4f090a146849cd55a0b22228d339957a134238470f72126d2ca707333cddcaaf)
(br 144
(packet 5 5 7 0x4695333c3c1f532bb1324684dec657ab57b3527a53eca24f3716b9bd5622a6849e6f114266ae5)
(br 136
(packet 7 6 9 0x2aae5084dce3e95aec2af177292b054cdd1ee5578438a731c7c57cad773310515d8298b3d4793797831a3c39c5e570f067619371ca4ea4499c260aa18b5d9c54cbdccdcb1f50e8a2ec5db94af176578234e6832bccf2b4de6b27)
(packet 6 6 11 0x48c5cab92b93891048d3577515063e039cce2e13354d464f3d87c141cb4d5067a0c39eb966a1ca1ccbb8295f072abcbb1dd466b3d9382bd1f172c25fe6b27959050bb6ad063f09))))
(br 155
(packet 6 6 9 0x45c506661039ab963e127a8cf61f0528a282a92d44ce1e9d6284ebc44ce1f515160a40c50d4e1ce3f2723e0a36948971a2ccdcb1103397cd6152839387d22e1e1273b9cc235ca8290d5f1d)
(br 83
(packet 6 6 9 0x9aced2f4cc186818f52f84a3b2705dc25aa24f1d396962a699aed0382c7c20a4258f338b90941482b963e4bc638aaa9771c1cce3a4451d11d394f64748ed1526af20a21305b4c0e4f43)
(packet 7 9 11 0x23b6745c31e2e08b63cce3b4302070982c9e2224eaf8e827523114844164f1d9591110f82a22912864864f1d0a8c153a3956b099e9114843962e97c24a5a671d1358b9338ed0c2d6121aa8edc4e5a5c7eda712768b9171099dc9efe04ed160a8ec9c52d8e4d6076d8f90f2ec31e8a7b20a49f266718e187715164e1ca266438187dfe5645c8b9098fa3ac728a2228781c9e8683))))
(br 147
(packet 6 7 12 0x84a9c15ec384909484509527399d6c5788297972a3b93a9979187a58ada460b71476671f04151a5152733142c32e82b48e93399454f88d08e935a81c55eb527d332b2124253216b112655f43)
(packet 7 8 10 0x838f87e9848fabcef670af8e8a9aee3e2a423b434599c476868f8729856aaf99a9c394b8c766615220b0fb492da79f449a6424499218a92e5362e52733958474e72d25b4325b4b11a4c8c58e9ca0c55495a4c9d42a4e7512acce3ec7))))))))
(br 129
(br 117
(br 155
(br 130
(packet 6 6 10 0x1532315d9484f51a6b1519ecce460d7638a85e89146c8c495530b41d54998ab9ac24f5735cce46e5047a0e170f)
(packet 7 7 12 0x262dfb08df1614c839a5dbe6b156a756929098d555b3562c8453833a64a1af61608f41c2e1e097a757a2ba9d94c7dcb2502ed353254c3ea66524a442d170f5a88f2c612387023d2f97358ab53d8d1b3508f6f94e4d49aa3516b156847cc45cca41ae5e9494d08b31cd529ae92999ac5cb15))
(br 143
(packet 6 6 10 0x252b5132c505457b219a82b557238adc41415ec8d2992a2b0f0ee1736704dd154d84a4b57919259a85053a10f734dd5e52e5)
(packet 7 6 10 0x123246888a6c55372f0c391c9c25e20e4eb6c45ca4bc9794b87c462b3125e1ce1e49d762170f4d848d76858b578c3c42c9d072516f98853c14b2c967e494b3cf4a991124b0b98d2c0b55bcf652106870feb792cfe1f7324a20b15ab9110b6b9622908b6ca62a9716f173558aa4a25c99ade8b72ade5e4942bb3f09f13e8353d54bb8282a60a8112e107053e8aaa454e9d72c464f43)))
(br 132
(br 114
(br 143
(packet 6 6 8 0xbd0d629d8652ce74d14e2f5726ac5c5342769a5b6826d9f93d8ac14515255e8a8c95054e95f2be26d516ac969b23)
(packet 7 8 11 0x13ab725c16ad53e91a4567a5113d989438acec91827562d592d345b84fcb74b5392ebd2825362a998b929b2350662047cc682bd0a761c14a093550636b19ec5c2ed4e1419ed345bd3a173419ee2c7629c5885e9fcce9d418872629184ecc6de45e5e6b1aa50662918fc4c67b1ba78274b998d041129da6c168727))
(br 93
(packet 6 5 8 0x9fc550f1b5acf482828ac4938515cc163624f1b13247d3f0562839e2a9906b8f889a1a7c82a5daa7d06750dce5146a9c4a71151435f28ae65e16b3150e4eed)
(br 79
(packet 7 7 10 0x25ea7049eaab57682e60b2715f93d567a27f0529a21c93d353b55929ac24692d5dce29e5e9b02e5831b4c43053b257384b88bb7d2e5e4ec535db4127aa688776d545392624e36534a6ceedf0593d0c14d368b560bb6822be26eaeed918b927ea6c9e0b1f)
(packet 6 7 10 0x13104ec8eaea1b9c2764a9184ec944ec8dbf3f2160ed4eae4ce5b8b5a1c9c18e8d6288dcd430e4f3d8288bdc42de2b2f49daa24e9e88dd3c1ce4f3d48d1b052469382ef2746b1c9d53b1493b56aa91))))
(br 97
(br 114
(packet 7 6 12 0xa70a7b7cc57b1114e2c64a98c5491892c44d72705cc142054f73ac85494f05a788daa444a9e4a46c92c8c2c64b4198c5c09b23647cfe834f3691211eb11234d91ebd9884494f3f0b9a2c8e0a8ac7c8291b46933033a262255c546226791a2a6b4582dcb623f05c588c828875a91a62821a1c1f57209a739a99d526b4f90508d88cc449488a05528916246c554e4542228133a9d2f37)
(br 79
(packet 7 7 11 0x7315224ab53c8fc538739392e2beb799ca6c2c970814ca9c538a735d8ee72f02de0b234840679fdfe4642c5b96c33a2ee7711182d4f273028aa47e8b082a2a8d3b57245440b14468eaed5499cd7370ed98869c8c9a829cdb6106d50d045b3f82882cdc8da9e2b1f)
(packet 6 8 13 0xb912e2f614f59b788dc9f02a8cf6468acdc11b234c84de0a6d5482de2a8153b14888dad524646d4e23662fd029cdb317e893c8c157459ae47378288b09962cc46a88d98cde2b63)))
(br 92
(br 138
(br 152
(packet 6 6 9 0xb5021d6a93858aa94622ad1650759ada55ab110f2c3175762204dc6a8b28d766a056ad0a956c456a8d2e62c417e7e106b70ea23d1b35b1ab66e4bc1b51ab742eaaed)
(packet 7 6 10 0x2d43a89f6a9f49b8067549d623559f92f0819bd86c6ed1293c8978ed9bc44ea2bb89288931234d66f6958ab448e2e16b55978bb162e59281ca9197d5686067b1aae6b27a22e6f9ae6a271025262e6f9052971737e7a28749769543b6aa72c966f3b))
(br 96
(packet 7 7 10 0x2929d136e594c9449c9b5a8ea39e6a2ec1c53e4d49a9b5427514f8784a61e45a4a764aed0ab19827cbaa15a89f25216b35509d5da16d87893bb53e10f76aac9f9ea0422d2216b274fcd51a08fdc527a09648fd753b05)
(br 145
(br 54
(packet 6 6 8 0x1355541312b6aabd9ac8455e6e05da16eb4108bd5dda3957b51a783abb40f2714e90f4bcb74daf66325)
(packet 7 7 11 0x88bb44c62216146c9e0b3d09b5b887a6e63250e6558bd0b4c5d279ec6c56b7cd64dd3c7688d2d482a46aa728d51059eb94a71161db1146ab44588dc14ce9f35846bb44891adf2dd0b41cdcbaa8a26e5469e4de8b3d14f6a8a7aa33d4c6aa2622a66e8ba2bb6221db450eda2c7c29f690b54fd16e33d82850ad47293e7d0ea26e1eed0729c4516aa755485d4e222d03554daf64a51))
(packet 7 7 11 0x43c1da729743962f4fa8847d3f272a210f2ef0687c688bc7dcb4fa0a53250e65691f948b1093aef0aed216071aaa748587594a6e1e26ca0a75cabd9283093f88ab488822eaaa95ec94282a95eb942ee4a4dc11aad5383adc53f3f88bb4bf31))))
(br 77
(packet 7 7 10 0x246fd11b15053c458a2362a17b2322b3f41d548a831cfa990a79a8a7a7a358a3c56a2d42dd1e63cbc3ac7dda9f09ad4c13b2329b6736ca64ae506fc450612938dfd6d72816f6f4edfc978b172ca5fa31c5a8b72c4fa7eca62a23f230bd88a5ec73c4ab85bcfee6274446aeb5282b1b3ca64b0f)
(packet 7 7 10 0x4fc29ea79b85c4fb376a881091a3555bfcc49989d53cddcb1102c53b0ba689bc2d1b9a8b124687cc478d0c72873aecde52fd13a14d44c442dc25d42d51329f38cf6fe2533f04ea26234313a2474f4fcf54e0a1c7ebaa7cfc9993d08d9a8a8cf6374f3595141c8c556ae2dc99c3c5bb549f9e93388d366f05))))))
(br 126
(br 139
(br 142
(br 57
(packet 6 7 10 0x46c12594d74adda6961cb29a692524a396525bd6e82284af1693a846d8c2a52275b8c6c1432525ca6932b1ca1cac12665b6966dac915a482d34f526c72b0e5a0ccd5f37)
(packet 7 6 11 0x9fc954d0af94cdc8d872ac653431422355e41442acd2245587492b6526360b3b1c6d8628407d60b9682306928d5794d08d82d25239114e082a2e361d66f5948846ccc9b90518246e0b594dcf1a18ada0a4d5e8914363878acc7289769ac48d1574b82cb1d2993a4d5e3c4ae90513f8294eb3370b39bd6c5c526394ea58ca522494564ea12e755ebc4284ea282e558ca5874f))
(packet 7 7 10 0x912c6528db949a89715b4bbc42bec60e297a5ca51b958505631b17a4b5632972d3c9a846c5463c961e3b4accd55a25ac728729728494ff1526a4553542bc450e52e56182367b05053cf6b21ce931b29a4b53552656f116239448e2a653c6872948c9c42831d2f4172897858b3dcb1b9e8a8cd54120a15b34c167a1428f183491564ea0e836126a126b3a4c6e5709))
(br 135
(br 132
(packet 6 8 9 0x26287123438938cf2665f330c5858a6941ada0e47314edbc4955b9889fc8c5de2e56c72464c53d2de6724648edf4f4aeaf1b)
(br 142
(br 155
(packet 7 7 11 0xaaccc4cedb3f0ab348e558d745488d13fa5b44ea23454d56d115213a75689b6aa33c576961b5628b7287521699860ccd5329dde0b590c0a2dca062df69731aeca439853498c11830b33d1619f4b2aa82d65a34904b8ab44b448b5e860d64394af41468c125c94c55624a429af456d742448f46d2526af)
(packet 7 8 11 0xf12ac5597c568526df570694ea53673b89481bd76b6835bd2c39506b128208311729b9d2c46929b8ccc68c8d2e094dce9691a0d6e3946f9b4adc8d8e9b0b13e839aacb14e8a4b44c72c57a56c4a4f145863142a99cc1a516f137d3ab703f17b2fadb1d3725))
(packet 7 8 12 0x5ebc42f5e22f58f2f0b141868d6ca082a682872deb76f4955656d8f2316e494979d53a14f48c96c54c81a5cb4158ca4416562163f2d645499c16a62ce16879b94905ea75a24bd6359126565674192891cf5370e54e9e21491b6629d4cd343c456e67779ec140e67909d8596237a586fc8e7a3034d5743169a2bebb0b1cab19bca52327)))
(br 133
(br 155
(packet 6 7 11 0x4fc609295b9952e0d3ae89329a12e75a4b4e9e7d0789d5a6d127e33cbe11f5d067cc4caa913f3453af1a7a2e3a9115a2865619c608878dacc99a369393825da6b111a459054a4da932f63aaf)
(br 147
(packet 7 5 11 0x27454eab6b16637c322df1dd8d077f078a465220d3b491ce3c66a17b1b276aa1295db1478cd6934f1e24e82c5229daa89909aa0d32df56d6c2be8220aafa98aad2483a289723a82a6a911262ccbe50986af78cac57833abea650443d4e3725)
(packet 7 7 11 0x2536d0adadcc4adcac186755b8a943c94479295d884c8c2a4e22c64b316f92b2cd3357b9ccf23691a524cd234a441b3d2e28b1b4a48d884c6d1a78a531d738f105bd2d23292a620d6f1d1294d8971555ba463acf17a1169b949098db9e6256c50506b702c69b41b7e3a132b357b9e573f1be5d9490f18ad544feb72b4b92324b0924a2465278b0d6f2f)))
(packet 7 7 12 0x2522572961a3a4944fe8a286b692b1c106df063b8d2e865ea76120abb1937131a1d8e671d1439fa2a27f41177259385d1827308d60a4e3aaf23a5d935105284e292b0424b3524f1d29cfc10a9f2ed0f23a1c2453ac611a53cfd238e91504d64ab13f83dcfd5e5d1524962a7395b0e36e7))))
(br 130
(br 117
(br 155
(br 133
(packet 7 7 9 0x9d4cacc30e4e8948c54915469334ea442765210b2911b42d0410e67bfad454e4e546bb2559c3c2f55e5241f503713c54154815e8fb89dd4210b430de2dd1341093ddc37d557f35ccc99834d76b2a0c953b1d)
(packet 7 7 13 0x54b9413a2de9d3b9ad6630d334b9771868953c745544967f8fa188e843d046fc76de6b598872825663a5248ed5ce78f1714acd75f99823a8ba1ccc24572a761c6c9f88d09d53a46aa24f818e8c11322354e912e31dd1808d9a67a6b5ab952b11b53814d3aa750c76f22a33f928bf854d66ab3d12993aa2e50debbc7667230939cc5aea6592c621ea643ad95321449cb74ec959f0f))
(br 147
(br 149
(packet 6 6 10 0xf102af6992a75e31d46c4bccc27da609d33a0c3c5869f22834d3e92cec5b8834e86991a672dd3e4539aa75b2360f1add555246cf15a88d15b46a7d7315)
(packet 7 8 10 0x266f111d99aa35318621e8ea75e247487a1c9fa9d6c1bf1d5991d23a53998b0dfc409815beb299ae6462c2b93c44f89f59c3c16b1fd66ce071276d63fb8c76b73d23a13aa0c451dae977b882e361bcc8c5ae7e4a5ca1ca5309f1fa0d3b11072a9e831db785397911d35d5e47718d81ad8613a879dd6c23586b911d554bbbc82353eb9618abddc8729a9ea743))
(packet 7 7 12 0x1559a91da9d0c2ae6669925027516a921d0d4e15213e8eaa53b254ce4622e16137291615391123b53928b7085a0d3a157775da1c8e88d2131d4e88ea754555a9e872314329c6dbf3f153ae8a9d765211d56cfeb79da36106df59e4652459e7b2319e54c546a777247670a0ca6af5b4384dd6ca93c56f3f928cf19e77252b709d3b88d4b867d5da60f7295be26570f)))
(br 135
(br 132
(packet 7 7 10 0x23b3b05ba267696b4c9d8a4a167f2314db794f5c8a6927b7a1c5050ec7ad88dd0693330599833b1733f5265a0b960b4c69c6e832b23a4756660893d6d4916eab127ada933bb787b0f7115044e838a3502c15c895a7f81256a7c5e373d2922ee7e0b79fc8efa0875dcfdaa27a7307d62b1e3725)
(br 142
(br 155
(packet 6 7 11 0x4589f78b3c8aa4ec1042a4cab38813a81b89656e1d42e35b39adc5aeb656d2659aff2711f4e89fc0845db6bb0bac8b8b14b713fb8c2e929123e5de4e102b324e16af)
(br 143
(packet 6 6 11 0x69a9f3f2a73d037edb57a9816ed3a79f67e2dd2716e2dd27ad95e9294c5ba6e675924e306762e66655c2e583270b94fb1ea7412761a2cf456a62a6d14964749)
(packet 7 7 12 0x99ddc49cee247715ba2e117bf8689527116d6468d26ee17150c9c1fe2e93aa50a910ee235575b878d6c48ee34f504fa1833b4ce2eb927654c3c6676d4b847d6d335ba6c93885a0982216a127ebd0a9a09e29d5792327e2b37799b1c2057a574f14eadd3725)))
(br 147
(br 92
(packet 7 6 11 0x4a45a6561ec53ea6af276221829d24e4b4d0bcc469a04f9369b1595aab3b1558884ea1d9e4ec27cc3534184ebb4a984eb3ed63722a67ca5273713e182850f6498934f878c54e72b2ee5dd6f3307b42c8eb248e533d09f2a6bb3e854ad51a11a9f1caa11692ca758341)
(packet 7 7 10 0x4ceef3d078cf656356662ccb3a3e87111a6ccea7250a98b594e9a432cd0e26667bbcdc5bc4469b33ad95918e3562e2235b99d36563c4d54a495a0c4aeae2ba8bcec3550f7f42aef5b9e818b5308536d56bb2911f5deb2a8cb4c1977bfcf437d660dfb88dfc0c46a62bc12b9ed651a7399d366e91))
(packet 7 7 10 0x26ec72671f0bb8892b2f81368746dfc4f84f9f4ed2a65548f9ea3622518a8d30b772d645d8e542d05824b485cac1528f4388fdbd6f3310e8584da1cb721854cf454d05a73f25a07f54cf6e22a6232312940869dc4e542b069eb9))))
(br 139
(br 142
(br 160
(packet 7 6 11 0x97591822157230c97509745c9862368f23f3f0984eacc11a6d9faa453c9c4dd5e61a5c9625c2368d54b0c93ae4b34f0599988daceda1578dcf5a625653e373d939cc50d4e14ebd08d2faa5860814ebc4adc2461c6c9626e78b0d0689)
(packet 7 6 12 0x99a76574d2d21a73b4cc205ab43a6840d5c8db442da738de067b090b9a6810aa1b1a7f1ba193f1739e822ce30917f9fa16871b18d8d8a18c4e45235d99cdd1226eb4ccc93867d5e363033799cf4e64aca1c9d2d26e49e86adcfca1a6e26f3f2e3699ec6e9f591a24fc69b3c16ed595a5e121639b89162dc4d18a8a7cf42450a39850a1448a76e2cf039a46e268c563749))
(br 114
(packet 7 6 10 0x4549fa2b6d4dc2de82282c1a7ae457a3656c46d1b35063a451b4d506560a15cd043e89d488a15cb567b27050d3a8aa369a2f42f6568d9aa7a15b95a5e830912e25d5e01f56f5b6aa5d6a5c8b1a675926673282b913d43c6d52c3)
(packet 7 7 13 0x5348dcd45788aa366a53d3b96cdc24e2a2bcd316e26a69d75822aec734e9f2d4cd1b5c8adcb4698d3968d311f379983ac5637596194915b9d869ade932d1a699a373d236638734e8c74b96412eb769a0e120f14bad4af0e63552e4982e66b0bb595e3f15f430e6212976a81cd3a7f5cadc24b579ec6e4f2b)))
(br 133
(br 147
(packet 7 7 11 0x7b41b4c26506bb05bb0e7e069d3d733f09d5cd069b1d23a54e822de8a5341f69a29b3facbc44fd4178a0efe0ced30836992616ed3618eeb6126c11a6b70e7499067b5ccac546a62e66a05cd371a4744fd3d2bb4d4e832509fb088eb0c506f6b3b7848b0461816506c32dadd2e13f8da4459887bf99d5f37)
(br 155
(packet 7 7 10 0x4a430d2e20cc345c7430ec20c34588d57d763b1514f948478c333abe5630c6189d1434693b59b2a2c19cdeaf8eccc8a92306746b0d3e53c9984cd236f33d64a786199cafacdc4c0830f0371b794fa2d263b1b)
(packet 7 7 9 0x949c49985ba06da2de4b1d11d6f8df2be66e7084cd63608384b7e462ee5263c41b3d491169984ddfdbeb715e0df78dfe52e78e88359c99841a5e12b711d5d8b357b9e573f19e26c5da0cd39f9254ac2ee473f84a371f)))
(br 115
(br 141
(packet 7 8 10 0x8d11a9127c6f8bb474a7330b9938458fa6e732561725b613434aebe60c27ab55ca4b4393a6e930a9aee3e4f461a3b4995824ec6af2aaa2b0c62c766f1508ecdc4f8df5d846abd278ed0ca611614e7fa1c743dcad873f)
(packet 7 8 12 0x24ec710607d43cfd7227e121072716a2d61208343cfe4f43c6aec53c53e66c15c89689dada449e8469434fde49d60ae64f2b0c3959450bbaed0450891628915b8a993d66660bb84d746f89d938ab9995d5cb0456e52127aeb0a17787bbaea451275ddf6b2a4cfe871d))
(packet 5 7 9 0x49c9aa2b3713a4d424e5f9b93343cf51b55053c258abb14e1be4e127ac9be6f1d))))))
(br 132
(br 117
(br 143
(packet 7 6 12 0x88932b509d88b940dfa5a0d3abd18b1d0a6d05ca1cb41096a3506bd9182153a4fb962217b4311a4953ac58e8505cad302768b5d72a2b11145428e58ac8c628d33168b1d33d5c13a9916f87af64621f2509b5a8734eb96228717604daf503452829d728bb9180fedf5eaac99891d5d8a2e2792776fa1a763aa7)
(packet 7 7 11 0x48cc4556de2f66b434ac928b79585464b237282354f432372516f2b09292553c8d3a2871d8db15bf3f1154f8c55d88ea041cd6f2504768745a492b92a745356a14358d35ca0fee55eae6468dcbc088c967e67ab888955918526771d16759cbe7a9db7853646e544448dca16e9b92af5724fd3d4ae370f))
(br 135
(packet 6 9 8 0x9dc9c2ec91ae7172b09ed4556852460e635a6923182930738fa1c5564645ca4c9d828d5cad4a09339fa460d34f93b414869a12e8312341858c9eb67312796ae656d5)
(br 139
(packet 6 7 9 0x2d52e5253a7308d55ae4355622ac9d5c8bbcb54b39a0c0589f58ec112796ae62a25ac79a82cd2140a743692b39ac5ab1d)
(packet 7 9 11 0x1514caec5a83eb55329f16f638dfa58a1093b1cfa995dd0c9185ba74a705ba1cec26e8699aae3b1f08f4f861a5e5623f671768fb9c15e99275ab270ee1a71f47895a65aa4da489904bc8e560995aa1d76d53889d0bba1b9c265a71f10f274185dd9c5d93f271275d9444f89f5da1c6faf5730b))))
(br 133
(br 118
(br 142
(packet 6 6 11 0x13304fa5d42c309d3b9ce1064fb044ec464eb90a96fa3e8793713f9b92325da6a161813a8f26e9edf4dcaac3c2849f2767e51583275cdc4175024542a64b599b824e6ac14c4a1c557317)
(br 92
(packet 7 8 9 0x13f17626cfe5151611a45aa4a323133a6a62a28a92635513f45939ec0a13ad3d76093a7cac1625549aec9f93933117a5976c110f2316227cda24c9f275832787c942392743d6e27ea2adc5d8a491d2727a68aac9d0f1314595e15f27a6cdd0e07949c9e2f15)
(packet 6 6 9 0x13adf4cc8786aab70f92825e230f19e6e092b9e867d13793943908b8cde2aada2abc4c66e0b74bcde4e097a2893c8542814f9151333b89f9391547d142aab54bb5451449e4a5162b4d69cde56c3)))
(br 142
(packet 7 8 14 0x1338a84e87d22b29b896427e2a949b5622e33324e1167b27e7e11c9f8a827ca25398ae4eaad26e4de524fc4fc0979b97ee27d48b4cb3a781469a16e7112e2dd1737a7a466625225ceb37618a6a044b89fca42b6bb312e912910ba3ab0e2ed515e618df06fc86873faa86fcfe8a0459a42d68356cb93a8e67f3111661cdeca13a4dae49709d9882dd528ba19334d94c13ad157acc11f5b4dd2e4db0e9ebd)
(br 138
(packet 7 9 9 0x27f7f1173598a6430c61d0eb202d4cd14ba5cd340ff494b94524e0eb3f54d36220b5627d00e2b54ccc42464f4d3689ba4eb10935793f4dad4fad529a4449bdc425e2f492e9494dc1529937cbf455788b08b54ad44ce9a8bac5721339b836cdd334d445d6ad)
(packet 6 8 10 0x98cfc132b598c9c6f8b999a4f2b05692995acdce8f8bd9b850a445784be534d253454bcad8615b26f1157a52ad292516434d123359392b2569b093568256bd5aa65864fd334dca662d5))))
(br 142
(packet 6 8 11 0xd51d61333ad7b4baa8999d62a20dab3749456825d373d4dd7a4cc2e86d4ea2dab6d0df9ba7a0935eb7c5e8b8a4dbf37aa838a6e29f5b579f5aa2ce4b27)
(packet 7 7 9 0x4c65e9926610ea97594105554d364f110c221cadaddd72900db5b39d3494856ec7299e88bace4aaf93b5413d97d6562262b749e521d77b243278882c454c92a4cfaafa6c9daa3ac5788b75c4422d622a72f75adca68155626aa46c62651757c9d5b15))))))))
(br 104
(br 149
(br 126
(br 127
(packet 6 7 11 0x8b86782a3a12f8da169a8908f9a85553b338e857c161e971334bace26b0f46e4f310f157849d4c5dc46962ec20f0655cde1e0e36504ca0ec628298a7ac5516d629e866793a36f9)
(packet 7 8 11 0x20dbe20ea64f99c0b67f27ccef193893abe6f0b2362ae7f4cd2e26a4bc61cd52ef19887ca44166f948aac292f948cdc3e69215533a7e8258c99899a7ec6912be6af193a130f1418e91d0b196a4623a89a0d155e4449a96391ab7458482ce6b0b105a6d05150bd11299b4849c2d4193abc5087f12f4f4c89723ca703cabd32b35eb0c2457b1d789db17))
(br 118
(packet 7 8 11 0x11726eeb47a4f2509ba4e48e5e9913a15f33c9d2fa9c45d623c7b26a181a8cd5154ccbc34dd6938c39bc461ef91110b73f85bca53788c3d862232716e2de5a27a8d60c5c4784fc9cce061cfe22a911ac15bc3d730521e047b4e6f110d347add86093c45062dc5bb0cff0f0c18baed730b)
(br 124
(br 98
(packet 6 7 9 0x25e2de370f2124c61e9b21607fa9a661e4d429cfee78db0c27b11a5813b699ac461e1438eb064e30c275ce731ce93c7636ff0a18d846ce71d26b0f4258213b0f0973ec5532eb)
(packet 7 6 13 0xa6893c2c93c3d828d893c2c43e120e68124d5ec126e30c57cb5cf1b4ac14a68a78d91b7f86342c13b2725cc623b1146bac43ce64451d46a6dbe1d609d408ff4fd6e6e6703ea4cfe3fd1ae7093579fe2344e8eb9ba375951509969092cb258ec9c939090facf87a5d824b50b12e2230f39a6d6eb5))
(br 120
(packet 6 7 10 0x1fe42dbeb522a45c0a775cd4e2ff4563608fad5d65ccd42e5070b6faf424f0f4a8ff21ebd39c8a90f5ea645e85ea9d7214e671cdfe61a163705)
(packet 7 8 11 0x46d82989d44743ac6ce6c50ab0b755ae425b1155d825b9ce4e4fc4552b11039cccc64983da4d6ac15789ee048fe4c49d2649c236b224e4e8961cfc9a8549cd862af298ea4f158dc144492f10f33e1d1b42814f333dad63a33c9eaf44763e223252673542e041ed7b5d1678fc548791d7f90f6fa5c469a62bf1f3fc50e3e7f9ee2218a17a33358bd23507236fa9e12eb)))))
(br 146
(br 135
(br 120
(packet 7 7 10 0x167170b3938c398cd5fa9904ecc56b290549fe7e23d7233cb393c14598a110e9db691f1359fa3d7215f812e64e23e6913a26f6d9495197a6a8f75bb416ea123ea2112b75a84d8598e6a2a0bf4252eb3aa3d3b1d)
(packet 7 7 11 0xb198a6d09137948995e843843a6ee64723e2208dc2d9e94ad42529b11f94a16220c5ab90e9d6faf612eb18207344d66a62dc16ea982ca52716642eb33761826ea75111f94aa5274dc0ee99b38bd9bc2dd615eab1fa3f6aaa90fda488f94a6ea122e1628f26e0609b55d4d377ea763a27f050874eb0445952b721642c9d6089b5bc7ca78c1456167584fee71f1122add69b81a3d72ed))
(br 142
(br 126
(packet 5 7 8 0x55d5692a91568ba840e6896fb1442d5ebd05ea9c5eb0e0637e161660bd599134325abe2e9d)
(br 118
(packet 6 6 9 0x11fa0bad565cc0d0b0932c60685a3c1e53a4dd1785824f555ca74a109b5c90b5089b1cc5563eb94ea3c2a5724dade0675)
(packet 7 7 11 0x27e9b2ac9486fcfd7b0909b9f91b44850b0d8a27f290df9fc6c4fae56b050df5156a10213a8160ad44d89d1e5bebd84bac09357b7e0af100e781955d6ab26c8d8ab848750b68f2de06a123650937285829d6284dc7c8f94588bac39e131b0a74d841a749326d8223e9b5bc0d6af9)))
(br 93
(packet 7 6 12 0x17305085823cbb4d4b613054abe4c50b18b8f99388dc2e12fd047a544bdfa858949b52b638b89f20685a3ca9054c0c8bc2d1e955cbb4858aaa5442e129f88899077aa88fa3e2a12743d3616f94258a14397c0d0b2a65560685c9ddaeb)
(packet 7 7 11 0xed7c85a98af975c8c4c8b55b9be17ae73e58a11ef92229d0a935bb40d2a735af5d62229d09d75af41ad8253d1eed5c8828952d5f26d84c0c4e9092e5be30c16e9b98c0c7c8455dab34cbae6e2f4759fa9d09d73d4c759db3793c2c698d3938426af2f7589bbf40eb319b89d69a4eed13a22ddae713a12f8a9d497a4f0b76baeaa9f))))
(br 142
(br 136
(packet 6 7 8 0x4794316b092754eeb13a5cbb46293a0ab84b149d388c52a6b52754e1cc5558b4b185aca9b2715e287555ac566ef9)
(packet 7 8 11 0xd31864dc0c8283fc9c9b81d0c6296b4d13a136e7829f23e69a13387bc57242499c141744698b2384bac415362ef4311a9b17aab75c0d4edf0df8285a91b5513b49758c5093b16974318b5503aa843fce64da358a5544f93b575ad247591591840ad49d59859d34605ff5739cddf20b759c3c55846aad7226e2b0342ddac1))
(br 135
(packet 6 7 10 0x37e5b091be10edf49d824dc30e37312121769588cf58a44488b162a40c9e89584b7c96c6e0af9099966bd9aa0a4dc33d73058dbc48193575a4e22b2705ed56830b2662de9e2de762bcc193c1622ed)
(br 93
(packet 6 9 9 0x1f284bae226fc5437e2a132eb29b15095759117fcf5f2c50538a9b7d2a919384a52ac111b1b84845e76df789ff05)
(packet 7 8 11 0x42453582ff1dad303ebfe2a1fef1127399fee782c6c4248484c666ff42623155a8a69157cc45daeb07fd4dce0953ebfcb91277884d6deff1ff53739ce361fef16985341a6ffb9c44fb1505ca4f1185bb5d610b9aaf47f853636ff5e9f315036d34c14a834c6c49e365b855c6ce6bd7881cd2a23612df08aaad7b1b73c152355))))))
(br 124
(br 129
(packet 7 7 11 0x274539275ba0c47811a756e4755625447a0d3e73173aa84ca3cc626ac146d56355062a44ca9c485aa833e89bdcc8339bfc29d1a235562745091aab6082b4eeab176a72aa304aac94ce834c8730e609955d54cf5713a152e592cdd1eeb09f4c91e09d4096c7f5bb0c6a88eb04999784c49faaa1e99304ce4244fc9433872cc64a61cdd1e4c52542411a50eab096099d6e9b)
(br 135
(packet 7 8 12 0x14c264fa2529abad0eb305acd5414ddc216a5050f2975a12830b59b91d13219d6ae1a982056aeb0b575a1d6616a2ce629b2961851516a73a9b8413b533988307139a74fec35bd344ee52a0843acc1cd1e27b6d5ba7586d50b504eadc8fa5cc5362771d1573d84821d335723c1fd069badd871116e2af4120b09598abcd447949a789ba56634d02d8e6879b84ad3a7f5bdb5871b)
(br 117
(packet 7 8 11 0x235771517617614357a5c249e8a0aab4bb0a6f1547c944fd278589923492c84265125647d28d062aad125858bb055a357695cf411eababc7612c114e1c28f7295623d86399250cf15099afc9c23d9272cdd671b)
(packet 7 8 10 0x1fe3fc7f9cea6a1c841829928655d07417fc54155b7d0dff090c71ab09858111319ed0f4b0aba0d0e1c28716a738ad4dfebb056acd76132222b74e84eadce6c37382b4a741262476d6831aac3296a0826696ad41d0dff27027eaac77f9c20c15abfce62b4939c267598275cee509d73cac729054e9fd871b))))
(br 127
(br 117
(packet 6 7 9 0x85538a18eb94a480739bd055a8f97853cd4afd2637150ee4acbb11b1d60872d242bf33a0a9e3709)
(br 114
(br 96
(packet 5 6 9 0x88a3c0e72146a84475429b00875ddb51b11097cee2a4de3a6f9988891111173d4e4e7340d6a9f)
(packet 7 7 11 0x539427b10912b413853e4ed4f150a98aa3c0b53894f4d8d88bcc40c6418e78d9dd054d08f9994ebd8aab41d6da8e8b555427d2a53c6e9a11e4de8a426aad311a8e88f56aec938999ec8fa2a3a25461c9cb6c26ab3104de8b33308a9618ad5ad351228333266a09f45353b99a2e4ee82a922e234a0a7e76ad0aaa158e106999f4875da9e2b11))
(packet 7 9 10 0x27c2ab15a6ccc2576199c44298e71b12d60882d35310e6c19588a97b1109946b06aac722a4561210eb52a283a9863cac468c74f94c82d2428b098887b0bbd364e7360d6c056a64aa533da9e66bb0b507350839db6373350d824749e93554e37312362d4e60fb6d99b062228227e67712664cd83111772f12a053a9d566661c6e2ae7)))
(br 117
(packet 7 9 11 0x12587a3c5682aaad4e4bc2355ae59bc545084ca851e0d2bd12f59a653a1074115610a46aad831d0a4d05672f0994e8e14a51e2443792b97a656610392c8c19c7360c755677ab82345aa765b0b2c2275be1929d2ae4b231be192a19e9ca37c325435d92ca50e2ec2f63a5051d94b7c959ca6fc6d4f09)
(packet 7 9 10 0x4d46484957a6d94c242a6899284dd345aca5831d25a284256829fb8a561be83304a0d0c506d733222102831edbeb3aa87324e9d0e64fc4ea24736f8738da4449e3646ce72b618713044cd22d5093acdbe27e916a8df60d0c93c963ae7)))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 ex5 h3 h15
  refine closed_to 109 (by decide) [95] [131, 119, 125, 113, 101] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact ex5
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ex0
    · exact ex1
    · exact ex2
    · exact ex3
    · exact ex4
