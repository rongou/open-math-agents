import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
The bitwise propagation and its soundness proof are adapted under Apache-2.0 from
proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H1.lean on main.
The endpoint argument is adapted under Apache-2.0 from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H3.lean by @cole-dexter and @Genbox.
The certificates below split colorings with red sites 108 and 123 and a blue gap between them.
Each block packs the leaves of a decision tree and propagates both progression constraints.
-/

namespace BlueRun123Block4

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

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
  | zero => exact hm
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

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  exact lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (show N < 512 by omega))

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private def force15 (M d b : Nat) : Nat :=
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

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

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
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

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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

private def rejectBlock (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect height code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let v := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land v.1 v.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma rejectBlock_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : rejectBlock N g rounds height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectBlock at hchk
  dsimp only at hchk
  let z := collect height code s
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
  rcases collect_cover hN height code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 rounds init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn rounds init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (n := 512) (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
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

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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



private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2


private lemma checkedBlock (g rounds height code : Nat) {s : Nat × Nat}
    (ok : rejectBlock 218 g rounds height code s = true) : ClosedState 218 s :=
  rejectBlock_sound (by decide) ok

private lemma atPoint {c : Nat → Bool} {b : Bool} {p : Nat} (h : c p = b) :
    Fact 218 c b 0 (Nat.shiftLeft 1 p) := by
  intro x _ hb
  have he : x = p := bit_shl_one (by simpa [AtBit] using hb)
  exact he.symm ▸ h

private lemma atGap {c : Nat → Bool} (h : ∀ x, 108 < x → x < 123 → c x = false) :
    Fact 218 c false 0 (Nat.shiftLeft (low 14) 109) := by
  intro x _ hb
  have hh : Bit (Nat.shiftLeft (low 14) 109) x := by simpa [AtBit] using hb
  have bounds := bit_shl_low hh
  exact h x (by omega) (by omega)

private theorem endpoint_blocked_blue (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = false)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    by_cases inside : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 14 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono t ht
    · have last : a+14*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (14-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(14-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 14; omega)
  · simp only [if_true] at bounded mono
    have inside : a+2*d < 217 := by
      by_contra! outside
      have last : a+2*d = 217 := by omega
      have endRed := mono (2 : Fin 15) (by decide)
      change c (a+2*d) = true at endRed
      rw [last, endpoint] at endRed
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 2 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono ⟨t.val, by omega⟩ ht

private structure CheckedBoard (red blue : Nat) : Type where
  closed : ClosedState 218 (red, blue)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_0 : CheckedBoard 0x28001020010000200000000000000000 0x2000000000000000000000007ffe000022222020000000000000000 :=
  ⟨checkedBlock 7 8 14 0x11922f3b16a4fe2612b3f2be2f0d07f5698e2a452a6244d2b351a64fca9a3c945f8d34b4438c93484d4acfe2624437ab59b0d26a668915cbf62e1cc6323e5ed52223f54a2e6724ccb91e522435924ec18e224e9d4255fa9121a48c257e2233b26a52846ccc37d4d2afd2d55ecf0de34c5299f9b5c85f9ec92a9676344678fe295a6b914a34d0f3ba38a514a678cf50c259305 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_1 : CheckedBoard 0x28001200010000200000000000000000 0x2000000000000000000000007ffe020022222020000000000000000 :=
  ⟨checkedBlock 8 8 15 0x414fd19f170a6244be45cdebf15a9722221daa85851978fd10288afd9e1bc85ab52f3b10a2fd5a444856786d1234113925cde2b6230d12d86cadab3113e9789f2172d0e25c9444fad5aa27c4fab453c359229c5fa7c4fa5f0b2564ae1ac92f93b0e69f0e64167631c56a4616bf15a2f499bf4ad4fb447e93b3987d42cad6a90d64cc4f64444fc2cd121c6a8f63568ebf2e52e35488a1a7d2e4a1678a715abd142cf83c242b53143c7f12a888ad5cc5d8e217311930910ab913e85b44be276144889f52b6aa0a26ed51aab597a7c6aa1d4ea51a26a87b15b7f222968914c45f9fb4722237ab67e52b548695a18d4ec98b8c99b42f94d6f0ad1aa0b4ee43552913dafc5fa5e1713 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_2 : CheckedBoard 0x28001000010000200000000000000000 0x2000000000000000000000007ffe220022222020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x23c8890a3f50510ab53ea7c3b89f41d6a0e6994aabc3ea0aa511e0e6d52661f496436068f1aa974f89f57ae44b8712bc4b8fa1fe1b094153e41592a115a2e51a234ea2b66a21cd15944ec8991337c2d5a2b54f356691922646513b6ab498a261fcb914b13b687f4d59a2b456c657a79928528fe29466c8c3f94cf229436d546686d1ccc592ad6a8a1294b922e52c95ca485b3cd5988b922ecfa790f2bc5cc5c5c917ad8cf216a52852a8f9d9cc5088b9eccf66867b355e284d10ad92a944690b2165929cad52cc456a162850e67b344f97a6791a50ae4e642d192323ab3452ae4c74306f5691f6483da735f25627d323dabc4fb3c4f89f37b566229495344929253255b1719f079dc8c56a766aa16464d542c319179da162b464a17691595724b17a190b29cfcda11e3ac2e620de5eab456b24569422b5925315a464becfd0e47137e8950ea2852b3b14c8591e6894e1eca7648cf18c568d564c2d42cd19e468cd49456a142f88531a3622b92165e8cf232a3a770b668ad20e67ca42b61747095969253c93b46c457333216b7a1e42c790c74314e7e42c64c5c3b9a3312fc4e1a4c42f495db6168cc94a1c3485856a846a95a3546aab6d24315a5315e3450f431924ed5a689ee463f452c64c634485ab50f89d74508d556953648ad48c5090b568ad64ccf4a3543d91a1a6173329b43878b894ed526abd2a8b956c689a4951aa57d115699256c692561e0114244452c2d5b5719234513284c91a289942649561f697e93b1a23455f0b22230ab6ca5117e838cc4a76ad4c6a91f568ad2989f23ead12ad13d88c93eafa1c8c478379b55a87c4eba1ec5690b92af44a88f3789f3892353b54a1c36de7315a14ead3d8ad1bdaa2e59e3444387737ab46a9fac9858c9226246ada39927f88b361241c4fb443da0e951726898c336a20f73f27f2914335958fd255a323048a560f331423a9326a8c91fa4fb44f61a23f54a42d9e7317a4659b3347c241c5352348c94d9e172cf0fd6792b3da0f5339d3e0ac71fa354961bc4b8b2631fa18e17232227e813cea631c4ad8588592b31c35aa4bbb91111f0d1292472b7eb54e61ab1713e25497214acb54c70b15a8d10a3caaa3548d0a6a9c2c6ad0e5a12b552430da6890d0e4b1113e4290b2927160485838951aa9f4bc16761cca388f20a23e8f1111e953a8730479ccde9548b3e9e41c730c659c354e2494d28cddce73314223c40cc98890382d0ce33b20e41c91959922e4318710c64bddce69da7c7eb2666cf11a818d51ab6f1aac72523f622495036a8d51aa29dfc6ac1f16355359d9cc7ea44828536aae53e1323fb555a15a31e9b311fb1964c8c7e853489935fc4792231d0c965bc56b54b8a7c6a89fa6972631aa31ae3339d92119e0dd1f33a7c2e121aac91bc9295a2b47d6a9ec9c90d4d5ab3125ca188f0727710d4aaa486a92409aa7d3d90d0ad3b8cc3d9faa90be18c42d4ca38d5a4a3cf67d0deb99892f0b12e45d096492515ad51322f52992c4498bf4f62e4d5091569ecdf238992341c4152a48a644361648c7582885c3c30952915e88f2170f5a9ed5ebf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_3 : CheckedBoard 0x28001400000000200000000000000000 0x2000000000000000000000007ffe000032222020000000000000000 :=
  ⟨checkedBlock 10 9 21 0x2f45ecbc549111bc40a84ad8b86f85ae47e897ae6560b98bc455aa51728390f4f4839732f868a6a046289eb14b988a949fc4c2632f368c505e4d498b2456655293f89a1e2ea71619c839a6aad112184649b462cd48f5696b3b888a50893e94ec524a4962214f3125ce64454aad84a7c868fa12a92864a26270d508a15c88d1d482a02226449318692382b2446c05422234353b34508fdbba221d492a270140ae62e4d49abf4308ba254cf0d222314e68590152e2e0ff0b86ab464862d150b28a4e58b175685092b0b8689cc5dfa7d1012647e90133a9d7a18c991fa53c82a033b11a18e5685a4932a11fa4ec7ea151180a9c39a6a4c501444fead8b90d21b2b0950ce44d925f266918689dc960aa109c8553267f98c4c1c8969586ab616cd27e3ea565a866c041c4e6ad2022569a1847d27e911456293d5a4056abd91c24f64d4479014e4f666c4c81895314e611a7145e264d59b2322eb790d47a1252c89ccd1766c2c3d87ba390d858fd91a66297131fa5693118c1f8fe23cc71320b23a485f4cc5c9aa470366a84869011c480c6c86c1d1a25439a355ab93793334c8892b5260640eb73b2062f6862c3439d8bd07162ab531c5c8c9d9239a9234c43c9ec95a22278fd5a2344b95a795e9cc48e8aa58819a689123a69f57a9122e4360e8d91baf9290be6f247092528b9059dd0c2f4e75fa69232ab1113141c83c162284d7c94891ca6765b498aaa2b207074ce225bc2740e13433894744427222586465dc9fc1547959235262f4512e3994591c25fab94fafc234a50a532b1464a02295038999a5ca3c1d6622047566972bf28e2fc56aef11988770bea123d2244d0d404a721a1c602b51115fab59a29c8797c8f20629d1a62c04fd529ec5488940c2467f13112bb97266ab57e334698d3978a7ab69a731ed2e6f8b86f0df010de3f602a525e18a6f3990d2230981ab48492f234a6b527e1fd5acd8c916b2516acd978ad1a61fa9444d493245e54c69ced8a56cfe2ea743b2c8090e5292b4f880a5c80c25961faa915244886aa48d2965650cfd34e02434b397f25ccc54d0e1e9728e0e24b4448894ca3909a8a236d869250e21c4da2a56a5094ec22473b25e828a89c677432a251e62a9959412224f0ff031fa3ea5d129f5c8d340d0d20218e1a43532cd2164696d414a893b2768148e9a48c84c14e28d2528bbf53eb911a42d8b53cbe4ed0b8688d8094340c19e170d2921c55f46c059aa15f8891a4991027d1113ea1a1ce029f0d6878fd2224457e1c42f4b2063f47e8b6c244473a5cec91a2223d2240482c8d1b094fae57acf22e216448c5406466f5694e18c56c2c62c8ce62b47e901628fd8598cfa0e7314381fa734a9ec86913338894150d4062e324fd1fb5312280c8c89c2cdea10fa388bf17f3313f19cdf138584a9bc9193b1be1657d5141cfe7b0fe878884391f4380ab47e91380af59a224629f444d749198a730d34f9130d4aa91b0b48891132c51315752a89c2c4a88f9d94737a464ed3e1ec2398435a7c23a3eba48c91cd7035324a4cd07889294ad5d44e176d3985f8bf3f9ec1fc899bce24947588c2c3fa1d9aad06315a3492acd08e3247e99ebe735f89507ead3f836b142fc96699f4569232476fa29cd3ea78492b13f2324a43ede27ce69cc4432c4c809074fc24a98a7574aea263f46895263234882c8d328a24899131788f2267f0de51859132767f918d35dd3e6113e32c53a7c85a3e8a4a430a352a7328a22f133fb362248d092467f80ab54ac7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_4 : CheckedBoard 0x28001010000000200000000000000000 0x2000000000000000000000007ffe400032222020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x2648690d3e88695d1f0b2328590a2a50520a2666b38af51e48447c35129f08f85842a253e2948f57b1c2f466c8cf64044d47b47b343da7e4aa2e1a44a91e8bb359f0d0f61ee77055482acd5054253ebf24648c52cd5371a69d1128cc353e29489c355ec50b51a6a520a411af192253e55d214a49f0e64645f8a5578a598a021c43f4ab3646c727a4fe1a1cd3ed73da9c808734fa2e48c4fd0c52887919dc5319a7123c1948092ebe2f4e6a7578a9142cd2165151a53952234fb17152948a74a4808cd2354ec72a6467b11e11e2266b138b9bc9194e488bf850abaa7bbc8ce69f5f90b21627d4d86ca42967e29b5382c65ae1c41338ca249b8e2c54faf5a622e45e1acd17e13e94a93338cb5d9efd22645c66c8ca75782a57a732be17b5fa28c798abc448a981c5c9f5f866abc8291e29efd20aa9953338968f54afd9e40c57a8f534c4a18bd202a5a98a3afe8b0520640e1a1f53726a7ea53595e8735bc21b8388aa48199aa15f822622416a6bbd0ca99127357b3daf1b1a634e1a0e23b11e3ed0d4d15b46482c35125a4fad3232444fa735e942275091124c8a9888a639b5d8a3347e9299b91e23c548c54fbf4508cd1aa0a992622660a2259f5339894839a16897e9c48f99b5d5e2a64c6227321a295fad353cbc3da161ec3dc2c538872952b1921642ee229ebb6113f466168bcd44a871438578bcf62221c1fd0f17809172768ba1645d37a9a943f8ae5150914a2198436a7d4e1cc439119cabcef230cd1013dabc9b8afa2a7e465311f0a71726a8d4386f85c4dfa2541c68a29d4aaf0a59fc4d0120285a230926a9194513f7726b5b13e1c49fa9c8ce60af1342bf57a27c99931262715787515e6f89c2c4f9399899a1bc98a2627178688915f0b0a644dfa254512261d4959d8ec9db1d9a15fa2c355b578fd0a71b1fa335093f68a4d4cd8d9cc7ea022bc5dc7ecd1115359a33212444a273539534fd0119b094ab1e467b2463893b0f72339a7d7e31c8798e7b266869319b853cc4e60f73181a7c298a290d9acc4e72f12a9aa5e44ca2c443687ba288f09947a567297c36624a44a9393f463d5e271152c2dae2620da8918a2887d7e9c497a9dae15c288577ea3c3098aa752a7c9f852ca5fa08f0b662d7868d74fc889fa448ec5a9fa714fc2c07353c454b1769ab49f95f8987b5788715a1ed4357cc65e2bc5a95f29678b50a9cfcdb138b8cf45ca91125287b4243e99ed74795eb5212bf82894847a962669846abd0e31c5c404912764066aa557b3dfa4fd1f10e21d4a2763da960b2f0870632f9b62717276ad90d21a4360b2f3d9138babd8acb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_5 : CheckedBoard 0x28001080008000200000000000000000 0x2000000000000000000000007ffe410032222020000000000000000 :=
  ⟨checkedBlock 8 8 15 0x43c4b1fa8790782d4c689216b8fd1dc82a842d5a2415422db08a1639051527b12e6696a2d482ae42f61258cd4a468bf66a2f5210e24c8975a87ecec9da652ad109f335fab988d0c7e94240468bf66a5dc9916a2d4fa7b888651f4258a6b917ad10bd1ae66aa482a86b216a9521648ae44ab4623070e2528fd1115a8ded74a942991fa8790d09c7e95e76cb0e25a90d2d5964a491509ee664321e32e5e2673632cf65643f2224fc1c839076ba647b858929114cb36224f6bd14a3f4889113ba647e8d71a4e23d9949da5d7ad10fa45c90c154a43d2acb19a27c4b13e66c45fa0ea9565ae686414d120ab91fa26afd26286a56521bcbd1969582b5c6b8bd3d84ab5d330f1fa5ca7ea6730cd548e62d4a92990520a535089f2567d6887509f39af446922b97e9392024baf44fa853323 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_6 : CheckedBoard 0x28001080000000200000000000000000 0x2000000000000000000000007ffe41003a222020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x4448f2223ac849993592a169d24a4d485a544aa365246c9921622fd2563449d2522051a63a188d13e8f81a848ca168091249439cdcfa46492c3490c4486892c36770b5f85f20a8c9c486c0c88a9241c99bf481c46da4cd0b27e56687050e711928889c44e89d26d0c4798c889478d9cda22770380afc1760a0e225c168e23c47aa44b91b3ca16227d11e42a0a23d3d31246c8f2e87d88d64c62147ea74a6894faf4549056589d0e21c5428525ca293513345928711b468a7e6f112362a49d91e9f88c0423d5d26ea925e221964451b4fa1447a5e0a63a194712ecb26b25038d168657e322fc8da53198690d2373128627e764f9ac4494a4a32ca196d28b35a3a7ca39969d8d86326aa126a2848cd268e8f95c16064948120e4c9190e2d11c9259a903290d22f51e2f492d649ac2c859a52e3444f4f90d1530b1024c92f47a5c4bb2c3e88f5ea7cea264cb152344876112e25e170d21a34455a2cd6e31199ad4829052240b89f1cd224a48dccc4a53f5913f116b891a7afc4fb1d7a4a49193b0546897414489114baf4918c794a0a8d0de54c34d844a964a612a2331837914829054ea357ea918e2249d2fe4a48cc782a7cce206b50de398c79c91942e961e4c22849088d9ca96a9a7dae2769f0513a4144c56a829653f0d17a9194b20ad1246791228d4f89f54905152bd31c5e94546a7ccefd8394141490846622bfa78818de69c461a752161a52e25c889560a22212c399bcd285afc34a56974e90546481a76a924a7323231ce6794faf43482c9bcea951520e235cda9710d81a7d0220a9f3aad51e40c409949dc04858524a51b46c34446aa3451afd06988911c19433f6a685c14299a653ce248d0f21a750ded75e894a0a7146a748290d25235c5b1b46a84298fd4457a3451a1a486c2c36a3d6a50a5c91902444630675e8ea530ea8f4eb1d0a0aeb51d43890d11939c153a43517267052be3189110e666f468a927650ad502bf102204ce43443c46662334121a48490cbe0ad7152a0c06a69765ae42460a19623d3e1bcea46c150d4e89a8cb82a754240d2d21a81c9440d331117e319072222be5d9aa33250b988c16062162050e414fb251a63ec350a9f1ae8692f818712430b21a874c92524aa28bf81cd6229712921497206879aa32cb5a885a648c90b1a3113191a9720e88a0218c4ea5d1240c9108f8390b889f5015f91941c8588526e897e8fd83ccc7e93b2368a7c8891e42c8290a8d5f98e2472541488a068f4fae57b0921a4c9110c671478fd08f11ebd99c455223c21cd720b39338692051ea91ae2a51eb55c8d721a99509330e28f2061c51e992a64c9174143f6024f480c9492a064968f7788977266446ef4f829a48c87520b330e6aae263623305a99ece22f45eaa6fd2647e903acc16f21ae0ed2b0d20a7eae616a90e2838a0a3e22444712230b5e907469052228f265529d20a43532404c087b47c15238d90b0f6a983a857e0a64788120e8d50ae58ecd103206445035164b191fa954790b3e9a234c69863153015e89d2766b94542632bd92a3c5e9a6428734e51e23c478ca636bbf5720c64ecd7858d7216a988a3c50a656a35ca10c61a6572fc94225aebd0752a46895240d01445ae635a9a68f09723d72fd4f869869284959073193319b4cbbc2e0a34c47a2e44425ae85710e34cde4651a2b9c9391bc22994c2677e9012347e9a65852b1d501a2c14858fda2c950ab9638fd2843a93b222d7199531ae8198caeb51337e88b9fa53e7273a9a5d96a5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_7 : CheckedBoard 0x28001800000000200000000000000000 0x2000000000000000000000007ffe490032222020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x8112e8f06525d1f5328654c8f4b9cc4860e0e3532429739abc9d88f27a56936b6d310a3d84f9f8b90de952b58e4b8d11726f2a43d8850f65f52a9e5e8725a83a362249fc047320e224734288501d1f5d20eacaa45ca5e6656d2912e4cd0a23c44dde6b7f8188924abba6e81a3da61e47334c8c929a19439ba3641c41eda6d1322251f09bf91b41c83afcc263cd84d60683d0cd33d89edbc2b9375bc819acde1f4f2a50a699a5c216670725a8389712f41628975287ea9452ccd37378fd1cd8e27f2142d641c65225c8ca3e664fd3d838a551e37451a22e5fa27a89112d320ec5908b94ce5b09a98a5242346df430d31126f0f22952937a8e4d49aca67e8f3dc0c7eccc9996d50e5a40c81b164b079d88520ebf90708ef7530f6838b94692f4311e22452c055d428552428f0e2b95492e29c2a8a72267e1c60f0d20e1eca55aa3c46a0e5720e47ae6a60f652a3c47ae6866312e1f457b48899a889112a90be54a151e15c9fa3e52d318a358fa1f435ab6b67397a7c888715a85b4b8be444973984860e535784a9bda62247b2223d8891128f1127b27d743e8bf2376f4488f2ba1435972970f67317246c5c90aa3cbe0e4445cae7539f8891ec44a368511221497ad51f5d25cc6264e74314a4fe924ec9fa3e4a0de11f11ada240c242c467e7114a2149fa46227d97b4c56e421cc92a1a23e7e7b8894718a4de8ea58dc0d3e444c729c3d9438385325248687070f7039f894c1f1e9f05f528839c4319a67d2e53e2954f2f43c14958af12e9f9aa8e27c4f91337888972a494a945f8b5aa8b98c88f0f6a6c367625e6f1109f9489f90c1cc623c97a426d11ea90a6529ec888be870f6494889ed1ec71115492518e51c85a6a0ead3dafc3d87b4b92511e52e5e225fb352944dd1e59d473dc469a5449b95d9a88f84cb48891112e7356c94af9114365f21ada7da625cad132274891fa5ca5e9a4460e9f13e3c89f83b1c929474b9251855214a2227b41d7e8f22247ae53e2246524ab79253f50a9f6398c478569114783e89d2e7b5788f2223d8b9298be974f9ce862d4a4842991a63191121a88a153e2548728e51e869f4bd34439521458ca7e8e2fc5f93e57d845f92529b7f4fa1433541bfb1e222bc92d1dfb0715a40a8249423d3e23c913188f21db54f085638d34fa1c31d5e22a5998c71523d92563d5e25c4452f4747d6e270b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_8 : CheckedBoard 0x28001000000000200000000000000000 0x2000000000000000000000007ffec90032222020000000000000000 :=
  ⟨checkedBlock 10 9 17 0x10521217d3efd2024062e2953ea724642c92cd62245e021e423c454a404faad2523f6021c60ab913e1ec9f5793b27f0b8986f14f1320ab931d2c8586f2e2414a9a0b55a2abca1ae33b0f253918b91333b319110dead89dbc2b462bf438c468a4d5252c3118486115a7713229cc27b11e4398c6289f0f70b223175683bd8532791174789f1fa475689f629bd4a19c52a3c56c4c568ad1c55e7b0b9296a61eccb0b448ad0ee8715a2f91a9f1450d55a6f13e2bc9f13e8289f539ec4f94e677e91f51d0113e28b297e9675465b110ee4fc2d5b5d1015688d27c9d853cb53bab9ec4486f44d8a99888ad14e46a7e876f919cc7e8ad538fd0df2315a6521e3318c1cc39a255a294eb4514a438a74f5c8ad2022f8b90ccdf2314a2f94f0668f37c5c56c2e268505f41c8f4e857a2f0153b34568fd236a911e4d4fd80c4c66c0d123f4a90e641c4e99c4ea66ee912370115e2b44b21907404be1552b6334544c5c94557a36a633480ae4afa0c444c9522bd13569132642f2b4562b5018dc5e4648457a4466c046395318b211c491a289e945a1ab4484afd155a7d15a40a4626464b518ea9c059a31cfd2349184c4409cb8a1f11578ad24440b34a615b092aa2b466b1c86af918a9102434479dd52911111755254e521f61aad89c2c56a6a3f64650d0d15b2b406762a4a1a472b0a74ee47010fd3991b91a459a4ec869d488ad48890b21b3b4888f4b50d246fead2a68690d7ec0627173d901101449017e8a94ae0eb90e66691315275889ec3356a3f49d913928cd0e244cfaa920e4eae6227ed1cea87c2cc605456a5c828ad4b92320f0520e12883c148a8915a97bb92c3990554448f17073897c928535960a41d4b45d0b56903207071b51f3b1324fca1c8dfa18aad83cd85737118a50c8d1a335b8cec478fa1ec5c9f4a63f49aa5c68c8ce747889112e45c8f65324b3385c253ebf14a6884ee4a2962e7b2b6294751721f49fa96265747c2d5a2e4671729085f9d8b931c2e56444568851bd73178090b2ba42e12255323d9848290f10b117e91eb92ae358f65fc9d93b52a3e16ad1121d54a9d638ad2773f21a7b1072a57251c56c246387754a44f70b5f8a4a4a4968f3b24a298ad3e84d688990f27d4b9031f513110bf44c14889a24458e344fa0ecad47a953ed3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_9 : CheckedBoard 0x208001820000000200000000000000000 0x2000000000000000000000027ffe000022222020000000000000000 :=
  ⟨checkedBlock 9 8 18 0x69c14ae99a2222069b1982ad4648c99b86d2331d11305142286320c73788a956aa71197f881415424046321a42498c05334b1129ec15110e28289dae8ff27a92b53051ff0d08982a236f129054448f8813ab14764c5251331180cd45c93a3fc37a5cee83a34889251d60e4149d28501c2c656a2526f0be1f5fe6329a2785ca5cbe4951b37a2301065378c564be4a586fa79253fd5b27a53450cd48cca6be6f24a978f85093d3ca4a3fe326f0de979bc154a2d4890dea50fe9d092b90df1b27a195924c6330d0b5378893fc4447592f92327c8b586bfd52c304352846d0e0a23243cd53326b9750c476221d46523b9786aa4a1a356a2e49a93352c744ce224648cc44a5c063a2349eaa61ab508d8c8a5a9f195294b53cac94b354ec15860cc4154b190a582826552a18cc632b8c5919cd919264389d72e332363a8b6638e8991f48c919284b63792f2b3dad51ecf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_10 : CheckedBoard 0xa08001800000000200000000000000000 0x2000000000000000000000027ffe020022222020000000000000000 :=
  ⟨checkedBlock 8 9 15 0x4788511e7b8ca829f2665064a4cc4f90abf12e25e7e4646289f39ccd7e6314a2e6525fb4ed62a47150676c312517f3b4f94144d1f145153398f9099fd7c9cd1ca8951359292125da08811032550469c34a2b125045e9031927c467e89dac378bfa0c6c8890162911132b6ad6833b61c749589f11b19869472035f152c30a91767646eb2bf4663a2a51930c66a8aa092524492d0676a1afe22cf23a2826b23b2915f92d6e7e3149d18a15aa9296c5aba3c50c23c9d92aa57acf13a6989d276286a75562b0d7ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_11 : CheckedBoard 0x208001800000000200000000000000000 0x2000000000000000000000827ffe020022222020000000000000000 :=
  ⟨checkedBlock 10 10 20 0x2fe0a4ac62afe3a2a6169f1414747ca3a86c145a85114a2b5fda650d7f0b4faf4408a58c90b2875923a85df4858448290d20a868e616475534f0f65acc6475533f5a8a921642e3242e0b7d5e882ad44e8711f26f1f2404a64126b1d10333548a910a815caf44090b5c9d57e16a9d92b12b38cd50b2dd2c3692b204b642c39d6d2b5e85b6696b2d6812564d4539dd5c5e56c7cdac50c970b0bafd3ecf11d4153e25cf921c41429c352e4d4c54fc2d7a3447117e5ab149b8f944d7e2850e6513e7326e698d35282fa9542670a57c87717c7fad9ed8623c8088f4faf498a1680ad47cd059e991523e4814f89f17297678bd28264b3c678d37fa6e42c5ebfcde1bd0e4d4b952b0c8c8cf868c51f4e69f13e7ca9c468bf1f49bbfd3e4ecd353d0c56224d310d08ab9172010a22fa257a17d8abf0b9699374c5131a64151ab91a68161a94a7338a72320e3199fa7c4ba66cf1fe27c4fc767e18a9f7c8ff6489f12f4367cec9297e21acf17e19f0d31af53e18ca08cf98afd530b298c52024b8ff24a61be412a5e6e20432af682bf2021873762b4c42c971fecf202755f8cf216ff61ad45a90d14d8a2045aa02bf389053fd129f2521fda618a774ba95322facd10b61d3250d0b4bad41f5524fc8c9439dd5c4096d6a9f0ff8589923238aa59e27c27e3ad3226465531a699a253e4fd9f6b26e4657e26b3367c2efe25d2abd12517ac54f90b4045e94166aa57ef90de2248cb15051a64ce32b54f8d30977f98d4e0bd379192e56a2f505172b52fa7c56a54788f08f3188ab51123fc474b8d30be7d2b689bfc9d93b89ca54ac32163fc69a3cc5a187dad90518a532768ec0469a87191a625e8e41489adc34699cd7a9f1054f93b7f8c94ba9cf71111240505298ff0cf38c14a150d1e23b0149418e0a1c485b3cad871a1a97474787b62ad41b97a1e467ad68eb92d8a10e24050544af4de314a694abd9b98713e296164660a17c9f868b519e1194f4d468ddd0d85c169616b1d2b214b5ba5c148589f828898cc34de41446c2d1f2169f9ba144490e33c8fc14ee14d3f9feb52385a91a7f27e6e99618730dec321661a7c5e8c33a86f5a90b30d3f4d13e14454c3587312969d90d20a8d8582a4a68dcb90b446864942324a1b4ecc320b4365eae21695c14888951f61aa92162a61a9da7b3c4fa1627c7f0589fa18a118a8091d3fe26c3988cd23b0152d9e991fe2a5532a69f42eb6414a0a96a91524cc747f9053a9014c8cc9d8d24d5326f0a69d93ba1a7c3897219434a05524d54b4c8829d480a64664ec86ab70b3785a8a4859545b1cc174fdbc7f8593a9320d36b2170d0ca43502a9216a1a649620a4c4b30b37d3d9e8f5f882a7d5323223231943a5a944782bfca79fec953c6c4f8d325cbfa689534c4aab6215a2977f9352174523a5151da6c849da324ee3a85cc49a9312fe171b6482a4b94fa5c14c479bdfe4dc4651256c3ac94f68f4fb4c4663a4dc8cae53e436164d499474a19729f4bafc868ff2f8ff4c86511a8599a8e885a24deff5f89b9fe8753838933ada37310f662a5d3ec910e089bfc9f69a5d7a1fc21c658ebfd92a588888bfc889119291a9f24a445febf24a7fc64989296691388b26122aa64bfc479259d9370f288c949d096286bab5a224ecec4691d3abfd7e48490a747fc75929f0879ba9df2ad (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_12 : CheckedBoard 0x208001080000000200000000000000000 0x2000000000000000000000027ffe800022222020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x434ff1aa25cb72972f9589d22280a5c548819d8d57fcae1a8f16a2d92316b612985f11a17d43236a8b516d1e2371916a475014691d8cc8c42901b0ad6d32464046aa951a8c87d1aa795ada677618d317b2521a1d51a9d2d68f5bc1c4c498c759a2049934d864ec4eb5462c5487948cee3a9cae44c457e77258eb34a0aa2275515ada6c38893b4ac5ba248e8b90fb5f9d8cd3991d46a742772b4696aa11aa286be9f8489926a8120e3a8759291d47ae423a40a960ba679a95d2b32145d1ac311a40ae54234ca789f1f93d8382b9a89926b5546b0d6a5bb54408aac1c56517aeb54ae8b98ed7d1a2d4a6d0488be44c4b95b8b547c7423e2325548d529aa94fb343891b41d1a2368523a99548a913e3546ec35a8911537d23a0949f668a95ccec388929c5527347af6024fc5ba9e4a46ac86873b42cbb98623a5de16b995a876926a335358e861aa49f1ff611de22444889a7618388112c889cd3b1024d63acd1030923aff478b95fc46a3a3347f9dcce80a84958c36991a9f6a8ff27642d9aa90ea336c29d5bd54548ff1aab9338ff1fed51527f99d2a17ca79211aa5faca52b924a50b36564aca923646e43658e90b24b2b1aab930d3f0512a33466c056ec9869012f488b349c909a5c742c572446628e96b19b170eb0746f162f45ec74b592a4accdb09730519a2f63b0111d13a2b11d25c2d6b5c91d66c44b58b14095366c6e9e13a2b54c38d5c5890bbaa3b117fa3c868b952ce64ad1111e474c717256b57f8cd2e66232482ae491c74ad8598e9bc4248d2671d829391f4eb8b0cea49059f92517331a18b9252692571dc585c8914e49a476533339ddc95a2e4d6221169241411388750a572ff4e94b12c4491d8883ec14e250c829f692ff0fa2585edde4ab94bade32bf1862e52e30d2b1ff294453a2e438ac49a962a116ea4a5ca986f6192e514b980a22a58e8ff1fe752332b1fe30c9ad5d3f8e8ff959111ff2b0ee3a83a9de3b7f0ea95aaa74618b7488b926ac38091d8392b1f32511aa793301a09251864747f8ff218691d80a86aad55f9294d44a94d8cc3484be490919509332845493361c661a285f31d17e2a68c8a5468f71d14a4bc969e4d49acbc4765e43663472639b6191714a8d2e5091526a871464da2951b46c746a9433691926a2d8e8a1aec9461c345f0114a5f854a9446464d54343893f20286d7cde2754a26a5d232a5bf93f29a8ccc7371d2366a92f3e9317ca1b476183eb0c3323a4772e3ea5c5ba950e2124744ecae1b197f9d56a2862751e52cb752bfc528bf268a5b99474a6663fe571d17ea9a5214a37dcd4311e11e5fac572285873328ea68beafe9e2754f61c6e722e44e9522c51d2357237bfc5f97e566713a294bf5b91d548d6294950bf5c89558a745c9c51e29e9d095ae57effa19d45892a2e4be30d2b28e5bc76664d6362fc4ba1c379598eb0c5ad7eff3a8b72be2c56eb9266c315da1943cdbfcb30d3064cc7504bc5ccf4f6194146d2f12e8c8b15b96430962275192dcb22f2b69ea9e2a4588a5a88a58cd7cb79989755e2e678e85c89752d3e57258292b4cc5889d2c4d22756eff1422a56a52c744b95d0fab74fdfe25c5f8bf9a9615ba76130d10d4b94b0164b2ca789d13b0930d7e216592e447a1225d73015a8ff1fe3fd7a94cac88ce47fa2232e521d446ca4bd16a2e57b2b187015fd561a266cb0be2fc52d045f9d48ca1633a794f30660e32cd96f484a10c6955fb2c5c8712fd2e52addfe3fd1916e46596a5196a184cac548a95ba460ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_13 : CheckedBoard 0x288001020000000200000000000000000 0x2000000000000000000000027ffe880022222020000000000000000 :=
  ⟨checkedBlock 9 9 16 0x1552930c8995ab5162958bf29452cae7b091195a9192fd5b112b65c55f9fa562b44f56a8910e4f65220529a6a5ea556e3e2d4a9ab4a5cc4568bf17ead948d32d4ad10e2d5a74b98d5c9893156ce456a6a4c498a95922842b46254a6b315ac7df257c61e14af99c30ee2a953c4c57e4c56e57c23d6ed310ec9528bf6695528e2b66a2fe33314856b1388c74152d15b8a92548cadd8613b3916a4ad1d5f9a6b72561a4aea749cc7632c913d8e8b527247656bf34d6e5544ead453a55934d4493d174318b75b475a58df2b32450895588a123a474ea50ad48ead2b9479865f4958f2895bc649b86f162535522344698d4e1756e5919e56d152c14b488e95b359f9212aa9c8992d6362b657350bf56a6a266573d7cb5432456d9d6e4745b9d4a196ec92beb795fa18a7bbc64b58b53245aade52af8cc5b9424449957d6a47a58b512a7f3784f23da63245aa13351922231934c69c4e6b1d2722b2b74ccac6993995cbcda465371924646498e56b715ad526ec30d31222445a9c55a2b4fa9d20a15c695aaa56e324568c92d8b52b4c98ed2d4e12a6f12ab525e2d5194eadd867ba686316b19232bf30e4242c8a7439433ead44c95a85a59352b5a6b71195b8648e6a743889afd32b123a4757e649519bb0ca692b3795b12250cac588518e871344452a43ba64ea1c46d56ad4a6ac24ad524bc29d6f09a191d2dcbbcfe32c9a589d1225fe9aad29a7d16a8f699ec5f8bf043c654eb56497e630d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_14 : CheckedBoard 0x80208001020000000200000000000000000 0x20000000000000000000000a7ffe880022222020000000000000000 :=
  ⟨checkedBlock 9 8 17 0xb728a25d873517ea3986cd26230c98d166a5a4a08ad192c59acfdaa2fc9f91f4766c4d2526a4752e50c5291f1353e822269d0b943a5da626a23d6e8925d7e4d4bf25c378cd5f8a5c589d2a6bf19b1934e261eca743ade220ee54a5c8f86344adc2945c92f46da52f4b23e2a69a4b89d2d6622dcadcc497179114d4899aa97a5afc9a935508a14391d23b358f85947ccd5fc65861435b14b4f26a52c4c978a516a4494a4f2fd3a29452cfc99d349f897a794fa5cbe8a5fc5f92eb727ed36a8a54c6371d29a23632c48de4c54e30d6ec564c046194b898c38c8b7b791e9e89717e9491f97919a6ad44bb148ca5e464c38f8974091929f2f18626b1939a968a94b263a4652916a52c0511668c929421e6a44d35a0943314c32dd921dc4badd7e50da7016ac24809aa44c89d4d5a47c61c973647d7123a61c0462a4a404a12da94c7c5bb163a334b7568bc94d1d6a16b294c45f8c5a594f4849e9cd298e8c5a3c4c285ab01698b51526a95f187255a9a7011135fce682267130fa5691b5293161880a92818992f8fc7592f90e65b91d16a30d3ac92f9431935b186975f8a523ab74785fa745f97233a9a2dc628a55cd3e5e2de7b1d8f8a7b0c4e57da78979794f0ee2fd6f414f6362dc5bb54b15cc764b05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_15 : CheckedBoard 0x208001020080000200000000000000000 0x20000000000000000000800a7ffe880022222020000000000000000 :=
  ⟨checkedBlock 10 9 17 0x3246491c8ce6c998973e43ec750720b331aa2e6c2335f23e60e63b59312631923307a9afc53888b546acac5cc35a62b59242495a9b0737cbc5488d569332825fdac97e6c334c219c7e424de97cae0b1f0ada1aa6335058f91f2d63d9734e60a8f97869a0f2f23a475135fa392f23abf25e5fc4486b26ff9f1014a4d320e4ce3269c445fb26a62fc82c7c3a886a9d932fcd84bb331f2b64a63f5f23a8ca3f5333e2c8fa224651d82883c6c66a0b1f2023691183c34999078f8aaa5c9fc1e1a275731d13a23b0d23f054b9f3455f9470ea429047ca0a1931123b055a8650fe7b41daaa906323f3f23e8cd2c4bafc83ca48f8bf9cc16924165e9d0ea315923260a993891d23b0716a88c9488a0a2759a2fd354bc99c6480a23258e84eafc8c9233f84d548096a1cc319fc5f8ac8094a458e9413260a14a295022fd731d0a58ea36f917aff1f1051f8654b8a537b1464a8232480ad4a58888f8b55f91fbbc6df331448c920e506025060a415f39b0ea6494b9793c388671c4c954875267114e9070a4b535449552f923e2293333c16be22497a8afc338631b53a2d9fcfac318a16b293e95320f5f47c5a9259f8bf98c35862451b4945691d23b794d6aa2668acd15a46ca93193294ad44a47d5ab4c8eb25f2494f90d35288e52e0e6f28e26a86b248cae24660e61dfc9e294669c44b8cd56c34df3f24a99907318f94046689d57cea4cc750da98b8cfd86bf16a2fc46b38d316a79a3a3e22474631073a8711f55a1bc7da087d252ad147b39bd3f6993f64d7c528d39fa3c7c8a22bf1124a44653074eafdab130e28c91f0cb0d0fe7b25d922d45a8c956c74cd7c847592ad12556ebca58a0ae48ecbda7076a92f1d497ce4c98287f20b1f2a60ca9d64837b248f93a651991f226f91d4a6ad1922b43d92f119d56a489c441511bb8fea7178ad13a1f54a4043f9f4ad5a8ad15a7f8cc1e8e0974e9f21bc4be2cc982c7cce87 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_16 : CheckedBoard 0x208001020000000200000000000000000 0x20000000000000000000800a7ffe8800a2222020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x529cc7519a3356a5389720a34e8a8f18a2c60a7352be4a78c5528a515a5154a734bb248691d4694232464c745694a8d5a9015c8d31a6b11018eb2464c145a99a2d42363ec98e886b260b9b53a1c829053a94115218b2552c148fa0b198e90d21ab0b151920a17cee47632a92268ca95924748ea0f2f8090511daaa7b352e4649530eb198e8c92760a265aa204a690d3ac7464c156a4e572c526e3265e545218e89ec948fa9a1d5598687b6553a2f23253cde678288fb243e9d5f21bc1fa745ac34b916af980aa42958a86864cbc54a834d1070fa7b5a9730d27a2967297c163a40490c35aa8daf85a8c9a68c518ac91930529a4a60eb516ab9afc74ba96af92e69b86a93d92104a5a0a1ec611faa480ae45e3268f2f2391123ecbc74828757c9052644498e22354828755a91958c74ba3546315264a6444a3f0513e3c7ca0a202f9549071b52a4647cca48fc14408a1115f283aa49890d20a6d21b9b64a54c66f23e4149a8f966919828ff1e4650d09d6f1f20dc8e8c9828bcdf1f2de8fc4cc76b1928387541c4092e47e0eb53549c8a1a894d2023adb52e4fcb5c660f0d2665342cad4cd8cc263a474b51529291da0d6c8696b8e89d2859297828d52c4b52024a9627111d4059a1d56aa97cd7c4a5aa8889111ad512f059c89721acd91f4453b0535593775f87720a3160286b2446905435196491f1124ccc6021ecea9d11a5f8c92fc648c58e8753ead43ba02404815fa0acd7c8cd20b1b20ad5205122d498a549785d16a669144647c06234914a905205126f3daa44e8c9888bf446622d492a55f21bc82945a713a32472953dac45a9122023146d46c453a58ae4fe4648cc744291acd0ee47c8e47df305071465422053a43480d3c7721a8d20a80c65921bc7d274eab516a3f86753d51888b540ae50ec3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_17 : CheckedBoard 0xa08001002000000200000000000000000 0x2000000000000000000000027ffe8a0022222020000000000000000 :=
  ⟨checkedBlock 9 11 17 0x444a12b6278d54dd7b2321a2d623191f24456a4059729416a842649ab591a326b1aa8c9a634c730ead50df11ad91906769c742ca3e2744f4fc8c5ea3257d2f29e9fa5ed317b198edac889424049f91cecbe972dc91959514516477f16a2756e4b18b3d9293d669252b2d34fc628bd92a1257c62adca118a5ac2603236a94518b2119a8c9555e8c54cc8c9c95526647778895317a7c94da89111ab51928b71aabda0a732316a9cc7e3a5048cc7480a8a5164a34e3a3544eaf48ea648e96a15c44355424863b019e8d513ab71aa3564a9f5c653230b7868a6929aac264648c27462b54df0188ccc6a91928288c948ca537f133658ecfed627c5b90913a4cc8eb7142c580c8c9e8d5a08d516f23c685bd7c4ed4cde3148095562a3440cf45bb5529848b786c745a89d1ab412b6356aa715b8b724486e2c549014752e354f38fb68991537720295a8c444a89d2aacd3889d2033723a476aa4759b23a65508a14f9c44f542d562be6762dd4d1426f4eca988daf9552aa8d0b2496a33d4c64661c37a8531a0c745ea3a194a127cad9259ba6492b558a1849ca275347d6ef943636bf18a234634f94713b84c8cd38e8d319c9195fadc0450880a235b468bd246a162a7c698b588a1daa31469a8e34cb21f4698c51d88d11b8bad92c4085229476674bc750a4e52517a8490d17a671d50a4656f1d10d4f88ec8d42d55f85ac44d523a388a594a5ceeb90508b780b164a2fc16f2316f3b5fa5f254e622d1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_18 : CheckedBoard 0x208001002000000200000000000000000 0x2000000000000000000000827ffe8a0022222020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x808570e64357397a5d8a991ac4360247469c6440532b50caa92222a4ce97628cd22214a7f6aae4ee19c62922212b914ab56a9fcd7131538e955a6837cf447d52ff0753247fa7e335b14dafb2a4e4aad2537a29a323828a908697c9894d86802262919fe5fba8ac98b15525882f912a92c63a671313899a8d8465ce1a9f06398962c988935192339355ab149a832b155227c4fcd4388fd6b0113e4b96f42d0533c34b58d64d48913e6b23e4d6236b4347e4ec54c44ce31491c7c1fc34acca49da524d4c527f0d44cce4c498a3e4045adfc5ac44d61c6269d1fdbe3a2a51f29657ccf7313a276935b2462630d2035b33cde73251f257c98b16024c61a0f92971d6297b01202588f94fc7eb64345f17a3149118a4b8e93180be49a9428989c6d3213b0113a36c744e96d13a4f4b8f936b14808a9275f2204dacd09f1fe5aa5e3247c9f8a24763f8b13a5c91f0b1a29652e6891f23a9d62d6d73a4c1414480a161c6925d29a7554864a1a814c88ea032523a8529a226446db35649114d6330d0de1499223b412e9493261b054e8812327c919242292771311855111649a522554a59f349b6a7482a658a274cd4342c913277011ff4d10325318810969d29a5937c756a8921a16480be63a1024360a8926288be59a468f91356492534df313051448f924b5f6698b0109e414989b67f0d4e84058af91f21d44b23a6d29680be4c62b7012446d2d91c3162643489b1446674c8c52770d23a8bc0423480e0c476630d4ea0b392628284b081aec056b254b9944f848c4c8b8818c8e6976299a514648634fb1449626b57c93d46c4b875448b1112225398d8e7452825cbfeb7193460a1055c8b95cd2e232621933b9fc4e1a7d5b8c5132aaad44eadc62917318de19e7aa105e624812c9493e56e0912365bb16b67117a55e6e55c4699ebe6b4f87113eb54c9351448d8c58e9379a8d3a5cec46d654323246475925a8d64c911244488d69faa91d34d4289142a795f4cd1123a286477fad93b2d432b156e971374f94f16f734dc6996e1d8b7b9d352e314628763252544a842453eb79fc3446e02475251114491ac523a18d11add556e4c8991320f21a1740d66a18cde9d1f5f26750c4daabf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_19 : CheckedBoard 0x208001000800000200080000000000000 0x2000000000000000000000027ffe8a2022222020000000000000000 :=
  ⟨checkedBlock 10 10 18 0x2dcf926a8120e8b8ad11f0711ebd4f91164ced4f11e23e3223c5e15b071aa2757a32532891326d5bc4c8d919b390127cd59188924613b23c5adc5bc2c3e60246d933715f5b8b531480af5f3079d88f2d51908f548bc9f9537c89d4660eb78991ba788c2362f45e996478b2f88f0ca4051eb716f192922a55a2f89a9e430e21c56e1c5026a9072f8c927c7c84b5b8bd928b76892383d6e7623c838711aa890a2554e91d22532224710e22f5522f47ade26631524c636285aa4057a404bd918450a2ad2246486a4053d102354974944889222405aa4c5f25156a74568d51aa2117a354ea3d6e274a92461e45f0bf492776dc587527ab464a853e32480b545e91f588ad50c8c3e5071aa8092c89c45122764ee570729a3560241e262c676ad47adc6a98a4044e9b67610c592029b93b95a0e5f568f911b0750a7e12731323e43b21ad5568895f44fa3cd520ef924a83c36aa24a4ee0e7cadc3a9255b93ebd16eabb164ce8a27cbea7b560244488cc444c659217c514e62fd6c47d3c494e62251f050ad23d7a31491a365f53daa1951713a2b42b51e9d39a256f012926489dc95019f8b72564ad5f399119dc954f4488db244ca7cbf0d16e9282f5130524af939925a7c7c282355319289d28b6b7cc8caac7eee2749f2b6a0adcaf8bd92be677078e8892165b90b2df322dc9e231321f91e5ac6a91e47256b707e3546ac956e4f39d2c8390716c238895b9072dc9e11c44adc8396e4fcc9ce973321642daa42ed64949291dc5b560e12c9da3ca689d9d8ed6e6d16e588ad13ec52c46e3545e96f3d1dc8593b5bcfcb62dc8596e2dc9e234ee34889236a9621aa1b63a3553b1d8d580a244e9c56e2744e97b1727c8b93b5b9b4f94787117a56c5f15a3571e73bbc8e0f5712a3553f958b71259bc1d0d9d8d513a57dab072fa9f9325646458a54719195b85862af501436762f4aab549f0d552512b739919a799e123547cac4588968f2620cac56aa36222d5224e24246aa7a4454b27657c5e356035b21b31228d556a248e8bd88c1ca0a3e2f45ec0517a9be53a5047c9947c9c4c94c92506522be47c84a8954ade26910bd16b554c5122a45e9aa952be48a849a9354449ab56bead7c8ad11d8888ea2e23ce71129f1badaf53115b238c8b1688ad2c454ada649372571d6a91998d361aff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_20 : CheckedBoard 0x208001000800080200000000000000000 0x2000000000000000000000027ffe8a2022222020080000000000000 :=
  ⟨checkedBlock 10 8 17 0x3550d236a08d5999238cd6c6a96f074ac428568d5b4c0442942405371f946462b517246b77c8d52beb783b344ac3ed6c7e4064657c58c8e0e46e62b921247c8ec1c8da3ef9b591d4ccafa67054244c4a6c26b647509af91b9bc0462a32315aa426be3366f0720e82c7e462f50d16e809238eb550523a2de322dcda4cc99d2c9492399b560e41c91b2662cd18a8391f65c5baf66691a98b73248ec145cc4435542988f961c5e9235bdfc50d7eb64d4f98fc062f8b23a9ea6246cc9ad93105ec26d7438c91b19aad15abd0bd4c8c5848c546c81142d5668d55cc04af97228ab519ac57c9452124f5445ea3ac56ac1e465ac98ad78b21298c64568ad2a88523b395e9092124747f5f18a57daa9cdfc8bc6e023149eaa262b560e34c6ac1c568bd046ad202d51a8a182b34b9cfc8ce65f1aab7881668f94888e9f48119ad5ad882adc91a8652c9fd4e1ad55c9052567c95baf84ec7e476f92882c642991928e2c5e905a49236aa448895a35488d860eb9389052464d62e4949114598b3456a5e2225647672556232382c64afa630d282a59554748ea4a94be6d651462be492d7c356aa95ca6464743c9333393318491d2d6f11a9c1ce632466c444e85cc455a4749cd7c5695f6a9ce0f232fddc9e94518b238895f32612355723548ba673511d5b85188891c47463545ba47174450ab0b343151a92c246a9232dcb284ae6b618b251aa2ae42592d52e6461aac9a0c7491973219591d088b266f312a2bb9254e60b3f8696d18aa9d7c612861723502f3f2994124a98e3ca1d7ce650c46b721248e962124e9cebe23a476da7d2970d11e434172996b11cfc80ab75f5b8b716f094468628448eab0962b545a91aa18a124aad222d53990116a2d55ac52969eaa59a1aa66a3466aa522f983cec47a46272c68631725359b4965d121f5394bd6c506ee2e52ecdd0d6e19a45d31c59051d8882320a2ef35a6a622f55b438487d216ad1432f97f9b99cb715a6a89bc449bb54ce2e56f6915a4adaa2e56e2dcbd16ed515a4adaa3546ac24964ac6ad47067d16e69a6a248890b6490b29617e6729a194b1125cadc94a976f95cc61aff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_21 : CheckedBoard 0x208001000880000200200000000000000 0x2000000000000000000000027ffe8a20222a2020080000000000000 :=
  ⟨checkedBlock 9 8 17 0x414929071925121a4f3283c9052290d648d4612ea44808454050d4488923ef933af47c90541d22c508a24448d7c2392c2c8ae2223448c0480b24468b2315024511a405922b7c91f23e9889192c4c494fa19ce2424aaa4acd35603232023549188901202cd7cc1ca24741091d92be498c3425859354c53384b0b8f90a25902e4b2e72e2b0c92224d1f9147c9723560e1146a91e3a4342293b868c57cc4c89c05920cc0c5aa4146a88c3110828cad0a472c9110d589be4808ff3e66244592331f20cc808b4808416486692471016a822434afa02d5a4804ce6304240482cac21239052024acf9849fe6323244e3641656013386a8d57f8d59281448910a4288c67d122629c4628d5288f94a59209619432089c51a0e2f91aac9318ea4726286891416b64ee0e8f36a747f8cd688cd08a33af42148a752322f62681448cd23aaa93566c4df23352b83aa45dd1f26b533149898b2323ac97c85116284851488fc7ca3cda12cc50e24eb560e41d0d4646a99b4d1aa145019191d36a740a5078eaa4ea41c7cc5c1ab07a2a451aad18a274ea514c546892ab4c57c9118691717a2f480c7d3a58c744ea3e6720a5922210daaad5c8d523c314b264862964c9d28c9998c9202afceca4cacce9d0c23566a2f58a3147d0c26994e8a1c4919239dcac3caf4baad848750e24ec148eaf4d123f0d1112a57b1321a2671d2864c6270d3a84e93471829aa3f10da181bad919388ad8990d21b13af905184a190538cac46a3b5b8f99dfe97 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_22 : CheckedBoard 0x208001000880000200000000000000000 0x2000000000000000000000027ffe8a20222a2020280000000000000 :=
  ⟨checkedBlock 10 10 18 0x16a43444a05524cb34548a92b4869118386d91a44062aa6d3394c569014c456a25228eb4c9585e8b9a08ad6ad9e0248c91847339550d223b546489d6acff16274c995d9c848aaae482cae7e98c342a616d14492513a2f4c6444d5346c2b94b8b9202aaab434941a9a7480a822464a27646474538a784d54af88e544a72317c460e2320a4ad3114e1a2a466973019192521a56901204b6b94b83c8e92954ed6173312630d1f284c9484a9241572212b98696b92cfc988cd94c1e861631d3243253af923a22525829735b8f90d2869889913a699091199d127cdbc8c9054894920ab9588b91e5a24144e9726310d8390d82871335324f216495f267b7dae564e48290b9fcac9885cd5c4e5730595c34aaa564bc048698f2aa62e973f8e9010fa98925426aa14e971d4a623079d92c8093113a57e37018e94114ec90caa588f258bc808a96498c8fa560e2ada5931649443895256d55f213b253e52b2b48e91d5e5f3552523191f198387115a8f11aa73687527630ab42b4ea5126256e8a8d91d928ad4767a574ad6aa24c18ad2ee4f475af84b5ec76a6972566a8510e35515a672532b9e91b45c5aca45a8711a57a8bd4c5a94e52d3a2d4a94798e3a4a48ed7c8b95a8f92be4348ad9e8d52b51f09222316a88c958c767e4ecc998c34fa3246a8ad84c5c8b88a3354e691d447eb64962e494ad09e56b54949258f876672aa5563b2b0e215acd329251f4d34e84eca5aa4b15a648d519221a3636554761bb58cd19b353549a9176a94453d56a6f911f0edf2266d2355a63553114b4e935a99256abe49fc34a66d1f25c4f9989559491d15a23e4a2f656f9b5845354a08bd88a74a989d9f94e77074890107527657eb64798d7a4755a4049891e5393da0c74afc960e23431a02bd13b32ab52f1111ad55cc4c5a91d1724f56a6a98c8e99eb62e498d4d354b8bd3549aa3e4f6d664891aaab45a8c62d6ab317c91f2464763f8b19b4314e2356229c7d36840cf43ece49594d0eab51729dadd0512504bd0ceb94bc14829318e9052ee2d4c71d4bc463229d092444694d09746d2657056889911d5a98cd32871914e4650b569929c9b413939a997216b131aab9b4a5c488764ad3523a3492b1a4ce8953d361aff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_23 : CheckedBoard 0x208001000800000200000000000000000 0x2000000000000000000000027ffe8a20a22a2020080000000000000 :=
  ⟨checkedBlock 8 10 13 0x88b244764a335aa4b2564c447ae61b3b132588d30e6a0d6c8e89954c80a3b5b448a17cc4daa44c8e8b980b564b1721656e323a93521b338e8996495f143354444b8c950c35aa1f44d5f21d632ad2721e44ac6539232444765ca5d5b0d247051f24748ea5cf9888d1123114c9552ab112ab3523a4b8b184c644444aa269b0d56af44a91911a650be898b12128d39c3488b355ac915a09146cd4b57c8ad2425691d2b6d29786b5496ff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_24 : CheckedBoard 0x208001000000000200000000000000000 0x2000000000000000000000027ffe8a2822222020000000000000000 :=
  ⟨checkedBlock 8 9 17 0x23d052c483a2e42d073d87d7fab46a87714a2963a8f10d89ab456b55fe2c54f858979476ac1d0eb921611e6f8492f5287315c529ed1f29f07173135e89923c8ea26a97cb143d91f15b1362b248692f48c54b557267d1312b8491388c044487510595c953a4855a4749fb546aa3a3555a9293fa0c446ac26264fc92a24d58096b62d1383ae48290b98905c592520b2f2b6929092164bd72a582cae762b4489c5057fb451eb710521aad33647553c5a3c468a5584912ca222aa2b512b98693f80cec8fc4d6e344528c936d0d07162838839fd6e2f43a9c47c5bc254e0e652ab49594a47f164ad09213019da3d8a9f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_25 : CheckedBoard 0x200008001022000000200000000000000000 0x2000000000000000000000227ffe000022222020000000000000000 :=
  ⟨checkedBlock 10 8 18 0x1422fd9f312943b99e4f4bf448891aec9628c58cc44295122c64a56e33052624ee0a50666314a18e87926eaccc5493a85aafc8e8fda2a84a53386a96e3f4f3310fd54a852224450ce45a8af1fd8a315431d14a508a928592152955fbf48e87515f315fb362617e5e696fd14b0518a2befe254c5309d4829357e882a553196b2466ce4549422a4738794a5559a918f8509f4475522bd42c52aa3e87518e3ab507516f0508ab554b346491d20e3f628b52256ea58087d272955145f8c5398b528450afe022946d9cd7c829237716a404d50df0516b8f54a6a2a555415facf28e549aa2a4548fe9ca3b5f8288ea02a95a9de4af91311dca8cf52f6a95f2fc0e2b537aa63a2d48eaa4549dcb91fe2bc8eaa6a65cd3444919233396b95e12f62b5eb6a513a275ae2a46bcbc46ce602232d7202acd7e4acf2728e85fccc37ce6a707828c5102b517e2d59e28437c0498b3c809dc50b54c55486f5299c828ee4a95550964529054b4508bf54c0513a9b25f235c9e8b635c82d3e1ec51931388c844445bbe57e508a09b4cf19f1119a588bf50be5fa2545ba949d93b2c96712b3b99c1c5b95f528a5acc943a97e4ee0e4eccf468670b2cf0b2224ce6f5288d4cc060ad114250c75678cf2fc5f8ee9117f392b71d7c89516eacc3d1d8289117f93192579054e905b784eafe722959a5918a0fb053989d4f4fd6493d5a97f6128a3e45f8b5138d2a917efd929052fc4697f459c94f97d2e03170fe7e9a28c925142d51dcd14644e8bf6a98b6d1c93522ebf0fa8cb249e43d5f27b113f4d1368c91841fd522444d0de48d1c27b252a2a4ca324bfc5c4cdc4d58885f4754aaa496bf4c2bf0fd15f1caa448ac57e153115a9dc4c90ad17c854a348895f8e9311fc3997e862542c9fe6e284b6bf1a24a91d12aa95f9dc27623190a94695545d110fe5b22290d0c4a82caa4ff375f9372544a84acdd52bf3b9058cdb45094316a4a8fea915296bf57e416322843789d285522a5fabf20b1912a19c4d12a3fcdd522a5fa41632688e7062310a444710eb3713a274693ad649e97f1d35d524f4809322a5428d21e9557871102285119b888a2e4d38aa56a651020ccce80880a3a4d6db5326a3a8acdfd6f87d0d7e35cde4f6789121ccf28e2559a51dfa51d6ebf1523aad4a295f5c66e51e1f1d15268939475190d250d64de2a49ca32755bc160f0d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_26 : CheckedBoard 0x20008001022000000200000000000000000 0x2000000000000000000200227ffe000022222020000000000000000 :=
  ⟨checkedBlock 10 9 21 0xa14649e961a4864a66430d0fe5f8bf17e6bce61b1d16a324de2a4548c94cc34d55fc444e91d5a89109150b5496c357f1719217e5b8b9fe2fc4a99ab50d6b74c8b723abf4e89535d426d14b2fc8ead62289162579554d448aab0d27224415891bcc348fc05520f2754cb344cb557e15e434d72144f4ba4457e958f87d9093d18b5f8eaa454a92b1648652023b9d46490f5f90d0ca7d20292d5c44b54fea9192955a8c527a4134464a6a195fa4849ecd4fd6a8a95aafc4a8d15796a870654ee6e3fdfad750be4628c53c8c56485e0eafd16a3252a2d5430d12a24443508cd4cb557e1aa992c4a91aa54ad486952c93b8951e44aa85a235c5489d86b244449a23486ad45b91d1f388bc8e8957e91d1324f542f945daa234509f49586afc7f9fa2d53a50c642d48d4c9dc8897e588bf18a8517e2fd9a8d10a314b126985422dc8696ebf2225bb44fa11aaf15e993bdf45496a2a484a421642ea54762347cbf5ff0d0714c942d55f90f17ef968d240b4508a168bf5fe793d88522e0e27cd5e3ab516a2355e16a776b88d3fcff0d15c4688d3fb54879aa7f9922d467324d1a28ff8c8ff2d5aea10b5878d55f8c50ee5fd15922d45ac3dae990595a8511fe4062e549c4444b5349f57e2143ead50e4344693d7faa5ae9d2f8b713a928c94aafc4aa1ad11a211b0d3f57e4dcc550984254d7508bf1428d2dd328517e2b85aa65aacd368a12e4508bf5b8a17c952d51f23e4d554ad4152b5285aacd44cc48c99228480a3450c6446dbc7e9ae2e688cd2324656a7ebfc2a4b53bb56621fa1ddaac927a2258a7ea84b57c8ff1ff371ff01192fd1fe476323fd9288cfc3fe3a2d62321272548888a14091d17cdd8a4c4c97ebe5ae2e50122e7e98b190ca354cd1fea944ad44662e46642795ba9443dae2e57e2625aafd3788835d6b1125b01908d521c629fa254d750c3c55552285fabf19a62a4a3163ab57c92d19cf93f5a30726a2fc3d93b12ac91dcf46496a152c91d9dc628c5a98a9314d79ec7c5ac961a192fd1929289926ea56b88734cf50243c9c93966a42a914271948a9464a2afc314999e87d5493b0e2254827b12abf1de1a25486ad652c914a294d2434f91f97f47c4eb44f94390d2fc83cb486b25330110e264628c586a1c9e48417cdc3eb263ed7888b713b7d26b2d103191f28c8cd3f50d5fd1c629fa3f6923f4ae4b42f278bf23341a287d42436b1420542fd4e9199487727f7f0e24a8af1c8955fdb61ac90c986911192fd2730d8f8cd57e624f45a8b564c35f30116ab4ade0b988c642853a2d45e3bb248c8c518a848a17ea74348ef0d6497e7e678b9534b4948bf868c52962245ca9a05fa6724a809712e61a3349da6e92c34a0c867e3243ead4888b55f9943156a21d927b065629fb837c93d25b0126ef983d142d6224fc4e84f5cbf48fc05520cb371523aa95f2194c527eb9ad4b986b5c5c89d3aa6a1922fd7b42a85018bc663a97 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_27 : CheckedBoard 0x200000008001122000000200000000000000000 0x2000000000000000000220227ffe000022222020000000000000000 :=
  ⟨checkedBlock 7 7 11 0x812126728a275fa4ed4319c7e89d9a8cd92afc4ec66022561f1121e2861a66be44293752909978b74a45be3c86907949c452cdcea4352525a86dc4ce444990fa4451a0fa17d1aa58fae45492e66c360305 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_28 : CheckedBoard 0x201000008001022000000200000000000000000 0x2000000000000000000220227ffe100022222020000000000000000 :=
  ⟨checkedBlock 8 8 15 0x3149d9057c905cec9498c341ee0b1918a2dc412fcb6a125c60a2f4e93f4f5094c61a2744ec1632c908fcbc5c8a90eea5a9d3c379ab5914a275924345bae45e2fc5fd646ad3c5c8a5118d53d8bcde5666b5b2a635462d4eb307828bf3145f8a55ca6b054662e4b42860ad57cc0486862db45c8a5b6cb462a3f4188850cddf2d711a29502295aa848a52fc8292da7cbc41557a6ae417b56b653df225c5a93c33e0b8515f3dcf49bafe1a294d535d0d2b66bd5c86ce6631d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_29 : CheckedBoard 0x200080008001022000000200000000000000000 0x2000000000000000001220227ffe100022222020000000000000000 :=
  ⟨checkedBlock 10 9 16 0xaf1931126aa3b3c4fd1a6790f96a724be3a326137323a33ee232464ad45a97e8a2d44b93151d5ec9446e6152af09996a5c62592b5b09dc239099a88d16ab112e8134a3a4752916233e8b49262a292b4d3a93f1421447ec44a1b6a5d924fc9d9ed22bf2121a66a8e9050d30f3d8af1ec9a8953dafca1488f92c21dc06424a27e869285f24f27e3f5f29164cf4b090dc09fa5289f96264c34b9878a9a730d12e35bf45c93986cf4949295285cbf4872af8b9f90d67dcc52971628974142fd2d9fbf6a63249fcd61b5b8e90f1734721ea9cf4a18cfb99112695119f4328e33e8688dce523245b99361123119fc345890d64c26622be911fabf21ab2b3c8e8cd43488a266217d1d3242dc50afc7ea15928ea5e7e4349113586ce51d67dfc5b97e204aecfe3b5ba2c64648b7528b92745293afd1fa7917e3f61e47633811aa3f57f934b8d52fd19668d52868886a95f3d4654a4147111ad53ca5c869052bcafc3e874d232284d508ed7e2d7e29450afccbcbc50b0e4665f8b15fa717d6c62a1ef9a58f91aa324d75f29a50e7a3261b2f21a35489a690d7cc3c7e89d112b76a90d5aafec252cacc3cc9d7cafa8b7f29625d613557e22497978a50f252a247eabeb0d64e75b9ac041ed411557e0fca9448a5426322dc2fad4ad8470dea64fe1b1911a1ecbabf8e85f8717ec644b95b57cbc4489712f455f8730d55f0114a2dd1a3f57f393a8398bf238a1438fcaf4887d12f4112eaf0a2314fd13a514b96d92414bf17e2fd9a2760a4656e9a88d3e72e4d2324660a57e6aa5232fd21a275197e94a4f47ecfc448754b8970dc4bbf4a5a992d0cb3d12311b0a745795f4bc36e2c920212f3f8c8b7193972a6a2901246b6bf4f69a414a51059ed34c7d6e5f1d21aac9f24649e9f2fdaf844c64a2d06ef391794316a4642f96c775f11923285528595c91d1e5121931d50e7e971924493f4badeff1f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_30 : CheckedBoard 0x200000008001022000000200000000000000000 0x20000000000000000012a0227ffe100022222020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x1251ae38c644a96ed511f6b8972be810a1a08a598ca428852d76e2b98cc74989530a598d763231531262d74665a35d198e93b2d4fd1fa3153b3126e6291d5ac947243cd7324648d7679945faa64766e91192466a67b9e92921e5ac95ab1117e3252d9d8bf55467c647ec748ea022fc73112a27e93d14a62a662281a98fd44466a0b19948b56acd440483c264a43c24448cbd6f072c248c24255522be6e5b8fd095468e42cb24b75fcc45b4389a6e28c97d12b1912a6a8e4408e33b1fb092c86516a991522d48db6d7dae41cd79cb3e5227e7b20287cbc64b5c64a5e43cc911a2d4b5d2e02713d87113b0f1b5222f2a2404808c550db52e5446f6793f21f2f4e67a651524b8c94bc648a927dcd6a7726a5b95119f390f6b7a2afc32491c08cf5ae73198e85fa8a2fc5fd1e62c9263010c5c98954f552d716a2d5ae16a2d5724aa5ca18b123a970bf8b9fdcd0e2e4bf1528ead49567c64324bf8f8b92334523f3b4b857dfe634b09fd4e6254ca9cc4478e8cf28f3119e4b8cf58c6457a3ac5228b6d4c5fd1c5737888888d27b23f3d0b125e544bb6b2de1f0710188a3f5b09d1b87b3a92f29b1f80850a5d934525e2fe3e2a5692dc4eb24508509be028c935294b8d567c760b0d14a296021530d355920fa57c056a2d4564ba7ea85012770d1522a49183a5486b5e1e2023f4c35b35c96895a69110c96b8c957cf487c1e770d26282ac24146b8d784b167b378f83f5ae8093b3f5432d19e514a2cb602b521a43603059291f54c62cdca7a3e2d61a2466e110caaf8b5202b786dc4648fa53ca7d36021dcb74de4b45142649fa21f3752b5e3a4b44aa9a296baa4bf4b721e33cb52dee6284a3a76a9122b7839052d4ef0d23a2d66e2c60b2521e868fd52b5e52f9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_31 : CheckedBoard 0x2000000008001022000000200000000000000000 0x2000000000000000200220227ffe000022222020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x11d173113e4648fd6b8a14c5223e4f641464a5450a62911f27b1794d19e9c96b2451a23a40b3caaaa233ec23924552274975bdcc5b8c97cd0d7e2a49bad450c145a8c2c18548b56b88d4eb3c6bbe6e633e6f290f99cc74ca4a50568c349a8d7829f21a48d13d5fbe643010c57e8c52fc6493d7ec3c4e955a8cde6a5b4a0cf44bc96424f457afc5b8c99e8c99fd2c64cde1a33425d3b0f689012222554aa6c3c5c8f65149dcd8b92345e14a9d6b911649011931123434a1e295aeb928a2e61e5144f17f0f179ce9b212425852e29446ae602d10b76884adb44a8a91d9519e9a27ba6c360a33464cf4fd21e43d1243d6a6686f222a924a4f4d7a9c1487ad4cd3290518b43244e73716a308549846493522c457e554a11524ab2487b5e7a2fcfd68c34879ae43c86ce52120a6be4cde3347e90f48a729521ad79a887aa52152ca5f254cc185fcc45f85fdd6e2b988cfc7e9555f8a9164fe6b862c45092d30f9b87129652f90b5d469a3e4588c91bdf2234f67f16e59e7f455fc363b1f29e5f94f628bf3f4c5849439884d4ade5c13b3942bf2866a9355fabe0a514a7cd696224b7dcca1a62224aed366a7e98a4c45b8ca4d44917d0cc51aafd13dc61e2d46721e910a13d8854b90f1931dcb8bc878cf9e85f59c88d6e5a8e9945b92dc186329a25d6f710c66493f96a56e633d81a1afe1a33cbf50c828bf17f05808bf1d68f5b17e5887311d2295929011458eb24809015159abf15e5147e93d2e5144a93f5baa30d5f8c521a9728b1d28b010d2224a2afea6135ad2c9e91112ec5cd8978689d544a6d143d8a55c95ba896f2fe8a9728b4b809511fb458ec163f171a2436ee25eb641480b2482b469e1ec3d87ba5c7c3284ead91c688978fcdea648432c3443890c148e11d1f1218fdbca08896497c8f9ed2f0126e91a18cf21a34553476029716247d0d2c951242a52a2346de2751249027a5d6e484a937d3429452a5e2f698090d53d419cc1454a42435233712e908a50a544c860225ca91961ac91796125c82c84d129a3567a909a37311a47494a059e4b67a415a30d878b944482c04548864153137aaf4f25a246e6222ae85f5ab3ccb0d2c24362244cfdaf2f16e25c62daf0f8e90f0ce9d1725352996dc42c92ed58882a5ae48c4448b54142bfa291d9c911222444df7b6bc14328d5488b72e45e2a482a5caf902cf152629516a8a982adc6a86f4ad1ce24748108d8eadd474ec3caea52828a9338b53f5ae4144a9bc379842ff0f1121e446e243d5125a9d5492d9c8e6da43c508af46aa522284672231d12e5ab5c6788da88d733e236d1051523393b298790f222b56bebc508d54e51a88a44ca2dc9d12a414ba1c56f6d25a0e552d715e2a57e914c91d23a48c459b730cf2a3056b93f04488a0ad71115fce6da19e5460ad7d79372a288afd239323a4453a4759a47488e1c6bdb60a4766f538684aa84588a12c922af2945a91d354b5408b55290128e9514ad714a4a90d6be5c561f466a544a91d9fafc8e887cb5aacf35cae9298e89521e25c86d51aa9eca65a4a487b567f7b27a2565a82bf48a2d529262d51422feb6295afa32faa43560a9b8d72b65c72f3721b058e887c363ec57c94512a5b90dbc90d1c459b9c3ccf21e3355ef911f4b60a87c45a307 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_32 : CheckedBoard 0x800000008001022000000200000000000000000 0x2000000000000002200220227ffe000022222020000000000000000 :=
  ⟨checkedBlock 7 8 11 0xa3c34909319696d26b47628976ac44344d721b4d92c1482905688cf20b8519f0f17e67ca49c9392c905aec661a465aeff21243487233096490516a876b90d35d092da0feb70502715243612972bbe6d621a489af092ba1fcf96bc16be2a45abe482a6a3454aaf0b6bf7fc7c968c58ca0a2bd472448790f4b99467c661a1fc97122cd415a24655935c8c8b2cf4c6432f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_33 : CheckedBoard 0x8001022000000200000000000000000 0x2000000000000002a00220227ffe000022222020000000000000000 :=
  ⟨checkedBlock 10 12 20 0x9fa744ba5217e4feb64fca3314a6bec92730519a3384e897bca960a33cb4e361a5144bb1462c3662908971430913a7f92f0d14a27643050a54bbf5924d45ac34c2bf68f1919e9e89ea422d5feaf13a51490d3ca5bfe0a355934d1523547e9ac5e415894bb3e6a5144bc249ed0663010ca4a8fd3a8b119e0a505458c94515eadc14888cf5cc6602404588fd3aafcb9a9b19a3c9482905868d74145a96f0d7c8b71927cc34d115e2ddf22bda37f2e2aed3dfe4fc9e88714a4918a5715e8130b24a7a73018b842b244e8b5192a17ca1c8bab652abc662d50d0d17ce0c9cc5c8e3244e8b57c90d2047ca15923e5af5d08920b2580b348b90dad8c97c90d192f9b5ce4a68b57c87cd764a4348d20aa510e85648a50fef914252dae723fdaf4b16e17d9a414c50e2b7178a53e5af6f16e2d49e325522e490992345feaf242d75290554c3f8a56bcf43fb45f24719a2345e48890a955e2d4a1438cebe4e46ba2e2bd4a2d5f35f2b2436ee2946b90a9d4360a1fb393250d21e2e325f25b18a4154a4f50e33c389ac5c528ea92a6a7c9454e5258b94f3e4b7ab24169a7ccd6a7011114a894a12951429485712a470c2713d8691f2a1a08be7a41434c4452a8484902718c8b718a812236d44b244e972ad8c58884f548a5205f2d74b8f90d14edf48b8cd695f2448891423f61266be486c46aa911fe25d3a25d050da4b897cd8a9b5a561a4fc9712e9d215fac95fc7c6784ba62c53566a19e25d3a2e58a6ac964225498ae5a253490cf45767b3113116e899aa424c58a7e9a44b8ca4067a162fd27a2d4f64fd7e69ac8a10ac6497c41192a68cf1926310afc648b95f8bf3252b3f98c346a935868bf18ad5a78fd16b1120288df480b5432c345f9113569e95cec947e909223253f5726049fa5cafa6a57e7f3186c662e22e9d12568a1a25ad1436be444954d62e9714f2356124ab9356424861a172a7c850daf9351ab2517f0d8bd34b09172164a4347f9a9aecf8292112a848b54263e2dc5a92b3f8bc35f22553f192a688d1622a56a4f6127b0b5c0b3e6b0d2224066a405f22747ca3284cd50586cb45fd1916a3555e2fd2a214fe1a4f44696e6927a5f87b262bf3493d272bf4ac34678cfc08cf9fc666b177fc3c35c6aa5c80a74c988887bfe0a24a999f91110251622970becf21e25e8a2d613732121ecb5a587b51d2e2a464ad430854d56029712e2d66233e02498889719232552245631116a324b1192b588dfd47b99dc96a1e25a829ecff649111fe7b48cf49fa522745799232b4d879edfe2c4a6b2613198690520ac18c53db2429602d71aea08c99fa637323e29b4514ab982a2425cd712e40592294a913ac9178c56bd360a88d3ca99722e61319908971231943c8089788b347f8528f2ff11ab980c15a24250526a82c643692f0d0be1ec5fc5a824845290f4b1ab41649ab3174b12e25c4b9ee9a2959f45829213174b26b098c8cf112b716e3998c33c724d63252d938116a284354ef214b88d67a945e35545bfc045a8a52396926b1926a325619fc352e314d5578971922a56f0d26a3549fc64b212f8b545925f1926a8c98c91e6226a4d49fad67b0dacc3e2f2f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_34 : CheckedBoard 0x20008001020000000280000000000000000 0x2000000000000000000000227ffe002022222020000000000000000 :=
  ⟨checkedBlock 9 9 16 0x2b48e94f63b4cb515a278c531cde24495578d1315a61d56aa526e5890d09130cdcb5578a788d3fb154ed50be3894f584a64443f49f0d0b273568c52b47c8bf1f14f2f8bd4e08226a4d642d5298d5236fdb88fd22290cf68af9222c393daf94b2665c622ad2ae9a9ab3d7cc355ec91a6184808a5c58bcbe2b58e2d55e1a486871629413e8cc27880bf63a4351aad0c61f8d51aa9da9e5f17a9c468715a8a12029ad154a29c39a949798abd9214c445aa4e562a723e2b46a97c5e1cd51053138d5a785356b14afbf55e2848121b1f2b52ec921a2b51a325a6b57cc5c8690da58a742883a9c37a95a62b47f0e61ad3f2bd4a83d4c399eca28ad299453386891cbf917a7da5075794f19cde18ab93066f2bc5ca4ad18ca5c9a8af238de1ed1da587b15a8d075a0a048f86b23e2f8089d5691d4b440c643e9a4462b417c7c38abca7534bad43d8de1844f31e7ed3888af2971f0df3f0ad8887d0664fc538fa74738b9315ad5386a5c56a624c44693b1f4fe1a7b6487f26b410e61ad6a1ed5a57d4e19522c90de29cfed37cadc8c87b0f65f649194889514a0cd1b19178a52149b83339b255a0a64735d6a1846f344538c98c8c218c5a9a3113f54a1fb192d4468ee68d2c6a89e5b3dcc46a94a1dc695449b9179cbf5925abe55e35ca59cc35e221dc6886c68cec68dad62d31a68093f54ca39a635d871af3fa9832ae4c6a57ec658e2631d14e2749eb51311f2c909eb517d2c86a7a32452c763229c3e93d6a474d12d696470f647498bf48e9f54a4cb4d6eff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_35 : CheckedBoard 0x20088001020000000200000000000000000 0x2000000000000000000000227ffe0020222220a0000000000000000 :=
  ⟨checkedBlock 10 8 20 0x4843f92d568a922ead64c74506a634e869c8b716e575a6576aa87d5d39908d32969aafcb763b54648ad2d4af8a9b88b12bf4315eb7d1e8a4b6731711a275a6c76a87515a1aa5ad2d53358ec445a8951ccb529d1a34c698cd3b11aaf0e62bcfe4eda66f588d515a234eb5d276b8a144688d42ce56e17e34d398b9cd922a46996a90ab4568714696a9d0568955fa342b552d3ae8a98d356a572d8b8af4f57915b5d0d2852a56ad515a2bd1a5485fa8a2b6874b5466a2b4a93fac44e952274d32a56ac93d83887b4ea144287b2cad45f9222fc468d2b52769c88da1a9e1e1c45f8bf468bf58ceda6d52be4b62e18c8f5a8b5a2b24bf0d1522e4da284bcafcf6344a9842cd4f6bf12a959a634d376892ba0cec4a8913784aafcad1e4f675588891133531c2a4c77908931e829d5bbf4568bf2aaad29f1f9c8631529514b4ac5c55d52b5868b5514d328a2a56a56d7e3a5ec2668b2116a15abf398a915e5f88c7313d4c3e90232430a34951927d5093129640642bf0c914d4266bf44688d254b248cd55e40486a84a75a87f192af5498caa8a7868955497915a4eeb35d0d23f8a9aed2c87ce44c88d45d5a15a64aa55f3d11a8b94e2656a1cd5f451525fbf66221f3b2c257e86574568b557d7cafa66962668b319a895192a934c9e93d446be262ad4ccd418d929a89969d16427b0ad15a1657d1314cab51a11e7b3cc3c50854a3e2ec9578a12b58e576a929264948569fcf68d21eb887145c11438d559aa7488ad4c8cd54afc9a901988cd568a9266f22b54513187c7642b5112548d5152568ad5fd2e2e47c539525a95b31afb248696a4cb4d6e1a3450fe3468a344614a8fc569a27515a28539a78856894464c5ca28759a9451f5354293521e85568a2a643ea9d2a17c855ac341d6624dc5b90b8717f711fd5a2dca95ac745488f9bb3562f91428c90f276763a8b10b95895a2331d2b56ed319a57a8434d5ac98b919325524648cd745ca326495a28447ce49cd3cb98e88f8fc5c638a12e4b63245391f17a591987cac5b95b35bb8b94ec5092b9d88d0ea5bae8a1bcb1c9aaa66215a9511257450a6456c86e22bd2b3d046b4cb5989434523e47e6a1f44aa3444b4c9ba866235c9891458b255afd15ab88d22a5514c4508a1b89510fad38bce67a15b4b15a2dcad3ed5eab1d28acd7c87ec5c7e8d14a45694f17bbcf49da424493b5c8b9252334ecde474c64f48fab44892156b54464c71d5b8b947b4c9e89cab5fa8e93912a34d5b2d15ab49392263efd8b8ad90b248e8c935c688c954cc67a344dab58892d23b17152c923a4696c8c9194f495c762e45e774b1a35f43c8b96a16a1f4d28d21eb76a92b66be43490a8788b952c98e93508da5d156b3180a947e8a56a8d55086bb24a521e355a65f1923551a45c80a359aa75a98e43c548cc1aea54c88c9aa716691954ad41948a2350a47480d2c8523aa96a91d6490d0711461eafcec8ec5d622946499a3f152434c235ca30f56a9cf63545a8b58cc5c0e2b50d24f33d7c4756a2348e91946b345293ebe4713223c331ecd2354868f68d0c646ad4fe3f480b26e219223682fd8cc3c52983ae9831537b27b5e2249917269307194798326490cee9e2953b2424c87b5698426d35b866a32a50695f54ab9142528b514ac921ac469a421330f19a7eced53588a52770f1f254daa7156b1cdf3f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_36 : CheckedBoard 0x20008001020080000200000000000000000 0x20000000000000000000002a7ffe0020222220a0000000000000000 :=
  ⟨checkedBlock 10 9 20 0xf701276aac342c456c861abf20e428cd2a498a7b3b86ad45a9458497115a66c265a2b41cd4e4eafda61ec6f28a18c6d4e89153afc5f9a66691d34ad67e4045ca7e2b612d352c5c698a58b8ad908b52354986ca41bcbf6a8a52fd7234c2fd4e7b0ce978688f912d36395f202a3cc4698a54b95311f4719b0198c5c41e02d111f69b1c5e235192d4638d1465a65aa94699a3071aa4654a1f43e91c8c8cc5f8bfa59a6b915a1bda6d59f9091a6d51a6568d524b5f0d5b8d2c5cc67173f17e398a3d1633318b88392515a9dcfe3ed3639171e4644bb34464ce1d43ea0ecd5f8cd3f8a50c70112e1f57e67d88751a67b56cfc6991e34c568738f8ad3eafc80a3d2e34c348e61d4694bafc198f68f9893525a671aaa981f8fda9d045ab5602a39146292da9875ce9358cdf44bafe8f8755fab67f171a61a4b9cfd534b87d12e58ab4f70d07547da6c74e8b525c6697223ab96acfc98a6a4645fb3522466025152d316731711a25c66cb56a25da70d16a2fc5fd4c5f8b58c8d5699ec699b62e1bc3fb4c5a9b61a34c910de5f8bf3e88d489ec699b67e0ff4716ad18387d15e8cd4c8689dc355e5ca3414d5e114d339a652ead1321cc46a9c97569453550d489e46a8c28cb1ce22bea9ab4c08d32aa45548d321a7d1725287d556a6975691d556733f90c44469322c93146c3566a71568cd2a5012b46a873194e32915263aa88090122b34a9b56823146aa9653c46c3707290e25f98c958ad47448c3532474569c6536b0d5488d5308a5244d243486ca4389ec9482f868d1c19a47f4684c8d30d4bd7e1e5148688a1748b9f54ad50e645c879f54afd698cd23a56a64a2c5c578a71445399c3391d2bc5e7fafde48090116242c75253e90f57c856af921a0fa2bd5a99c3622435092a61cc8d5692b869d435882474673e89d34ad62e17e2fca394c6a8af31523710f7459984babd6b0d13a9ca024ed111aa853694508f628bf8692b23d5e39d4d2f1715315a48a127b86ca45a9aa22e7d22e86abc3dc3f0e1ab1717e1bca709d6aafe76435398b91757d550fa45d3abfbee1cd28cc766221aa92bcbf14e54e7453d1457871869fa62dc46a96225d451aa51642bf11f1f3e8b518b210e2a918aa2a3d5e2a4d348c5c869a6224a921ab5af8af29891434fd2b6e2517c90d35444a7462b3a8cd2c629127c9846aaa42d52e5f917b094b6a89d22e2b56a9ea3a97a29f67ec9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_37 : CheckedBoard 0x20008001020000000200000000000000000 0x20000000000000000000002a7ffe0020a22220a0000000000000000 :=
  ⟨checkedBlock 9 9 16 0x21a8d12aad12ab509548b4ca28c769a9428428d7ce62944a8fd52ac454ad51e3f45092a915f852dac7c88c314664354fa990d9d8aca2a820d94f0fd39e5ea72b57b245f89095717f5f64d1c862b4bf698ad242bf15a5fb4ed6264569922467e34a24809922a5a76b1992b192326733f57c7cafc5488917ef94c8bf09d4525abcb367e331fa1fabf648c9139cea6d514e2e453c057e5a8a0c0450973712651240488a349aad44966a29d3988b4c54d1a54e232d9884ad1a34ad48e8ded3528fd1aa6f2d430873379015acf44e96f0df4b2577347ddc548730d5398e32b0e75f16d5e2145891d8f9bc9695388a1b734795f27a17f029cb557f311522945e1a4b111a13daa4f61b1127a4e94b86ce6de4b48e9fa4754b191a454834a943353d2d1e214891528f5fcfd9221a8d22228696d50a96286f579215f8a52c49590d5491d529aaaf1fa6aafe962bd5f14a40842c85ab3d0a184bf682c91522c58e278de254754257ed315e3245fc76a6324af17e62d4c8fa28c94aad5f26311a698730e71d0e769086a54ad5f96b4b588a52630d0d29d8ad1a49a88d9da448e9f67e16480a428d142284a2fda090d4865abf162444ea33456c44808a542a349ad0e8ab502dce522444fa2847ea467e244997cb4daa7b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_38 : CheckedBoard 0x200000008001220000000200000000000000000 0x2000000000000000000020227ffe002022222020000000000000000 :=
  ⟨checkedBlock 8 7 14 0x8ead44891d1bb24a7ac42961e2ff16464ad122bf3d89747c435f2649be7717192528d79d886ae73b21a354d641d3b1f2d727d4e5e35c97ac46b93b6a91d428d5a7e2cbe46468ced2f29eb96388ba952e8711d3d90960cc7979091aa84c747cbf6a625c8e9aaa523a3555291118ad13b05152d54246a832a74ad5ca5c9794788a1257d0f18e6722e87c163ea512e43e5e222ad27434925354a2c160215e1a975c856aa4354ce894883c5690525e13e232552a12379d82a8a52ef1d2828ca14a789d3d94a435015cd767e4f12e4843a9acb15c9bd0eb7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_39 : CheckedBoard 0x200000008001020000000200000000200000000 0x2000000000000000000020227ffe202022222020000000000000000 :=
  ⟨checkedBlock 10 9 17 0x10d2fc3897c4492e4c4bf578cc5f91951d5e23c89232af256355012ba87abc7e8bf1932b549ce3a4348cabe1203cb90f23e3156747c06afbddac87ae68f8b52bc5785e2a53f32c3452c7d9258cec4486f9891945c5790d45e962be863e63f093990131e9e23c8c905a2ae4244ad5fb3431d2f47abc368e2294ca43d194895b4fa39194bc47871848d516d9a2320a334970e345568b543c4bd1da2af0d91f0b6591194b8d13a8cd36a3c25d1e1721a4360e4157223d678e8ad2248bae47ca945c8a54b90d18a6121ac9416ef09879012530727a23cd55a91af90d70515a2b51223e328fb255e33b594707386ab498931ad88d0ca56d5a978690d1724365f2983c3c4792e21aad5788952ad4528a56a9590e7011ab074692120f4111d478bcb386529d1c68c3d2e1bc6aa4268abc4788f2b89e43480d059a529d56b1119a11ab928aaf4b88d83945528a2a5d0715ea797234480d151e5150f1bc37ae48fc45134d12ea3b0612f4520e6123e41e1b110a68d57972713a8b947c23d2e15d4a294e72f202538894bd14b30521a4346f15b8315a4f11f411b43168a89578c543522c99dadc5b8b91bc48afc68a42474ee2951b19434e62355e2fc9ba1aaf87a563f454abeb56b886a348e837ae5ae9721a41d1d20f4ba39215050d6bad43085ae2d2e2656f0f0652aab54242991e57b5e1ac99d8fd11a7519232488cde86af15e2bebf09212465452dd5e1b21e5b8b11f4c1ae61a25c5aade4b3bb5b3c8ca1e41c4721a5b3a8cd2a466a862bd1a475530d16b25252223014698aa57c90121a9112e5fe86bbc248690d628b526505233298e83725c3abe68aaf14e578c54781da5c528be3f3b6486f0de94cbc528a5a28cd0a23aa5e5e8f0de56b1c82a1e1d437a365e370ae25ce23451e234911692531c23d2e15cb711152c93a90726247c442c91ed531ca20bc3aa346aaa41a275528c954a3c37a260aaf20a7c8af868ad0dea515a6897786d2c3a88f52a5e124a437b1d0d988ad17e6f1628f12e2b4deaf1524d632434758ea443789747905b3a968e3544351117e89a690d649d433466ab48988946fe7321e4069e43d4f9484711e2bc5a90152a3cb38a67396a5c388d563c3e2219aa92943454a44857aa4e27529e2789784823529660a07321a714b89747abc54a45933b5b8b7162bf4a42857ed52fe87889638a11fb0121a48add7e414712431958e2c868a917e6f6addc37901908b516b1f2a49113d0852e8f16a895b83721e43cbf95846afd0543caa37c05aa1c443c6f0d58abcc7887cf4828fd11e2956ab787c06b64f44bad63f3b8b8b11f48691d14d522c60a1bc3e8228df0d194e24356e975a87d142596aabca292a2fc5096f076aa459e7b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_40 : CheckedBoard 0x200000008001020000000200000020000000000 0x2000000000000000000020227ffe202022222020000000200000000 :=
  ⟨checkedBlock 10 9 20 0x29c6391c8f94e25d3521b29202154732fe3b868cb9757922c921a47c57a85f2534af4ec8ee5c5791a5357e5505497eb73f15e2bd1a56e964c49ac261e43e0b016ac5ca39478388115b3515e408679ac148ead5f22b45cc14808ad41480a974f7c94786abc5b47e93e5b3f2024062225ca592f05628f95052d9acbc9aa222be8e15f7382c5daa3f4809878f92f0cc210dcfd5789c3889e2755a8b87d1ac279c40e2391f8d51aa7927ab65e35480be50d29e4be1a8fcec46c5d5e9723e53c2be1b1f4b91d4a48e846abd2f0d12e25d8a52ce6f9979ed928719aa7a764ec569024164a874b854840e2c0f5ccee1e3543a9aa7b0fa194573d8d51f5f28d1128fa1a4346a9ed5b21a5a88d7cca43297243daa5145c54cd63e432b146b17a1d5a23439a1ac911a45d8a0fa8d5abe4b22b47d23e9aa346a8d5649a45693b15b256a869869ec2c9476a8ad3d8ce029719a5a88688a2d52588a5c86aaef9568ad31d12991aa355925343e91c6ab2552915795b41c466a74f20ea78e72b12e1547cc1d19a9dfc41d0e2d90d21b2d9d8970dc8e901a989d3da1c6486909d86a1d2f3bc587b4744ca2573bfcbc4653b0d2464f90f61c91d5a464f933a1d2f3f0f2b584b91183c24ad8f2b99d8b9a7c3c9e15e0af4fa384bc14878aeafb58cc4160e355831134120a8e8c9a088717c7c4f4b88d20e35439d6e1aaf1aa354c241e230987cec4047c90d578b58fcb456913194b9191aa3556a8cdfc8ea327cc7e97531f8a921a25c8f8aa2f88b348381eb927e19b058f8b53548097305838d54fc6689e3547f071b8ad4241f8b21a8b8ad15a034b85693b8499a473d8a919a9d25290b5466c160e73105a68979f897426434f5fadc5a8b58c87d6490d25e43454cee22b56b8c95cc43d2a611920fa335882c8ba2866a8d3261ea907d469352769521a1ece2b52c88d6ba5d5e17d7e27443919436a64b6762bc8c9198694f82a748e83ec355eb52c88915f0d64a5cb590d4c5091724ed3a5983c3c12e7d3995313b3b21a1999c4e8e6975cafd6e2e438871648694441c48726b2b86d4dae4649590f9da057213a5ca256e970b721a1999e7639afc56cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_41 : CheckedBoard 0x200000008001020000000200000000000000000 0x2000000000000000000020227ffe202022222020000020200000000 :=
  ⟨checkedBlock 10 10 19 0x52b24324bf50a349da9afd0da0cb5f4b9092d75f2bdf30d0af20ab17cc7c25c5791ea512a8ecc5931921a4854a4847e8c782c7c5090f56ac5f24ec389a49a90a34afc57a870515e178a90bcbf3487117f094ac35aa7b21a436da8c88f21b3bad8c7152d53245e4650f21e7521ea790583901334a908eaa45f0543d4af911e5694557a120ad15b5b8e8c59dabc3163b098689ac7632c93dcbc46482b56be4b847378ad25458c163e1aa35caf46be4808952daad6aa5ca78c58391d12aaf7c87558c142b48d5788d2bd2e1dc2ea9cad7c89715e8d8b8538f6af15e9786b243a96b2a631612a564c665e2bcfd2e64d486b1e96f92a621aa9abdaa9718a25d5f578d514a7515ea77c91f3447ec1d630525e23441236ad06546c851757847538f915e6f1f24bdce1ac99da1c62a1a43545568ce2948690d41e132f15e1a4ce1955a972760e2af8687d7ea361e16427b348ba7433a5c4ed157e2b4d508e96856ac54e11e69549ec4e94734a422a5a3070ea1d4f61f87548466aa6822751721b2f07bbf8d10b232c368a97ab49d967378a56895b5166b014765a9720eb986529e4515e8911e379ec478759a8ad8be0d2e0ea8919b255fc646a8a53551a6886898a13a033b25f099a95b2bf31232fd8bc3e22474a7cac3794faf89d5fd1c5d112294de2027b12e13a78b913e0f2f14a29452c74c53091788c641744348f2f1722db0797c3c8390786d1e7625cbf11452a3c5fa243ea74873d9d48490d17e4517f09b5887424f60cc4ba1abf1126fa28892344e67828a521a4370234c244a4f61c456e0e628d08e478330e2af56945338529a4528ce56c248fc761e9708f30897514cf057c86f28a629aa1946f46abc978d528aad8bc244bc3dd155a328f918a6f25232abc1eefe53a1e3a3e46f2be3165e50c98d155a45c695f8d6130d11eb9857d15122230d23ac598c6592b720a464d790a1a3f47ecc44b89712a2f3a93b64c344b8b3251f2464815490f4ab5d5e21a9d8b1888a912a114cf0d37ae44753b095f89d1c43da246f21ac18de3709d5490d9d93c4e9923783ec1482d9c3289da2afe4a424a520abf8c909222a9173058388c88a0a2fc2620a225921a5491fa76322fcc90eab986a3d6e17ed117e652424152111e65a7c645490f84a6f0d12e2950d479412fe2de1b1d11ad75c8b758d4c5f88f23a96d9c5496f07869094b64b3b1588ca4464abc57b5c869196b9194842c4d5868d58b9f33120a8894b4515ed719e0c8c90f6a9ee86cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_42 : CheckedBoard 0x20000000008001220000000200000000000000000 0x2000000000000000200020227ffe002022222020000000000000000 :=
  ⟨checkedBlock 9 9 16 0x2d4549192d51ec92c48790f809192fcad588ad1f2c752c5c528f91f23451f82a9496b556a2751f21f191198b9aa2969a2c53aad11715b1f35d4a2b61ab9638a514b5d264324faa923221a23663176a9170e24ec3456c7d62c715a3f50d3e562bf3dbfc8b8d58892f47c43e5e4f68b059d90518f2520a4121e2b532a51aa91132371125692f1ab0d4b921264878dd4a355233b16225c4493c6aafd5a4bc87c14d5529ce121444bc348489786a02d514a294ce2940643e130515a2b467138d52052e0ad279054a4bc4bc348489786a02d523e2944ed252da288f97c14e62b456a5c1f3b2021d43aa7a4182d3d722a4a513a0ea8f0918bcf43a8c93e93122e979f53a1cd22ad1522a456c7c54a05173ead4f6195f30d13a404a93e917202b54491952c1445c38be5524c602d57fadc809192e4538f963d3cbe2e445c5b8b130c3612c92234722217df2d7978d704fe2f3986ac43d93252addfe87 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_43 : CheckedBoard 0x20000000008001020000000200200000000000000 0x2000000000000000200020227ffe202022222020000000000000000 :=
  ⟨checkedBlock 10 10 17 0xc91622c4ea3e592bf17f1f21a4361e8fcec958b15ca3e4c61f9f1aa8c8c91e6760be928a54ae02d598abc878ad43c4a847b34b243ccf055890d0aa2bd5a3f43c9a4a6a630986856aa64b0f17e2847557a13056a9ec878ea4ec98abc57c25056a90f2a5f2495050b24b55b211523e4848a5889116b8a544632976290515b0986b245698e236963e484c1463ab61eb13dcbc648d111a64c3d375295213a7e9591422a4eb3186b257e21a2b4aa7112943e562761b3117e7e84ae1eaf256bf12a8c8a923495aecc61a14e468bf4ac35f2c90c70de3208e6d1a25acc987abe0a2bd5f14e4c919af91d9aa521e43cca43d5a23456da4468bf2acc4578af509311333d16229d7f71348a76352b2b14e4a864a56632d86b54f62c452914d51ab4d11a4a5923f5aa4dc8b8ab19192326ef05192d5528a92368f88911275112c982a943b8c61ee1ad5a6abcaeff14a354b1508ad648c930a4366ead2395745c3d9a28be6c529aa2947582d7c648ad47c3295a356b72f3454a47192414d152cdd5e3543e602a515a295224d54319163376390d08cb915a9088d4643dc3592af1925c9010e22368a8cb255f1725b1f4ba1c588853fd4a294ea3e429dfe1ee22ad15ad51aa1642cc5c062145d1f26aab642a5878912322630d1335b4648f0f10f1a2569ad4a2947fab5f23f0ca43c4756abd1a504958e240484c66830515a34be48289d3a95a414ad5c93b52c3c84a561447520317879012024915a21c713dc64628ad6ac3e222a4c52248782abc8885d828529ec8e434348fc6a8644ca74ea8f4b90d21a671f25c8672253a4121243486a75fe7c9b44eaaa3546acc448be6922b47c9944ec148345222aaa0a2b50520acd92d6c8687b8888d19a7b828ad20a97109090eacd449091a2cd4464b195f8ad315050f615af96abfc8bc244ba0a23e2215a978b92f2564ac2b53a4adab31ae9ec4ac53ab4bf6abe5fe2b4c511e6289715e4125f21568ad1a57e3584c347f8ff25331263095698a4260b1964adc9c9ae3443266b17a28d117f174ddfe2421f5fea90b91a31b198c987a96021d47d35e4a4048bc3c8f202929194949a9ff0f8b91968abc46a2e92ac4a48ff2aa2e45e4abf7e8c92be1d6b24644a856466931721e23456d154afc233172330f4eadc4452e4643283b1746abc5f96e0ceb7ab8750ce4161ebf202971c90545c5bc3c7927ae61a2fc5f8bf3ac343fcee3f490a354a4d53b4b96e82c05aacf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_44 : CheckedBoard 0x20000000008001020000000200000000000000000 0x2000000000000000200020227ffe202022222020200000000000000 :=
  ⟨checkedBlock 9 9 19 0x4048690152c3c80925192334f905d1f055f8a52a46aad4aec361f1710a4ad5f668d5335092233116f4ec3d1225eb5082174f30f5284284f10a7952c3c13b0944afc6eb721a104fa429450f7051f24ac344347ebe552695f9010fb0d112bf0e253887afaa921a9d3ead44c93d4056a3e4a28a9165f32b5fb356e0ea20552668cd50868c054eb526e5bae466b1c3e92f5c89d5b98e16a4161eb7142c7af8752dd328921e2d59a23c63bf47e8b736abecd8ccfd4a2949b90ab5232af89d20a8987adc1d5352790d102b7429374ac434fa4348d159548ca1a434fb4957d5219c46ae542bf6790f2229aad4539723256f1731c649721fd6a17e2d67ecd12a6153834afd3225e9ead41c4cd5a995530d6abfc47847c9486bfc3aafdaa2d56e2a48792b4261aff6487f8595fb545aadc6ab266223c23d5240454b2662576121012c88d87b543ea8ac92dc5c66a3e3545ab3453a36021d4c98282b335faff0fa0eb2f2567d5aadd4a494c51228d142648c9849fea51423fd7f310b56a8b511e9917e9516ceacd3686ac3c86a522d5a33710d4a66e2f2be55c26b0d35552434c37f192254af67878fd6050d9bbfcb3891324868460b9bd159eaf0af958d5465222a4ff648a51f25aa1b170c9192a5082a75abfc6491788a7623480a948690d6790d6acc552af878cf1fe588a16786abfcaf95c347e8ff45c7faa61ac95f97c29d6e2bd4219e3fd1aaf8c88b932af0cf14b1f5787b1fea516ab753d7c27eb5538a55791c5e33c7f92521b376a99ea1488b10fab7338a71ff370e21c48e314822847fa3420b16326113a67a159287137439372e4c77f87f20a2367eff64854ad48c96a43d5295abd9ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_45 : CheckedBoard 0x8001220000000200000000000000000 0x2000000000000020200020227ffe002022222020000000000000000 :=
  ⟨checkedBlock 10 9 18 0xb51ae5488921abfa9ea947b247cac48e9196b9a253cb96392e871521ec3daa4fa324d135d1f5290d6a868a95722950513a5fda30d232d723a8894d2c4631ae2b4829f52dae95d4b1f638d14dd7eff06ac94a9be63a4769e20eb913cc723a54856ae48e8ca2b49f7f8688ec446f839cc3e50918f078e91d326334f2b631e5a474aad6e0a5748293f4ea3c43919a69f37f86bfe5e0fc2b9eca2d4d0520a4a43d8ad8cc76ba3f5a24e55d214569ce1aff20a4790568a7f4f8fadc8690d8497e0bd3dc590520a2c5f31d20a294c95090962c64379f25aee264c069e494868b1849095b9ec5fa020deb75ca5ca7a96ce2dcb923aa9a9e5e4bc9843e84e4648eab48eb77fa944060a2f8568ad5b952a515a2943f5b9922f7fd34a7cfe3f170ea25468cfd5b568954143dbfd7e475175388f14263ace2d4a97f98c54856ce463d6e424c62e7b12e4754e876a8a712f53a1c8788f3d89ba9d0f09152ff6491d11e45e6a2b50b3115a15a54c85fe45c488ad1fe721fd933125a09cfd09b39ec5ca7e2b4849d48ed6c6597a5d6e2dca91aa2d456d7cd5868b716e8982c842dc6a9a45b898c34d3675f8ff2623fc5fc769631531a0b546a9fec9b894da2c5c90a221424796e96a0a2ba26672d517305adc85fe4c45ba12355734f16f878bc3e0231c5c96aff0b515a7b86a1e1eca90f70d7fb25ae3e4828b7369398eafc6a86f5cd3c7c90d5c8d12e55a57488cfc7c91111ea95ba2f7322e84d3c43432add176aa0a315f22f2e64461235565a58b73e456cc52e23cb75484e3a31daf2f92852c5c8494a204ce37854a1a4b9ee5ec912e13a657e955928a28ad8bbf54a29452a449287b48c3456abe29476c78e8d115afd476122e47f14a2957286c744ec060a4345692e48c2592b729a2b5a22c4588e2c7848ad15ab71734d8b89d222549ec2a56ec928290b5e0a22282967aaade1aff8fcec64a3a09e326136f2f91f184e63e46aae57e40464cc498a94a918a4365eb9132212f958afc9894a82b1cde414c72122a5f24e5ab5311e4151d2335354dac4b88bd4c2791e56c7482a654a294529aa614888c7c86d3e456a32a58e90563c569c44b9f2c9848972a48f9624e8b123f418e8a584c15721bc3e8fc5ca3c8b91720a97a94f9a2c748f90547a6452972b3868d152f3e91d2e51f6b1fa3f5f24251d13b416ad4c8e8a57c8f96a91d0a32f45c2791d466b753cd80e9e730ad21484a5e1a1731d8089d11a4ea5c9098e9e8bac84756892f92a942c52152c260a1aa2b43e9d52f0964ced6f2b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_46 : CheckedBoard 0x8001020000000200200000000000000 0x2000000000000020200020227ffe202022222020000000000000000 :=
  ⟨checkedBlock 10 10 16 0x14f2b48ea9e53e5a53e0b2117e3545ba8abfa08b982c5c8b8b7242bf6a8d582bfc4b54d192cf20b5b263379085fade3259e1ab394c6ce3f456dbeb72d1928ec162e3250925aad18b9f2da25c4392e57d9ec9cbdcc67ada62cde5f0d23a26aff5f8f98291d1623160305528cd19a1ed23115bc7c6a9a24359e44486833be63a3e60287828f90fd58a84cf9bc1c848c6264f923b0112e476488f2339752d6223e142a54791c7c8fd6a992bf1aa82a323f447c644aafc5e21a4163ecbdae9a25cfd15e516b62fd1e86895426631917f01649bc2bca5a8423e32b5c15623f45fa8f0d6a9ee2e464c91523f59232632af25ac715a43468d9d5e2940947e1c2c41dabc8f378a72742958e50c6429cc72bd4b05238a114a294b24731d2c3e48291e415a2a5578a5114528d1192f9579bd63370fd589aa45c3f61ac921ad57c8a929c7e8ad1fa8d7cac49a92ad53d9351430d0a97e951139a6c6692434f2c931afdfe4348ed2c80d152d15a4c917a68ad14e86901a7b357ef912e2bd098b8f917f1d1f2314409d52e37abc4c65b3b8691725f3180b24568652cefd29b196485383f8fd2c7921a45c58a9cf7452026a9faaad6c7e8ad14e850e4569b69a1b513195fbfd6f2b1925b8fd4142de56c92855215ecf2dda24bd018b8ff0cecf2323fc5bc655a8eabebe3fc52b1464a3a9d95b47dfeaf15e3fe32b720a4148cab5fe29daa3fd6f4b14a50464add5e3e45bc5d1f73238a51f22948c8be0a43592b13363e59e1644ab5c8288c8fbfd3ba090568a2eaf10e67901152af64adcde3e5011f26a905648f91523f632c9142d5adbfc9090d3694e435523fc6d8c8d50fc9a8d5349447f9178e91db889d6aa244e91f7c9b6b683adc8091d4148690da3a74955c8a93f5017fb3d7f1b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_47 : CheckedBoard 0x8001020000000200000000000000000 0x2000000000000020200020227ffe202022222020200000000000000 :=
  ⟨checkedBlock 10 9 17 0x32c147c8f9468c91f34b379593257e324548a97ebe4648de5446ea6d2c6487b54c161a29452b2633170a58c8a53090d21a0de13371430737b3c3a93245cd52643daa592b714e285aa23cb92dc0e4b48c95e23c46a52dc5ba14aa4648f2e51229452a84b512f7c8a5b3abcde29452bf45295c3795597ad43f90d9aa3243452c7cde08a6f16a36b548eaf1925854d668a51845291d5ea708e3450d3e4b2434551125361a23d524354e3364ade963e44ebf47e95ec91a23eb3c50b546a8a7869015866a3245496f4d8c931464952829d7e9144c8af1f29917861238cd5b8cd539e57e0af509395f8fd6493524214339a8a6b9367c3467a427e8a5105cbe4c5ab3c8e92252a86f24e61b199bbfc82840aa56a2a51920b8323a5ae6d5e3d8a514a7ec14b0a5eb529dfed720a41642122af2d50e4148e8c582c062e3f4b90b995a030514e52c80b5d2b9a90526ed754ad5fe14e5a8cd5fc5c7cc845f8a79f8bf0a8cad6a4b5375fbfc9b95e877c92d17f4d56cc3aa32b3dc345791d2230597c1daa1846a8b58e9fa1bd8af915e8e8af514579be965fc7c1bd4b010821f4279fd1e3f4355524f52b138da3dc355e2147ca0aa95fbfc3f8a55a921297170c530c7d5e87648a910511aa7839a2872562a57e2fc958a22fcf6a9256fd86c5d624f48fae62965b014ac9fae6c90ce29602225926f1aa2a51f8887b13ad53490d20f11112ff668cd2a46abfd72bf5bcec7f8f959d1f579452031d5b8ff2147ccac67c047f92b4ed1f8716e7f90720b1f7c8bbcac57c1d534120a2d4cf14aaf7f96ed11fe6392f4ae1b17a58890a96b9fe8f1f2af10e4653b0ff19b5d1f87152415725dc9ae1c678a590ae5fe414d73fc838fd6b9ad5e232ff638af11eb55bd04828b52bc808ce2352b90a95fe2bd6ed11529d8f921caf86c5cde3fc438a97f85357b24579222a56ab70c94655e3444f15247572115475798e6f35dfe4bc54bfe2e3fc47a156ea518a5b8c94048290590cac959af193454a1ff1998852ad452add0a6d16f072387f33c3256e67ddc8c94e33e2e33ca745e96414d520f1d233312326f1935920e55468be50705ecfa2888c66634b10d8cdbcc241c5bcac52a2e7566abc969126890520aa72f22d5137f8c8b725b0125ac98f8649a25fe32af07d64adc1e496dfe337714947b3e962948cb1c5291947ad46a90110117b356ab7c3bfcb71b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_48 : CheckedBoard 0x8001002100000200800000000000000 0x2000000000000000000000227ffe020022222020000000000000000 :=
  ⟨checkedBlock 8 9 13 0x25e5923a0de7583aa41bc4b83a5c8691a4b92312ed32f43a942286361d4a12959e4bd0b4bc760e41c5aa96263f0da22e6d2891912e4e58ea50e6a129aa94681c8c746a944bac4d2203071525fc4c89891b3d5248d4a5916a2952f096a99c2945290797a851a294ae2348283911ac45891aa52a4961bc1facf5492e8d23250c4be9e1bcd18dc2e0a17b057ea95ae2329715244c67c1c89bf5421356244cc50da299c83920aa16ba34ce16aa53aa14476462448e8c71230da38e46a886bf562ff468914846298485378d51428517e2c8654a5ae194bd489bc2d4fd6b9a46a8b516b1b3546a9fe3fe0b2f869d5522d4d71a641d0d1660a3156a8d11a9c9a52e71 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_49 : CheckedBoard 0x8001802000000200800000000000000 0x2000000000000000000000227ffe020122222020000000000000000 :=
  ⟨checkedBlock 8 9 15 0x314c91928510d10b254c8710cb0b0b480867cb5a233cb28d24a42cbe857e92511927cbd8a672325e89712f2f2224451f1bc88c652e444a7a15a73386c1c4288510a6f20250cadd5cb4911aa9258c9c492c2dfa86b3c37a257f1b0fa8291f1a26f428d11fa415a2af99c7e9edfe4444aa648c9ee523144c899a586f3088d1bd0b058da94415fa1943291d321446384f1faff23a64629ecc219c5b1faff4b86f2349090563c944cc4d0a33c92c2c4c91b309f2fd236c55f8872548d31552a11523d8710a938af4ca4d47b1925ce172f2163490512e85a665e51c993dc4437897606e29483b10a9923a1bc4ea985c1e1a4350b0e2294808712151299338991a7213dc45fe2524366acf21b4b21b072621bd7e8588d1522557a2658b4117b198888d82a1636b5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_50 : CheckedBoard 0x8001002000000200800000000000000 0x2000000000000000000000227ffe820122222020000000000000000 :=
  ⟨checkedBlock 10 8 17 0x2f469a643fc69b1caf2a5fa8d9d47ca1a3fcd333465142a54c9252322bd0bbe89963bf50d3a8d31a62bdfefd48ce4868997f899528993f55f0121a4b8fd6992325c869f2d327e2965e2a50d2859e4bd2e679c8868cd639ec56552711423f59e57d1c4351a69ce522264669bc38ab69712e46a94828cd23636a980c1c4d458c644bb4dfa7c94328a991323feb69703ec147e9054ca370225d9aa918e18f4d88932a580886aa4f915efd1a63fcbd2960299296335527148c7c6488d948cd04a4a85ec04d23aaa43aac446922a18d8d12547f8ea244754a8911d57aa919a46a847e3fc7fc349caf4588bd9288dc047f8ff493a93521a64a34caa90da41562a1338c91fe910b6255222544a8957fdf52e30ac43a875335a23fd2a1d43a994328ea513887511332b3592a9119828c94151a4aa84488bd808a950c0624448a54b6476424350121b13648388656490d53438c06664363aa92f8bd2021c56a9722c44f62a47547454a162863a3ac340a28d1d5a24a931131468ff0449e3fd138e99c169d438b25521ac58a5282a3a6724689b2542fd04355212eb12fccca68bdad90d11ab185c74ce2a47fc659311428950e4a90ce7f12a51e1623501a5992fd11a3252a202b5b8c44255528e88d2a45490d21b39a19744a8e4ea2d4869a2b133c6c8ea62335a22d60217a8515264a5489a3ab58888d0ea850eb0d285fa40498c748fc14549a68e901203053399311272215422a4d34abf492ff11a2864d5e90d202c90d30521abe91b809929521a64a14868718090d33af552214868fd4699d4246c4d054c34d667202349d56a654c8970ea1d59a404369d5321843689e7148c6c7e8b20fabd20299898912361a7b23a2543e932617c91b1cc952b6898cf246992267ba5c5cf98086142c4ca166719a910f642d929586a8444901378ce404672023292c8e8a186b3486a153250c46c052eb56aafc4750d255aa4fc4045d7e9ee2e17c27216d126b0121a435fac94c8a9a0a5351798a3b33262349430b1f21d5110ce9923942404cb1b0ea25c8da1a654ccdd522443ac044b8753e4368f92cc0636d51fa24419552fd8d8272aa185431b6a9ed5e3e43a8f646c80c44930d20242901889956a40497c746485ecbc07e4b4b9cd333712e7e8d353c4bad468abc8512f52c4b89797c75521956a99142286124bcaf888a97cbf6670d0a58087b17f190f68c8995ac06221ec5f8f91535b4cc060b1b8f8991a62863e47485378733547b979231bd012faa4354debd0c24044bc7e6739897c05aa2943a9944c87ccc4ea8ec348eb55524247cc05050ba174dea95088ea647ca3b0d5aa5c4692f1be0a25c95234ea414829d4ba1aa48df2a12d4438964352242d2f8ec14349054cc86a465e751aa46c9ca44a982af4e231656ea7231531b2b625e2243a5f433dabe0ec5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_51 : CheckedBoard 0x8001802000000202000000000000000 0x2000000000000000000000227ffe020022222020800000000000000 :=
  ⟨checkedBlock 8 9 16 0xc725a8295f89b4c468c534e3e23a8127a5c8290287913204b0c3c46882bfda63fe1e5f14397943949057fa5e7a3fcc536c44688ff178ff4ba14ada0a7f881495f2fd23641e427c9438890f52c4c8d37ebfc324de57278fd222ff4ba544ec88c4da64149964889b4c37c14829022f4c520a5b17a34eb62d9045e9e4be18a6f3250f11c44993085f09d82b4c699e447e0a6f42a2462837c6e0a20e5f1fb0f1437ea43290bdcc626ff7c817d3d0df218dc15a22353b1faff0cf4ee0a5b13282889a5c7362be48d88ec4c8ea651b62c857ea10fa254ae1a53a41d1109588c4c88cee4217e998690d0be9614481142284ae40a322858b212264c61f0d42882afc8695b43d7f110fa44496e8c82b161b072429285f8bf96c343887dbea06221c5297fc4d2eb5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_52 : CheckedBoard 0x8001802000000240000000000000000 0x2000000000000000000000227ffe020022222022800000000000000 :=
  ⟨checkedBlock 10 10 17 0xd327b0926f051423e6128285c50a168290b1a6f91a625c14575716a134b5508a16299c4f4652056a12ad312b258290b1448127c4aaa61b2f21e2fc5f9c5fe4d6160bebf226f94164a2f53f21ef98f8a547d058c8b92948f9733b08124a7d528a154be4878b95fa270b0b913414549055cc3cbf050ae44fe32a52f8b9438b90a154be4cf08246542a5378611f45085f52ae61e26abdcc48eb3d7e2bab95517b19119508b91f5a69dc745c8a53e91f9dc14868cf68c2c5c94a545259d8b91f4a98e8a541467b4616170bd17aa55c84faf450a96863248e94a67c3d5203978b9152345fe296770f1fe264a99aafc9d8a12961628467c15f3251f22e66231c50972651724cd7d87cc69e3fc85b3cbd5fc7452a2629498cce3a8293f17216d7aa5b5c64cefd17e5e8c52263a2170d288c540885ae438a041190b178c51448ca277f11a42e333133c344c88911319236fe4aaf52e1f43e8d4b917e5caf45fc345c90d1331d5f865434c903499d7e2e51ad1144bf312621242b1a64b0a2675ea249290f628c518a6564be5524bc5a8c22d4578ea0a5f23a4d0c2464798eb1c5e91d978ce15c6985e4fe3268ccd0b25854a4a3f52515cec68c2cd62d53144ae48c919a79727d5283987315afca185f8c9055295b3161a50c99638ff2ba24a1873158ff4b9f53f112422e4a90cad318f555e8bd152b913219421548814fcf58a2a45a8a928b6b5ec661a264fd2f65053915354dedfb3f0a92a36b0b9508b9638b95ebf45cc461e2f4a8a1f0d5fcee3a2fcd131c90c741d9312722a6232f0a935cce322fc408a988cbda70d17a528869957efd8585c9bc928891726190a94ae8a18e90da88acae45c932a57e9512949cc96173b0c2113414e92f688b956643438286f1a23f485a1e17da6c75090544a949e9537e93324a5ec4d1d69aa5f30717e4d4b598844afc9517f1d5e8b53244f85f89d6c549a331628b914213568a85521fe19d52995f97ca094131e3b07152344aa84ca56864760e50e4aa927d7ecf1429aa95fa5344f9c44fc645090fa18688d18fd6c5091990d0cbe3447d23f5b1da9485ab62e56754c1bd7f939d95b286bd9e8a52b252af6730728650e4227c50b44566872114a286b33592b3e0a2fc46c75052264c6762ca164de224754d3226f33d7e41d1321eb946aa43291a25489afd0f5aa643e93720a5bada7e1b1b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_53 : CheckedBoard 0x8001802000000200000000000000000 0x2000000000000000000000227ffe020022222062800000000000000 :=
  ⟨checkedBlock 10 9 19 0x44446b1c2f8a24651a44492b3d72bd1f23e462c465a8c8f918a5e8c57cdc57e64aa47c89f5488d5ca84628c54f8d182925858bf494b8aa45fa85f24a432942f90c55cc466242c82ca427877196785c2fc5faa45fa85f22fc5fa74a96788d13ad111d23b259986f6289d20a44632cf5caf48ca624947fcc62664aa423572474d30c7135fa32a115d5c68a0a349054653e5086890d21b4f104d19691d8ca5cc95484f8f2cf5ecbc5f9192fcbe11aa9d2c9a9251bd5334535abaa488aaa51c46cd4e654c5fd2c8cd1e869f67c6c87a76988cf4ec562f4d14b85e9bce6494652e41be3a20622c5102bd1fe5c98a5ecb48891123a4459f6b99c64388714fe3a24a717c86513a4d4e243438c966643616cf3e57a18c8593b5f1bd8abf26626313237012270d329115c8753ea34308816290d388c57cb25523e498a34328f927a876291aa91024c58eb9508b9232590ca46541444fa9722262b253522644e7643d139fa6a4ec87c4c87cfd353087d172509b42866244e3261aeb1c9988149487c04ca2e4d6bd1133166253c50c151392be54a6718e2f4d13789d04e4b8f9acb14a9929998bd5c9bc7c97246a055220430b1c34cde1858e67a0a6521624af931d02809f4308f962901469ad4a2fc5cc141aa34829f23e5525d23a31572810ae42c5763a95424ec971a24158a3aa343a84f0759089709f5737d660a1d5218ea743788d20a6f0df479c91120b3b17e316ca9d1055c9848893b444de47d3346c62d1d115f8bf46e33394faf4448b99289d12d32ae58a18ab585185a1e1a4449dc75192224ee52b7a37251f230a22c521642d9e47636475292e48e9f35737bf57e4447eca447572aaa5ac51f29d4baa44845fbe4a3a16d38e91d102308515fbe48d7e84e88d5c9be0aa123a1bc9491da3ae50e1731d23a10d7a8717a5c93b8697c5ca5a4588911808b921698c345e96b8686f82a7440a848e9024768e4845ca5a4524a34e1a1144d5ca1c5c8b98edc62280aa6ba43486a174723a2045c92d88c8488b16ad93b08cd30d27e648e91d23311869952eb538c1c25c4ba744744d4b99432b25524749709728f0d83a749aa3a4749a9361a655a84f324408fe1959217c8793cf2a511a9f222102a983ad4d650c40907134e21944760f015e9111030786d7444488c4e1a41c7fa04e2970ce19cfe41d022747ea5d0718a309148090720f1d23b1b62937445010be35af56a81328bd26a40ad44b4679b93ac511162b447c88dcc59e33c8d90c7c86a9d23a81223355e8652230726ec8be58a33cff19e204cf115ad5c5e91d4d4815a91123ef9628c568e2ce2a928a8289d17e36424929a42a8561718a812224163646e763f4f91fb05222816297c63a185f3fc8893a315030735a7d7e33c349fe184679d4cabf19e33d075f86564c3464888c6d7ec510f90901a5898c2c62af4c21fda64049eb1592a50ca1c487cbe1a7f8cfa590d06534c443891a32b3c888d238c1d52b54a88d8c5144c2bf0c697202908811b4ce4342f98c86b1462cec18e1b0b9788eafc5f83ad4989a60fe26c450520231e3ac930a951225c050b463bf46399e12a2f0925f308654b9b47e85f899a63148ec04fd4ba04308e218c27b45fa46c7120e7c91d9ea058a3451abf0819e88125e3685a9790ad54299 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_54 : CheckedBoard 0x220008001002800000200000000000000000 0x2000000000000000000000227ffe820022222020800000000000000 :=
  ⟨checkedBlock 8 7 13 0xd51531d16e30854a4454c057b112beaa8c523a9d4a499888c52966f4dc5b8546bf4b30f533fc761a3551d2be54c4f0d90852e6aff68cc4869434e4579534b506763345ab143284b2f941476aeb8aa45e8b54490d4a9fd324342c9473ab143e86162a84b56a84cb3486d548e8af0a2a93a9333109164553257e9532aaa9494309413389d26a67328cd38a643893b295bbe44c8a95e95b0995559b4512251e73257c92d24a66be5fb07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_55 : CheckedBoard 0x20000200008001002800000200000000000000000 0x2000000000000000000020227ffe820022222020800000000000000 :=
  ⟨checkedBlock 9 8 15 0x13917ab1584ca8f9348d116f551234deab39a2894ce430a1e5567285acc144a8f927e8a2e55520b0faca8efd21e6a9591fc64d16aa18485cc5fa53467cec8ba967f3022deab452683fcec7ca6b4521e43c88a1450b56aa284a3c3dfa5fb69172df3b1f33910b55107276f9aad1c3dc447cb252a5648396c67a14828a12d8a113e85264be2a4ff8709f8891198cce6e2c45ba754b16e6ac2c44875acc1458883115cc348891168891ce529446aa4152143592314a912ad12225b8b968c3491bf662112226229f292588fd8889f82b449184fa250abd7f8a92428910ab92227fcc47fa22cfa7c649c9235e8651333106acf296f97e8fd1129f2470f828d54c46acdc32a8ad11f23e5224aa8b552aa8b8954d5f3471512fecf1ab318bc3e1a416332518a3990da797153ea61fc66a642da160a27c737f95316e879cd11192ff3d8c969c9da649ca92b71423fd321a44aac4e23f96ed11faa9937c38a91b4fe4ed2ac57c8aa9553f9257ed7caaa7220a9f2723e44fc16de2f68bfc3460aa6d16b64ec9d86930ecdacc160f1f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_56 : CheckedBoard 0x200008001002800000200000000000020000 0x2000000000000020000020227ffe820022222020800000000000000 :=
  ⟨checkedBlock 9 9 16 0x105354548a95e93520b498cd9c5b85bc3c85d544eb4454cec7ecb61a2a50d9290d3f434ade3e284cd9bbe48289e2e45c96475429536685b859378672f9a5195486f2f55f0720a8c8254f6a929e9d86942cf1358ca3a4442a6322a63a59a38b910db793b2039144e5706475172be2de2f0d0d188c66623f464bfc4ea62344993f52a3f46ac8432af4fe8cc06464cc9d87b64a1e7f10a446aa1ed921bcc9238c9152fd142285fad5214b23e61e9512a4b6f6a8921678b7262284f632499549317ea541c8694487b16e9d2a4b27fc9854adc7fd8667011fe525219e9294459e3fe6319a784a942c5037a5a64509473f8628fd3244437a224aaa50b0d1529887d91c666e0de2a62211dfe95095868a926486c4602132af64a249a8fd7fcc42561a2a5fa4dc7fa23014c8a91a56ef98f8b73f490cc48696f8721a1f45f0df3b8285f2ddf2a916e17cca9921a51df2918a121a857e8f920ab95bd14949012bf3982c660f8b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_57 : CheckedBoard 0x200008001002800000200000000000000000 0x2000000000000020000020227ffe820022222020800000000020000 :=
  ⟨checkedBlock 10 9 16 0x434828a986a143f6aa255014b63e7b242434d50de959d8858bcc4a3a329bb3c1bc8090137dae0b072624366e4ed058393b41c808b744d363e13c38aa49b9724de0257e0e3f29e53ebf1fce9372034f2aaa78f983cec9d94fafc7f0e53cfd2621ed2257b5485142629fa4ec88bf6c3012223f602215931f25a5ae0a98c1d2a105449492ea6751e7a4459f4f4c633932322dd3e3fcbe57c8096f86e54f62770d21b199889f2aeb70a9152c9829ec3f5ff312929dbe63e19e6f26acd15244662859be0c66866dc5210de484b92a48e95b389c8c59b94528ac5c789f0d2a99dbe42c8d54a96ba28f91aa6918b45c7c860e3f483d14b5bfc4e490cc6ce2f66e3f8cc8c5e96e4b496cec549fa6f2de1a2c454dfe4a4344aa5afd252b78f9451430b21acd9b9014749d9aa2a57a2a4f627266a449daa4ca51d9f0df052f8912d6a3ced2b0d282a2a168e90d1251eec2f91f30b9d859564b782b14a990d9d84fd649d85e4f9bcb782c7e0e2a44ab14508695bc8482905baaaf1920a928c56acdc4744faf4309a33b62c1e4648490c05370ca28f073d9ab0d21aa167e8c989396896a288c515ea79ed7a2a59e29289444339924e4cad7f1e272a95bc8c9a95562e935716e334c24cd22484af9675bd2672555934524264d3e0a1c4c51551530520a41572cf48b45fa354449ab210f63986f0447ea92423f9faaf13aa284ec145bb564219ab77c9645265ac389d13ab7908d552c4696a2ddab210a982b44b36715e5492a194a4c144a933377c9391aaaf0cdc6a962a4f932c7646c512a308d55bb1a2dc628b74f8cd54d5466899629e5f22dd418bcc48293d30932355f28ba86022753920a8d09c817610b90ac520a7c89d15ec58091c82a7246882d4c9cbe58a69202908fd6792d1949cb15f2354a4bf616110bd6660a3f482d0480c849bbe4e646480b44f9669052f466be48297a2ddf20b16e2f6924145bbe462af7023734673452724e68a556922e49cd14628223142754c06421faa11533718b397cc760e3e45085cbd07d5e8c529f05a4ce4a79f23e63a5849e9be020a53116e7d4f8c509650b3c920d2fd20ab75caa4aa89f509fa851232724760b69162cf7c8af9f3210fd50c5e022247913f0520aa14c5a2524cf8c9ce4a4d53140462a963f4628a2b7398cd26464bf7063f47ebfc578714f9ccc24053526affb48a916ab725afd1fb35a9be42a6022a4c928a5bd55124cd53839357c8d13249989f152471feb2a2d54a688e5ae5b01a49015144fa8b354dca4a663fe6a63c80cb535a98fd25b01b4986fb051fe4d45a9e499a56e2988c5262fd7c9211a3711fe2f6e33544c463f5b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_58 : CheckedBoard 0x2808001002800000200000000000000000 0x2000000000000000000200227ffe820022222020800000000000000 :=
  ⟨checkedBlock 9 9 15 0xb948c5ca5c8e89f929ac8925a51d23a293925a484b298a7c91a185912217c9f2dcb29d359c46990d10cada5e8e4a48694538c9438d1d2220486a84a1cc53e43486ac63a9919a548da3364651437be43a8dea90ea973284e91d69cfca2c8cd6262314723a8cd48a745c9198e9592bf3b2b333aa8f998ca44fe427c8c517af9272328f9628f998d7e47453889f19e6517a2d49fa290525b5b2923e663454e8812d4ca7133899c349521a4e8bd4fb3456d45339950a4845ea5c2553a75245aa3b292446261c457b547cb464644e7e28a5152af912244c82a4b452fd6c918bd3350da292d89d0c5b913adcfe724b469226d512d262916a984a2da4a28d549496cfd231124a5143b50e5b0da382ca8ec52b73f2b65967f0527f0d8edbc9289d2aac5336d24959e314911422859e652469fae60a15ecd1532512e2f71f3f8882f92e650a2c95f282d843a91d4eac5324744faf4d10a1a28a1143451425ce625cd5fbfce4ce2a454a24ea2f53f0d232ada8a19c9f13f7186c450a5a50d21b1d21a3e55e66a45ab37 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_59 : CheckedBoard 0x2000000808001002800000200000000000000000 0x2000000000000000000202227ffe820022222020800000000000000 :=
  ⟨checkedBlock 9 7 16 0x4e48891194d4c4e85925daa5e90558be49c89f5260a66b44429051aeca48c4468a97215aa1ae1a13a56c7219cca23a9ea04f627d1d4c90f275aaf926e47448a567b0d50817a84912221a447602817c9395e9c49194211c3a8fce651d014bb555e4755313f1119a8685f33532f95ab149690f2e6ba6299a4b413e6b47cdf051a28fc248291113f0568911a9d0c8291db29236a95ec55e84bb54889424aa64378c5bc885275426586a34228889c53e4347c9c496b3c428a247d22278781cc35059c9312660220211c776122218b3f8ed4c7caa33723a4cc62b453f888c519a5553d62937929c48e9edf21120a5c9059f901a992d275537c9a6b62442e60b014443793a1bcea4dd22f92528287b4894787cfc828b13a9230d4a8bd4742e45cc767e315a3110b09966ef9b8aa45c8b9b889f20b45152414b2b94961a2a4468894cb1427d01a2c15a2b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_60 : CheckedBoard 0x808001002800000200000000000000000 0x2000000000000002000202227ffe820022222020800000000000000 :=
  ⟨checkedBlock 10 9 18 0x4146ac4482d5457a2301252556a6406438723e3166e2a488b5454c1494bf4d63148fd44488b955553054a4d3710c518b7188a0a41462c45a251d0586d144890d5ea4234ccd67896c3c68cfcb8c8623092aa7c919a486ad2496c8666af9259b9530fd5cccc54a7b370fd2526b998d39b89c7e921a99059b8fd27a92a6ef925aa6b446aa6e554fb2134e76b24dc7c9ac50b3450911409722f4af8c55edcc628bd7e8bd676be3e56f5d1f2cdaaa7e8a2e469cdc5c8d3a496f2a35f16a2644cdc58b374b5f255c628afb7cdc9eae6434526e5fcfda9c663b23266414fd2465f4dc90e1e1e41490d5482ccd2320aaa8d54a50599a4669b892318b1126e88a6747246b70d26a869466469f0c533a46918492352450b344de222e59f91a7e8b4328aa1a6e94a9250d290d22a63b0118a4c8afb8c46424743e8d550ca4516be1d47725066c75010a1b7d4e7a2a4bfb2f53a0c8c4b911142d52658a47553370b12535148a1f437c8949fa3164af968c4c54a328f91123f599c909a387ed045b9053999af924b4927a1c482addf22de229f13a3f53227d7a67858be4aac848297a57da29f2f8bc8cd276ab05a4ce46a8731a6452bc4e64a19da63156fab18b577c8bd54d8988d1c3eb0225daa65c88cf47ece488a736fa99494dc969734518aa69aa1536f10c4f0127a2658ac4c46424f4a8a7353273371faae979314e63159b451624e63e9b9534089df31d1625dc5eac68a335aa4e6e22854111ad525b771723162285172b19091f356ce4b46692d82d1692223450c53e6a6556431d09d5e97324b1d2fce45c8f95095e4e63f01b7d644fa3ed39433540f2bd628d35cc7451e5b01908fd17b116893713238a7c5ea45f309918c52f52117a266a2486022c5f31d1f2284c54c88cc757b45242484cd7c8f923aa4d54c52157a34438a1242b15329d28610abd1faa18eae44f491c86023e501b79432d4f9669211d50ad5899092a62030990b54629aa28661ac8629458fb4602516731118a2755227c7d5c8b92da27e7e215a3532426a8a93196542cdc4e244a4ce48ca02d1a2c16675b0a12624f2b2a91fa3544ad351184cb5198786744486ca487cc462ab2a9488d51f2a15544a8f992ca44a8bd3345c9236f96d0c6aaab490f992cdc8799a2e59e2d4393f47eaa2654ea43e869526f717c8f912ad590cc4949055c92917ab91385c9551f8c54f716b7cb543add6468921262457c95b24a232be4a5a2316420eeae4f2321c4fd62af4888fd68a421c4ab897211122358abd6a8b525284e65035519a908bd5cdc53e4145bbe4275f21f57acd48d1646554cd152316e6486a64a490c0482ae4d371153bb890c8eaa80d6c143b8c453e488b718a27d43b8c447e91142b3da251e1b4521a3f4b76a95313e66b450d8889f33d2191cc44c8b235450a653e447262f50166c2666405530bd80c85290fd5499a204a9c8c948b75bcc6d52624c5aafd8786ac8e02f917a2f5522f498d152d80c46277b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_61 : CheckedBoard 0x8001402800000200000000000000000 0x2000000000000000000200a27ffe820022222020800000000000000 :=
  ⟨checkedBlock 10 10 18 0x67ad6a7ae6f91a69a99a4d4699e56756f0231482d9c6b1593119a4fc74ad98a975b90f2d36721e792a25472e2de0b5b3dc5c224c54e95e2649db590913250aa75d4e48b8a17e9175bb342bc962fa5c828a15851790a1245c50bf44fadd9a1ecaf4b89c4886b4c93a69ad834939a49127c9735aa743896a993f86f26a424e63f2624c5f256e2ea12752b232b6284add5dfe284f61ce3a254ada4a978494db092316f79141a2b1415e7bad85b9fe6398c262e45c9da54508c2918b718b55117bfa852e9cd6c4ba12a7d366a102489ec9f2aa275a627433d6e466b5eccc5793ba289ca632310915e69919238b9ceb634c279ac4618b17142285924f9ac8b9a773158fd22f4f091629f22847e8a12c9462f5b3d89f1f2371f373b5d2c4b88d878990be1952f371ed5e5b90f2861d52e35abc32adf3a1ac4fd0ca6a8e535091fa5ee53471d96b2fe27e223262effa189f286325322de973135ccca78cf64ee63e47c8b47b13eb750e1e2dd4316e3b8bcec20467931204be671f2915086d57c2c5b889998893a87557865242b54c92269b890f17c7f86125a5c1ce86263212628d33cf6a14a8891920b8f6af3fc3492891c048097b4b38869202712b640480bfcc6891b43193128863063989312622b28b3512404e2f918a7fa224048538c856e24464c8c1f9399ac047e8c92626731867949312971726a2e98c9aa62fd0e2648c94e6927d3d892925629019e93d02f92be9c87b56e46103391347d7cc841edf298811a5f0c68933a864acc6e30d5090121a6521a8521a8eb349aa42334e24350211a42c3426be4cea14c9010c99ab3539192254da31469076348ff3b3dc346291d426ae42e87210e21c4c24c92a5eca389cbf4a3cecf78b09eff8b845cb236a54ada8643230adcc4649fa484309d52ac5ab9311325154335192c53dbe55f13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_62 : CheckedBoard 0x48001002800000200000000000000000 0x2000000000000000000200a27ffec20022222020800000000000000 :=
  ⟨checkedBlock 10 8 18 0x444888b9a6b455729a3febe7b2027c91d5cd6e3dc5c3d93e3fc86ce69627488c65252624c6ae46525aedee1e4a54d13e27ea359173110e69cd6e3f4322e43ca1c5e1a50c33ae4a18c988c35259f90f25286a03119891150ca1ae48b87645ceb0d678ff0ff8fd0c4a85c9a487a563e9723a4352e359055848e9055cc650dc58b7a9cfc46459159114a482c9488c66862530db9b3ed62645c9434ac7d011fe3fc8bdb6867b1fe4461b311175ac889ee32cfa5901203170bd23b0123f6b23280add2e19d9f531921c61245d424056e3245bc045bb4458af4e745101a98bd678cf378d123a7d1b56eb90f69cbfeb7332221b44f9a6d63fd5f21f8b09184dad2a1ec79ad94521219df29d928850ce4e8a1a7c9da28a97f9c43da3e7fa543889fb484a8eb3927dfe57cadce54719a254119c93eff0f65357331a987527c4f89f21a8e2bdff4508d4fae6bad117a48891316bd8ea8a344c5a3f1d5153b3f1fe2869f5ca4a1ec848c97f97343bd8b74247514338b26b7178c87b344f924a42892af68a12a47445adc7d191f8911f3255ba758a2345ed4cb716e2f61226ab70e23395b9ac74abcc6a6344b75ca7603230ce649012862e195555e8f90ea3e6ae1f56e3250b170e240552bdc591d0ce5f10a951f28ba848badc5e8f9688853e8854a8970faf95b88ba35438ba28f919c1f4a2b706716e7528aaa970faa4b467c8389d4a2a90ce4c8950cea10fab74ba16a63448ec648c935345193a8d13393364d6c50ca0838d2e6a3ace5a22443e94550b262e344688fd7b2328a3ea3e2729a9bd42554a127299162286aa7b4abe4508a12aaa8a55f2445852b2ab899a5c3c19c5e1ee974768cc5fe32464a2e444d3b4cb48bc947fa0331142889554d487a75f22dc87a767e1929d13a3e499b995265c28852c6a34b222244556233913257eab3528f257cdae1a23454c5c54af4388ce45cbd3485ec745bc5c428ceff31a5c8b8858e8655e9b573132b6849055c8972844b62252d6f318690d227231f231513689c449467ccc96cfe1a4362625a34c3513bf99c9890d6891712e25e8e5167f0d0ea13aa4cab71d87d09f17269256872915d688a19aabe51d5b28f43272b7989354c5231935f969358ec4dff0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_63 : CheckedBoard 0x8001002800000200000000000000000 0x2000000000000000000200a67ffec20022222020800000000000000 :=
  ⟨checkedBlock 10 8 18 0x41454c748990526ec527b13435524150d5893b13b7117a5c85ea25235487d4bc64549230b9adcc677138e85489d4766242d2f198799c3fd2e67882b448685d1053abd4487366a7c62a621f562c90e2314629f4628e2453090122643602435924057a8d4b8328fa4062e4059a4511a25489b259a44d7b292324a846c048cd0e0aff12a25b3b2f89112b01a68959089522631431a56762673f82b24730d548ff45c4ab444a84a8e3458c9451c502bd13b25af905d64a452b0d5887d24a43626a912e869199192c23a44d1f7f915521c48992a4b4bc04998a980c3d6a7b1434f89b8813892aa92d58a0be9d18acd26219440c84a962c749109d62b26262a55719e4d63e56d2d07b9ac7d6a1ec6582bfc9a935449351fc975a86918a829c5529d0b53391d26ab543d8a48c5a97a7b8fa06024dd172625ae6e4052b332025789118b45329313252b13192194f61ad35267015a896a253f7116a33cd633cfe4052a398692328e42d019199c4c61a5149da970d277059ca1f4313e27c80c447e50d3b0ac4e3349f21685339ac858c51531f20b391f91716b2342c6891780a768b5b16231438a5d6a828924345a9ecca28447626bd1f23a9424ee3e1acb52221c4f68191b148695f0b22686d0e8a245432468599c2a602899134143e6271d2761c44f0a9b5cd4acb4647011fa76b643c808a93a8549eccb0d4adbc68911aba8631462ce468b34fe4049cd0eb627c829c462a724147cb026b54c042225f38b453a1529f0911425fac9299985f12b33a3a1f43222678688286317c2b86d0c86942346b66732cde4a9920221b2510d3aa25224750d10b8690d21a858e33932d54389f22261b3521b2554913227411ac64a227111168889868f9226891130d40bfd324949a95f28be50909a3887184c648f912929f30128a42a4a4944108b1124abdc04ca4446520252e8a42d34228c912e659a90b312221cd2232488c048131955324a244d6b10a654ccf44d5fe4663b0944880cb489a3a4065a6519284cd43fa13257c8654e422a4a3e9a47f36c353a43c4e9314cc448489d44c941d89a9ff0f277118986543c549127f5164b0d24a3fe3a1c53e1047b23a898494386c644ee1a5a5238b9f225b4f2633327a98c8c5491a45d9a2668a4cccd7f8811448ba5d3b5b21a25d3f3b88c056a2e44486b5cc34a7c044fae25c93b247350e36127a9c86b1524ba9f1f99bfcb980d6c336b65549dce42889144ae61a34c4ea3b1f23e47d3dad8adc7d2f3380d144753a1ad210da59e7f0d21ed19d9432873f152d1859fc2e4a1a5c7faa480b464619c9f90d9ce2e663fc9096a27d55a494529b3d08d90ce5fe8ec8c4f9114d53a25c9d5ccceb62e45ca2e84a24adc8e17198290112e404f940d144949144c343a93e1b480a3244c88a245a45cf93ea5d02b50813388289f49388ca0d29123a6323225c8be2c428ce3b898e31113588c242ec15124050524b0b0e244a420e29731c4df245c388ff0520af909a2264b0d0c915c4cda9d2264760244df24451222489be47cc068a444810c627ce2893e4449f2225213e6a7132621946a1c52f014e91d103453e46b1922146732a4a8986a658ab7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_64 : CheckedBoard 0x8001002000000200020000000000000 0x2000000000000000000000227ffe820822222020800000000000000 :=
  ⟨checkedBlock 9 9 16 0xa90f254a54698fd3a91250a641e59a202a53eadc9290f3aa1454867528bd10d5baa480a951a244f216ed317a794489920b0f105338a527eb65f495421bc3cabc9194a94a64854ac1c5292a2a4a569886a1c91508a525454b4e022ca9a8b77cbf61f1321a17ca14288508eb548e8baa12c8a13397c1d8910ba73205421d56a435484e8d5829bd7a2bad50de424469bdaa2749189e869be72bd276908877c9023542e8acb54de6182aa42f8815489d13a335033f4cad53e4145ac447c96a810ba3c9cc5493e1749d96437984879057e95323b05909598690c9da95421d42c9cc613cb555e27c80a747913f051052c93e41533b6a8321073a2b442790f0df0b4f91d23a96ad44691197c16db0d5b85d2a464883852a111d525e97c2156a1ab0720e41c4ef91f2b5879bc50a1a8389ea42a114a2f192656aabc8b8d51aa8d878329bc86c3ca7a1e1949ec922eb54e8c923a3e61a34c3d32b716e2d5325795d12250c5e66d7d3a2029916e8d34e1a3e480a1e8d0ced36a8a518445c8bb554a8d0894cad6a62454f21e9095e54b566e7f89b1482905878bd288da8687f07346a7c8290554bf44492123a399e54a1a3051527ea3aa546c0434d130d5b8fd1d45bc350a2746d13a294a934cce1a6186426711aa96a9fc528a121e34c87ceccea57eb1c868ea0a26d469392048ea1e5922e99c048ba2287846ca517338ead30ca474ea79528d523aa51aa3f4349648ec054a8d54ade26b9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_65 : CheckedBoard 0x8001002000000200000000000000000 0x2000000000000000000000227ffe820822222020820000000000000 :=
  ⟨checkedBlock 10 10 19 0x7e9f47eaa43f50a5910a2551b25be49a9358d885295f244486ca49911a216fd26542b1142a59c99c4b91b222cd1fb355489952c04648f6928a14287b204d51aa3551b6495b2d4cf3d0c9238df115497a1c4993346a8d52027d4686769a948d932a93f90d1923e61f1b0e2434a96491b2a6227b1114682a61a55e2ec932b555e2044b1520ce65a2913111423e52a102711f267a2bf4439924c942854bb1450a3628454b4c286e30f338b21e440a84508a112a732a61ed50b21e5471426f809ed5e2a4d51aa35457cdc6a89eb620438a6eafa2a8420542b54f9251a67113a428a56ac3c9192318c995287d474d35e832a156b454b90b1f3472b72f0965ac5ac469e34e5f1d102354c220ab546c046aa023e6270f2c2356124463e56c80d5c38846d15aabd26e09e615ecbc6ac3e464443894b458588d152b58da7c3e90546dab2473d20a3393311548878814fc448d5aa1c9189f9b8974dcbd4090f41636414bd25c82aa4829435c4bd0050587a544f88d1f8bd8788d829f48088d82a85aa48c4b10535647013dabe4250c57a5c578b57c96b2d60a4dc9caa488a9f3b28b1b8e9645089a2a42e96aa14399c4b8b517a2bd2e124de633f4e243c7c8e5429f868118767123a2ea84889055a90a97142214a11aa5aaa61e4353b464468fa224a14294584c748595bb78bd869199bce52e6728a445aa4361e4254555486c3e5e2851116a3ba391d12e4c63ad50c30d17acb86ad7c54da4775b15b4c623259d8a126e2794a2757a97105389be169f9f8c510a9710aa5105446763f6472f223191a634d6238852b1c62a5f164c463c7c848d342dcc4693a7d12eaf1da264b0a925e67a84389a63bb98fd4fe262a45b48c69a46c724650b3c86a5eb633e364452f1fb2310f6b2224bc4bc26d64be468de2c4b91a235623b44e1e670d22552e4c9470df1b20a25e661a47b2ccec62c4d5231c9952c04468c51e50a274bd13225e0a5148746b14e246c4299a971e51211a2350b6690546d5285265429f6892f14b1d1528721e1e4462f4c59184f2a46248c54c36369f10b12162a7c8894391c3d2e294c24b24648d2e3e8469bd430110e5293b474cf548a121c919234ba34a94f89f0f2879a685a5c9650cbd12ed346e023f08d33ce64b8699f4528814b8810fb215153e3b2784d15227212814399c3790f8697a1bcacc34bd1f8a54cc919cc91a762c5055ece4408b248d0ea921e97a0a43c87cbc54c75059da469724643e0a31eaea111a31d420954ad333bf4446662f5614be464147ec8e768d8b512e67a3430954a28bd1be168de3490a6e5917a3149e5a52e13ce62f553710c5468de21d7a236db394f8a956488ac2354c251ca388d52355191ab2f4bccc468bdb8921988d584c8ca491f1fa219991f1fad5a192318a9484fc85ab2f46612a7dac869523544bc446a9523143cd0c6ada53e27b88bd1bcae9a3115665f3b272549054e4d28cc6e1e2a488937b98a143d144b20a234de9f1fa445aa8289721e4f102318689f5ecec9baae56c8793e1b1b0970dc4f92e7990c8e3a710ae0a8fd408694a94397852b4c91c6c8da7e34e1a53d8f452472f8e93b0e25b1944393a11543230fd588b1509528110216463c3c90d1d1a345471a63f4ba94ce48c4dee647c5ec86471d252978bd17b09b58fd2554191c3c868de4854a2c52acf08248cce46c7ec8e1e2c53111a670fd91a370f5292ac725a157307 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_66 : CheckedBoard 0x8001000000800200000000000000000 0x2000000000000000000000227ffe022022222020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x172b11925899c3149dae6562fc7c8bf9f93f5bc7f5719e264ac89dbc55d7e1cc7f4fe268180b547ca32226022b456d3e0e2032323a4455a474d22b49f92cfe5ac6ac8e03170b1868691462245c6ac8e033b23e262350121abb90f36bf4898a2ad0c61f4c218e1a2b5522b487d3c56aa4a24fc4088b010c6aa95a42c3440aa5122fcaf953139190948443c810a61a8536b548694bb5895a5ea790a710fa63258d1918d519c8144c157205356973130815cc0480be456b44328fa235aa2355aa94891915b0920e1ab0734ae4408829654f8395b2f07d28889246909f4164d26d5c8590a2d51aa81252194698688e1741b9b63a9110d34ae53a1729d11c4499d0a4355abf23a44c6ad4e0e2b4da4ec48ae42392b80b54c6355093446aae4d28f399292271112ba9a9e4147939a7223447c449f8ad888e71789ae44ed2f5692f11e39c842594f29f090da1bcee5f2b11e39a460a20a5b7cb454ab716e16ef927691b54a95f8fd17ed562863c648cb1491844c8d459dc045f9aa1e46d56891bf485509cc405aa43523628bf06d6ab14e6324368b73f8b71ab3725cec4797c5f86d3558a73a5a46121cc4790ab50735b91e0e6b716e8f9dc144793b3088f22223e0a738c9257c9aac5528a123a214a19288d88ceca91f223b3b0c5ada762a452b165f114789d9c46d424fd0da23c47cec9ac34b528c455ac96ba7c8e96a2048b8f99190d48b24b12e5fa43c6d0a70d13b9e9090a2a7c760f2f0da29627170771929a972326125f9888d7c93f2af6f2721790f1934f5aca62de531fcee2650d315551d83b145ca9629e7c94c36ae429ad6764f53f016a886c1486a7c4c4b593fa2c5c8ea7dab0135c8691710787cbc3b8a7ced1122f01989338397ca56aae48790d8e95752c98aa74327f138b90d20f1d9791d1aa8e93b445aef94fb150a1fc8696a4154a3f6270f0fe44d17529090c2484fa32a9486a866d252434653692f5290720ea582907889661e2a5230e66d48ae4919059dc056e87 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_67 : CheckedBoard 0x8001000000080200000000000000000 0x2000000000000000000000227ffe022022a22020000000000000000 :=
  ⟨checkedBlock 10 10 18 0x2257a3556a5145ec66864745ab24bd8f93b1b44ecf2649ece6ff16e4449091f88a172505ec45f3379d8bd2b71f42c529f24962247c9ba969649501428b730cec828bd17b7588875294c2738490515a52c7c2894b828353492241488cdd4a4a5f2bd0f67ca0a4dd4ab57fb445a836b2464af4e609e34af4445524442a6765f64c7c2f95a4257b195286f1aa154f649430b254aa948b1409a8f5e88f6292b3145ea0a17d8a7d284ad9358c8d51faf99592b20b1f2570d9dc94868f6515aa33c95c05fb17398d51aa464c2711aa4ac8cc8ede1f2fd16256c647eb47165f2222dda233c5b92e1a346b73b26e8c88cc3e8633d432032320248e231fa5911356b61c4ad0d17c92382bf4d5958bd15a356024463e530b75e95a33cd1588d5142f917a6a8bd8b450d5808bd17a8f68d6e762c47d1ab212774d18a569ab5b2762b686346564ac8bd0e325f0c5688ad8c9c6ee730e2354719d901444be41491a1ad544462a226a901125919ee8a31471b8ceca48c5389113544b77398712933b1fa5f17a2c5aa2f58a73a5a46120fa9dc142f48891b5582d6c54e222266b3714322f6d4ddfa45c56a5e224d4489232af4b8f89147bf48f913115e94b0ec8edfca19fa82d244d63a0fa4e96a1f5a32382d6d6f1923e4cc909f69a275f223444d34a6c7c7622248531a4cec428bd252857e94d6a8bd162ad35693432f8d50be569ab43212c5897266b49457cd0ed68599c6a85ea5c7e9aa5f3e9690a3315694c7c8d28f9bc34508895e875233055493713a5e8bd569ab5b2222f5f248dab4b0f6918b78fa6e4e447c1491b56b62b4db3b3989987110a891351d8e22251f4d5eadcd3017fafc1f4858891d12e476621e47d90c3438a3a4ba9a4349716ca4368531d90d388855a944398c738a655a1c45a90b2bc44628ad4ca5d524742f8e31115b293fc8087d8282fc762241438c451e1c48ec05fe8521a8f9114cc5691f2971942cd47e91f6b62244519a1d15fe4852b21295d7616203190ff5051f7ec147f87d26b819992f26a26f194287d54cced623d5d9dc467e1ff1f2428490d85ab4aa8858292f869773250147c46b68909e446b6a5943414ad95b57c42c14c9c9c3444a767624a23e873f11e43463d0e7f1110d9fa971d9784290d9d8c710a5bbf911222444e725add36167b202405fe3791905614a7a80a324445386924808de9d4288d0e67b0e66d0f214c1d8f30d08a733084910b469cd8a5f13521b0b24a255a344308ffb4c34848532165f398530c30d2870142885494733dc44fa975e88ca24949197fa16ad1fa3456a26b2f2a654c164cdfb372161b457948a9478fb2515ab4844b1c2e224f71f5e86d112850daad15a23e7a3b10a2151e3155246450c765709e8915b5bae96a5f64c44928894643488f88c944891944bf57b055289bbf484cac8d28a9487342e568090d2746491b110c782a658a47438c2c68a1a47485a4468a964a49533690c54064b3d26696909216732164a2161b11478bf1233d099c7428c050a21613113e92f40464a432b44af44498a2f45fc342f57f7f17e614f44297e324529926f5e92528c451e2fcc54caa5f2d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_68 : CheckedBoard 0x8001000080000200000000000000000 0x2000000000000000000000227ffe022022aa2020000000000000000 :=
  ⟨checkedBlock 10 11 18 0x1cc8e91dc0bfc1aa8fbfc8eac26a9f647131aa8693a47d3f23e9726647d927b242d57f8d51d495a2673276398399d448af6267b8ea3ca59524254311861296164743a92186cbca5c4495c2ce64a50b17a59e1711899111aabd1aa23d1139c246a93127e91c4448652d58983f11388c84e6a535c1c7f93a9f86f4b8ad21a4ce0b5b1cc7f905a08ff4bd3e023547fa12a51fe972ee205fa1b1fa4057a368bd448752569cc5c3fc854a45c5062f1f3fd2e4751154c8c4e8bd9189d0ca95a94972c8d527440a94ea6304bc369e43517959214cc7f27e6f5686d1aa4fe22a913f88a94eb0b8989131c5692e2baad5293914a42d5a48af456aa67e42c5290b3f63c44858fd15b113554b0907d4891d20a5119e889d4378da914e9250e6d511225ea6a1689889d55b0d276276867f93b13b05a09aa1a4288d2414b29d1aaad4b82a9bd9f014790d21a5123a652161f62643af4828b252cfa8d0870ec3a80c8998c9e4b4bd29f055487510b86b3c2cc3ce69d0d246a5e9723a2760a295aa62e4a848d54895a4c4828faa90a2adb490520b2b808199bc3aa0a1a54a5693c154528aa333790134aa42746f85a1e73a7890ca48e8917ec2c6389a3e0eb926242c7f43e26848a515b4b2130524648cce436963f44d1c55a414971124bd6e02ff1722e65e4149714aaa89780d4dff4f11a2362202baf55b110cef95290d252ad21b0b3fd523f49a85152ab5331315a29454ad442e2325216fd898a515b253e613073591125c2b88cc1c83c44ea54ae4838738586112b859d60a4c482e2c5350b8485ec2df34f2565ae5e51e2285cee4aa520a2b4549c61a8085694ab916a4647b56c045e9c63eff47b448097a1ec3aa5b3b90830b54309d46a9015ea1a56c29cee9e67101277213a91d2e164808d52c95a710f98794b258971ab4940a253a4642e8d53f489c352ead588bd26a414919d47b0eacf8e8ad98c6552075222f923c898991d23ca6a3b1726a1ac9a1485946b54898f9469334ec35d348b0d8091d202f938a74b287525acf3e50d5e90d1c56aa916a6889aa16029934887b44589534917a829a27123a4ee221ee161c47ca05111172249e13ca29ccc64b2b47ea0e754e8f91d4c58a647475a2c345e8389d43aa36224448d7eab52e1ec56a3aff0bd4b91d34c348690d348cef954c4cfa595710ea114689f4b253232494899198e914ea338752aa4792f1d27645cd24ae3b258091d10a2352e44c0507828750b4428a24073a691119690b1986af45e9074686920e445fa6519f058e9170d22f6a61bca24bcec8286942bfc8292e47c37c1488d4d124b8091123b0d12e40480c14ca38a348890d11b0182944b241c678cf2ab1d22c4483a2e23c39c1d9f050faa4c34ea9d11247911113456a90b1aa73216891b48390d3788a8eaa48e90d288da9d3a9070e21ce0e80873404d69746ab42c9aa5690d0a2590da2b6321cca492d9c83f3990acf1b61a1b6427d1210e707829c53ab15c88d1aa1e4bd17a7d3d8bd2e8611c46a9f438871428610e267399453ea343564a11a451c4e65d4bab49aa66122f46a8d59f8ff8c8ff4943db56722224260e80b546aae57aad24a225aa53492a274b8b9070dad5232898686a8d28911ecf2021bd29112bd899011aa80d05fef91f28388911a8791395be47cc169f0d0d2434697c9134b66247c1a8da530ca4091c8c92b899be4667c5d3a732228ea1a1f48890b86d54808b98691e1a45c9444a4343aae65b250e64790b3fd13355e8b921b0b1f48c912226767fa3abd82aa522bf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_69 : CheckedBoard 0x8001000000008200000000000000000 0x2000000000000000000000227ffe0220a2aa2020000000000000000 :=
  ⟨checkedBlock 10 10 17 0x13742423e16a519223cde4dc88c4c4762644d1ebd7f8bd2271711f424ea485aa1d57aff3ec042f55a5ad9e1f46aa146a95abd4787723a4455a58bfe3e33c3b8ada1c7c9d856af5fe8f808bd257453545890d119948a2ad0be2b496d5a7c2c0d58ed3e5e13a9090b1f57a4fdab1d404be878388f0cefd107083118e94a15c839bd0b5682b9bc36c2d1ebd1fa428593790b83ac626b90de23e62256260f617d0e1f43dc654b116491d0ea876a84c8fa870ce2f8c9222838c989c2d1ea55e8bd1927b11e23cf62f464a0e7b1115e8bd8cc2ce7090ca3088f11f0b35418889b2489cb4c22cc46428ba955a45c20824886028523c8590b404be3b91ed55cb142b456d25213e48f8c258895405ab173d99e4044a984a19d4fd18c11c89c849d8959ac355a4442c9c4f6b117a45c711fb0d58b3ca683394e76277172475b22ea180b55fe4344a81ec2f99e729513a597fac4d2354868952c55a6aa348121a2f4ce42cb26311e2049da86ff33881958bd2860219c4a85e8f8cb3d7244cd512a1c61244c86aa57a7b2123fe227e888aa4a186b3cfabf276234962e52f0fa7b172378b94ec9dcd44a8b92bcdcadc863e434a1a7f3789bfd5a0ad3b9cc8715a19c9521a4ac4dfe82ae412a751fa7b7fafd621fe3fc6b3a8ff1ac358ca9956af456a4a82ae54ad110e4848fc14fd5c84d2249912b5165e19c4797cdaa513a44e22145135695b52cb92433b03317d5a2e4571f15b199791d2b656e5f2115bbdc7ca690590b173b338fd1370be8d5693a29a22ab4cf430f217c85309354c93a53258990ce13f8cc4d1e4aa94c6ff030a05724a8979fa358ff232d14eae50a4ca1c309111119ec950b478d11e52a11e8f929a1c9414e1a2225347c2d5a7b5e84eb14950c65e9134dc62c0532a910a04f889d4990339c438a561a4449792f4ac351d909bdfe4bd1107115ba98ecea25e9a8ec98a569e1d6130d21a888289d616bd3dab592d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_70 : CheckedBoard 0x8001000800000200000000000000000 0x2000000000000000000000227ffe0220a2aaa020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x672268d1fe409f48590d9995b7f8672e9131f223642224908ad1d80a1aff398850ff3e4c2913e9ec3da621ee4617c808758690d22f455092a7b7f8ff20e4a98a7b0de43486d2ca59399f92d52c6d4ce2f1320247ab6144daff3d9351ff010fe40613174c9852221245c8bc462645c48d361a7b3eab44c81ed421653b1313a50d2c853ead44062e405fe45d0740837a555ab92121aa568dab91588118a6a8738eab42595a4046d1f8a9338ad0e62148eab68a4fc80c5e275715b078f8ad62cd6b9226468c53992a4cc26463546a8ec6a8cf4309946501569016ac8c4c952f90d21a51e2b4d51d95335869356b61222451356bf4898ad35b56462a5f26f7f87f91f259131b4eab91ae42c3ac8c3e9123e5fe8f888a3a2235e5a434b917e3b0b83aa4858d23e4ff54a64c625448830c8626246024fc9988838932d718a8690d6b913848d74c984858582fa1223a472693f29b0930a44309f62ead11e1cc399d4568f98691f1348aa4f6bd1332531383856a630712a7c99ca9488ad20a1648524aad8391320f0942c33c152ab912a3f485ab62617a2590539a545e92b185aa5f83a46462568990d7c93115a0db234aae457578b8472b48d2844092312d2a3546a99c7ea2e2f486c2d176aa54a9899f4858d5a587d25b172668b9399fc36264c82521b4d29a89a54e64341d61b1d54a44f623244c689b499ae84cb466a15f9a8998fb444a882a54e3193d955272b9226d122e94a731937bf45cb548987d68a1225486a6aad21ad52f89911a5f0a2239ccda43c4a48586ab44350a3453212b6d94bf412cfd44626d53d91356c5cab48995b7e91312c56cecbe3f0e256d5a2b4551fa54a55227b0e656d393546d4a8ad3899cdf3123a12a254fad1285fa272378731d4f6fd86be5fe164bd20afd21485a0e226677e85f82a546a8d58ba843a84b4ee1620490b543d8b983895445aa254a92166e1d4a163c2c3a87b1d4e717899f44c8611cc4a8d5899ec50c2ccf0931ac4154929cc8d5490d20a5ae1ad525683a145e9052f60e1cd1e222a79d50a9d0de4cc8ea2e60e1a858890d296734c60ea920e41d022145acb46786a857245c4ea3b0d23a4756b0121e267713390f21ea14a88d244b580b54489170a4a197a9d588998ea26b438793ab186bf5fe4045ca8612cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_71 : CheckedBoard 0x8001000000000200000000000000000 0x2000000000000000000000227ffe0228a2aaa020000000000000000 :=
  ⟨checkedBlock 9 11 16 0x1252425107b8cc443d92a42c7d92984309335c488bf47fcf512851321ec478c6222b70711f134091d19c97899438893db5c6b3082689189a3d1f39b1452a2623d071c42960f233d883a1e17cfea520e1fdae99028919444e68f2b67f6b9ee1613f1f9bd1f8b91721a889133f4ae88f1ce1b312a28492f8690d3dd6e16d76490d27ebb8e7071079188f4c90b1324064617e2e618988f1312472b41eae41c8f39a461245c30c1c89a4662c454a6f2463f90f50ce63b91e7b6a8bd1221f4ea1cc3992d33131139f8752761a4c4a12663a4449792fad8992ba257a4744a70b0b2849da861be664cca3a4357266a195e271152b5cd17fab48590512e220be85b5c888de8b99dfa214899d51e45c35c88c1d4b0b568d723c8b81120e43904898891718ce2854e8fd11248ab48c86b1bc8f861a185f222890d619cdf4f42d75fa4a43790b3f50b11569a24b48515a45cce2b48e99daefd89a95fe1d46f4ac2086f4782f92c8ed3d0a0944684b3ca56850e63394b5ee3a42e568f528a550c1d0167ae47f8919f44e53a29e6743bfc95c2dfa2962233d1f15a3f47e8fd42bfc4ec44db132b215c414fa7b9186f0ad4e8992626d17dfaff0734c90f4ebe626d13b90929448d9e23b4f19e2170d8e91f3f53f5286f19f0f4a92c75428679053a83b9d4569d38ae43789985887aded523a57cdf0b2fab60eb1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_72 : CheckedBoard 0x28001200000880000000000000000000 0x2000000000000000000000007ffe000022222220000000000000000 :=
  ⟨checkedBlock 9 8 16 0x30c39a7a50c93867369dcbf61c34648ba4292a54c1ce872b11ead17e618b521e92a54ad36cd66212a58ab54b090e6629121744297c9293d0912dd7c488965acc656cdf6f93a2586434318c14367643460a1b3b39cac39ab61231489192528c11791309182c37ecbc1b444c7c39a7b357e88f2d62d51e63cec232b54798c609cdae1653515ac5848ad2964488d56cec5dc3fab4899db1c398ad15a73ae8730db3115a899ac25aa4653526218cda4043f8c6896392f25e6d26ea1ceca1c066ad5232339312151222582214608ce2a50e8907e7736c344e8ee296d552b15871125e23c8921a3154a1828f122711fe560de8f44cec276c152d4d924fd0921daa5dc4294518219889438ad3a225ab2f18249daa6399ca18d52a63f8bc86a424864e84a24a993b19979218f92d861aac324e4fd0d354609aa41152434d56089d4c89db54ce8918319618d558cbc608c1938d718212ac19589d44ced928f3192b1628523c61893afd2bc98d70bf4ae123154b3b276c3a185f1233b2a70321a3149ec267692cac86ada56e7a84c665e4ac4ea02404824be32c947b04e7051aa3260a2d8631f90d21ac90d53998cc53385647e9df26730410f8d510a5f2b21785f8cb04e62b0b61dc5b368fc629398285b182730d59887f60dc4a9ce45e3549ddc4549825f21c03449318ccbcb792f9e888911a9905a694531b55124c486c444499263223293f5826761856912296c52b4899db546493113a2b2a78b4494562b0c5855a6283e87d95b15aa2849fe1462c6586fd18e105193158230c8942c154b17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_73 : CheckedBoard 0x8001200000880000000000000000000 0x2000000000000000000000027ffe000022222220000000000000000 :=
  ⟨checkedBlock 10 9 19 0x7f1136f35c5f96b3725e5b8a51f243c05aa34488b5d8f7317e314688d192a034320a4d52b1f60943918c547c6a8d52c84ec7e1a19d8abf8e89548460a0a978915b94c938f91f32d122c986955414b71a3238f86a946034320231468c35f337848c5344609a21e94d0e18ad1529cc49d5fa18f926a8f24e87d0ca190f3fcf4a656923294399825314aad14a44436a1a91295aa8f8f92f15a1e53a3985abe4c31145c478ad88a0b554e492a6a1ccc518b7761a4e30c93982f918b11ad92f24ac518b119bc348b91186a0a0fc88a0a214a24445673a18a51327920a9115b2914a4bcc182a3c82c356e17c82a95631f688c54242f89d2c8b548da256adc5b8f926b231fa1cc7edacd591868c8e4f6f11241487b56475f182354c22dc6094ce71f6190f10a2b4e72384d0c30c88c8e4e4461e1f24461a11a7f6ab0cafc268630487122f947cde024444758256c348088918af91823063a9d8694c56e1a434608ec4288568b1e0b2f206918ad14b1f14cff430d1222852f98e4748186f52ac268c9497c35824bc30a0a2b5339ac345aa670164a3dae27e1ce3a2247386b5486885338d54c8c588b0c61911223311aa618c58890d2ea4417d0a2b39d0c4e8d586a124e41b5ab0d988f2304608ec2cc7c2f9834334439a130142add7e5b089608608a94258a91295aa2dd1d1aa68a953a2d4c513a2758224f05688c162a44478fd20b3b0fa2b1aa6162a944a8c1182f947b5c7645cd122f493145b8d5509230b2f935602276c162c746a8de2fcee314a24848296986a02d5142c9608c52766394142a4ed59893b5244ac14479fac512a6887f0fe6362c35f30920aa18c518b0520b2312a1f5354798e5e2b52319305a9b5c429f22b4d5212f962a945b9fa289053546099d7e4142c8c6c1629554048094d20c14c916e435aa82be46a8b77ccc64e1f4b727624662155632ab592770d6294180b545692a48c4c9458ac9085628aab04d1276c586be61231497c8c60c14b589520a8510a8690d82b1460b265ef96b90509143daa415f2c55292ce63544ebe442b049d8b781afc6a982c518a448674050a17e6d2540f51d868c147a14be316070918a45c436761fafc82b25aa0f980b5480a756f271aa4d51e355535b9053557e35417a3d8a3544e9a25fbe64e2544aa622de46d52464ec9dc14a1a03236a9f2c52764150a14460a87775bafc5b860a546091ec57cb4612732124bc46adc7331e0a2b439b54f962a9423e3a3047cc74609394b5928f8682894a6290d3f5928f8293b14a12cb493937ced930504ada41590d8e86384dbc86ce582f9978732872f40c8ec24ad91b5cb72b0da1443d3f8d543882b4501b990114a3461a14e5f1f203373990925f0d3245b89d1a2b7b7ddc8bc9c42448c35aa41517938ec608a55b8ad0ad41523c7b5c8bc059240491a1a4350a4090506397c34919238fc04bf48b04a56a9171fa3f58a80d44b718a8091793848932c524631c061252b546b9236a96f05259ce574b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_74 : CheckedBoard 0x2000008001200000800000000000000000000 0x2000000000000000000000007ffe0000222a2220000000000000000 :=
  ⟨checkedBlock 9 8 19 0xc6b791da9862b444c8c568c1d3a4751f23b2717231c4daa3547f1aa34464a76227e8fc6a91fa98f98386a94a2fdf2911aac9bf88d33868cbdaf052c66b8bf58c53c789113aa93446b9a31f1fc7e20e35d3a4f97a64839072fc1f9dd22648a920ad144cce415af5f6192f1dd0310728873389aec913268a06a543907173053e47cacea9b456e26440cfe2a4be870fe20ad720673979011027f1fa40427bf53a235726d1010defd68b04a609d0d1acb05ae306030509109e9d68bf47ec320a2e489c5c5c90ad156992b70c52261fcbf36c048fb2444d8644d8a952a62ed5a59ac5890e355371fa5bd1719d4a31487648736ac4cc63e46f09e254ff1322644ede344b19f94caf9131fa82ae4de67117878d721f171aec73f8d145d0f431324fc87a03055c90550e5281adcb73b113345fa3e53b1ae87d4c6b8ec34460b5d2a731726b96e0a3f4c11022744ea04fa28b554244f61ed720ad1608c15abe54a294c721301213772829f97f1318a3148ec048396ea67320227a639311f26597a3e4b2825b6286b5fe544897223463ab44abf439be60f2912a2e6034d20e20494e24e647509bbc15aa3144260289b547e8a62dac4649531feae12c609730144cce19c629923b1ab2d44cb92998e2e404c94ec6f2dea68b9828fd808f9689012122963af9202c9b18d53f45caa4d19d9cc688d116a3994a81202d5849012029d3557255c7ccfe266b1f21cc214de21676244e7056896d6f2b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_75 : CheckedBoard 0x8001200000800080000000000000000 0x2000000000000000002000007ffe0000222a2220000000000000000 :=
  ⟨checkedBlock 10 9 18 0x8390daa631821b5aa49e0e8cd4c43c64cfc4f430f9218632f843689074bc8390d6bd4c8892582c0c42a66b19dc7e4bd7f29b0c4350f5495318da2b71828388f54c8c90da9b5d9213f8192540e5e3f1ae256328892f25f530fe631de1a29f2f81b0435c979af031597d864744cb2462992a58b8d517c86a04c95bd2c41daa324de0dac99f8a64250516a62a3217e0a2446d6aa04d1a587cb2464cfc279ce862441cc5aa063ac921b058191d4649124e2749123b8b9f90999c1ca9992399332031d30713408c6f920a4754a4147c8915290786ad73f0a548cbcc64748916af929c0c5aa1a848a548b456e44c5f0df5310abf94c9f821ab113ac521a6f89cfd9267ea663226c18b53e4b70868c56a9f3139fb248090181d4cc64f1227c8a514ab59f86d193431f2c51a2331026adacbe1f21a40e3a3550d379ce2ecb11e2e44e2a6d1a19074bc83d4c8ea2283c0c429dd862e56e23a9d19286a0644c2589d60b2435522b13b8a568852be44464e1de724666681b241de1a16af96ac049f3f098b1464ad5aaa7a061aa62c4c966f2a622f2735d2a689531af5d2aa4349fc9d92415ae953468621ab124441c9586b26072f1224bd6a4348eccc4e886a7592475230336852a45a2b76596c5296e3f901278b716e205725321a435722e4b73f90f97d0c304b73fc4e2e4bcb78c92be9f8aeae5c4d15bc4c6aa263546ae3ca737319012028bc3c899aa295ae8f14a435932f21a24b3f23dae50cc380c0c53c64c4e2e27e8498ad52a69aad6c38090d20242a748f11e23ca1a16f681be5ae951f23e5824156e2dc9689886a34818c187c148b94af9488c11645aade023148293a3e497c450ac31f252ac5aed11626a86b92c6b9bc563146286bcbd4af918235c808c16bd25f2c947848b456e632d8f918289b243e49e3562e81122d1292978d524482a7ac18690d13d24ec186b24d74a90d21a4f222435628ed7486ce435ede3548e8919c99464a267f1320289c5df2405a2631a23261a4343e4adcf4cb2fa9886cbe2e7365cec54862aa65e41c6491a20e9142c3503618891ae23cb614a7362cbc528d7206a541e5eb121a4e9121bc86932c983b0e0a10f9888f06c83964c925e4b9fc444160e3f8911929b98e7e324a9879070bc4ac246191e176729120e5c92920e41e87094c5870f9788f25e4bd020ad864bcc95aa240ad8698cf6770d6a8cb2946a996c5202b9192989fc618a59c852a55961b42b1977f226619ac4b19661e2c8298753648c512a31b56033f1aa528950fec3648a514a13d86c939cbc4f62235464a94e62243890a2044a994da35512c31724f622a515c3e2efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_76 : CheckedBoard 0x8001200080800000000000000000000 0x2000000000000000002000007ffe0000222a22a0000000000000000 :=
  ⟨checkedBlock 10 9 17 0xfc8eaee41c61c34f9a993c4c8b94798c5690f988d1618d115386a1f4d21f055cd0cb591d9f8c71315245e12434468bea95c88d11abf25834ae42e67e2e447a94664b6a6d13555a64d2c408f963cc6274398f931d1439c0e2e4753220440444a3d6a6322e6a899569ce1240c6a8cf1322681dacb59a27f11f8b90d41c6889d17a98f92b48b8be44c9e86354d11aa3f68a2fe86f98986d0daad819cc4091d0ca83c3439a0436a0e7c80647c4daa63488911230344c1f49181a268f08fa991f113174092509144915217c905689cc5089908d898638791333a85f223482a15a26b52b2c899525c9131a44350929f137c90d60a047cb44e6152b92265c8d15293c5c9fc53da244ca920ad15d47ca6726732586a9f28c8fd68d8d13319272022e5527d14a45c87927369a291295f235480be552731f28792d414ad528c113a4854b055c9ac4c93521afd27e23b3f54b548b87118ca7c5daa8ebe52223c514fa2f8d13e51e3561e7352b2ed61a23463ea797c689323469e4b0964760a2947cc74a91524b659cc528d51f2a516b09658d11126892d7232c425aa2446ac264a295a2f9b198c358f91179294582a95961ac688a513b0d35c15736b9789141d2f1098790d42486c9f2717127838510f55b2432f5caa46a85fc9c8ba12d5488d152be43988f939f23048bbe612c9a9cac5c96a52992435aa404b93f4a517e4493154a02d5324e64042254a7324e89c34528529ce0ad108d4a49ea2245c8ec34e6d548aa59613a4498c8992b1232f868d5449cc80932468a532c529ce0ad125cec8290d1224751e5361b114159630c88ae6762b44ec9992a949d93b5292d25afd46ae49d852ced724ece62942ccbcbba4e2145c99c5952a3497a665649e0223446c9c5291b0914a2951b3b48c1482a524161a4345293f4361f0548a0235b0da243cbf0d54cd03849291ab33122889038492f4a63b2552b2c689aa12c4c98cbf3e839a4e9d1aacb0e623e4e6598c215fad148831a8494a9f2525223c92c9e0ad152cadf25b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_77 : CheckedBoard 0x8001202000800000000000000000000 0x2000000000000000002000007ffe0000a22a22a0000000000000000 :=
  ⟨checkedBlock 10 10 19 0x1b497d0d071c4851224fc48c1d322442065e2764a9924a9bd36063248ca157186b144fe5e4fc4cddd8efd0c18693a35c97b04a29ae3053b21089979623260f0d4a9070b589164cfe0f0d0c137c0cee24486b144e93f5ac672a2c983c9d523254527a30507a9c7d8f051925acc61bc39ad7072fe523049ca03258283f31448c1c488c53f97e8d12724f6324e48b260e6f3b89393721f533190f5371f2f409074dd1f2221790943c8f9cc8690d429be0e4448693f47d935f1926f3bca46091f3260f056388949c64891428c90c94a9bcee254472920e43f3a2633f979312629acbc89b14b94a6e3111923263e544318e25ad933f93c1552d50735f864cfc732f9050fea511f6a9fb631aa446630111a82880cc43bc4daac91f83988d40446c36630f1aaacafc178fd13295204fe32464a544c9dc4b1cd821712a2554a25d7e3543f6727f64a023fa18fd07c6093124d4c52a630f3390524e81244ac9424c49e8d586a04cf530b6414a28d598d4c2d931b997c4a9fce64c46a9059f895529951935b248688919254c36630f97c5c648cea193f27e496065bb591fbb892a4f6b18e37863c8437c9d93072be6720e1991fc792724e4fcd521ac93b98f073791f3f96c20ebf93a3e73828991aa96a633f41464927608632b3256a88188c348689935ca982c865e4147c8a26f1aa3b90d1833510aa5828bf7c8bf13a5f98ef9446723f25e4bca64451f22250cbc7e44483be57e3e4631aa27468903a698d4a2851a3f0f982afeab7f2067c8c70c71197d8c2960a49d2fb18839133fa64a520e4694b0520e4c907b7c44529052798f2f9c99c354b9869115f94f0c707132678993f19ca78c5233a7bfdae071d0e64092f1222a60f3344daa4449d7e89d10527cbd134c90d5ac869fd1f24241e3f0520a4461a2348133cbdf6c909e5291f24a445f623ac7af89920b0da7dac86a222a5f72f1f8a5152fb17caf9fcced735d6c8f85f2be7f14a2b14a49e0b6b1f897232354fe0b9788c86fa8cbc5f91982882dacee47c92c1489dad8e2543b86f4bb5552254609dc8ca861c56392a443f92f018b8fc6b8d512a4fc6ad4e5f0d31cde2b2587f22e35552435178ccbc6a89998a865fc8192f6a9bd924bdae2b3991d2225f08537a946285f1322644cc45f77f648852a45288560933056bcbc4088230603431aa3f51a10b112f8c7214979a29d266435aa9510a4e9a44e89d81a65822069912ad51423552a91206b907f2328582a06d718e48b454a35c8e9bc42a324363a88c0c7dcdc68919475ae465f72f1322652f132a548d0e7e3f12a45d8e255324748bbf632445a254c52b1c8fc0c869ae8c9a32f13227d0d82171a25f90d8e89925f1d6b8d52366235c939bc7f1194467e93ddd825335d2c9f88918a5490d82b5e5e1aa55d2f9e8fc879033386cfe1122547915c1419c9d63bf4de43497d4c6aa5c7e8a5266222460ac72de62c0c3388292b2f25e678bdcc3f9176a8ce32452c3d3219c428ac48c14de415291923252a4ba6437a0281208d525c97c0c33b1c5f3d12f23f012224c65e86c3c5625e294bed533a2444943287176aafce618c31a6e40e9e2667e3f27e532ce43ea621460bf50d8b90f1948bac41fa64309124ca352a3248fb5d8f431124350543da2435f72f21e23e87a922717f772ee2f8ac878be2feee53a18c70fd8ba06fb979cc688fd21b4f6b8bf7d8d747511898c11830f10d60c0c6092a56da33f298c730463bf4ce2444298efd21acc9030c44aa244ab4467608c77ec14435af1d979bcb73b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_78 : CheckedBoard 0x8001200000800000000000000000000 0x2000000000000000002000007ffe0020a22a22a0000000000000000 :=
  ⟨checkedBlock 10 8 18 0x29e9db2c9d82db0435b15a32b23a4ad5f62c4c958c72d6261c42fdf22a52e6b15a5b4885317d7225c89aa47e951404bf2594d21433c9d137d996730bf489ad023f49f901b58d71318a5ac7c9ad96404cb2da4432e264d529849525acfb609cd3213a24483132e44e9222455ac718a952261f73188895609727328232e124942b67f1363895c4df25b52b544a8816586b16a2d4f27eb2c7cb144b945198cb57c97b58d521acb2d8d52a4e7133e86d0da256bf0532c658d51aa2d9b6623548e8d59894d2ec531d223152918af918a7c8fb82a5498846bf55ac752b24868959789531d6b898d53ec355f67f1a28d528cb127978a5659133bb552221452bec9912e4ec9d90d82c9cb97dcbc5290964885828a52b44282522244ad4cb2c25da22b4569447c83e14b05a9a55966739886cec4a895262d521af965a44b929ac4608d12d846a959630436932917d8cb444ab8673fb045a97d63cfc204c78f89dcc5964e488aa465a6ab113969c5b1dd973f0fec18985f1021bc97d261a80b064e911323050288895932c50fab14892b256c1162bf39c249592b2c6fb2564ac88bec5f6f5489125e5f9012fdf61c43ee5f6b95a5c8e8fb5054d48b04298fb0da39c7c8f8337d9bc7f33a2502256fb58ae447c95a5c3f93d9f92ba0c4c95c758a3ed635c8898913fb14898b7c4e7a3ed72818892b12b989731f84a95aa32c6a9326d1aa35532c11aa8f8cb4ecabd7c194da44cfcc1b7c4c6091f338679391912b310de4eb05965bc818711fcbf3121219c764ad029762a447da263f909879cc465fa2c60a46482a55962758aa56485f93f17f6925c4ccf91d405679d901102648c90dec73e8c71626f48cfe26cb1821230d21b3b14a2c61a73659394244eab2b1d058a1973121a4367632ce7098790912e58cbcfe1636b5fcadf263 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_79 : CheckedBoard 0x8001200000080802000000000000000 0x2000000000000000000000007ffe000022a22220000000000000000 :=
  ⟨checkedBlock 10 9 20 0x21b534cc7fc2c939339d8ff4cd0b8ce2c42dfe4346a8fa2b4e709091a4bfd6e6394c88a12415fe398354bd99c9c7c8a916e5b488d139bfc24f6d6ac260252c5e9f45e8e62f4771524d56f3b1524ee4f338087368a464b5b0c92d4d57f909222ff2122a49396dfe771277fab4929332d72d2d25696b277f8d5192b525ebd84c349aa82404ad10e56ad592222511fb095ec658a2dd2525e86be45e8e71121a2d56eff20a4bc9992f98a77112770592a95a262d3b2229fa124ed334261b2720a354849aa9586bfd7f4312a2043c9550c27fd2e1aad25f190a24ec93d36227d119a59439da1d6a414928ee1cc92cee2246492ced830b2170310b3b92f2172168a1225b092430518b938bf9a92d425351a2c1858792c33d81c449d8688d197c15826f928b54944e8de9c8912250388c9e035b12588839b141e886a44e63cc46162330b97837cbc88ade4450d97cec8c8ad2324d0f38588c2d823b2b6213196496127f2d18e3453f97a4f2525e93c6623435e95b16ac93f460891445a24455b252164be8719528ff3f494a121d41518e62a64938911a30b40eea2746962853369746893b1dc9dafe4e164b4ebe066f9289d24b3f06f4e89d0dec19dc9e02bd095286616089d68a62a57cb5c4648cc9c4acd4186230d5a8953f55a2b542152892762969da764a1c4869498c9348ca4e89978b7c9606d7344848a9097c86134d929257e92518268c24fd5290d26486ab456bf5930b1821cda22d480a5256a8e24448aea599fc0c92891979ccae89e49575818d11b65e75122896b8ad1a25f1220f325569344392548a2613115e8bf29a5a8610e71156c244455aa56a93316a17492b54889d4e6ad16aa167bec688d1888bf9391142488aa4bf21282b47164a480a874d2923054ad1287037f8a6af481bfc8297a524a57fb465e40c22289091849dd8a2f5775fc9c60933a6932514ad4844c9411cd52d520a8c9096095aa5628b520290b557e414ad11116a7d82a95a2ff1529090520a90bfd9246488c257a1830520a5687d20b1152adcb1af5a32fad8bf262b523a2f462b46223460a730da1b5921bd0914c88cf57a0de1340e63af4378b6b75f8bd68a445f95b3f55a4145fc04aa95b9996b0d16b356a90118b0d64bfcc5a224945e8a982d6e66494a88d105925aac44888e62f4a9648889a3357fda468e0d8aa59d82b64a1ccd152af48489168c144461252439a443e91152ab4a19db55f71f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_80 : CheckedBoard 0x8001200000080800000200000000000 0x2000000000000000000000007ffe000022a22222000000000000000 :=
  ⟨checkedBlock 10 11 18 0x5bc9c8190133cb5be50593afca9a3ac51f23163a2b43098a344bd82992c118a68be6127320a494c98c92f2c6a9c15a2a52120c518b695ec25f22d45a925a498e0a2d4398c92fc149c96b54486a7539b494352be65ed724a3266a4ad3f8092b529274f56a49492c746a93f928c199cd44c931ad949428f91322caf4b7938d584c044e91d50c7c9299e1748fadc629be3a40442adca1849cca185a9124146a9ce4224434ade3f01adbfd7e35430a22325822fd9e4254a73568a548492c345a8796094a405fb112024d45ac345aa67018890d21b2f2031182b2480a421746924e5f8953c927429bca10da37a964a4345ecfe66f916a818b51115ec16022225ead61aff6b86f2224ae7efd2b24bdae4dd297f8fd88b046288520a7121a4967a7924a5f9ae1830935ed66f24eff0f27ec457a50d0124f095abe43489121a39a5e1ceba9cbfd82b71ae1cd2a88897cac6bc450f7c92f47c1860a39c956e25430b1439cc5fea568cec7c8bd8c849dfebd16a25444a9b094ed7b250ae434a57fc65a214b094347c96e2145eadc568c1629ce121ccb725ef924a496130552b4656494c920b1913ad1182629194485110b11272ff0e6215197f88588b0448a568924aa5688851a36f0d14ecb468adec118a4dda28929af4888da214e24659298892c454ab525e608b59d88894ad111a1a513095eab5ae2dc388857e9250ff2185d44b44939130d5e94291125628d1256fd256123096bd479292588be57ad75fc2c4648cad32b21b0b203115a94235cfd568a521293a24528852de1c4db2f14b036092b425fad70d73f67ebf0e621d123f48c90d3f592c16b8fd0bec2cd4689cd4a56c9910952c964f0b1a2215122444d10a2155a24aad1230126b0484a0642d2f42a25ae144851ae89112d152c457a2944c8889b54aad1822152224437a264ebf6a9250269ce7711284818e62142e92518ed5309cd5a4341b54b2550c259efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_81 : CheckedBoard 0x8001200000080800000000000000000 0x2000000000000000000000007ffe000022a22222000200000000000 :=
  ⟨checkedBlock 10 11 18 0x890b5305ff1917a2f5096089daaab52224395593af64a3043e922bd86b445e86f608215f24654a0b11110d7a10af9868f998d6da21b45e97c1f298fd1525ac34548a93797c9b9372d61a0b25a8685e8bd2eb1149e6a852a5a24948517a893bd6c7c9191f2a90a244a157a21460b256a531587d07c7c9bc7717a21442be442452a457b251f33168e8c7c868af43090456531db5c9290d1825abe5fe4345e92721a51c98dbeba49642c554be5aebf14a424b1a957a58c1e8850faf45288564ad5ae324231822f65ed7628d71bd7e3448c8da2a4c13f454cd5f2378fd64b5c509056893b6293b182d724e4aaf4cf928c17ea9456216216c182a9482882a033b848f92174d0de42d5552c964ebd07d3e456b70d152891848851829107b14bf16a214de3f54a17a4312a8518a3161a314c2a97c8852942186f5296ac164b5c772b0d560843a956a4d438b04215115ac14fd0a5368ae1c444b042ba1442a465e215fa4045a9c44491980a144fd47bfc0c9a94a29512a9888751927110a21632a510a8c91a8985af5ae4249908588d348886f48b042f885a5982a56886d1ab270853f512d75fbec92848af61286884a1a0aaff0a2938ff8c9d582bd1fe25a4eeeabd92a95a249c629423b8770ee5d4457b250f91a32715a68dbc8489926eff6893724a53569457ac118a494ee26484ab593316b8c112a495f21d56ed124a2644121249e4a424d242592f95e864b055ad720a34462b052aa517a868c12dc495f21d56f090c14a8513e58aa5689254342352a60af484982ad6b86c828f91f305217496898a3163a314428fd2fc86d12324ecad3788d3456e64b047c8bd2de168097e122a6ac905648d132616bd21643484b24848fd9798c939fa425930b5e8635fbe4379f22c658e830b6486308d5e9930bb797dae4147ca54828bd425f214493d6c84c2c84b26323563ec5528ee561055eb048899e1bcc909a1d43b2e992cf17a3789564b055a50c243a90b24b1104d19b0460874365089d10b9888d35437c2e12ad2842c93b648611284d4a9426d15a944a8352548594c4a9bca9828b26169d0ad2bafd889d57a98b5df673 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_82 : CheckedBoard 0x8001200000080000800000000000000 0x2000000000000000000000007ffe000022a22a20000000000000000 :=
  ⟨checkedBlock 10 10 20 0xc11ab1f1832722e4dc60c5ce657c52492d7ee7272233725b0c849099b9096092724e4fd42c3298bf24a08512935496c6ad9bc259e18ad52424859e57c90b3ec62b61e7328a1246702c4298a12e9925b466ec32522590d64b5e2235460af62f6b28e33e3555260c6a9b57e1f8ba6e33d171d9470975e8d52a6975f95f62c5c4b98b37258c121a678d52521c46ad157ebd1aa54a862ec328e21b6bb7c9cd739d0c3558a314697f8a91fe45c6abfc6291794cd61a91c58d545c354b1488b14294d21bfc5f298f921a5f0968cc9c7e829c5c10e2f4d86bfe861342b0dc4297d2724a648d593884a2e3713a5f49d7a35488c9d7e68a44628955f8c5648bf588a92b42557eb1348d522ebf2c522ff8f87eaf48eab2475022d5fe56c8d271fe32482c9c5a93b2323eff608c97ee2c1f325938b520a497161ba764615a808ad5352ec13f5fe5318a2d5251a3014e8b131416ab4fd7fd0dae3fc99a12434ad15ad57f8aac24a18ad6abfea6c520a7fb4493a121f51d18af97f8ff1fe2f602916aafc81aae404ba405922f4d17c932568c540c4060a62b048fa22ad7f91132501408444924460a2c5ff0386b5eb643480b54869019189124e55203230fbfc5f21a49d5324f636a8d51026ac24fa3f44a5f2228952a4d5a6c35ff4324e405fe6ad6c86a22475fe7c94913a7fc0525918b51257ca7488c364ed7b590321a4357e355624fc37afd7b1716a4891f24ea4afcad6a8cf86c2427494cfe0ad77d9ec49d5312a811f243562ffa19113fc7fc0c48dfe444fd40d0dae1fe204d5a1afc58a1a2d5023fc5a97a9d162816095ad724a3fe4687ad90924f3f0adb690e40d86cf2062b59e214b5619af11163171aa93885355276199c6b8d7252c1b591116b276193f262434bf5eb0e2e5ac6ad4cd7158c1182b518691182491828133d0c6a88117d032528c89f8952534d5e89558b562f27489276b9edf65b13a2f45a876c324e929ec9485b2ce6761bf4ad868ff0bfaf5fe2f41f8ed87118c84b87b5ec9498ccc5e8bd94c2498a4a494963e425c9d45232ff5e9235a8496b64952991a6273568bd17a3b262b516a2d662adbfc5aa04f71112d1ee222ae735fc16b4aaf4e62b17a315f27b92a64a2a9a4b64a988c32c212268af53b25a3bf5ae2f45ec9c43622c3086b0d2715a4364e1cd876f0973f4b92543c9bb0d9e4dccf17a5f28f630a121b119f9259bb0c56c9c4e90d93b5ca61868118a4364e4dc7ed25869733ccf6b0fd2042f50592c9dae3f6127b7dc2c1da4a35480a8a5328a356a2436c6975e86a9f45b5f94722f531f6315336b060b54e62646aaa6735f8bf5099c6a942539388b9f662b545a43762a4415a5263f2342d7a18291e046717a414abc7e464b5f96b24b0b7d8488fd1fb1f919f2bd17a8c91991876bf21617b6f306d6fbc5953204a18c61f2bf2c498ab4967db547ca1725939cc408962fc62a664e35606314a63f45ea02ad1f2315aa3e6db6b1f2a98c1918f917b2329d0ce65b848c11fa5710d54f1e7324a819924fe46495231f32717a7e949a3dbe16531824ce1624b2321214e46f917e12b29918715245fb0484bf4588bf60c8df2425536492c94929828712de3e94562a65f30b39d5cb592520b1f9190917e1832354d7b052a6c939d0daf2b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_83 : CheckedBoard 0x8001a00000080000000000000000000 0x2000000000000000000000007ffe000022a22a20800000000000000 :=
  ⟨checkedBlock 10 10 22 0x1c49eb0c628894aaf4b11a225c39c9c388e62247d9c4a67b07395c2d7a4ac7fa556b051235ea62f909558825646bd8285e9f4a62f50531a7617a18d7e584b536c8c5ea5c389415f8c52b64ace67d0fa1aa557af917e1f4e62fcad9c4959624ae5f236389594c16162f5310fa9fc15f618c9d0fa4ecf40f439b44378e67d5e96a530da12c6f2d225885a44a6712557abf3dc94408811f642a760a7c98a47c49e1a49486d6cabe2c8fe143da13434060a4146187311d0e46bd1924ead41e4a52d95b16b0d1055aa74f62f10b11f3ec7dd160a1ee1673202ff5e87b08c1edfe408ecf952b448291a212436163186321b2526a3ee1b0b414772fb789190524a82cbd1f5e9ce872b03d8e625309ae8854ec94858b554c2460afb3d8732767babc3562bf4a9250ff1fe1cd1abf7cb1443a02b55087f8c70b6ff8085b23e8c8690b6c328efb80a760a1ec9acac9cc14ff24e16dff0186af512c121a31c1e9d4aaa14399f2995e86d21ac95a89721a1ecfebd2d5a231cc31f6244f23ece6588815a9ec855f90b0f29d8611fd2e14c5898d6b0d26e2f64a435f27314a2d47624a414b580a144bc9293949e033b25efb5e8ee1a23e97862939b487cd7c62912168abd39838ad462a95027b17a1ee3e1ec628f6d12164147dc05a25339902993e812cfa1f497beefe2147d2023cbecf61058242d1f4bcc12b87b2329dc2c36909184b6485f7370c5969c4acc058e4b4979a25b182306330b7faf42890d37aa513112163fc999a88585392cdc39cadf247c4ecfc86be44e8857c8852229f9ecf929d847c8f92ecac428d1495f224b0b3dafc8690b3e64a8f89d0f71f688c13e4979bc7c8f985d1c1cc39e150560cd6569521647d2b1a215e570b07124622fb8689bbed8e42d2f266565f62465b1125e95c64b621a80c4482c64f6895e8fb1ec951fe929f618f0b4ab049287d8c89546582c352bf49188eb1f231d8511fd2f2122664b230853c87928b04848fa2985344424b111791115d6ed63443cdfd2f26e496ff119187917446e148691a344259e64a5160af498923305194c612c9858851b49b95324aa9cbd2ebd1711d8b11636fa68850c49b94b0c65e3b609370f2c112ac998c2df64a46892529925242fb4cb1c4c52a1cc4b8794292b3b2b72f92925535a30d09294c7da558f0910a4c5324bc42b461aff0763fa22254fd0e3117d90d31c4352b298486127463a92534cb24649fea52323c8c16492340c8c97c3c87d0eac192a5c29a66220f2bb911b4a5dfa0ec7924a991f664a565224b0b12a0c29926afb4661709020ac4a6cd42c9fe4a3ec3886162c953217d1311638fb0769792f251514a929276214fb112ab359292568c2c214f28187985a131d86af4f61cc29cec7d8532465f1cd0a7b25e234a24b492c46461447da5492820c94a62149294df6c73d83da543b3fc2c7d85289e799487116b49298c1112a494cfe17cfb1f6c73d9232530b0be852169510a4353185bece6c9216608791a33124e4bc527b17b0923217e6231cf61ee76464389fcea3047f0fe610412f8e67b5ec4484b250a0ff2d25b0d262c94aac4b6ad (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_84 : CheckedBoard 0x88001200800080000000000000000000 0x2000000000000000000000007ffe800022a22a20800000000000000 :=
  ⟨checkedBlock 9 9 14 0xc121ab713a5316a5b8b78f9f46086aaf58a12e7d18a47e9212ebd8ba544bcde1a2dc4b8ce2d6305a393b9a6e53809cc4a8c53492345f46244c7122b729862b45091424a98a9116e69ad8fd16ab70e650b145a8a1212ad142916ac063e55d2729a938b745e762dd270b780cecd38b22e1aa9116a48ade765312a29b630c1b1d54a62dc6f12a69202b4e8c9db0a4069ab494e971f23eb593561487be67647c43e9247ede5be6b3ba6d0e1a50c3f45f12a3f6462fb18fd16a4b38d2c25646b8d6c2228e943b5c5d5a2147d5aade327b1aa3563e3048b9124ced30d1a22c6335ba18d51496a91722ec548a8450c617c91719c5e8f6736aa544496a45cbd0a6736a9336086acc49ca856f010a61ccb1a189d34486a856f1f9d96c609034dc56d7a56cd461cb6220fb27222292b70a71193d9c25cc1319111faf91425a96cc333cde1b0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_85 : CheckedBoard 0x8001200800080000000000000000000 0x2000000000000000000000087ffe800022a22a20800000000000000 :=
  ⟨checkedBlock 10 10 18 0x11d2d4c71aa88bec495fb0b09a7e892a64ad1f62561a8521ab56a8d516ad14086112a858d525ced8e7b0a121ab124ad38bc8ce3d2e6391116e4b5aab1c5c5e8d586b4e5bcee3e23e938f9354a7231aa8693547ec71710d21abd1fdac6a8952221c647256891760e1b3ba195748c8bd8d271aaab8cf12b2380cec5b97a2846aa54508d54a94e771f1d9254445ec7c184bd62b544ab1eb62469517a2de2e530fa3545ec5d2a408f9314796aed74311a3552a354b712a3ea1a1f56e97298bd292d11356452b0d0fa2aa8fb546ac152b25a18cf9bcec962543152e254fabd0faad0fa1c51ab70bd288d530e8fc85374b9235ac5e9458e1c44aa0582170fa3c87d588bc568f92164a48c62c16fe45c589016a88592cec4351a569237e8d54f50b63ab9271428d1aa815b8ee561aa345f24351f60943639ec82a222df0633ca1a4b3517b0118244562b70e2579d93195a14434d54aa04b62b5274946a97795c145ec449287b5689711a92ab57a0f25ec965212a49692d50b14aaf60b3b25224b034a676cf7d9cc3e56e2dc929f68fa22d5204ce494c122e20942b70b75e8b7828b5c5df2184b13048289d60ade764b0b77c92533e765b0a651c4a9058b8cf3b06d8bdadaafb3990b53486919888b7389cc8b925449250ba14ceb631f41758289868bd1f24157a7180b543790d0c90d21b0b4094258cfb21b0122ea19411d5f61be02bd12d4161ab16aa54868889118f90d2235b2d6fb9fb548287d889cd7ac53d93b17b6920260e2c5e8bd9dd2491b14629255b8c5182b14a8d5388b73543561a1746299d7a951c6564b0ce19911b58d526235583290e3119d86aaf59efb1aa3890d3ec8098ad51f2215aa63a248898e689f57a3f486b5463c2c4ee5a4363220afb018fd85a5562435427b0891aa5f3d96b12b2916e6f256869025f4287d9ec3daf471284e610494cc47c87b44af4994446aade4e3147d8fba6a1ad52045e8b5b04a63556e730b256ca65b9be065b849092845b8bd6a98a4265647c4badc6a8f93561a2dcbd8ccacfa4b23e165aa3157a355091176a9cd425b0bd399424fc5b9636ac5c509624358a1cc4d1c57b3b298889119faf41cdaa355430107d8898b19ad9ee3a9120259c48a1a1699daa14e221357c9ce86274409b56e19c9292586a3e3f66a5d1bc449259f93b24a4c53acf0c68987a3f1128e3f53219ea10855093b879258494daa4ec81c9622a1ca44357a10b597e871888b64c4b9935b18d513aa931cfc8698a4cc9c102a12b89726abd2b2fd0e31139d0ca7177d82253a43d1f20a1f8cf2728628f25316234529a19d13096a90933c2462e369c5fa1b4990fa1f59e675a87d20552fb258bd1f2436524347d9c57afd1129493f2044ba75f6992ce5a85f29b3b4cc4692724b833e8b767868fd68ade16c3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_86 : CheckedBoard 0x8001200000080000000000000000000 0x2000000000000000000000007ffe800822a22a20800000000000000 :=
  ⟨checkedBlock 9 9 19 0x1051ccc92c406e9147c7e93b445aa868871aa73ada5d7a31cd51fa2644c98a9724ac15e87b0db4d3044b8fa31e3246af460b26164d43ea5c9925a49485588c75de1e9788d2141ec96763dca4929379da5f0b67871234b58979d87f4ed9f2918a3e9033fcbdaa7356856b1c3f43066f1126f0b39a1abd689252621fac91927d568875ac2d43090896289712f1120a4ecf49786d2b26f8287115622891025249a2043898c97a1ec218c409352e43d1744a85aa1f4d522282b4532182fd1829d0e23061a8921a7d0c242888891829119eb54fa42d170ea25c7621ce37f12245daa1c4d54cd9c0dc429be5f1f44838909111acdcc489c512d536b157a494a4a52d521ac13156ac31aa4a8549114eaf5122244a9590de47cfb1143512970a6445024345544aa4379173ea944090d1134528b3588a144a91952bf5861ec414f64fd0d44af4a53064e22289112fd0891136b6ad6c608fa44a94b584852ad4408989cc429592aa62174750ba8522e81b094c9ca2e8954a4e80b54989252766acf462c648952bf54256d3125e60a946190d8283da249b96ba28a59a88560b0c42a53098890b4344bd82c37eaf485a2252ac5a25f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_87 : CheckedBoard 0x8001200000008800000000000000000 0x2000000000000000000000007ffe000022aa2220000000000000000 :=
  ⟨checkedBlock 10 10 19 0x3e8c668b0455642b091d9284a8179f67ed71ae4ee4ad11223055a3edae3ed1d4ecb189e35e424e89fb5e526d1a258d2981c264b1113d287111af071aed192be54a2226d2b4a554af46b9274a89560933569074cc35e7632c4aab4a184883c9e67531d94b14acb21a2f4ada5b5c9ec90636b86f0c2630f61d4651af07318fd1ed02c56082660ec542421a6d0a63d91183851297072964a4cb155214c5d29542911f2751f62541db1437ae61a84ab5aa464489110c70d9d90d474839193ea960a4b53b41532a90fa2647d5490d4aab59229448a645322613c62899359b5ae35cbf234888ae7d0ba3ed4c3e9221f47e7721b035691324afb14a89b1493a9215c7789afd527b12226b192e54a44cd71222f9af252229d2989125683a26a522532635ec2ca1a06508a92fe3a17b2517aa52d7090d548c04509034890314a4f3eb2c48afe4e1d507152296523ab2c13c5eaa4fabf898cb20b0b2162270b8caa45fa16bd1a241cbf6a94a354f914ad16590720f4785d4c528d544aa61aa9113a59548a568880952d521252be45c84eae4de41411549a33b06f20acb9785e8ded5a98cc764251306f489195286120a51245724955aa914abd85cac979674be768589d1121954a284ea294b2294529d6ea1d4926d07552b459644488c04488911d4dacb23ed13dc0ce615a3eafc32c4c4ec915f93b20ad1818bd11a175aab9346562445917b1320a48c1e1673298d114a5f8610bd978426f4248686138a02d50ea548a57cb446a8b968afe563b318a91272d65f95b448885f68ab45e9272d6d18288d0debd8e925216444debd286d1568bd35602b914a548a5688c914a3b21668882b4466171523e5a25f959ccd6b71ae29452c4c6292d1aef998a648cc24648bd3555235d4a3b14a2fc6f868bd1be321b3194f0955c9dd030ee97b5c4fd7b13080a6462b2462b5552265422f4d7529373048e982bd23ed5818bd14abbb145eae626630e24044f0e3436883498d32b729e54d2f6b8a94ce261333721214d1a52ae45eb44bf17a528615c8a56886aae57f7f1722fd322a57a44cd15289964d8cc618c5e8ad4894a9917a8f9bcae1cc5eae44355ad15bd2c5b9ae44c5298cc215a774bc3bc4cde1f24de26d74cc2cd60c27d25444c992324ed5a44d327d0c67362aa48090140c655693ab72628c895569131021f52ac1212ad6290568a943e92a2b5012060ee6f12299549831f629010fa4a9430d202f95fb54f6ff11ab88ee9b88586f8485c9b54a4a45686d3a94b3b2766f818ec2b476777d9092130d16e15ab7928b73090b1ab091fe4347785c4cdeb90ee294e6fb1527f9322dc4891d7f9353fd7e9915a6f3eea7013590906f8ea8e89892c4c8e90989cac9294301244d644cbf12586cac5ea4616b925e1bd125f8928a514a6988a16b928626fb3183b9f43ea3448a5480a64435fe4745ea6509898889f49990b0fa19bfc21a462677212488ed7e2f492a443a9114be06732223044fe16bd3e92548c4df6ad1f656a84f6cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_88 : CheckedBoard 0x8001200080000800000000000000000 0x2000000000000000000000007ffe000022aaa220000000000000000 :=
  ⟨checkedBlock 10 9 24 0x4051f08d80ad441d258588fc05fe990b642e5a2165368a16c978e70b9dc16562162c2619d9057ccac42e4e4b63e7ca46b64a485a1f112564b612f92164a5f240c87a1a3e25eb3d0c2b85ec2c2eb1e072b51e7630483a563b4b64f0520e17c949b45ea24858c6759590b4c61eb592a94929f27f96a24af952a84688c71f247dfed1428f94cdaa112811a2755a863a124665a6aa84829f48e90a3451923268c2c4d828d120a4142e41466184da8eb1ce63e45b0c2688d19aa14c72b1a216c9890b95a7644492c14da4663a73243136387fb456a2161ce770524a8c89eced350d64242d9ec6b308d12775b534e689d74da1f468c150ac71aa1cda2f91ec3c31863448639257ca863a42c43c4dfa91232368892858e4448c8739592b212b0c951923242e574d368613ec15a27552881844c1464832b249e635a9aaff23a9d8d14ae0a7c91924ad52324aed24ac8cc758e465ff052ca941c489a244a62649622616aa45522047cc0c689522863a5a911112311b439b44ea48a947c96a8d4c8a510e265224146aa0a294cb1d44d8e18c3dc141ee22a5549f42cad53acb0349b4fa16c658a0c9cb70310120e4ee060a28939cacdebd4890b4450f1a243c8290d54e1e7b3e8bd39bfc1bc133da455240468bf44e8d13a9f42d87124ed14057a914c9090f94e9aa9150afc97a0e4159e246161bc4291d92c04d64448599e344a639c151a0b26d22436894cc438c16560a32b21a6321acb4892b32c6b879bc50522616a93d18e31cb70724acb23a33c40af58e3450a214b0a771f0fa0ac5b4287d39b4454c1e0a2046b2f5fb2b2ba41cff42830b4507398c712b46b4494c4cd657468a5663a145e9fc68a161fed131e9e3f9ac8ea0e6890b5e9cc7b0f0fe2159634463a570706195a071d22242da2bd3986d2168e8d182d3cd675529011227ecac8091da590d43c60afd2f829ac8691363c2c8e8a90bd2d8a985c1e0a4ec23c1603412aa42c5b6388920e73548590731a96c9f9ad7a44c3a90528cacc614a0c463a58f480a146788094b05958a535af41b482954b24ae02a937c942d828a94cb8590d21b0b34883a9552474819a4da7d4e88ea747e9844283b3f54b0950ae48488918f0918f016a90d1fad1172c725a688d12423466283ae61a296132b14a294ea52c92c9d9e2b72ba79254460f138593316a2457b13276244a989c7423a2d5abfc97b564be864262640c81c74488eaa52222a5aa51e0713ad89fc7480a134325251e0713b587d122bd31c86eae170724a0ca750d27f5291f7fa16d116a434cf3e91148911053849279fa44279f57abf3d8d5276b92764acb5c1d1967a17090cf83c441b64a354e61bc37c650a4ec95b55330da7d202999385d0d22164a1b442c94ae7d1019f901202d5959bd724049d93b1d90d40656cf0c9356570784909217111332152af43f90b98a2256c4a4611ab771aa33b59092e6a72b1722e6564cc2e0e1cccf19f0310ab980b1c2e497a945c8b914a3763c7e762533f25ec724a2f61a2533184cae16d12d8d11076acad0b112354c2354b58cc3aa1e2a4c725b2b678c798c2e4a42c1cd114059ebd848859d442d1b3168ae48093213c80a657a1ed1f68bfc858de21444c85bf43dc24c237b1e0e4445ccb421463c2e232568a94d6ad (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_89 : CheckedBoard 0x8001200800000800000000000000000 0x2000000000000000000000007ffe0000a2aaa220000000000000000 :=
  ⟨checkedBlock 9 8 17 0x31cf6ad0ba254ee5c42ead69531c9956a444095ab9152205723f49bc44b387620657073e5ae21456ae448a64812d8889211a49687d2ac448941dae41c3e96572a91a2227113aa74c63ed270f24e527488fb1115a1a53b44ca382a2e90d22a91aeb53daf45dc6321b0b358b52d842ab48d2167e98eb61acb57c8992d4b910117b4b42d120a29109186a54f6ad6abfc7c90a4a92b1cd722162641c2b0fb3326485a02fb8890525244435cde4e49d3b0d63d2221ad0a670d6915c87b3e626bd9291d42ca920642cd249cdebd216929094a6d62a56b2a7271530b3790b88ae48590393932ff15247492c444c92737af5221fe773e9ec9d8ff84aa65ac4693b88bee0611afb3b9cc244949748ea4e07b252268516901b29531adfa6f0fa1f672494ee7b5e892c0d310da1b5f64456149480879819b4775ea45325b5690313b888ef131651cc590de695e96c8887d20f2b0a6444737d9d572634e87b0f6494888b27b89aa49d1aa2a4d61fc818da6b3a90740ae56a3fc2d6171d16a6b21a84a345a85ac2daa810f656a4542cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_90 : CheckedBoard 0x8001200000000800000000000000000 0x2000000000000000000000007ffe0008a2aaa220000000000000000 :=
  ⟨checkedBlock 10 11 19 0xd14ac9592ba7b2a1f437d3d2bb48639ebf4212a143c74319132223069f1d928630c39795ad492863414fa3d90b0fa21cce4be7b250821f65f2b60b14548b5449fa7c86750c5aa128298a6d1ae07a658e8b5a08b582aa47e89184a5460a06d18c8fd2a539282a79419e8652325367a6d84a6b1d8f89917237cfcc523a35e824c532a91422646b8fa5f132c162be4fd89bfc448a14050e5292124a87a94a17c881868f90f69988e9f34d414de3e532c5548b521e245025290527ab57faa452a8572d50f6304b24461621d2a20a874c92b1f21663295112b55287c87631ced052269923e828de4f43d9dc9691988a42485f26fa087d2024143ed26427b4cbfc3fcde41482c8482c649dc34f626486cace72f105194328809dc9e996b61dd2a637f85f27b3b42dae4654ab554b244c94a44c8d147ae947b78fb89c250d5698225482a62a51fa4ed0f9a8a5848a54c8c1256fb12a992132f2623f5f70f3986094b2935ab59228e4eb44928d7070d714a7362892912a565aa5f235c92a1a4963ad518a22492a1ec524ad77c9924bc35cfa1d46bc15a25060f2524b131f64760ed523a41632c960a948992507d92c4c97c1c3ea25ae0da90dfc4292f3ec6444d022a4fac552af483889928fa1d4288d7839f54a4bc89122fb4eae4c60a5928f9a18c5054b26322a61ad717343a59ac52cc66ab2c6b850c946b8ced160889212898609f492a65ae27488c6572a50a6295f62246ba4afb358b946aa57a14a4dc5b152a3dbc52996e7133eccb6ac2c86a265a4a9378d73443635488af46a8b9888cb3f7d83d19cd5658d118b131aa2f4d587bec89817c4cce5cb2ce60c5495ae44d2f2646b8c510d3c184fa4c58a6534582a50de2950b44ae4b73b43873286abc447d9253ee124ed4b29a83db45f888fd23a2f9073ec83984ea4252ad7648ae90f111aea5b4739c25ab0b12a8c868c0c6b8d7628d7425a32f0a3d649d68c2df26a91120e84a7685a443e9117d9251f48cbee164f432c9456e726f1f65ed75e860c44839fa494929119da96fb1af075e9252449da0f116ac2d5aa518a3e48fb14d19d92f47c6ab2c85ab63aa93d91d23a495f644488c2ce63ec7d8a5c2cba37c94d6bd11a95212444a5a57078e90741489cec7d9aca78d71d23a4950782cacce3ec83c4c82912730de4169e6b3aa94898ee41c378acea1bd2221c82939839d5f64943ececa7a1b2b2da747e8750c64a2e4379faa526e3ea660e3f50d107848b97ea348993b86b545561a44c5282c9dde5ab1114a9a94562e2643448cb52521a312640c3114264a4461b5724aa9ab7379d892d45312764ec98c4e6b11a5c2df62343786f5ecac3490b1f5114254a4251b1315314b038485d1bc9b9137ea66170724a1fc6aa6e49489b5676a99ce1243460a35722521066b31192496ba7d14a4eea6b92f654c9295d98986df09192368bd5cc36164ed0d21a5be6e226a59fc2c3689da94e6d588bec54e3b012d90d17a2273122637ae5fb0b0ea83c44a9a16076406bb3720f2f1aa3a94ce61747e90b2fa94489bcc30910b0da2e81b8490b37c1c4887344e16fb52852a6a1be730b3ac94d626649492c2d337dc24f6ad0d58695929572475033ec9156a859ec7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_91 : CheckedBoard 0x8001200080000080000000000000000 0x2000000000000000000000007ffe000022aa2a20000000000000000 :=
  ⟨checkedBlock 9 9 18 0x3f44f4509f4a4a35fa5ece454c04868857e87f98efd338c71fa63d3c5298f6b87854a8631cfb5b809ac528b58686b1650225d5312f0d3e90d43c8690d48c2d430705e9a24749e2848289d86905cd8bd8e93eb73f2d8d116c8689d2c8a9158a12dcfca6a593f0a5266473191d43c8e9874f6390d24a638c75548b87f197e8ff12e4727e31d834f86c769633c2767f110fd4667e63c76166b89ae4184736385b18e630f9898ff3a88d48b4468925474c67d4291322efd56c8087d22e1ac8285244bf3128680848cfc29b374f1fe32448a93170ff259f98e26f9202299123ea05aa5251d21a3551219df2813456a1ad5f2268b8a1226fd7c8b94660a3aa14a7845c9a81508f93e89fc4c7c85f0c2850e6a12bab992d3c3fcce1b6622154319638d5494839137ca856b1d08518e31cfb4f0bc3e91cdf470c644dfa08e2f98cd150a454a4d473102d1172409a2a54b8910814488150ad48096a8d4c87f8b243592164be7d0be8922e6a9253a88bbfc8e9ee021f47b828a142c4fd424c4531ac35a2498a848b1721a858b15284b1ab31299127d2f8d54c42849dcc5fe4e48535889cc4a7172645ec70e64756a1d48e92f0119241cb30d3e8b51ab131fa18d418b85931dff0144a053acb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_92 : CheckedBoard 0x8001200000000080000000000000000 0x2000000000000000000000007ffe0000a2aa2a20000000000000000 :=
  ⟨checkedBlock 10 11 20 0x13b234cc670f70f12abd2a4a793527b0d3d87b8897a2a56ac507b3546a9bd0f548a913b6f4956a2046f4448521e42a74869036aa1ea15c885222a9285a26b12a5e88521a355526b0fd72770a11526b1f21b56a254a13dcf4779291d2024f5590a64f63a1aeaa146526f0a72363c144aa322544aca44acd61a1aca7c0e02b521a4352521ab9925a19942f87e774aac47ca0a4145e902955aa643d92aa16085f0ef350c5859033156a2067d58a6622204638e642a74bd7eb5c90a524a46ba760a4fd0b152c519e80a864a1bc8b8378ee9186cfca08de2441be625308624427379028986ae46390121e1ae6a4bc4699d9243c2088d98b25173d9034bc752530f6790f26a4d61e564ac9542acd420a04bf3944aa494a62b986a85aa1f462ad45c83b9123dcfd8a35d831a2449b51a344c54caa45e9190bf3b224b5629729d888cf0be4e87b165a2b11473da85fafb21a9f84f1933f2f8a9222d53b84f4a49fc0d0d6b92917492a1e43d53116889f8c986cbc318a923a9d9f97c6a9dc818f928495278e64761ad713a274be2a60a2753f88b46b648c9911d10333868854eaa44e8ce1022153aa93788503e632fb148293a50b4464a4a4fc86b44672f99e2743197c8685782b444eb5ed67b358a127e64cc4fd424b19314aa6e4fd73291724950a27491b584893f15aa4a98959cac4de2754321a7721a46486c8552c564c14688c55a93f10ad72e46a8d50bf0dc1a346292d40a65522e5454ec4482929252952b3054455243d3a21f2942542cf7d835d6a5b29ea38a2c4450921ad87ccf3190d1af332dea10de28547142d727ad4b61ae9b87c48a84869aa679dcd77b10a5085313a5b5c88511d5097c5c8b93798223460a76b2232a910a355215493a2760ab98e8a1242f9a394c6b3a8b907c2d9bd233f85c1c338c525863286bd1fe3daa4678fd2f4a633ae43fc3daf54ad1358a5162530c24499c1622f462dcc36533192521aa794e0619ea70b0ca508d12544e9f45093a2f529ec274ff13f928ff1fe27a5a163dcbc17e066752888bfd526b6b93f25e266b7c346bc74435728e9336b92cc6a9dcc274b15e8bd6190509ec313aa5162a1178a11650b2063242f5ae9d27cbc5e9fca67b1256890a265371f43fa557a04e9bcc6c5548d5304689fd426b838c318b471622058620458c445892d7f41c6b2f8531870737a441ecb95e8bd9dc045e911b58b113214d631161b5c508950be278f64152a710d727a65520d612a731f8632fa943e8f6a95e90528686a16d722e45cc643482d0dae38ae46ba8562122566220be6386b0ca52c245d4a17c36d85070ca19432ce4c6b148ae41d4912e61aa3a85ab2f162314e22c6122848091752af48ba7248ac5fa4fc859ed03838c30e650a0b030a65296b2949f86f58a45015c8531036951c5c9230d4054317117272a3a4573296ad3c868d525e3569e6715253cce915cb3df622e33a04358839bce668902648672066b5ca959697 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_93 : CheckedBoard 0x8001220000008000000000000000000 0x2000000000000000000000007ffe000022aa2aa0000000000000000 :=
  ⟨checkedBlock 9 9 17 0xd74dc928958593d0fd329ccd144cf6c115a254a15f86b2b54a12abf848950da47e128692d2130d4aab44454f27ea7a05723e54aa937840a12bf12a24e4252a17542bf4894a7b2123ed2a4fe1a2549f98a4fe2252c755225462a9e25288a451aa91f62a4e6a55c9be162b47c90d21aad5c8ad40e1214a53c86c7572a926212eee2a4be2569ead8b9be5ed52628c92a35e1a4347d0d543482d3cde226359be7ec5548ad60893aa50915a354839cd4a466126f10d2555a4343ea95527b978a51aa44ca61d48190d899f44aa955a1cca5609be2ec929a8690d8988943522355724ac56c9452ae43f8a597c446aa4b0d213052121f875cb9118986f5290d2e486c4c2c95aa50f90d1aaa52e44b7520e355723561a493987542452a748f90914a279f64a49e1ad53d8d57c892c34568891992d868ad15a398eb0d8eb542f888c95053e92520a7d4492522e1bc66d540417429a35ab0d0be405123ec14e64146a9bc829114162e8d20a7d35ae4818a624b0d0754c503869f492ae55b130de1bcd6444484c2b93ea95522423a88d0f3255c8750eb2584ab4328e6a52421649994db3a562354aa95ca130521252be5a21f44352240542d527422a522448b87d33a85aa164a10df190fa5cc1c3eb454a4eca54e9cc84833a854a489ed02b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_94 : CheckedBoard 0x8001200000008002000000000000000 0x2000000000000000000000007ffe020022aa2aa0000000000000000 :=
  ⟨checkedBlock 10 9 21 0x4250b0de30cee3ec7f8ee9e424cf0d13a57c209be1b0521a48e4a44c416475b6190b30df7071fa82861a924749db5e22bd23ad53290d42460b5c434d58b90542e4a45df242d178490d216fd899177f94c86a0a1ccaa90d98d35fac34a8869fa838ce22e83b0cea3ed4592a56321fe6ba54d538afc6b90712383d8c39c857a41c839ccfd38892a7437dac27865379045e902bf3fc3a9250de35e230d222815e8351fe757eb0c41dae693b8651043892339923409453ac14a29137fa723fccefd4ab448e8cf6a8c9222475823048b8cf42984309112ec2d215e9930d89913226fb227073440b2450ff010fe23f3fb1c4d7a24e9d9297da271717e4fc8be4c96a562614c92c4c7d9255fcd57b0b1dc3480a16405178f892c2e0e41d0123e1e50122e95a881c868cf69e0725848bf07e0b1f6404a1afe7f1733e4e33d270da849453e82ec348bc252abf9db552233c85af43693b948bd97c0c2f64a2f5231722e0bd94cbca9c2e124741c45c8690d1d92591c25aa2772354c3090d8991347e3a0d22ca4486b1e0c4fda590144e76531aa61848fb175eafce643492bec8993521b254aafc48c9ac357e49486c0cfebd0ee4ecb3c8c8592f083231e4772526a28703929530df03a29cc9293f97c357b1121a2545e92b29436122f49d4cb25ae16435d8a44c30a02bf2265f9f484b5e1a771aa35e12953443161244c678d710b131da0277869a21841f58a4cc6aafc44d927d0fad7869dcd13a8cc678cf8084d848952c5af3b7fab48387d868736288486ac061ac91fe913b9a251431c341d52a7d092c2c8bbfe1a0e43a97429bfd2a9110d18df22444a8538e89512a9119ec63fe430d21a8e8951e523016a8f93fc80b55323541d652262d72464e6276b7c9c5fac304a9d48685d3ecea80b0c7ca45aa3fd5acf5f81aa56c5dfebf23a27438afcfb7eb0c68b5d62a118a4a488c357e2fe0e25481434629f6d512ac98ae40a1a22ec56ad444a8c9869021dd1f2b5aa18a572043ba3e56b541a314770c56abec40afc8695a325423558a1f338d51aaad1015ebed1f102bf1aa5692f7da3e2057fb118a3b8815f99c26102bf1aaa11926ab14628815fa3e355f73912f5e8815fa3f931ee34868d55683b18a815fa3e17a3155b0d216d57dcb64e4f438d648b95b4091f7d9dc3e865808e2bf0bf80b445f8c517e2548ec0e1a9125ec92990517a40d924fd038691d205633bb148eafeb63147118a3a9592a654ce27348c15f70718a388d19482f1a27d4ea649c87504f14c4d4c6c7d6cee445f71f0e20a24a9b64a41d926f62b558631488a0ec305ec955b2918633c3ec2d7e315a242c85a2280911222bd5f9927d56c362631462d64648eca0933888c568d6c6b18a4ccc556c4c0ee028991a44c348fb0d56afdfea911a30cd511a7118680955226915eaa4202816aa848b92294917435fe1e4898c21b486c246a8761fe3a7327f1329a442b82e13c73899f57aad5f88091f68ab4688bf9390d1c468c7dfe21b4b899f4d6b7105488913444aab489aa77f8b8c1102c522ead978c144c5e91f8bab45e15a653f8bd15b3f17a6892f62d3c68a546a8c54a8bd1f32f81c9c948d11a3117fc4c9390524abd274ff1ff5b68c7c8b88b9bc9d5ebecd63f456ac489a16182fb11f91b452abd1f641e8650b0c68868b160a2b4f90d1276ad1ae22c5262fd898d13e461bf52aff1fe41eb64148290531c1c9ebf52a44cfd50890c14d11a21bd7b1320e194c517b078293d7ea54a11da04208fd409a2345821a2bd35a75aea5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_95 : CheckedBoard 0x8001200000008000020000000000000 0x2000000000000000000000007ffe020022aa2aa2000000000000000 :=
  ⟨checkedBlock 10 9 18 0x1aec12232f0d797a5235ca9202b94eaf42f44aa960e2b4f993b545e9722b8a13185e9a217a7717ad719ab4a1b58bd5a45255a52b442655214a3b2462e4a6426a64f37b5e5e40c2b172356462262f46640646ad2992e86ff1722b5ab17b1f17abfa193f1fe7c8ff648bd1ab494657f6b17e6498ca7170718990d2a4848e29292524a718990d83b455a2b48b8d58e9ccc788b8753ed261a45c8e9f4689c63eff5f905234434378bf1ff132292e22bd24a8c8d58689f97e4fe27115e97312322265295258bc7da2ad5cadc8b8bd0662b17a56add7215ab75fb3c5ca5e18b2f1ae35d3a5c92f1aea97caf412ac597b545c94f172774bca7173784688d869aab922e2cafc6a91735602414829ab0144d7235491c84992421fa48e1301213212290510a4130ae57ebd14a2e513264a52291f14f178bd25e8d2c8b993a9497c260ad114214a1fcbfa29cd0d68be56e0b91722e4cf238092c5b9aa0fa1f45ba026956af43ea357248d1948afc2530d23a84c95731367cac40e0e29484c0e4e35c29ae44260e2464ed55e82f6a65c88f91f91d4daf2f1422e454b5e5e637f8d50ff48e270115a3e89fab6025047327eff89ae44455a265197fafc9192347dfe2f50d3fc958bda98c71f5c905113010c68cbfd7ea921a54c91c4ca95c91f2a6735286317b3f202a9c7c7eafdfe1f45c87dcdaa44bd2752cae0ad15b85ba4659c7f9dcb38761a48d3bc8c5e8595b98d73130b71d55a1cc398d5a999c5cade02bf67d6c7f8ff33867ab48d21a56ca0a22cf3fd7ab75c92718c6aa263e46aaa54a6f24e2b90d3786fa992f95ab60e1f48b94ca90a69116eff17b075f92f17a2654a630ad13249548a9529bdae2e43eadc88aa4929174955a49552355230d0c64cd193396eff14a294de2b431af4a62b4ced70b2295ae2b47c8d54aa3aa513a3154ad7378d75fc1f1e1ae2fe2e35c86afc5098dfe11aad096bf6789115ad72e4de2646497ead1fecf33dac35c4ac3456b54df073b92715c5f8ff869ae2b45eb1433d7e92c34869fe3fd7ad729dad2f81c2c5c9270b96a8bd3b92ca617253318958c184a94488915caa45f9dc6b8d55c92b5290949c84afc5fe3caebd8587724a1ce6e206739790b2227d2234389af41746f5688b90384ab46aa0b2b52885c4c899bc85aa4898561845ea14cea592ae4a2a4a24a4b84afc528ad89a859efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_96 : CheckedBoard 0x8001200000008000200000000000000 0x2000000000000000000000007ffe020022aa2aa2020000000000000 :=
  ⟨checkedBlock 10 9 19 0xb14bc8f952828b9172b129a262c4f96ba2e6f25e688d51a2b791f41454ab4d1b1c8cbe414ad17a202ad3e5fa31c5c7ea928c87cc260e6121a2e5525eb457e0c6f922f4f89adc5f8d122e588d54964245c8bae44ea2447e0245daaad2290d22ead274fa2a5a2bf5b86aae468adc828b98fb5cde4b0c631e3b2a6ff15a2b460a546099d62618c115b27292ff15a58caca64ac632562b2fdac1d83f10d5489543486ab5626f95cbdae1fc4a9522b48695ab11d9bc3786f2a61a21b5bb3b0c5cabe2de2657cc653c0e3f4185af2521a7f9597c2e5ae3f8b116ea0ae45b9fe5653838d717a14d9e53c4aa26ff33c976b0b93fc1cef0b11321a3f69235573a68bd24ae69e2e4a7b54be4bc25e5f5c97ed5318379430d4244e4a186a132f1821bc37ae497ce4711a2995486f588952454b050762987d1ae1f57a490e2631529cc0c7e2f8fe5f92f54d018fc445f9fa496023f440b569e4c480c9ec63443697c488a938afe863f4b9978508a9296729797ccf176184a97254456c5c5c97daa61921839bc414a98390d20ed72385ca952543498aa417ed63555a355022b582b11722f85f2baf65653cc10962b8b5d3e56b929ead8bcbc3552a255ae618a117295c5c568c661a565e7f858bd0cab1404a794a6711a8094c45d0b17b535c8a9cbe124bca794724b11898bd2cea293912a6da7ae62f6b298b12f50b162159255949629e86c5e17133bab48184b15a7d16214cbd164fd4455a80ae46ab0e2ebf67bec649a2858ad54cc317a2223f548a78fc5499d7214b172ef0315d5b2f25e444254fe3f52219c2b82b36ab4b219c86b967d0c568ad949862f458a424e4a2a8e2b6721bb5ae56f0fd21b6528e2c59ed51aac5c15724b53589d3c5c8fd5e82c6722f5faad67ebc61c7e2e2f4bbad6c32022c5472227d0b9889252aaa3ca6136b2725de232f56b3e062f45c92f5ea166f9594c2e46acae5e2c4de3545294f5499c45e8701618b90bc436b32b1fa678597df62b433c448690db5c5c56856a547f1315a2b623091024eb0c3398c21a44ed61d86781af55a4c4d1588b92c65a6bf2507e435ff1314d5e823af55a40480c149285368d3486cc553170b98b8a9809a3535b8b72a4b13195f24b4f3ec48913204fa7dd0c57e26b721a8e8d521a434f23ee26bd0d2955687520286add53176792c40486d348097a165651a2175ca13050da80b54a69022f612525133090d2f5a23b5bcad7f3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_97 : CheckedBoard 0x8001200000008000000000000000000 0x2000000000000000000000007ffe020022aa2aa2220000000000000 :=
  ⟨checkedBlock 10 10 19 0x7ea0ed7142204a16297e35ece2f49b96f0d35e068b99c5f9fc609aa1732527786ae45f0b133afc5c8a9314bf48cfe0e082ae5476ba7f079793f414829aa9111a234bebf5b8ec5f87e89c41df34fb3a7e2b20a416020df051021c4363ba64469250fc4093f37b1522d5548951dc4a90d37ae42f90d20a4943451b0588a15725ac813bb5d623546a9fa3f6026ba04b150bec549724bc3b93f17a4ec363ab98384e8535cd52b73548b9f2b58cf130fb1927f075f83f2df1321a8896f4a93249552772be172888bf9294ed7036b8c117b0b20b010be2f5ae829fa4bcd10bd9298217dfad75c8d720490a16b93552aa51ae1ded65283bb5e162e5fa21a09e5f5cb5e222950b609114cac49b8815f87d205253b8912944dc44a44ceb96aaa5f64b16e62829add1716ecf1a26787720b071aab7b1a26b120a1bdaaa95c882ae54a41483c7dae2f45eb14978d51de468b91f2dc84a1a80b5448c91c760e48daabd2f85920a671dd07938b72f626b92462c90568a26a514a979f2d71d88e9052c88533afcd718a295825b89916ea910521a8994d3a609aab95f89947cff6b92e7635c58858b5d0a31532770bd959862f458a64c36bafc5f8c32c5721dc61266564b28e89a5617b8f51cff6b8d7648c122630d7e2c90d2e5aeb11724caa49626eb908d588fe7fb5c36530548a560bfdae43486b0c9c8566ba8462aa57e17a629dc86860a05ae3554231552bfb599c2a4adae410cea259dcbe12a999254cac4909476b94535ece4dc4ad1c40932a923a7ea871e435335ec7ec305e985ae2144b21a38b5d8635e66b95f86b9dcbf142993f923186771862050d588f952b5c6b92a1dc928e24e8ee1ab91fc86931475aa186d54894a1648e93a30e670d122a95ccfcdf072625e94a27e5f20a38aa49292c92cad7226486ad6b11faa12222f6b62f4952a60e4345ec1e323b1322e4a64b12a435025089624a86921a3c1c868bd2930d83d6c762645eac4a129e3c2e492972bd2430d5885ca466f2654b2b6bcbe1627ed72de2847ecacd79f97c7712b49d6f4fd622fc571379fb5c91618b98b8b9186776782c6b93f3f44357ec1265622fd524b2766082f8250be52676d5588c3629433f4885caf4436de132bf18aa98893f1728d82b0dae531863b8c31870b2a57e67292414955c881294891ae35e22b95e85f172516d72b21a4467e206568492b52cec2e4bf276a86bbf45e9327ee3cb7cfc688b9608d74cc143445e90d36ac4a919c58a45722a5131118a1d48e1231111233ae4a19cb558617c9dac417e8aa51823f4a694da4b55721fa532925cc965f61835573494164f398b86d1733767cbc6082c622435454091f33a02b9256a56a840a8440aa450a2e3fa449b95220747bbb5ca588e52c56284329a247162354ea2c4a7551fd222945e8da3454a54c45af2f25e2945c8a9388a9628814cc45ae35c2e5ae316223f48dac355522847e49d7e67618b126e446d62962ebb8a924a91405864fc5e90124a4b1189ae46a8d55fa859f7f172486c6939fa0b92fd2ad712a60a461a5489110a548b95165ed712b5c9293061b275e89fcc45c90558ca148c9daa15381cbc5890a4fdfa2fe0a75085224869c65e4bc96a4e6f25e90a960a21aa490d21b59c7886dbed72f85b5c4bc81902173255eb5e2347172c791112a472d6a98952a4a51db5c4ad565e2c4435ae1d462b5552528ecde9161c1df663 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_98 : CheckedBoard 0x8001200000000008000000000000000 0x2000000000000000000000007ffe000022aaaaa0000000000000000 :=
  ⟨checkedBlock 9 10 16 0x869ec7e97a24446ab4889f54a4347ebfc9490b122fd7f8a5252677c9ec436172b50b449590b89882a454a42452b1cc91a218f258ec2c68942296354c268af5227b06122485a843da458e42da2735689792bb9c2c508528f3233e89d8289117a309a28529e31e4a295a3398596c4e8d11d98d722d45ea646a90b18c8685f2daf42dc0d3ab929c1c918c77f8d510a2257a9d1aa214632f53b0d5c94b202c324a82911a590995a947ea85a233cbd10256856a34fa42c8d2254a294852562355a7320532d10da409a22b440905123fc61d2c5291d42e7f1718288ca49191d9291d2571737af53a2346a8a584a0542b98988d2d499252a514a4248490b22242cde23216bd4490950a949d6389914b0b68ab60e6b10d1b5f2205aa4256a56d1322e3e6568e8b633c35a0eb0c94678cf8e9052026ba0835194449ae2e6f5caf4299032564ace67d206c3258c3359b44044761a80964d6404b648a053a06b1b53a22502c32267d4c89d22e40d9e48e561f492c1cb64351d0a652d43436271721a949194362f093d932bd56afc2f9092c9091aa890f655613291691f1f90d688752443a8f9262ff689f4638f90eaff0ea91688c91ff131a33b3ea14639228488d34446ca4757f992ad0a67c8ad23b071fa891250f492d2e26f93eb546a86758912b55090d53497b1eb92169d8c62c44be564153f85ae5138388fc05127d10515b4b3e91115a19263193413ebfc474fab9819b486a053a31d110fa424db1d13b052d532cb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_99 : CheckedBoard 0x8001200000000000000000000000000 0x2000000000000000000000007ffe000022aaaaa8000000000000000 :=
  ⟨checkedBlock 10 11 18 0x31c30afa388cf2462749e33dff5b1924693a44488ad49fc75fe435225f54c4c5ea12494bd5292747d032b63b15ca517a469252b71f4893ac723a23a474e75b8192989aa4bf071862d5422b4568a709202c321a7f84d21b0b5e8ff2447f8ff48c2c2167e2445888d85bf5fead2d54225288ab552122bd20442cbd56ca4ff52c4cbe3fc52cea1ff01829f45a9134e512a50fa3aa1a44c8d226c3226a5878a556a84d6d115a2c45685b9ebf50a3e46a984a90f9868ad688ff28aa5bf4d53190d21b0b21a21f0b7ebe4d58b830b4676853e87d1bc308e6fd1ff0523231a0a18c3ca0e4f1bc2e3e51922ed517c3c2c9118f84f4646a9fa098bab46387d689d430a123c8ff2532522e3e881253078e87392be43686730bf50aa1528ad22ef90be8190523f172061a25719d6a20289829f5fea915a4e45a1431d4a5f23e5fa15a2a45ad51a30520a4ccad8bbf63e34468a8463c160ea54685f22e30bfc8b86122f0d5090f3fd12a922e354de8e9fe354469544a8086f8688bc050d0ff8586f21a0288c74354de048d53092f20e5923e8ec5e0709638d54949987d4edab111aa3558e4c52d21f258891186c5cda3fda2ad27a05918652534b4b562ec70be8385923f178191d368c768c255a4747f9256abe542a51fe47c7fa63139a886907193133190d235a2a17c902fd4890d15a1aa4f448890894094ce71721a41d020aa1459240cda54cfc9e4361e43486a0aa918e8921a4f463cfc82a26024046acfc8964a05fe7d06aa3a1f63839b5502354809398690d0fb038eb1cbe911226a96a2a45491241488c947b0f1d4faa54eb2c4050d448ff4742fc34fa0bf3b21b2906b2793bc3bfe0a13d7a226464fa1bc309ce5240af52245c7322e4345e436173515f1ff1742d0ab13e46184748a8540b54868a92f8f93e82d2a4589f50ab55088d4748bdac8887d1a4898770b488279f5ff0d16a495232908924f070dea990d4493f0df132270130b541d92524b0d8993b8495c8481dc4c6121a44e8a114898c97c2691e2e7348af55abf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_100 : CheckedBoard 0x208001020080008000000000000000000 0x2000000000000000000000007ffe200022222220000000000000000 :=
  ⟨checkedBlock 10 10 21 0x4bc8c9943ea445c8b91795c48a8e1f45f8ec8a404afc1e5e324412fca123c349424523a9ecbed63317e29632328a5489171aa8091988c76835319e17f2b82905a089186c2c1f4808eaa16a85f9258b90d3ac741f54b015a845e0286a84869c6320ded52fc4eb0640682a11aa7164b0c978bf8c93f25f25018afc1452e1c5fc5c3e93f628c36b00c5fa1b0b938a094164839338eb3f4bd8640483919a891d4660218592187064f0c33a8a53399452a4716232a516a412451e5f23a0fcea2d50d6493d82883b550d0be17cca4760f2733c6185f33cf54219c8ec657287186173058e83d1925d1f6ba465056290142c62c4c465292787d20251a0b0c41d1f6a91f82a1d3a33d2717ec30fa4365e44e56a0b248992f23e4bd9247c88a3f1da0d4c4ee0d0f015a8c543450c04914c94c414829d53aa691f4248d192324fa1d48ea0ec91730550b548fa0aa5a098f2fc5c8a5309094d4c99789d5fddd132865cc2e561f5227320223aa162a1a33d2722f1d0724654b015a90d0c350884b54fa510facf6489d2843e942732322868a1bccea5829ec528a141c67c644855ac9a99491552463b1f2e5aa3553d6292b267671ab1d19f2f9287d24ec3186c94646a8b9186d51021d523555f87d4c53535592324bf0ea9d2d6331d0c36a8aaad4b695ad524f0b64cbe1a1ec89c346a9f4750fa3ad048998a2b4389f56d2461a4fc8e95b0d6ab2448913227350cf1da98b5869175cc66222d464b14438b50cf52d7e47d92ad31612d511d5aa3df21cc2863e4652b84a7440a3a444b54492719d8ad513a2848e935870d829b49291d252815a8cf54e1a4943eaaa86afc6792b2c92508d5fdae3b055c9133e492d544691d85c6450b5522554a5c944a438c359280ad4949425ab543e8ba3391964c1480905504928918693b553e8d511f829f572274d54492d8624488ae4a515ad51ab0510d569aa4760a21aad21ad523b05999352330d1ab059390d35486c148ca96a21942c8d56495c56a24568c961e94868c9618590fac9112adc3ccc6aa2282d8e42434d54145ca9672434b92525cab482b545c92b82a96ea250d211f058b8fa1d43aab6650bb0511264b55864ac47c654a4d43e87d869258cc44c989a74e611d23cc23aad4829496a90d5a91d2d48e89d208bd42414fac321a17461a3aa16aa448282d2330547a94f6a92521ee222b494a956a44443a12b58688f88d2eb455c8751f2a584cae0ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_101 : CheckedBoard 0x2208001020000008000000000000000000 0x2000000000000000000000007ffe2000a2222220000000000000000 :=
  ⟨checkedBlock 8 8 15 0x3245cc7482961379f22e4acd251d67cac6a9860fa2955d30be54230c61cdc528cf6b8d71af49c092960a42b523a33d1d61aa4908774ad3a8eae60a4dd1d256206c24dcb0ce51d61c145296af9a08b9155849722b448933092e64ecf282355f22d509143058e922c35fc944dd222fe3a2044090e0b592cadaf056785fc745495a2b4992d59ed764894961242b5af9dca8933a28afcccafb26524fcb4933a29279f93f29d56cebf16a2a494a5e65b98a110b39222c95fcdc5a85d4dd7eb0c15870d1ae5285162933267292be9bcfcbf8691d4fd3784862a34aad048bc74d78285fabf2526630c7b4945ca8b2b16a5cd0e9e30c52c762f050d75a8a99985fd163b11152a188ea1c8eb0e7f0d67835e8b1d19e618a55163b0519e4fc5adb586186c548c34828f6b0c259319 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_102 : CheckedBoard 0x80208001020000008000000000000000000 0x2000000000000000000002007ffe2000a2222220000000000000000 :=
  ⟨checkedBlock 8 7 14 0x1393e41e49fc444644641990c05034561cd447a3e32464a0464a7f45808b528ac97c8a2d3ca7b248f91c6194913a53e8b0164d7e5e44e731d0c915ac5848c31868d26a1ed1ab529ea191d14ac32128ee0c3158677206bec903eb0d4a5cd060224462ae42d4f64d49aa4ea51e58631573017db542e452b0649ec2a90b5528772d49ac658ac327e2068ad58088098ab57cc9430cb5b0a922e461972a90c3508b940b163a2a4a08a58eae50914f9cb0c528872953a21d02c98c853d9e618c33ace5f630c6794aa199c62a822d6a96ac764b05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_103 : CheckedBoard 0x208001020000008000000000000000000 0x2000000000000000000082007ffe2000a2222220000000000000000 :=
  ⟨checkedBlock 10 9 20 0x2a46295284c1483a9e6287f12aad3989d2520faa94cc7462c154a204a548b248e90515a409f31d5a8358497d9754aab429ad44caa6194422b46512c64884e60be0cab9264463248ed5480cfca6b54082990920f117dab52a7f1724aa35aa0b94ab550552a1c648a1b68a9495224fc50ce43b8fe5ab264e49c93c1c908773ed8aa508d43ae60240480a744ea961212257e7e2a4b5648fb2d68e3245a8c9192b512882a9aca130d948d70ff4d27a324be4953349e9ac516a7db5421b29a98a921b2918a21cbbc956a1954ed7152913f8d546486aaac521a54a3235e4a7f93cfc6a9299290d21e0240486a52a918aa5649312630726a4cc04c1c956b2f11a4a52554901408a93252a6a9075aafe222644ca243a9c44c9724051140b148d2024469a132655b55235c80a1e6a530fa808d5a79ec929322e45f6b91124e88a344caa60247e13411324844c9de1a1de6a24450c85116a90d49c80d043d92f9398a1f497c8501af931a0c1c9888713b1380d3c3562221eda895a84ca9eaab154e25f011334526280aa494a354ac911a2e480a354a5a92529492a1c8fa22a6d4c5285d43ae5024c4a6b1440a62b529b0124f1154c644c8a7469550ba4049675549024d4868a249e52810e2991521d632204b22666a49c40c36124b1021f8ae42494966d6535a8c94d440a6a5c9fdaabf8e94f28a4ec650d2ca4a57f37119afc9c4e92f869d4529426a850b144eca4d54a94918ad52fd5225e3552a4bcef6115249ed2bf8693714ebf0fe4de9ea90a9869de32c92be296329294153ca0941d3afe4e4365e3548fd0486a964e64e4cca0c963f5b0c5495aa86d3552354388a126c34a0c94db1d2a625492ae6be23462a749e9f4b0a7a4f61a6d8f84123f4d2427d23e8896153c3296b5fad9b66ed78287532492c145353526b4b20289993450df3740ad464a0aa723a3552a474d51f9053993723a75414928b540895949010a2c9253053d91f324509378295924b0518a81354766d39d7cde4750524a9eb54be4745f23f055faa49b9aa32490c960a5f93140480895a691f8ecd48ea9644e8a1966ec55a9371922658b05539fc6b9370816487382a9d8a47c9eaa5aa717cb0c4ad02424b52a2d70b524935b694332a34a8a72817d87d5ac3db5c9ac241f4a6d9d6a4d61355648b516a40d845ab0cb98c947324568ae1d456afeca7d0ea2b6ee4649aa6447ad4f6d72dab91528c8662a52a4eb0e22504a293a86b0d473246185acf5ae14a99ce484b24a1902d78cc9c9c87f0ea4bb58d72324bc1850c64469722046bad486e4e4e2e4a925daca621a47919a4b5ca93dcac30e1a7dcbe0a44430c939c62290ad446a2224ec382c34979864cc248eb2f88bedaa132ad102a11f22b4c315ad52fc6ad066a2034193ad42d489ab4568b540c24a1856c245cd8e7f11b58ad4065efb1869587b1043d8fa435732b5a97f050b988a0244c619ee96227431029d4bc5695150dae27ead27ed736a67112c7017d89915a2d60311252f95f8b94345ccae0aa927a5ddf62e5335692b256bf14a4acbab9828ad41653199292f16abf2129d232466561fe2646443c0488c4c3ea3d6a324c350c344697d54e322357eb917e8690524e5fc049fc94fed50e626622212d71ce3257c73215924fd252351908d4661a435aac31f56a2d4c35c91918630e9b01529dc978b55f93a2fc50a3305949530b58c86f82b0c8899313868359053ea9482a728d5c8b91425cc14949730d6aaa63acf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_104 : CheckedBoard 0x8001020000008000a00000000000000 0x2000000000000000000000207ffe200022222220000000000000000 :=
  ⟨checkedBlock 9 8 16 0x1350435c8e456b245495a2e5a2475171922d21a569a335a987d90d21efb57cd61627101a58d19a8b96a8cc228858c15794b5cbf45cc162e3543ec4c9884b329744a9014bcfab95495343cad68a9432a125290f21b0b6a8d524a6abe47cb448590b128ba1ac86a347cd4c4e42c5493b17259955a295829905912441254a1b1e4b578a512a54c6aaf1aec11722e54a3f2123eec650e2e4b828fb6a880d0c35e4a356022e4d717319097011cc1706354a548a044157e2bc99243a3a38a524a294b22966b0112aa495f191aa8c8d511a814355ec90e21c54e25428c3592bf8b86b9054055321222828d5202a7a89194059b53129868a9102a51aa7980c5e5e45c3f51d8cb3c6290568a5e5f17e4359e4b4bf21acfa990d2962e1af0d2223f63282b3c4065e5f1021a4c91fafe9640468c34828bf244cd86a3b5518a94c866aa9112204899a8a52c862c3462e0c62d059241c32a2f0d80abc808a59788114a5914ac922e2061b01578955fa9e6614f0d132548a514a2f1fa868a56acd4a28af2a59a59a1c5c2948692552abcbf8b917a3c9c7e901978cf1fa5f91c348992c725889172032f528fc6792f6aac619b539b92d5220425a6b2f53a44208be5f99c4c99ed77d91d192f912acf1f61a443af90512d6bd0c48cdd9e1fcbe2648c8c9829327f23a99b3f1e46464dbca094f1f6d54894f8eb3c64a0b2f8baa4408818690d8b8a52c88d3e58318b4164abe16c3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_105 : CheckedBoard 0x20000008001020000008000200000000000000 0x2000000000000000000000207ffe200022222220800000000000000 :=
  ⟨checkedBlock 9 8 18 0x2770d2724092154895608a957c14568d715b710c589cec56ca44760f055490723a414fa465538f08f0fa75415529986c2c5488d292815790d2b4811529515a2bd522a5030b37c5ca18a723ac12a623583438290525f290fa2be5a1b4b7bf52d30c94a9c4e1642c792166f22649616af2b62e4743154f0d18aa587f828eb5314d628ad86d0c17cae878ad142c5436e24350928a9aa0e869be7653d0982c2c8990d54456a1afd2270b37c5d92f90952034da18ad3f45321ea9cec7643e4a47c7ea623f6028fd4cde544569d49dcb48498a48552535615cc14848af96be45c8bbccc5f25a2a51e7b1bd5f0d266c7882a4b6f37c1e163245790764a1e15e2bd930543cde43c82c36870b97b544ca6a1332d466162161f4eaaf6a92f2529924e2bcde85cce0a2bc1f9c417d5e8920a4370243652529f46a94a6124a42e1a9929e6492717f016a94b5316717d5f3321a3aa171319a21aaf6a94a1f4d50f21f54b050fa3cc068617d2799d34578cd292a0850abcded5296a75b8b8a52270f3248b8c589d4c4c9228491742c96d4d5e43e270d15a668ad2626124aa9d3e2e82b546a882a258a1f4c55089ea1e2c705839f54a1f4cd24532817c90f0de45e5b0d0fa4b43e90d87c4c3eb34ca2448af92ee8c8a51844ca76c6494aac643e8ce49490c7ca12e8cd7cd8c4e9219d87d66d0e522652f24a42e4f3386c14568ad2321f4fd12c2cea404a182b2464a1a485412eb43828fd43437b246690f858fd1f825884fd8290f47e2e2bc50c157194ccc5090f335f363298712164ee2e92c3cd2d554856cd46528aa521a436528bc3cbf29a08aa911a1149616cea996694f11e9d99b6352c15a2b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_106 : CheckedBoard 0x80008001020000008000200000000000000 0x2000000000000000020000207ffe200022222220800000000000000 :=
  ⟨checkedBlock 10 8 20 0x2b47ec950516e9292526925528917eb544351319a44dc48ea1a92cbc449a56e2857e8f24a4954e1f44654238b0cc911d23a56cfac3928471f4eab714230c8aa77e87d13d9da1a13479a1adcc9828b74e41cc945cbec928f907b0d5090d5c92524a43a84b9b5934828a71f49a95e476d2a1266426b70f808a12e5f628467973ad93b3ecf61afd080a8572796a9412a63f67aaf2fc3e87221e808d544d04879ed3a434894cadc4a4999290f142fd202796a8bf224eac3668c31868913d1125bc143eb5682274f6af468c32e48d172678671fa37a847ea9c3b1952a045f8d52a24d232a523ab23f64e525194048784f77a78d59792543475172ce87543ee74f0af52a8f27a592d4c52721a4350593c06b64347d8cd86b548097f251724d6028f87d2dc6499f27adbf4328faa59d8adced6711a17d1d2927cc3f5e3f47db3d2217c92d84f9a0dcc8790fb392f2e4be8ce0e1623c64cb5651930514a186a582c048097f1f10241498b55862e54a0df05172a507d528eac30de3a95ad515bec96a0a33c8ea3e1a4750d8cc2ea62e45cd048089d2033d208c35fc14568b9888e26520a29e1ac919e356c22bc47c1486b267a19305186cd5f8991224d56e1c4c94b9a8cd19a43829010bd4a43c404823eeb211f0192cf492afc268c97eab4d23550519e33e9687bf443d72a513d6c4d61a52d532a33d8290d52c86abb3d0d586d861e1230d6492929c33df77556cbc2b5aa3546aab6a126aad7e8cf1d60a29467d4c2964f6180852c163f71101828a552d9e29452c9452c15861b494b0d9a2445ca945297305434a5c964e1230d98c668633c5ca945cc145c8ea33cbad6e0b1d4c44146acc46a882add1f1dad8cf233438591117e30d432915a4ec478b7488b4329be1e104530ba715b592d5b9c348c8a5274828df192be61afe3a3555b1f2768699223c82ae493d854a5053b1930d9ac06664b49ac647115a14c9acb43f6a7194eda48cc2c4664a1f4814942353b357e90b24b392732d868195723ebf54acf0fd15a455787d52b2492992f989aa4328af3d8579d5fa1a47d15e239ec11cf6514d27cbf48c89948c955a2e41bd5a5cbf487c151a4d480c1492871115521d53252d0d514868a98090d87cce0a415f2cd21a4c9298c8b98792509a6528ab68cdc18af3d9d499a349a9332d2870f889f2ad5b87b0eb191c4928eafd1023ed193a8990bcbf0b7a2a327519e722a4285027ca0b0d26b29879052449d80b348799a3f444cd50554901275728d6185916ef928499a9c43953276b70da48454b0df628aa6b0cbe2521c9994ea9b36024861f051194387b25af90d296d159aad52b44345864142317e54a4ad523216c4b15d7ec3578a92323f41c96d7ec350857be457b0d4a1bc3d8e230c712eafc3d8692e47eb543a90d7cafd86a919e4cd86a548868b0c35889cb4a0c648c919a9c169e49430994bf6a8464969a859a08bd86af1521eca2cd48161a847e9f21951961982a510e5f8fd1fa751f268aa45f8fd40a9d866348c8ec8c8bc8ccbcc1528f91f61d54996a324654afd67a4467933082cce8248b3d72679c8509ec5f8af0f70d98b3cf92e65054da1a6224a2a6ee9ab545390b14a591732d4d69efd7d943336325bc46a044d4a79dbf4a6ca61ac319e4ec7b172cf1723f448ae587731aa6f86cce1e43c3da1e7c8f921651522a51ec68b063da35fa1961acf2164c5117d8fb5f87b21b0f24e3c8529b622fba18849bc9897e969090f665244f30d99b555a0bf6190f2fd22205291bd4f0d14e29d4a2fd8686c159295 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_107 : CheckedBoard 0x8001020000008000200000000080000 0x2000000000000000020080207ffe200022222220800000000000000 :=
  ⟨checkedBlock 10 9 18 0x4ed1f534528a5a6c048f87b14acf19229602405f66f47e9f05111649190cf7db5c5486f52b260a6aa542958633c52b260a6a8898af7dc2c3351923f3b1ae35ce2448fc996189535616464995bc444658664c146294a41461bf4a54ec05533519e6b9722b5223ecf62766f0ded50a1ced9305538618fa4ed692527db3cb7b999499c64324889948ea668fcf499c658657e1630d6e7b2664ed29618c90a6c324e9da67299790b2debe9106f4146aa3a4c5054aca586a7548a90c344d8a15c179c461c655e4656e7b12a61a9d030d0ad8f8c54358623b3342c979fc56b3c568844a8872b59f0decfcc58a29e3b131522b626a5272fd6490d0b7849af1f14e47c8e47d0d578d5435015bccc869294065f3b19e86c2e5a2954323a4f54b3327a808d71af29618c36ac7c6195e4749dca67b0d82be493a3e338af15a328a557cb56e30c5b8fd406672d7c8f96792724e1f452a9c93aa63e4399f0182b443ecde41602294a7c1511a68c99888723ec319229452d459e4653ba6c14d54a88fb0c33919a6c14d515a445aa22485b146aab4de40480a9b0516e41542414494a90566d54938c94aced8620437c1461cbd4ea99a89125e7dab4af0d53d8d782a9c9788d678652328d2fe465018f9ec4a8659d98a91618b90cf6bb0c619edf64141ec48b35872953aa46187d187195796e488c353a061a47c62a1ac315a4861623b0144e9e14a87978c518b4535c89c355e474fe3f4ad67b24a795e2b442456dc6530d97884adc4388761cce3e436172d29e4d6664f5011ae25652c33563e50c8e91d94cf61b057c83f4415f643c063e57b0c4060a44df2cf1313362215a57c4452be65ab76888288630cfb87c2c3e9131851acf19e85adc4e8f96686f41416898cfbfe1c3291356867bec61c7e2233d2982a0230c7ec4d017c8d50ca56a345ca247d85d15a7643710f63ec2cadd9a33cfb359fc568f94d4c91d59e0fa8d61b5c8f905a18a5416164748ec4ca567a6229452c44578cfce9ae3fd4c6498a43ccf1930561cdc929923ed5a7eb566a1bd1319f9d0656796e7f11a33e1623586d7868a515a2a60b252771f1924f60a3a93319f0f49487c7dfa2b50f89c34648a5568a52170f6183aab59f377c9b432943878b915a7b15ac90ea1d55aa53790543429452bed5a295730b1f23f6261961a242ad222a521a757d9933b678c92bc9994f8793360c5491ad71590521ec3aa6166f0a9878c91f9ec54a9586951421f5522e4d519e53be52a2dc3e986679747e8e2519e8b7152255870f0d554b3c5b8cf1424059ec31aab9548b94ad3c3ed862559f3d2986718633c3f5791347d6ef916e494b782c84a744a06ce3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_108 : CheckedBoard 0x8001020000008000200000000000000 0x2000000000000000020080207ffe200022222220800000000080000 :=
  ⟨checkedBlock 10 9 18 0xd52743e87d2bc82a9d3a315427b18a91172578c92121c5aa35d9ead3d8bf10e2e88766ab522186326632f0f6d51863ec154e9518a32453a0a9d284f625aad232838ad8586f18aa543b24828a120abf64b0c528c3248c91ee1acf4ac84554a6b1462b560e3ec61e8ca78c9859f6326326f47e0a33c5290730d9249d9f05809370fd28847add9f1321667ccc8c9190e642415218f850c650129b21998959db0c9da62828ad44c9bc159e4eca7c2daafb20a335311930561a9e6a20e48a167b11a4dcde3db3c445221bd9241c838e4bca4482a3e7b978939ec4dc386119482875b09f4509073786f6493520a466ff07949117e9ec669294ee22325aa91998cf46464afe406da4b5232f24e80c7e86c30de6a9051d49093732a6a8d618af2024160ec3186d53d9554a4bf25230efed548bec8386f0c9409344a8956aca4378d59494464a5a1beab0561a9e1aa92160facf898cf19f0b226b7c38d51ab1f316e22b482d0c8e8c55299f3329e5e44c5b8752de9e7d29cfe5048690b7e87564b3cc36b90726684883ccd8630d9f0d21a2b50e42c999870d96c4441482c2e0f2119e2b464a84de15ac984c4c5f89993596b0ca5aa92d29daf1f4a8ad122a519a47e0a35c54c7d8a38b0c3f6270b1facf226678c55b85552b1f20343618753242a63e7b998629441ec5154d554f0d0c93d92f578c55b97e8f2be2bcb79792f41452c064230cbf17f018fb54da2850118a5094d072fc628a154895678af0c2a52430b15ecf8291f0c380d3e5a2a57e7b266296521932189a3e4148fcb6034112a911074759211d64b1586a740be45f8cd13b35296022524c5fb1329e9888f93cb4bf5b883a5489adc88a95f211a4eca59e14a2374e276a93790e67c060ad11423154e528a11aa71142c59d90fa19135b8a5858d5678710fa3fa8430e0eaf2fc5fa9c62a461a35c29a34a12445fa9c3790d9683f0f95324ad5b687b1126f0be074df8718ac3a16530ded76190520b4344d6e0ea1d47186909085aaad67be4da4ed050faa3b3d0b1f22b66a135aa19287c2cb7829050caad1f633b559e10c6aa4467a347d9f2cdb889dadc82c2f0e6f0c242d6e274f6276fb223270c387c2c8f8c35fadd222dc99abca793517e378c5b8d8e76c3648fc37992245723347520a408eb251aa1f50b669bd6e3245ca047b1acbf679fc8395a1fcc91722455a8d15a1961a9d6788126e4090b27a85d7cdec50fa8d61b5d520533f992ad2948395a41cad20ec95293154c335525cccdaa6f15e298ad14a295224514e6a44d3554e964150d08d2455a2b54b0b1f254cf97e86586cecde21a9287f3ed22ad3db3c3d85b2a47ca6a5d1077ca94ea4d48d2e5ae14c868ba17542bf6496320b1f0ca4354723f0f7c8b9828a90b25c94f0f152678cf88b5c56434948f9afc3f2f331218f8d712986d1c54cec56fb20a19305549411226552c2cde2fc5f86a750659aa34153351077ca94ea3f21a998a9a399e28484c3cca7b23b0d2b67 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_109 : CheckedBoard 0x20008001020000008000000020000000000 0x2000000000000000000000207ffe200022222220200000000000000 :=
  ⟨checkedBlock 10 9 18 0x19a9daa4a713a66a6a3048128e77868c554c0494a6e18a8118aaf12a4a44cd1ce2a986a44d7a6e4fcee47d3f13f2e8814cb14fd54b5c5a935202bfa98b527ea3c3c4aa1e43c5ad545ab148a4f4e33b21e1a59cbf2d4cd948b5253392724f61ecd9bbe4628c54467a4d44ccfd7e235353b8b51c53721e3f8b55f8c553a045a9ddf20ec53ef69f9110e496a7e431d921279bc315f2570c5a98c52d56b3783ba39442187718b53a58ae9924a2d5f32954c745f9223b8bf26b4f0c55c8fe23b3f10723b3f888b6f73b0ee2ba65520d2a94a92921acd19a50cdcb57cc2c53840d4d4b5f840881a996e4e2a616216194b97eafe8e2a429c428bf1940bf4f98e889474a08cc4088125a3a8ca9c4e9725389d29cbe2193f4b63a4f338af11b1f19a8118335232c580c5c2a62245c8b95c1ecba1a4fa43a74b9424f9928b91945492b40c942088d1c55e30d433526a54c748ec445490ba28f242c96cd4fe42c3fbe44e92d55552389f4a39f64755522f2554abcf61f27f4387710f3546ab4968f6338a90d298b0c877c87d216b9408812565461e7c9bd3546a561a0c3264a92a2aac2e6a2c63bc3e3b0d26a56a82f925a274da5797f0e33f438af4c9291332d0d25cd0242c859ecef0d6b8548a9aac349b93754be63a25a58c8e92dc9cecf70d21a2eae603112561f43eb5d330d32b0e254a661a4844ccb43fb330d152274548ec86834f6ad1a2204a949e1b01888a90f630e1e1033554c35f3615a8651ec8687d0e22b4e92ac31013291d35d3a4aabc3e8bdaaaf91f2693d9114b50e3e4889f221d8d1a26f1f26889c3eebd1a659b895474874eab4328ad0ce9588ae5facf18607d88a658a21c43b152a19ead0cf568af11acf1d87b132d74e9dc608cf5495352e2e45c54b3e1622ead19e4d62ea91862a59f0bb08c322ead29e22952761534b132439272771d28b2d6788d579eca788ad4a4a7ab49172a55e87b161a45ca921e42d7e43d530d10b4a96b6123a7c8f98795362c1c22ec56188ea165062ec554bf502444568c3152cf19e30eab0b4a9352a56a2b4539479987d29c92950e252e62b5888ad17e1f555b68a920522959cc351d94b24999535787f1f5323162e54c27464c2ef6bf43c9d93b92867274a9a66224b45a9fc62a66173f1922d4c9a290e5cb3c494869538ea1c47542284ff295a90f16acd31532f92321658647df21646497f3514118b39338c580cfccf4e864b1462b353317408cd2222b53245ccdb0a74469198889d618868517ea35221f488dc50721a43622510fa3e59a434a3290b92c27d7ea1acfaa9944e90d61c66a75027c8a10d27d222451024d4f6b1a759e13a2b9f466a0533252024c99e4448d61c4086561a64b0a66cf8690b11a7d21ec346652b5548888cf87ab481048a5aad868cd11a4859e8cab68a6521e5c888a64f93299b2524a33e1a49492a8af99484f2a65fe8f0d19a54e1b0188ad5a2b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_110 : CheckedBoard 0x2008001022000008000000020000000000 0x2000000000000000000020207ffe200022222220200000000000000 :=
  ⟨checkedBlock 9 7 15 0x15b4ec678c95f96fa7886ae487b3c2a5ae92dbc408672687cb792524b2119f0dd184c5ab164359e8790e7641d1121a2a52b711022f0a6c3552d726a82c3e5f7b19231494c1492a538320a245aa24afd4093146cd5522fd2516a35d9e6f2ddf235c24502bf8693b14f1bc67887a7b261316a2e69e8790d5b90e7641c408bc2a61ad726a82c3e5f7b278ec508c2488d525ab90dec50fa4f1319c95521f3b15931b1bec8e8656688162c6448939379196643553937a44762444099c9f0d21e2630fbd95560c4a4b8c74779321bf5523545cc449dac68caa44390d13c6954a452a5553718a5f90d2732948c1df33f1724348789186a12b721eb9409471fb7317f257c90f24a495191584f21d3c469024fc64decd5b093b0e24496f4ec8791ba309dee6a434672197d531725e2c8ce6b895a08d70d2bf28e6f0fc9b83bd79171aa1dd1e7e4353767e4c53ccf1ae245aa3fbd8cf26ed7881266de67def261320a9f90d21abf0d29289fbedab291aa9948890a0ab9a0d8d5277 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_111 : CheckedBoard 0x8001022000008000000020000000000 0x2000000000000000000022207ffe200022222220200000000000000 :=
  ⟨checkedBlock 10 9 19 0x7d3d9aa1fc8497e7b0fb1194ad4b908086793b5573171226786525e13c8d0e29987ad4388653d91ad5949274d44d53b298b87f2a61f84f3f12f0945c87d92c3d6a0feb96aca44bc9a9330f5a90f6ab3c6a9224e487dee7e3565317888911aa9d2964d56926b598789fc3c4333c5c5ce1ecf7e881264628e24d49ac9dfb178086f45c8be0c3e91146c060aa91424688b93a8d222cd328b9428cd82b448884f038aa5aa2d9493f6787b8b8a90f62bee71710db1b3cb21bc355523f15288b3d172586f22ebf10d114f6348438baa4868d2af48a544084b19e54c9ed73d92a22282a6e278e493a5e7b09594963828ec1f5015a98a8120a4a8691bce2d55494b4bc8ba455e771522569e2e2314fb23a94a1b0f169bc87b98b733c8799986c74f9c58f919ede47cc91bc2550e4f0ae3e41fd2ac94384c8399e435826703f8b5aa90d629bd52d7a98a711a4349abec629f71f409016897c8f9a28709e4389d40b04958b8b91f27f21ab721e3f59e2dca98e8cf7c93c7d88e9be0e41df2335a23eccb99f0f4a9836b8ec2b8c91021b5b8b72547daa48f93fadc34f62345c95b9fa04cf172185f29e35e5e2a47c8c5252a783c3e7e4fece6f0de33cce6b8d79fa1c9788510a2d1ae7f33cde2548699cd74393c4fe1e21b3f49cce4dd2f4389c64a02a3887c04ae1924361ea718aa93392543c5c3160e43c3521e2721e2d4ce3e82dc070f4c8d76793c9fd9e1a43c62d3c2facf0d4962e434aacfc3d93c9693f6a96b471012799c8693f27f075ab5d5243c8787f3f192b3894d54838fd27c3c87b24de43cff0d222a3c952a404868b71fa5bdcc9e8bc3c8790f8bd1da2431f253dae2a60e9390d10f0749e7e8b96933c5719f171f243c45d72a922ef980d3c5f90f21f0d2786721f2d9fc1c09d527cb5f4644497a9f0135c64891868f91faa96b8b49f9fa435118292f53c49e535550486886a1c7737c6964a7ddc88cd6a613bd91d26268cbc86c9c8fd9c938b0b5cb0b045d58a7ebe480b458305a1fd9e3e4a54d20ad1978810dea95b4fd043b255916a6f8f9295365f0d4d49f530fb978b747c9790d8fc74f969e1e434f96b8bf43c9791f5fa1e9110ed7138b54442f90f4aafcd111f2a6595abe4273f0a95f9679394f1aabf5b8d530e4060b1f12293bec5e205013ee8e3ee1e204471a2af23e2c9a2b7438fb0fa3694f102c0dcc5f0108fa9d025ce1ac9152415724167a18b3d17f6786862c164b7b10286adcbf17a59552a44352b2715c82a0231486d54868c990aa72e5b9bc828a76497c62a1a4a483a7226e1d524352aaf1024345496f1f49cf62fafc378d120e7b939f6152572dc8087962961222b52bcca21b375384ab1457994fb2135512226cdf2e5b9bc6292a434d15796e878f82b96e7b5f8549a21bc549963f05105a8cde5e21acf0d15796e434a2afc534f98690d8ed2caaa4e46953053d8a915268a2466a9c549022bc36aa49b9737c7c869a24173e48482d466f2f0a98fbec4f5318a4e8871ec87be4955a81f2857e5b8d723a354888c537c75521bd6e2a49aa1a6f2de3e3e47cb54234df0db9c3c5bafc549252422a63f9712215cd622fb1d8fb16b0f17e7dc9c6b86f35e1e1edf62448e90f489ec6b99e1a0df1f7caa46a96a345f643c8eafcd186a348f9a2b713cfec73b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_112 : CheckedBoard 0x8001020000008000000020000000000 0x2000000000000000000020207ffe202022222220200000000000000 :=
  ⟨checkedBlock 10 9 21 0xd631462aa676af14e810ac7eaba35d6a2d47786c2c62a1a8490d21b2920a4066a1dc838a94cdec8e8a94e87e948ee1aaf21a57a465e7b25e8591f3e482c5d5e571f245c47c76b54aa1c47d5e244959391f12e7e47ca6a52af17c7e9724f4579030d54c74578b940d1425a0247c65a98acde1ec7c905958b92b47da267e2e4fb879bc4090f5697e22e10d0250ae486ab4de5f0a122e2b49a955fc9e161f62b4962a50923a15c7cb0aa7018b9be5e43485ad43786f338889176493f7d9c48d5688d25e7ca2e9ba455e9543b544dd5a2d4d19391d7e9052a6474a3d4ca2a2e2a6776728f2b3d90f4ac5492d7ea2ebb92d9dd9d37378c9b9c34a9bec8692a444c9a28a12ab0d8ec644ac82d9cf7271a20cd533b91d5e2572908d10b53958811c446967a9cad6a4ad5e7710292a7e194a89f485a5681868650e2448813ead622a91522348511a6556be5ae2145b0ee20afd0cf7721473471fa54e1a5485ab05ae6f20a4ec32d846f6a893c348590b939648590d9dc3c9fa1ad75a86742482c3542815c93b21b531118690d9cae486a123e68e5fc9bcfe2211c9643672d121a434d75aa050ecf2a62489120a5f09aaf8e8c5256579892b112cd25aad2a67e87b47c64ad49110d8b94d5a9234b848b566abc5aa0a5f6a92b27b1d1ab0923e3553f49d7e2e60a87c04475724253b190b96791f2f8878c48ec9c8793a2fe4ecd3d87d48c345a8a1849223345a891669552463b531230b43867244bef94086693a1eca1408814493c94c5c82a0214d41e5f3b56e1a42df241482c9c7cd3c6a8d55c99c86dfece2bc451fa4c440b250f86b545c9197ec162e474d553cb58d53397c6693b23b1f6ac5e7f8b12d6a86f112d525840afc7b939675048fb548897e8cd3c264d72723e3792d9a1ab0d07b6ab248ea6b19579010ded55cd4c678c29a8bf5a90520a416165f29eb8b3ca7c3c3e8463543890d90c7467cc45687d9390494974f620b6b2fabc56a161442f3db365657548579532b19a4962243df2651f21c4ad9a911b98ad414f92444ed114cabcca2bc67dccaf0d08721b050bf2b43d6a24e4461e80ad61248a048282260a8d549110f32556ae5a2b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_113 : CheckedBoard 0x8001022000048002000000000000000 0x2000000000000000000000207ffe200022222220200020000000000 :=
  ⟨checkedBlock 8 7 13 0x12f19ca98962090f83a331d0e257b3c2849a4345ac04e20cea10d2718c90f0e2fb284388ce969331c61f3d0a7268e31920c5c7e833bf47e9b4821051dc04888ce510ce3aa84ca1330d41427a2641c654145f0109e3546a13c2d2e9d4e22a7050d33f097170ce19e423ec34c7c17278af3d15b8094265087a048e1693f15c6495382cce3f073eaa48288e50d3f258fe3148c877050d21a60b0d648712a7216b90519ad50d2446c69992c3e8e2750fa2861a1a622c954887c2482aeb074640e2698286988c348cc5d6a9527e194711e9fa264549f44c9c60243cce52d2914e674048cc243a95253c343894e43d1a3abf62e1c4752221f44186aa59ed1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_114 : CheckedBoard 0x8001422000008002000000000000000 0x2000000000000000000000207ffe200022262220200020000000000 :=
  ⟨checkedBlock 9 9 15 0x444a39231722e2a66a84c3c678772fca48772d17e3267f4b94959296c982959212f98789fa130f4162f0d0f9ac84087d25adc50a23779f93f8bc7c1fcca47d1129e5ac5d0222f0d16acf3bc0462883923873e8993893f1451121a48907a28d2f9082214ca1e57e4751f9fc5d021c48ba843487182b244159221afd50afc889f28ba952a1448e9050e26f0ba618f95f2d4878d2959f90f8b92d2429512afd22ea520cf48291d414b1d861a2864a21a6928994878a107727b38878ee7e0ba4a8715bb26a612a6f12b3fa3c1d533316a6790f2b6a10ff3f8e8b519e6724415e870f8b8c917e83d14539fc8387131476348fd316e229cfe6d7c85d41c54c869067a0ba452c6491a55b839c4a496e5090d45e1e56cce65548a920a5d15269152444679748f9967e8b8a90d33f64c3c7c85d1a552751521d4da43c5f8bf87cfc45d52a52ea452b3b24e1d9019287e9c4a7a3ea5276a74a901202c525438902b52525387110502a1869171119f8ec7ea8e94877888fd12b4f0da88917868f61e22f473ad2c8389543e3e41c4a9fc4aa365282d8d52fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_115 : CheckedBoard 0x8001022000008002000000000000000 0x2000000000000000000000207ffe600022262220200020000000000 :=
  ⟨checkedBlock 10 10 19 0xc91927ec7c64a032d1525a8a918b55202b50a5242672458a688b6764b480ad4cd4cc449791951c67629272874f47cfb7e88cd346751e5b1704528919888a58093f2645f8bfb1864d2e2635e0f3b203337c92f17f1f18a2948fbf632464fd80ccc7ec4e2f1d1072d466afdf26887da9432ad49088fcee96998bc1dd8a2bc27a554a910fa671f63f6722bcb519aa6cec8cc8602338fd2032f8e8243e8c54691951d4a44ca4a9efd233098e919338b62e1c432b142d49e38c5cd14c8d74b4fd67d144a8c5508951dd6a14443b2443d2efa2d4b7142fda493b16313e773d286316773f0a12567a28450b257e3256b538f9432873516a41e7f3b2871f968c5142285221dd015aafc549015acb64a1dc99232266620ee915496f3f1524892d32c4c408990ee71988773e87d25e33e26776b8549f4315327764ad4648c1329310ee9162bf4808815a92d488b543932cd102838b59689f84f1dcec349199aa1d9217522958887714225502bf076534a18e53215f4b7c9d47c8c526462aa5022fc548654ccd4689524b17eb73a93b33ccf392b64944316b352d8d12deaf1fabf1351035989ad697012622a6b24fd6716ec4d0c7dcec9d8b53498b97d6502214538951c477334edf2204a90e25fad5330f8b9113e44d2aa628a987c1cb1a0e3e43fcfd6abf25e2a57e0eaa98c877464bf065878772a6324657f3f5a91715e2bd927725e57589446333f62ccc43c5b5f87f2964fd7f115a854c458b138e8613043487d649821f542950e23ab345a94256446a64378c23886f32492b511a32a9cee2343e83b9db2483b5d2a4d2b280834c059ad182c34468c911a393e8e21927d0c23916aa1548c9464751923b8715a9425b1523a9ae694a8a10eaa914287688b5192469f43a91a234758caa47ca0ad10715a891548750e2b529e0e1057e951d887992850960bcd73487112e3a2845a184649dcfa1f4474a123b0727a77218a930c34f9128711f51d5fad4a685b20e7ebe54268a942c8b53e8fd508b7268fecd0fa6782d3886bad47ea94b64342969afd16a7134a55024346716e5f9a24a90fb7c5c468b56797e7724a9a8951dc66a224143bad48891166c643aa545ea912a4744e7f2325f92a8d8682d52b1f21e206c225542a921e1daddf221e435f2cd415a3630ea2055e3f4868823d1d52a3051a7115e4aa1cca3f47e8b2a104b1f56a58d9b0d14a1963238c5c328963e9192323b5359a52aa452838dec7e93354875278ec99c5e1e1bc1d87d436670564a5443c8b9193e4eb3344d9a25483cec388ed6782b44af29 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_116 : CheckedBoard 0x80008001022000008000000002000000000 0x2000000000000000000000207ffe200022222222200020000000000 :=
  ⟨checkedBlock 10 8 21 0x2d4c2184ca7d11a44cda3aa2460885b983557e3e91344d04429968630494c655917f1342e8e2e45c913d790927e84ebe166529f1643c8586c3f5f64950d85b06de4647d24aa6ae48790f1931353c3492ae6acc448c8a21e65e5366b01bd8b548480ae46514ea390f21e6529e878b11d8588cd845cbf4929219ac0480a435924264d16863150d26b011fb1d89dec263f484c348690d34c64434cb2d2b24650f23301529015356ab921a229f4808495498a899990d1fa89d3c808fdac91d173478593f89e2c87a1a4fcb9d1c4b572888b980d3ca3d15f64048690d64cfe277b101ad86586913194fa2bf198fccc868121a329124cc5a9fa29617451fac140901263330fa214d30d36be4448fd2fd3a4649a94f8f9454d521bdbeca2a333380852cc47e8563f50d5e6677387b44328c5113316a8b50aea516abf122246de7511a8914e854a9050fabf1faa715e52a748690d5b8cd87ca5a22547d18a495195f94767c4c4a88946cfc628468f8d1448955fabc278c5304ca6894f1d487b052aa54096c86a5218a750ba2061a1d1d8a1c0480b56422bf13b7840c35212276f03514a39112494092551cca1b4528e5738d2c9451aa2d4b92cc848686d27e1d23321a190d89b26c22541aa947da9c4c92a2554b0b14a2447e892811223f5030d57b145a8a5ad8995f91c408d15396a20486a9cb5b787d90da1cd55e8d2d91919e316324650b4523a31603530a7468c54086912a81018b52893f2d50b0d14a408b550491429948690d8492242602b9998af28efb2b657c2c2561a4371aa93147e8b09615a8c996cfe1a566264b5f621a8e90d476b73f0ca5a8812a4be4355f472f74f858968fd9fe4c9694dbddcd4f1fa2554564a8f13afe2c867724a98a1a29c8c90e720815a94f0d6488ca9c89c447ea5a34446adb0dc596c898b643152688fb10cfa448a94b486c66727524a9893386c744088144b247d98240716205130fb7714e689050ef0190913b7cd4898895fec22048caa446489a1a9e6a2e440be4d1428aef6194d12261f47ea15f76f2d8d5101b9dec54c2c874f2f87d08c408a9304faa72329a892a1a44b045cc65021f652dcda216b3523ab4832c3582305f2234b968ccc763f47e9a444c2ede5f0fb5489d26aa90ee86274bf9f6663f878891723b0b6858fb29f0b26b3326b6f549dc8794716b3316a2d9dc29626b9b0881354b59a9338491d9e67 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_117 : CheckedBoard 0x8001022000008000800002000000000 0x2000000000000000000080207ffe200022222222200020000000000 :=
  ⟨checkedBlock 10 9 19 0x4146790b82b5c488cf4089112295948cd495aa4a433dae47602b935642a91824888d4c8812e8d52641a8c5a6932911aa476be3559e65548955a890b549291997c754e3243a9945fa0a2452a256626786f193612c27f33daa49cfb9eaa485ade0cb1d32492af0c99787d8288d8ea9e522048d2444a90b3290b2bc9390cafccd2251c67ccedaa929dfa19e6526e4c43fa46be33cdea929e270d0cd294888a7469335cc160248b44868f98584d6524bd325ac34d14690b0914761a33e231321a7c91d46486923131faaabee16524bc8672331dbe919a4c2c85a22fb9be4c928fb4ca3a4644895d4665e1331193d0c37a3242c914c90b67bee1a7cd8c869592b32f51e22325f23f46494789c361610daa994448513a85132924de464194d12328119f8baac366b335485c8b9cc8cf4a9137ce2c89d048e857cb31386919664acbec57d23130822d4b337c992f0b29106986c2c949114e66efbb1aa464a229392f7d88ea0626a73fcfc8c919b19274666e3e488c648e8f937c050213c68ac2124ad9fb5f37a7ea91824aabc4a86f2551a414c962a9c6291d232515489957a461a41420a51249bd7228a9bc34334679b90d4dc869225b97c44978b525e4452aa994b55f64fd4721a4d4d520ad79085d21a3171aaf64cbc9690d6aa4f37121938828a766901244eb0d202d197921326be5ba192121b5f0de434f95a87f5396e27532826491d4fc93a7f3720ad55484c899328994893493bf410d024e493b2464a652225f7327aa441e7e35c8132ad61a354a09392e65b9bc95f2494d120e1531d648758cd4c4450b92a32152424ea6f33d033718a3143e8c59bd7cde3f67e29b2f29b3f25e64e249fac75b222828765cc828e4926f5488d20aad8fd37aa482c055e464b6d548891d8c9956b0d1a24356a2350154ae66626e4fc3bb1c346689fc2ca9cbe1a33466c366f110af93a6f052224466a2a48125e54a444be4f0186b55f78f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_118 : CheckedBoard 0x8001022000008000000002000000000 0x2000000000000000000080207ffe200022222222a00020000000000 :=
  ⟨checkedBlock 10 10 16 0x5c43fc94529942d512810fa3f88d0fa9d2d5030d25217d298787f2dca57c8a567b445a8d5222fd53830a9c30a04753fa541b47e858538a7548a7122cfa1dac548170b3f83f3390b2448ea9c3e272325ba6a2a4897c87568840bec68912755f8a50fb0b0ca8c8651036b53c2e9aaa59e43c5490d36cbd5f1f22a61b0b054c4454c2e8efb1a22961629cd146886a047e912750ea591133547d53331a247c99b451a132f8a9152d5153470f91024aad60e21aa97dc2c4888d5aa421f44aa330d54846a9c951aa3f33378ec3e9823ecea44d73649ae57c86c2c86a724363a43caf9bdf313252434f9afdcf161fb0733c41d6a3555295152254ea6507e4a48154a9c548a95c8b71a381252209a253440ca61b8b28a3b3e99c548855c92d3e8b91a239172434693eaa50b879115ddae5f9983fa1695222d1089a9cb78690b35489a9c85addf242c810ca1f502f91fad1ae84a8d12561a35489ad5f27f2df038b16a5c840a9437a9c5294e397e8f95bdbcb643464be45c8bf23ab9898b983c2c679392d616fb16e214b8a945a23aa90faa74c8a95dcea2545be2c40952a73787d3545a925355530d344cf332186d09d2ca9c908b5869054fe9e44488c946b8994ec34ca42ca184d553257e7d06513a393e9d42fa024a432c645c9f46b85f1797e33d253ec467e314bf9a85a90b5f9942c98a1951d6aa9e1a8118a1967e314878c52f8c52ca066644e8657c86a273f1aeb5d0c929016ad3c82ac24071e26462a04b64a4a7c96166526627f0b6a93332452933628c9859bd03073e8868cd89cfc4361f435fbe43aa5a164899ae2b0eb0d7e81f8eb0f6294f494879aa99c14888d72be1641d8b0d14e6b93320e57c2c7210f3c8fd8af90ca3eaa4de33c89913539bc489d4fe951721f4995b95241482c344ca768627eb94a5f621b2989881334a521b0514af9809132272914e2dd0b0d33d22d1bd93c2c8822387527e7d082a7278750b47c8f99fa243aa544713a414b249cfb1f313368c2a7099211ab3f16a1f43ec04d72aaafa9c88ae63e2b222138a98fbef2644427b189912a2544a9fd4e3f11f214890fe5295e817c91314b2d23e4c8a5828a57cc05a21b43f8a51fa452a2706514e47ccad518a5fa05f21fc869d43a8753fcfd2a4f2d8b915286929328f9839f42dc2720a51440c462641df77b09ac6bf338a72227e9215e4fa62d3c408b54a94e5b14f9c8a98c91f29f071d4fa329390fa1d4caa90b8f9214810ca19502a953ccc538a96b91fc9840abcb6fb2424467e4d5012223360f3f18a1d52337cb888849a79116b8b980aa4809077e98af91198391915247633379f8952055f0d0c5538754a9370ea4460b0d23ed529e672324365249548d521a6710285152499090123e8ec34548d58291d57b1447e0afd7ce5c9c90d7c90d828a929a9ac7442ac2435faf98f92111d80be69f5f998ecdf53 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_119 : CheckedBoard 0x8001022000008000000000000000000 0x2000000000000000000000207ffe200022222222200022000000000 :=
  ⟨checkedBlock 10 9 19 0x992943e87116e7d17f6d278850e242891216e23d35c76264cb0d10e3151240442c1c3eafc538e3711e899b2464cfc64afc8934b545a9094c8b518a89438a516f4316a47512c53090b202b53f59e43c50afc87a94a2901a1a26324c51ab01af8bf23e31626c9a993c8f8d5314fd99864d4e274107d80a467a325012324649e9d27e4fd1f42dfa4f5456aa84928ca2f9f4328754e838994756683891f2de5fad9f2fd27b13629012844121e656aabc88a4a194a142e264965243d3d1433f6aafc4f4f98e8f9649014b51d0cd8092d64a3b4521280a76261f31d32652b510f858b743c5919c824bc17cce19c833d2ea2141d0be4133c6484882315325b83a6550a962e3542dcea9918a1d43ab548ea1e5d509322171d4048b8ea1d41d94a26711f56a4747f5f893c7480a1f435b862a65226586a04878a58f887294ca2d502355a7138a523f0514a750de294eb3f1d8a51947ea047e8eabeb549e43c6aa7e3f65a3f64b33253139e8b516b4d889290e22bdfab187f1ab3d64c7c4399311a983a8dea11aaa70ea3e56a53b243a935a88a789c3c82905b794d97b5c5aa0a35cc93e93318b07378d72450205a470f948abceb670af43842e5f07379494ccea194999332be0e6f35e8124a2e85d7e9d6ce3b11a325aa4453a3256a1bcc1192b50de38a8448891408b54686c538d2354fe29d1a3f94891092125aeb54383b3acfc41d6a1bc37ca54e41c3b1a4af0723150ea14882ebf437abceb538688521c81048a045e0e2815f8fb4654a750a78687d3131914e898f88cad48518a54e3f132786a9c57e464913e5051021c63e89e242d44f89dbc34a145e29c88d3c88a5a2861a4f48714e891415a8be871f21a38aff36c909126a1d3a96a1747117e4342bc6438afdfa3f4617c9d55f47216929f652ca7c2ede2850b0f8b88d11aa514238881378b452a170522e1f45ca760a8696443912508d521a21502b51aaa5378d546420a94b534b2438a7a2040fd8b418388294a1bc5c94b7ba7c2c9e4bcf99fb5e42952124b453a36224087d14a9914a43c045299cb7a5244e2243486ccc98d0e1e13a8d296031712d86899a190f294428913eccd6e1945ba64fef9668b713a2547d8ac969c4b740cd44688d274ca4ac44878cd86be5fa5647d0ed1721a436ce8bd0c4c9110768d5cc060ad121a1f47c8c56487180c5c16a55020c940b1440c05324cc713790111db888e40462be4ea254fe812e7063248087d869d43eb366fb683e9014698a355f2125174aa042eae6822166292518b1d1f7018b8389d48e85a1c6132986a048690db790d80a64ca324911228d0fa314a3a5472492122c8c56487d809012278b1a262dff062550112b0918a3e4ea5d266821c44b5f2334329521a991c922812022121d49a49ef72f2131786882c06422051d18a4345a3921a2053291093a44389faa3875aadcd4386b2616d524a3ee024a8991324512a2e90275132912222449a4a68f0705a1d4935586875335a22050112240d544e65578c550c2f9948096a19a1b082cf1f631616992162e811220deb92ea544688d82b454a32480be4648c90bf3f4688d37929132314df53122246b22448d27e5797ec94cd0daa2bc4893fb18c526e2f999bc770d22e174264ba4fa18591224517499139954e77 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_120 : CheckedBoard 0x8001020000008000000000200000000 0x2000000000000000000000207ffe202022222220200020000000000 :=
  ⟨checkedBlock 10 11 19 0x57c8fabc5a8af95b5468896cf129202848d157a062eb716a43d9a47d5e466be12c7e8a546c9c5091700d5e25a043e89677678811228f232878af15ea10be57a3c579223340c5d6f6b15e2b4ca2bc57882390e23e9722145ab25aecf8692112b15c89849af2515ea119e35c6a8452b93767abc829aab9958772dd230d23a50e0a11e46712af2de1b17408568af8797e2be2ed514ac91aa23c95b554a5a8a2a0ed5578b5295ae6f4ac2c7c8e24148f2524a43b8691d57df2775792710d88abd222a486c7483862963aacac3b877a3c1e1a277077cabd09858d11a2850eeb51a23f4d1329110e2770a932ca41db461a10907650c8a77868ad689c56a21b2b1f4388de4a4ca771921f4ba8146abc5791e916790527694aa4479530b1924ed8a414c5a2a52404a2cee2e1830585be54a1a45aaa44756a3454aa116a294b54086114af968a3c3a95c40868ad68f5788f93d9c97ace344b58f8afd14b094547eb2436168f0b23451e3448fa3d9d5e4a482a0450a1a4593c5c4088112c3891747aa4ad6684f45c32aa468ac61f42c94be54b3f5b8a115f2533c38a7eb712b5789115f055b8af67c3487901529012d61223e6528a9da4e3b4fe7a15ea156c53a1657170e212cde4788f262c38d267cac3ac5d5e43483c2c578ad076a12e88e2851f2d3ed2242d4aa914a1bd5a4157b5f92b2fe2e67a55aa7b23ab3919af8a921a0bd52c99d89135c549196b8b52b46289ea915a2b4ea9586b242a4af27b56160af3e9dc4887d578ec628c52a55e8f0c50de9513d252a929e8d9792f85be51ea520e4a882c74958bb54f62354114a2d49e8f1722e567808b395b9e8a6a94f7018bc14578a58b86515e8fb5be45686f09eaf8688d5c87515a8b87119438b559a529ec468cd6aa27162e4991aa8923217ece590a5968cd11ab9828a519b053dc04c947aa56e6b16a4762e29c5a95a2d4958b8ec5490b5aa3d922946b90b1f38bb1c951d1414fc2b5fa8ec45523f5f33723a7e8fd13f3e84b3baa456882d152ae44fc41202a55a91d235728f12a1f4ea5c8ad0faa91f65a8a13f4fa42d5e75328951dc7c91a649827d0de4aabedb0d6784f21a43603172764fd411dc448092987be40ca5cc5c7546846ae51223c510ad92ae4fea95b9292544083a8de771333bafe1a2c2a2c35f35f1525155eb3e7c8698a2d440a4f4516a8f3ecfc2855218257e163249a8e9c43ba345f967958bf1c85921a6b21a4463b0b0499eb2552434e2253771932d469f41dc7f2570b86b5d6a4343b9821dcc1a2abdfa1f51d1a22a47cc2cfa3e5ae651a22bc608c1039476b88d3ed5f8b3b92d95861344a9152144a9648e27d28e42cfa3ed2ad71d85787d1dd9caf0d56b3c4948eafa2a652c985a94a48b515a4f45c5abe652334888e2b58688bb1467c6452904486026504f6794562851669c48b90141d6a1054aa14087121e9299b290e22d48d968cf87c35a2b73d8528816292b578a716a4bafb24a29ec508568e45a9ec52a3c5a91e1f57e9522e3151a5aa05930b1fa496524951e494858f9b0db43e8964fc85cde562fc353dab46081a9ed5afd868b90772b26a2646b3f93546ab43aa6a1ed5efd11aa5688652022093734ad4209faa540b3cb713 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_121 : CheckedBoard 0x8001020000008000000000000000000 0x2000000000000000000000207ffe202022222220200020200000000 :=
  ⟨checkedBlock 10 9 17 0xad23c57b5c4c83b18a2491f17294de104ad17222488ae56a7ed045ca459e11e6f20e175122245a8fa1307d64d2ea61f653415baa4a0880922b921f0d6788696f0f7cb442445a92485a3d921aea914a405a248ae50d679dc8790d25617f698ba044082e45c7947c444792987be56e584a38c19fc348690d3abe48721a43add922346d0693eaa4549422750b0d2a90b28d3b92d0ef472aa68d14469a2c13e90f0d192324ea42cf9be9228f6790b2522fe2e2d45a94456c5d5225a81688d116a2d529aaafcb8c3df22bc668b586afe16b72769f8a9bb90e21d6ec90fd3e9116885a9ac5a952a122e77072a289d0eec95a9f4878682cad51ecf21e45c1716a8f11e4a61ef9102a7c2d6e434af15abf21c43add922343eaa43e8a91d8c94242eabc2e80cee5fc34aa9228f67ccc2622e2d49d549a221c86c3df2b713f4f50ec90b54687d3453acfa59ec928819b85f93f3b971aac34608af7c8b518a6d204989f25047eda5023e43b8e68eaf18a91378ad16a8143c5d9249457972fd1534688d8b87b888ad1044e86f22efd46abc7d2e4ef0d092885b5e563dab446ad61a2d51ef96796c62856be59212a43453b145691ea937b262e2e47ea1c5cc5c478fd4a8752524f1fb5315a9b8fda9cd49b9733f5487123cb98b843ae5a34b16a21b5313d8d9e43d112a69295c9490196c344454ab919e33cb53245ae1cd2478754487d0fa5aa64fea95b91d21b552c6484811d92121b0f7cca419a68d8c761bd7119b297c944464b1876346e2a9889d456a964890d7e96e2b4af1228ecfc1f56a56be4568f9a9b44569432a4fa3e4a915a255522b5f27d15a91b3ccc7616e54565b1c341f55a51c8796fa9d8e1af925286c7656cf1925b8c921ab71f2cf1d8c90ce4cb444cd9e5bc367e871fa2b51d8c8b5968ad47579a594a2052d0ea2d502434908e2811223ca3e227cccd6f173d85688918aaf408c54a8c516a8f21a2d58a9516a8137b2457895b5c715a87b8887114afd8b8fd4343f8af2d43fa661b290ea868fd2324fe1a754955a59cfd4360311688d110d5a9027f0e26890afd7cb3cb623 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_122 : CheckedBoard 0x8001020000000880200000000000000 0x2000000000000000000000007ffe20002222a220000000000000000 :=
  ⟨checkedBlock 9 8 18 0x7521acf1121b495308b168a942e59e52a7460a66254c718e338c180c5d4a1dc86ac436add322dc60d2c756890d266c11a251d2f638659991d81866b1c818d116f03a39d436c76322c46d8f863344c7266a99734b80a948e8894056e1456299162258d1808956ba9cde2bc32b5c67a74a73cc14688a5898b11faa514a1d55ef9122d1a99132268921ad52021bdfa2bdaaf9639250eab73049e9256095e3f5732774f23e8d202405833d63be4528a514b391826f3a9ae9521ad18291d43468c142bc66b454aff12a3351d19a8eddd0918efd52ac632344fd08950c8ed4df247463a54b7be61623a4150b8cd4dfe4748ca670525e4cd0392be4448cd6890315ed18cbfeb6a59ba84528429113ca759e44c31e0aa51a2cf19a3f4978c785ccd4a3459f472063d99e9112a24b0508286a559ed7588a514ad157bec5295e19844a4462a96a62947f94a44d8aa727648627091aa80a262bc5be1cfd182a57fc5cc64248ca868bc3424a9433c86cd57505a539c48d3290919e50c3632b121a34922c54a8af162304929514a314af30be4eec9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_123 : CheckedBoard 0x8001020000000880000000000000000 0x2000000000000000000000007ffe20002222a220200000000000000 :=
  ⟨checkedBlock 10 10 21 0x31c67cdc6f2325786727e9bc2d8e2bcc14a9012323148cc2e3a6ba04955a8c518b4b15e5aa04528b58ca55925b12a1b62e3255e7b0a54088bbe55e2dd093ed8e1625acfc31502c92024e457d2d92f927e29452a32c71dd624ddf30b0a54087e96aa51622d54a810b5529b67eff0853e4eecf2d8a52d45785b5a87116c64abcb1869dcf63316e2de327d8790b11c4b75a89d508cc9a962fb2783bad5371621b4571ec50bfc66a3ab15a87b19ab153c64414ca4367e164f61b4308594e89d58c64368eeb5528d120a41667190ee1ddaeb56783bad5aa8d1424d4d580922232c1232cf45c8cd4c964713a25a0248adc688fb5a87b1823446f102b552bfc4e8b536b3e3235ca514ab91721456a1f439609014e867ad532770cf80b448bb1d1a49452c64a393a33c8bac4a5829251dc99ab6d75adcc8294a6a90d9fcde16434a3c644b2223456b012456e331fe102a1678d1254868b55288f37858d12847c92229433d02b5416b7875b88cb642c67bec5091d24ad78294e29467beca15c88915482b5d6a5b2166ab1cd70318e2d67e2d5f237ab631c7ebe66e30464ac4b7192afb9880a94578914c501528f6a114b47c62a055e5bb247c8f98fa02651922390132464ae76f308ff192a2c7d01a59067a325010cef91f2c7448a531da22d42d58a63a1b4b31e326fe19cf967dcc294f931c938cd19f27bec346394e5ac64b631c649058bc3486b5ee75b0af31e971f8d8910c9158aea5122cf22e4bd9e434a5648cf13daeb50d10cf05679aab97d8912af0511d67c8dddd6267c648c98ed70d7304c7379393445a93f5899f0d2dcdc678cf21a6521ad7588cf5abee16294d122e4346140b243246a8ce2f011f24bc296ee296ff171aa7c8f56a2d5422bc7ca845aac22145abe54a3da588ba05f64fd7323ef91090a30d416322d4f968c5aaee8fe6e9642452dff0e7dc5c2d5f2b7648628c54a8c52de1a194617cb247c8a568a852242c929255894ef96b96c429f214ad11f271488916b8f91a23e5024b21a3e4b09f2d58bd2cd75a9172e46bac5f64f0a54484ac64d75a917245a22d521162d11fe3fda21b9b89521a85b3df6670a516296be480b5542244d57db1e8635cc11aa4fc5a94ec9286962d5f71716a1edaa2454a9518a1f696284a79b8c9214895abe42d662608cf4e8c116aa1119588c96088914b19192c114ab19fc5d022c43da842d61a2957318a369833f8bb242d50d7fb5d2a244308fd21a91588ff53b243099e1851218ac9b98c9b0ad5f25b202405f62248550a1a2d4679825a904648c914a1d2da43194a8c914a897c99c2969bdeca3866777c8c92122d935324eef93dabc1bc3e4de9fcdd19508a5355f6c789937404d7135809aeb52a645ed6a692235d62fb1424e88923244c97c15195aa948c8562d51a9d258cf24e33eb64d4de2d71327b43a58a123ab78c91733c678f9899bc96b525e4bd9efb8091956c89e1d3726e496d63dc2c2d4a18985abee7ecf6b8679bc7ca3aa14896c5b8a59b89bac60a45e3e97b1c3e8cf4e8fb509051421bc379737fc660aa56089f9ae8b895678a5209bcd15899e0663 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_124 : CheckedBoard 0x8001020000800080200000000000000 0x2000000000000000000000007ffe20002222aa20000000000000000 :=
  ⟨checkedBlock 9 8 17 0x3142ca042cb0c7fadc61b5c2e8a530d178090d14a608c509962be63b53258c3187036b9bc379823fd071ff134a8c518a4893a5130424a761ec3f9fec11fe83943608f73b86a5450c988d521b1b21b45c09fd2a254898959ca0f0d488af4043c84d1ecc2c552be6a6224328d5448ad52be438a323e48cdcc7c93ba587dfe464de958b90d21b3726ea890d1991722e5bad87c6aa1aaf18a2d85b13a3294b1730d5f331f22ca1ac9860d2ca5a1aaf64e2f133b897cd47f9dc7fa4e31a94183434a86d1956f0d13a0b232a944e8cc88ade330581b24618716493d192650f2af27a5ba454a1bd2d2bc8095e1742ecb523536a8d5294488988427f3d94a4dc3f87c4ecf49b95f11993bfe864656b8bc3582c91030c71f7c9054c8f944d9258b5d2a29452cb4448af528bc215f23f54a2948ccb50314a46c6ad26b630d013560f530ba4348910aa5a98248188552913278e9644a89d40c2ebe4a240d12c9186474a244b5d02295a2a113a4054a1c46a848d4d8a518694d192c51872d1878f12f4892f4c4a18ad979eea70d1123247e993133795f174a8a525464c3444895618c7911324db071aa899793cee414828cd45cc914b0517cbe06fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_125 : CheckedBoard 0x8001020000800080000008000000000 0x2000000000000000000000007ffe20002222aa20200000000000000 :=
  ⟨checkedBlock 9 8 17 0x649fcb735c6486d5b917192b7a984ccd8cc3f8c9838829fc6bbf5822746f0914a86581b246492f6bbecda2442453242b14ee245a2c318a316a63f43b8d54ab24649397ebe736355191823e4fd368eec93ed871314a868cd818b520b3d7c89d1aa7140c529862d606304798d91c8b986fb1791b09d20a6d8386560d4c60c4c8c87d5a889add122d583171821fc5e434d510d4256a43583538b8652743ea2e82b05869523e4d6a61792126e4fcb739898af20e41e828bce636f91530cb0d4eade4145acfe2e2548cc744ec158703648809743e52a7120e45d8a354868449d9aa5d4a9131c46a9135b985f227432c74a581b24388a5902819078d9b58658bed221f3371f24de1b7b23f1b10231432c15f32f1f23ec60a0616d037c9952ac36b98c7c98640ca78772f83fd4d1f60b0c99adcb6192950d1619fcb716a8d9135b9176091c7c9bee620640e1a3319268cc4898c9192138b8c92148ba5586c113a2d4b723f17648a16aa269632464d4c64a263e5af3b9b94c649822558a4ecb72ae315f21be765bb248bbec86886a0eb1648c96b8d73546a90d16f6f8d8b72da6ec922612512b57c93523b131aa2952f15f6f82c6c8dbed0353162224d13ecd75ad0cc64b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_126 : CheckedBoard 0x8001020000800080000000000000000 0x2000000000000000000000007ffe20002222aa20200008000000000 :=
  ⟨checkedBlock 10 10 17 0x324b51922d50a214c9a5c5c1642b46901688cc369194342321a951834b648956bc0c4e8961823ca85223e55a1923da84648c16188934a44649fe324a6b54a8f920b2721a415827cbfcb71fe3fe7e5b8cd4145aadea63248d104f74b1ff370d73c86abe5033049d649037d8fb3243559a8d97b0cda3f1123e4ee33450ad47ca14619531871d838c9818c919a608c58e89118ac97cb0ec640dae3b8685ad6c7c8f92956a234318f452a14931312a198b1162688cd1a434d7192b531c0dfe3144b0c54a87ca54448ee616493f18c36d8df6910530fa4498df2b56a9bc5a9fe325862348cbfc97922b700c899055bb0c23819432d45318ac309d0ac648de325fe8d1fe538988561c34324f6618a51fe7b93844c0464ab466b0d1b033b8ff4144b16aad14a7ca45a25f26e58c8b994d18f8d11f22b1f23248fc358a6f8390720b2f192f94848392b41193178d8a5234414a58bc0460902c9a18408d1829f7171324151a7707b468c535502184897cb24358c1105469de1a0c2c57cc744490d1fafb368c1354608fb4a9031712af91e8a11f23e542d50e2c530a45862747ca54238c9b193726f631f295346a6631f22569645c7ca5f3761c6c469220767b18af9649ab33298469ec3063a7c98c8c8f9838c10c29abe5921ecf98ed4c68dac8087cd4ede26f5350e7218c809927b192c134696ff107434d131862a72f93ec5f3b153378f9358c92035d29e3e6e7390f7272d9014742d82dc35fe61b06963ec5a98c53178c91aa1dcb72709c5e26af14235480a85fe5b8c91924eb0464be48292952c914a96c64895a592f7d9ed861d8b516cb71a247c1f2973b649117d88696c2dc6488c4c26c32961ed73ca96e44586539f93b16ad713260c3447daa32672f934486a0a31486c74d71aecd23e3fdaf9321a6290d9c99b632024bd1f23b0711d838be1b4ba98ff1aa15a843e56ea5ad62641c64a5425a952e6d5af9195ce5f395ee366f21a41df20a2ff8983d24424a0e3fd131139e9123260f539c99af91863e522d11396c619054edae355071626b90735cf69586becc6194951fe18cda475f2b516a436222b4cd7c87cc760a19a254a625449989ecf97fac48092f7d8fb19a3ecfc8cc761a3244abe43d92a9d82b0c5a83d4487c992b53183e434ff414f92dade067f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_127 : CheckedBoard 0x8001020080000080000000000000000 0x2000000000000000000000007ffe200022a2aa20000000000000000 :=
  ⟨checkedBlock 9 9 18 0x35461a7247d4352c6c8ea124e452c755e14c2da749cc1e1a54cd57ca048f8ff52c8085e4f13273a187325f5f1f24362f4b9994f22e45daa86d2e26c707cc242a9352c6161cd317cc342c616fd56b44568ad8584526a81c243785f0b5288923a84c2c6291d52bfccf408ff2c43cc247fbf4a568c64898f90e67f8683463e73638a51fe3f49aa455a52b448e87b868a545d0353c2d9ace60be379ae26c78ca3449489466064650d3e4ce29481c94cd0cd8dcb450a2213a274d6898b85b2748ea84891423f8bc19e7e334a12067d52c5c66be682284508fe294cef996a047f8fad18088ec0c8923a4743ea9486b3e0647483c248e90167c34a630d0d3585368a84298406830724e67a84b636a74ea0f204c3d9f331464b7031fe4352d7cb455ab511d3f9a218f1d0c70123a30e033d23a8d7c90b0678198cd16786aa0263838f94e452c8fdfc8090268d0e2e4ec1a36b99c7d8e7325e18e9627a2d6e71d08d47543192f8a12d225cf4378ce898fc0d4a19488a24224c68191f40433c0c40ceacf41d4233cf2810a581b1d3a4cc449257cc0c81b1c50c5a85e2245399a0452b462e4cd8f014cc14568fa1c485238b1162cf23aaac1c86cc41987d1ec868828f8ccb639ab4414fa894e90d4887d2648e9421bd1250612d52322759f050fa4c903285832460e0ea14c693ea759f0d21a314d64c88ea3e14dfb4b11f5a9bd1317408d510a818473991320e8fb0c7f0737ea26af9e99e44c899219e9f44495346d5e1948fd750ac311247d5e42c5c30d1b8e93d1cc9ea055e424fec51869686acd49ec7e26fd31a85f2c9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_128 : CheckedBoard 0x8001020008000080000000000000000 0x2000000000000000000000007ffe2000a2a2aa20000000000000000 :=
  ⟨checkedBlock 10 9 18 0x7d8b51f307a5b3cb5c5c7db1c8e8c97f91914b971f34f232cb8c98fbfc648b516a6d7c8b51226124e3b68b3c7ea1668c1ea63e4b53f4131f262a534f8b8fb02d8e5b0c92d8a5689ec528f9a78b5182408a17cb247c8993bb562e234a10adfe264648fb1924f11a99869dc5696a2d736d1678fd26f0b16ad1838a518242d6af90fd7cb24688612445aa64eecf18a5a90b324ef07358ad0ad7f922c916a1f6c91921647a8d869dc5a8776785530b44f63316a3e592192f9345424a8951a24a8913263e7f1f2c50f9164fa4a91c4a89d158953464e2859a3b19e284c57c8c53686f07e914a93ea6404a3a54913b8a1ce4469227714244a3e324913b8775f18a2266a3269620a271d8c9254913b8c519a3b8fe6c1395b118c9254913bd1e2e244254e22064e15ce4cd1224c9dc648c91a281449014b462b25f218a34489b153a8914228696f917c5cd624464865468c50ed22771424059ad13db0c41450ac5a27c9051f32f1a2fb838fb8f8cf14ad11428cc1c7d8957c8951faa168ce45090d7dab45051940c7441c4c9c502c92384a8c38c8d123e82be542142816491c508cf14aad68bec5e1bc7c9644d5f63e48cb454a6aab43fd02c91d862b2462a0a284ea30d9227aa186a043789256a549e30c5292a68a844d60264896fb14a294d12547228464bece2231a2216f9227363e592294d1329ac688d18c8f946440b248d1129391a33a58c9294508a158b45f628465186392342b87ba18d63e4674b192528a1142b168bee9e2f0e23793941460902828589016195687191f27150856a551a404fd415f71f8b8c9204d110d5687ca351d82832c35929911233e1a33da29d16352df6953b8a112a750ee42d53212235822b6161beb737203055086b0bc8d415fe284509d562a52264c8751ee0ad5639cc5893357525678b51ec3d87b09a6f9a879356a28d4c8fb0ea38b2464b052211a4b21ab514b6aa45f21d449c9eb52647c8ea4143ac6666a1142224a14eb0c49c86a2e32ce53ab1688891bc30886cb489a1ad5a989c44a0a4169f17112224de44c5cc589bd9f0d142d1a990520ac12262f390a9c9d6a44468af72d7d9aaad1aa3e5827da452a3ecc13e43fc9144ea63db558e530de2d440a32a51aa99a98c720e29513638737ca84b226af9276a1c147c84d1c56a3e5424e8772747ca848d178a12cb0ccf1a21ac5aa866a4745a9a24158e2b6082d4ee5b22e6898f4b3da960220e3153a508c1263433bc3441c8fbfc3e87d838ee5d6287b8091b2123fc83e6e97130534690757cfa47c8f9f49e91d4f4e2c561830b16135305e154a71750be59230c619ec30b1c7c8f91f3076a91d1f27b52883be59e3e4c11aa30d2935a4e234939acc227974679c66e3fc7b23632a118a315023553711a9dc7d0711a184e30d7cb252263 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_129 : CheckedBoard 0x8001020000000080000000000000000 0x2000000000000000000000007ffe2000aaa2aa20000000000000000 :=
  ⟨checkedBlock 9 9 17 0x810c63b93c3fa060be6796cee3e416e3a81448f41ac924360622440b14be1943d9c47d8e2572061b49695d2a3bc9c2f902c527860902951aa40c0cfec9112368892550d408c51eca58ee819c47d8573da549ed70b627a1a0fc492028142c7d8c92d8fb16d02898186b0d3051f6be91f20f272227f9db252a9d089808d73e435d9e7c94c7c89e42c8e8cf869f32509e13ca25d21a33c72853a90b20f1d6b96c8e929678cf0de4f7c8852262e674089a8cf81c152aa10d10df050e6409d4838f940b25fa21a3e63a6ba056a21433a059a4447d2232d21642e0e40cca1951b2352d9a90388c145a91a19e4456b2d3290b19e5165a65b08732360f0d0e61ecfa49d0316c13e76234de7326a5bcf92dad49f93fb9a323e9fe1a5847cc143f86d0e33327ad65ac92327e8c9073678738292d6493d033f9d4378f920e530ca7f465927ea452a27e858e47d8754259e81111678913687f4d460c5d92325422847d93b6091983b24608c13f9d60a7e86542c9386d50cfe3053124b256a9524a0f64362ec90da27c452a2d4fb44450bf5023f47e9d5a27d4e8b516a2d63a8286323e869cc4f350ee0feb54a87f46c44914cac4889fa4348290542b5c916784064aa3a22b522e5aa54809621d61ad14e9212344e9d481a1acf2062157b40cbe43480a52b567a0542b9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_130 : CheckedBoard 0x208001020000000802000000000000000 0x2000000000000000000000007ffe20002222a2a0000000000000000 :=
  ⟨checkedBlock 9 8 15 0x204a6a3a5924e18dfed713a0ef0d5a85aa9ea1434528b14d5fe51d633fd6f2b2c8b113acf6bc142c4918b8a53fc7fc74915b8b516a9d67c646891f8499e3443a8b1475ff1133d1a2a4d70641b8cf6b8fa7129a2f0ea3449796e6d529ae4f19e898cf7f8d51aaa51f63a45c9fa6ad533e024244eb3dae5b226555fe2a63a33e022dcea234754059a475a91919f4f27247d424661aff16e54919a99cc2970e5fc689ab8711a5a944c38a560d55fe294ff14b83a7cac678e24ac5a98dfe2dc97c7497b345b9825fcd167bfc8e7516f9aa8e50dfed782d2c7f96e29480aa452adc86294b716e929ae43c39013344a88cc52dc678f933c6a88ef6315ae43a58b142ccf14a295ae35e1a446028d1626b88152880c5ccf118a514b01202d721ad6320bc2dadc0ece61632b2c92f23b2b5be1e0a6f24e2024d54a58c9c809113e94a58c4daa2653d163110a913ad7869012864fe1ad75ac4c6b9352533f1af535ac259e49d3933e5efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_131 : CheckedBoard 0x208001020000000800020000000000000 0x2000000000000000000000007ffe20002222a2a2000000000000000 :=
  ⟨checkedBlock 7 8 12 0x24ab50bf8b84b244de415ff5b1055496af9031c04de44c6f7d9398594b23f051af0b7c863122245826f7fa9444905688f21853d1f652905421423ec752162da4ed711950c760aa56088d07c9aa4a45d722a489d2e3a53dae4308905959ea68d2824c5af0b529325b5a8a947448b54888a98ead57ecf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_132 : CheckedBoard 0x208001020000000800200000000000000 0x2000000000000000000000007ffe20002222a2a2020000000000000 :=
  ⟨checkedBlock 8 10 18 0x68c34588a584bfc1d56e335621bc67b461a2a4cf80a34319ae2dc7913a319d4d71988d0b17f89d3a8d13cb3c66be42dcc62c44eb3cb73ad2c8e5bcd714a998c1b792b31495ac5fe4256e3449516ea967c64858d511242e52a58e94d66c94548ff60c342c59e3fc54b3ea629495b0435d62cf45cc64bd9f60c8ec856f871fe3fe563448bac452adcea6b846452965fe6354c5f4b378b12dc86dcc5b98e6f1f2284f9378a3944791826f0b73797e565924a495f267b5cb7051427c91d12b09434f9588d522e1a47c8d27166aa436a756e43437c74476225b8ea2c5a29d0c644cde1bca9468ff2e4ea2c5229567afc4960a42c82a348298d82284b111a284608688dac131c14cd37bfd4b3724e444549bc9912280a95aa2c45fae43fc250113a2a6722342e6a69d6ba13051723a933588b15152fab89991356e8eb132c359efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_133 : CheckedBoard 0x208001020000000800000000000000000 0x2000000000000000000000007ffe20002222a2a2220000000000000 :=
  ⟨checkedBlock 10 9 16 0x2d4409f2b114acf17e7c85a92cd77f8cf4dc67c045a8b55292a4b158a514ab550486a0a2956b3719e2c49a354691cafe166f1f22d4762fd222d56b245024158eb72164c8d726489a95024145ac05a2570d52e59e3eccf488b22841c8b550b5c3fc7fb154a29452be452bfca794acf6b895285226f1224c8fc408bf48ade160fa1f5225a9dc8120a234ee3546292b46c2cde214810e59e5ba943e9057f8d720b257c9aa3149152a5496431ae6a9052d44cac4d53789d16af916a2323f2330537a9452a0ad57f89113280ad482866c15f2b18b9054049113a2960a1be4a591122757247455142a8a334b528b5245326d0e24685aa5e5460a8d528b511b134c9dd9e404c722e258cf809239b2c2296022952233d0511b1d13250a44da41480a33651b5032710a1f48229522284829193451a2fcd2593691916a8d16aa140bfd6e332d646482d44f93549641468c643fd178c86d93a345f9478c83ba962e4b1f62e91d4e43e8ceff49d1a2945a8b54cc045fa447e3fd1d24e1dd4b012bd4c40a4e35d1a274fe406a62952714a29502d71f680d4cae15c52c9c2d5327f25dad9e2d4bf23a33dff2b1fe50a4452a325fc04528a56392c5292b1f3015a86d3e60a29452b1c976b1015a850a44da7c90d11da090db9c9d9f535b84c3a8ae6a86f2960a3ec528d12c86f2565bc2495ae56a295f6436786f3561620a24498a3aa5589bc3ed72849092e4562d485c149ac26922a441501529be3acf0cdb99054c90114b0519abf23a7f5498eb7258b12fc7d9198e9824761640480afc408b93689d52bec8ec15ab1714224632494ce58d0516a4740e82d6c688d1256a54691d5adccb623a889014468295ae57ecf14a8288ca944b14a47452b3d0236e1d6a4741d53ab923a6a8dacd5fade4e235091a219c469257e4e943051521427520b2b5cad4489051d49888186c74428a72a63acd5a8f91521f4b31d2fa219d57eb723a475f252cea16c218c53ad2e0a4166e16cc122ea111a2349cc74b62d49b9173790cea25651d8a6f11a3054f3733c140df1d469555ac4632464590b6b726e2b8852045b286750de6795c15a2a516a52d452834d282938c5a6c760a2fcb57c85cad54a152cf86b55fe16c9e93d2973580a3b3f1524054b5abe47c949142b91f21b4a180ad4888b99c8b580bedaa16a4668f113e63a3ed2b13a2c583252657d9f61acf23a264529198e9d56a33d7e2fcb518a4c56aa516acf7c8cf86bfc628428f92089e1d4fa4723ab194b8f93d4649f92c75529bd6a50c6a93b3f132355724319a679fd7eb78994724a495424149924af920aa5589bc5a94a2d48ed1ca0905a3a970e51c808c25cc5491d86d1e3251d192dad42c5554355114a5ac66e7053793f27f2911a4645b5287f2867d58c143f89f99458c45530d7db3c5a8de5491d23b052ae6720ab59134acde21495944829f70e5b1422d4814ae0b3752bfdae63 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_134 : CheckedBoard 0x200000008001020000000800200000000000000 0x2000000000000000000000207ffe20002222a2a0000000000000000 :=
  ⟨checkedBlock 9 9 16 0x41553192ab8a921cac7c90947505639193e435dfb2b2567c91929b2bbb9a5055484aa94d55cc3c848a544a326bcbc5290521ec75497e46482a5e87a942561285b056241460c2c8d11952aa59244c80a9487ac247e56b121a3f63ec17cc5c52ad22974d5491f7c9191625b162fb2790d233056388ca94a394a7521b0f1622bc58afc52a358e44c6954b548e8acc3dfa47cc3c3c68982fd2390143e86f98b90518e3444ab1d2b58c948bc6454a8e8495e3549e1a248a1eb163bee167b14286a26244878a5334563f450c24cda49052f8f4649a65629c9794e4ca849e1f3530ca6497e6914a1851b2260b1907b202296766f828d55082eb54bf4891d27b3b2e64061e0c452986328d2590544c6acc593170f6429aa5097e4f54894c3ca78cd4345fd16d7050c22bc8e3f61f0b1f2528754697e3e43d922cd294b2414a1262b992c9154c5c7c8a18589922e4cc3c34afd9a1d54a4f6884892b3aa848d1f2534ea4eeb629b054648292373a79bc8c9423349111225a347ca84e24648b8d24665ea53e6164147c8f289a6c3c8683dcad0f01844942285230f1425938d2d8eb71624357e2fc7b17e2548e6b9bc7d549052a5f21ae6892ab10ea548a937ae44de426894f4d4d17da96a63f47e89554afc528fd3788d20abf14a54e3a2e60a6f5494524f39415a31913a2a45fa3a395ca270d8b8c912a2a491a9bec48afc2951a245a24c8fb21b35152c91f668a94648fb52909ac91ea6294899aeb1858cc6885290d8490d3eb244e9e5625c8c98b92ceecf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_135 : CheckedBoard 0x200000008001020000000800000000000000000 0x2000000000000000000000207ffe20002222a2a0200000000000000 :=
  ⟨checkedBlock 10 8 17 0x1372166f0c98ba16b70f91aabf8b96e2a43f0a9122d55fc5c9e7b1329f93f3b937265f2324588a19fa04405aa4fd92f98b87da145abe59e5b0a51f36b5b90f3790b33c2fc7ca7f17378d716a9916aa567a046496b1930b22f3f37a54b6152bf43c6a9274a8bf2c4a5be45fa562e2d440a459e5b3d88c6a9132584bcb92b0ef1310a4b678910e232abd6e47c5f1aa7cc4c878bf9714a488912f919258c92849193b3c34467c648edcc4154b2723e4654aaf8baded635cd120a8b92b495a2a5095528d73c91d0971321ad75a8d545c958d586d84b75787c9a2a535d0b5d20a3e4de1f22159eb114aafc78d558c35e1e3f4f9a79bc82a9ecf9588ec65052630f1623255ebf8bce4579316491717297b459e5bc9e1614eb509e33c5fb24b221a9547517c3aa4648b13156b0914e548328772d9428cac60a1531708d17e558b8bf858f4468a12098f456a8b71a245cf94696e610ee434f91f2d58b85b13d6f4b5a917142648815bd2d8aaf18a0c4c26485b8b7209551eabd272d8f91a22bdf2771523a94d9dc5c8b8eab7a5837b1c95a2e45d2f31e721b4638c758a34c930abc174859f28badcc232696b58790518e31cea3f59231dab0b7da9444c7d3ed622a42390b2d83d379275fac61a284b71523c8b7508af142b79e8c915f0f959040b2b1aa98ebf152896a89512a68a84639fafb528a925e434b7a5b258a9114a2fc9e11a57c3d8e16a8116a508955f912d51a28cac4246fea586aa32af878dc879a22de02b394b89cee2e45c80a34638e33f21a2958e45c68d35630520a8b8b7878af86be65ecd3d91f44c8c91f23a2961f7725e5c48454b254b3b1522a5ae46454a54a793f9ba1ef952854b1dab0b2028ba1e43c87b1c578de434adabe1e5fc5daa4fcbf43c43c5490d62abcee2a67f2f649ec4459a20289aa4548d15391d3e55e5c8cc5f86a94b0f578549be267b23a3797e87c2c86b0e32454cbc5e2153f0f668c361f3b8b87b2e44c97212d4d52c3c9e47480cbd730c25c8468dc30abd4b0f63adcd643 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_136 : CheckedBoard 0x20008001020080000800000000000000000 0x2000000000000000200000207ffe20002222a2a0000000000000000 :=
  ⟨checkedBlock 9 9 15 0xbf33c6a97e879cc6aa123557e87dc4528c918a4697f7d399a4879fc95afe2d4bfa58bf2d5326789ea1a84b24bfb892152c428e645d5e1cd4ec919abfa28af2fcd22fca391dbe8d55fc84fe63192528a5678528bf90b3ec63546aae692324991aa3f4995f8d56490c7cabee229446b3c42b244fd718e8a548c445a91b14a7337a1f018c87e94a679cc43ce61b4379cd7e404d5648a533cafb18ac53885a58c918d5e5f3488d25621ab144466be4c60bab53dafca48b508e7e58daa1f4668b5258bdf30f3faa48795e234a716a471121867e2462e6f1f30f2192533490a945f8912194b2fdf317198b91f2af0c23e486434ea33602202f933cb19217c99e3dc38af07aa98c963296af3fad4a58a722ec51f435552699f8d522ec52192b57b245a99a334a97c8f92e4febf31857b2433e3245c5e2d4793a9926f242334997c83f932ff9fc3cd6812221bcd546542474a7b0e53c793492918a94c8463a3be61ec7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_137 : CheckedBoard 0x20008001020000000800000000000000000 0x2000000000000000200000207ffe2000a222a2a0000000000000000 :=
  ⟨checkedBlock 10 9 19 0xb51222757e630bf23a2d602712185fa1ab11f6a94889d2d4fa7b17e0debf0b681a2a244ad2a5a8a91bc2d8bf1625b3dd1c63c05f62a71196cc44aa7a2c43797267405f65a545484a95aa945296a16a33225312945a94a2b2d854a54a53989d15eb515e4443e9bc694643ecfcda464588d21ce322097c7ebed4aa91f6549194885b23a7d3f582811223154a608a73046a9827d868c1296129531b247e8a9152c515e2aed59e9397e98d92315255a8fd1fa8d1fad525612aa91590d29215cbf6f05e2a42f1f21a29582a2c74c6c921a8091d21ab0cad92b5a5be43d96a17c3d8893fa84b55489917f0f17e7b4a82b256548ae95299256a757c3c504fd57afc9883d3366a54ad5f229ca11f226b1d3f90f3ead450ae67e22e2d61a434b5074be18b0da4aa49c9432a41f56a7b86a545c49e90d0df3d3297d523f4a95f91f2a4a5952c50fa755791d21aa72bd6af91020d229e7652e2e45df2222431f4de4c98c308fa279ed523e486ced450f62a6762a682d75acfc8c88d47c46c5e1a275fac1649175c44cbe450a04948bf0e435a49171fa64dc5829514221ad74a8af5487916a7cabc378fe1fc37a469695119328b53b9845fac6a91aa3ca32cd21949142cd1f277086a9199ec64a92215f21821bd7e4d6570d3f52a264ee735888929e4ecfc7ecac98ca4318952d8955392137a531923a7e91762917465631329d9193986f3db143eac5524f462be52ac92c63f4b130462a2e37d2c31a15f245c7cabd02a11012f9172022f9ec336aea191d224a19a98df24f5190cab193d4dc4cc05ae475118c98d52b552bfc3e9251f6d79a97225b250ca35d623dbec39a6552524648c90f8c2889f4398393e8736487b2521cb5df6b12849c894cae4a7dae52a434888a948ac42443a90b0d4a8734eafc3fc54cad015ca85aa1dc9d0991991a12cb7a560cc86ac458cdc58cac866f162fb31aa43d87b2361a9521a1b52a1f2390ee2c4e24dcf923a3bb5ca4a548e8e285218b14dcfea921a9d318b67d202404ea1fe248d64752180a35522353ab95a8bf1f67ce2c7d992474ff3e458c957e3548ea3572a9162324648c988bed522c43ac446a9f52a9d7e8b9242b5182fd1ae3ec8e8408d622b52188916b6316afb0fb5c8c91f4474eeb9888fb11a4ad118ead6024331919232b939aa43ed177ea554acf0cf6b9921f65f26eb1c745298a2956a1aeb57d91d3ee6e5fcd48ea4a2d4c59fc85521225897ed5639252e44a8af92972b10b98bb54549722e4489115faa59e1ec8babd62fb18e2e47da962e7f8af1f65f18e2bd2aa558a84549372958ac97e87b284a9cac508a93bbec7d8b55fcdc2fd2a2fec210c4aa84af7d83dc456ac91aac28b51dc488ef7d1225bcee21cb57e354beb113b1ab611ae997d9422a43ba543b9371de22d75a854927292b53ec648955490cc6264b67d5f8bf26e4e6c62d4a12dcac9b92142bfd72cf26a1f5922fe8a3243d8653fac4588ca2c44a932435fa4467ae5f62aa275f6b13feba1b48eafd2b23a2fdaab95acfc58aba1ae6491167a556a3249cade2b93b67dcc4a8ce48afdf6c1868b53f4c91824adfa1ecfb6a858b543db159295058afdaac7848fd2d46796c628955a8b121ab5b99bca38a9bd93f15e9296b931525790cc628458a72952d4b6bf17e3246aafe12515475a93528ac1bf4b5c36562baa8c3653371921bc548bf28b1750b24cf7e8b592d05f30b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_138 : CheckedBoard 0x2000000000008001020000000800200000000000000 0x2000000000000000200020207ffe20002222a2a0000000000000000 :=
  ⟨checkedBlock 10 9 20 0x4dc968b1b7bec32448592fbb78c94ec5b2332f938d52564c562592332f61cbf57c5c539523244c88d2fd2ac1588b997ef96a901216415a24e5f2a114e4248baa61a2a4538b30d14f199b90d14a315f3872d87d5fb242bee62bd7ed531bfc8f90d648a58d88514a296ba464a1a8aa43449512b2f52b044754a1f582b1292354c6bf95880e1c828b132482992a9b7cec5c9fe334589933b6ac3fd631b54db48fa824acfb1f797a7854b2676fd17e65c868a5a6e1dfe325f7198b92b21a4adae46458ae441562d7cf90510d58b5c86cef1e4b5177ddbc7eaba3f6e68dbfe166f142649173457e28454afc8cc446a891324de5f8756898f31368d522e80b246a93554afdf22a46890190a1634632a152adc5291f5f8fb1f7971932b1631f2323f48cce5f62ff2f4f2db8b3791714b1f21a4359247c4a9f48c962a9528c53c85285126452d8d8aa913752b4456435393548c94e5350d628fd58cdf2f2b1922a456152a5325fa2fcd17cc6c8e91d4b495a5466b45423148e98a67468f92821bd4a4caa44a89552b048488d198a58cabc829059db2ea0afd92054d8e574b12a3e542bf6a98c548d523a1e4539461a80b25f2132b112a57afd824b7f8c94647ca9f8726245c52b463222ef964d2c6a9a2214c91f2cd548c94eafd6e3e4869f2b1232a52bd7f1923262efb85e4c3f4b1bc9724c46ac05f64670e324bf0a9405f62ba792b3ee3e46464cac64c6c64bec588b123afc8d96b1f2ac91952d2e564c46ac05f76f256589f71f3188286f549f2315926320b170fa415321f4579d454a659235446b4447233975289129aa48c93e464bf696a911958d4ac11190ad4a3e582b10f9548fd3543f5f2b11f2a923afcde2fc538f94a92d54b241d50560ac4972b1927c9a221ac12bcc6324f9232435278b98c8e20aa9153173443e8af6a98d7f437f8853546aa24a50c98d8c91934b1e51b8687d8fbe43e5422fca50a58c8bf7c8ce56d131d6e324415a2346328b98c688d18cadc52868c65fe4251b8b91c5495d515ab95a9e6f28e8b92d25b5745c8b9314163268dbcc6fb85ddc648f93169619aa95f9171f245e7a45da34b22ebf20b5b8687d1aa950c15292f8ec163e31c828b14a9052ac343c8a548b4484a3a3c94a2bc48a12717c8d73fcc2a5e3151aa50a97fb560a29d172622548ba354a45c52b456eff8c8ff23a978ff4bc66a90af86be5934b0c920b19539054ee12234094ca2945e32496c509a29d9241562c115258a45fe3fc2c8be2e3246bc341924665f0dc3bfc2963317cb8f93256e6f1423546aabd622c454d344a9621bdab491a2797f8d50d19aaa56ebf958f920a2561b2f2ff1720aa78956887d23486b562e256cd5bafe86858bf12a14ad1b08a5a38fd0830b488c76bac48ca424361615ea554b25f67b0956491d3fe0a414951419cb44828a58ec2e321ff052645b9a2a5809470ea9d202a911a2e53b37a95f61d43aac42fc37ae60a3edaaa91a2488d75c8911fa86bfcd7588751627b4ea547da0a3ec5bcd5521b5a2a51d858a346b94a3ec7dd152a6f212415fed11fe35d622a5aa3fc7d4e9042350a4660a3edaa2fc3a9226bac52a2e464aa43ab453b490c27e875688b924445d7eff35d5243452b453a6d26e4f480c1486be6371d318a917e9108d82952d710a2157234468a3a6baa5623ec46b454a354c14c8cc5c8d1474849f76320ad7588d122f1d5298ceecf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_139 : CheckedBoard 0x8001020000000800200000000000000 0x2000000000002000200020207ffe20002222a2a0000000000000000 :=
  ⟨checkedBlock 10 10 17 0xa5264bb9930915225562d70d50eaa558bec7d8fb869091a21d55ea5828a117e6d20231c80abe1ea511154a25aa294a4ac45287757c3c84afd922c458afcc908d21ad111ac7878cd5fcedf3171f22a44cabd1a1527d1525789560a64579d592284f9132a911a2363222ec95490568abc5388d2560a7eb054aff17e2fcf9968a92bc50afe5609154b1c4a95ebf8b888abe161f482984c721a9a8af2866216487c44c182882b35f3171aa9d911849ae3f4d521f177dc2c4689d9884c89960a3460afd2a16552ff588c1256c513d60be482b4443d62fb15e3442be2e2f80a354a4045f98243eb21dc350b21a2946b8c526a54a9828952327c8cc548d55655f0f0fabf7f8f9466172b649ec978bf668bf7f9058b850a9c66a661a284a592901292212c96289152a84bf3190516230afc868695fa44829aac95494d0f44c8266567187875469051c57ecd19aa568886c24911f23e61a4edaaa122e7c8a543676434a13aa358eb716e3446716ee62c45898c578ff12a329ed625ba647c8b98587cd3dfed1878ff16f718c8a52130d2321fe95bb96c7f94e1f2ff52562434a6bfd5e2bc54be56f0f1f24249daa4f787648af0f9415323455eff132b73c8a91f241553491a2af1fe4eadd7e2fcaf0f986a0aff152449f2d5030afd522648d08d5faa51233454a9c46a65f2b71f62bd927c8af3d96ea58b92c649057d86314a6bc16360bf2c52a754042a64e162950bf9cb463280bfc2a5f624f25324fb7ea443f5621728d324da4ca962e22f0d22e2a60292c149389d3262e1d482c9e4abfb3b3ca5846a6a294de2941be76a964cae0a424c70d1bb9212b777b786a98252ac58efb14a414fb5490f1f6d5105958d1428c72334f8ea945290d21319076fb4ab056243460a948c92b44662a9649bc35ca518f1d2562bda2fd58888d1d2b6a90d2424372f6f0ca29487b4482c6562c77d9ee16434869430c7195390d0c94161a1d6332b58b0494905908a71fa538630c6a7a1cae32a50de11c6aabc4aafd923146494d53c95b258b0118b195286f35512a911a3595e2566f58b445482c656bf60810d5e2966e5fcac264d180e8cc6777f882c7c64c8482a4b1b19a43c8cbfd0b7e89909d92afc8e8615c9bc3e85ca9452593260b2b05f9fe0a415936717e488bf162fd2323357e2846f10525c3d4b6b95901202bf4aeced1222474fd24ad52163451f88a34508f67987887a9a2c5190fa8d276a10f64ee42650de87b465656c650b2a121ed12571985a960ac75b8fb42c92a1a437068592c7da5e3451d2344156243662fb1623f682c942c64c9f1e3fd0bb398d9f63 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_140 : CheckedBoard 0x2000000000008001020000000800000000000000000 0x2000000000000000200020207ffe20002222a2a0200000000000000 :=
  ⟨checkedBlock 10 10 20 0x16f17e3fcfebb84c5fd8c4e45bd5460afe7f7356c2a642adcdca69112fd6e4f65e63c4147ebe50dc9cdc57a82bf17e7e8ce57c5c5f95eb7648fd14a2bc1f1bcb1cde7a44b25231f21a434ded726a2fe4e2fcfebb97b1525c8d55f8ff3fd2c6f8fab7011ae2bc6f0fe579abb133e6e32468a3eaf1fb2713a2fe022bc9523ef964bfc47466c7df22d49168adc5c93acf22e51dfe4e64e37a6e51c8bce519bb8a16791734537a48ac5895e2bcd57f8b967a1261e022bc3db35091ff01a48af232b3a6eff15d37e7d2722e3fc5cb3e1a80ce4579726e414f64646acdc7b7fcbcb63450d2cec98f95248cddc5bd5edf1720b2f1929b95e3f87f1a47cabc64adcd5bb8b916a7f6797f1f317232465fb772326ab3e923e47cdc482905aaa965eff0c1198ff3f6ee2559e182fda48cfcbc9e964251d21ad717e6b9122d45a9dc434b6956090552c3e901335a25b20a675290115216e1b4d6a90520ab524f21474938a18696c5490d2d9fd9eff29a404af5299f2f0b5809013f5a2b7b1cac8b92767886d54608cd6b10d7fb3e6e1aaa3c5d7e4352b24f8719abf0bf668855295e2964f171224064f2f099285922752b5b88c90593e7caa9178ccfee62466eff2d87ce7c3fe2f3f14a2d85298a6716d4e67cdc574315e29464be4378a5b192b1911abe96ed17f895bfe2e63c828a0aa72e6b89168bfc9585b6890d8bdfee63e52b05b9053e92a5b95bff0e19c7c91f2564f7f92b8b8ff27457adc8e37d2f261f23262e4145a88562c0480c65fe2c48badc688d18cbfe4e5b2de4464e2a52b2332f1a2a4c9dfe2d47fc147f9bc7c92782c362f73ad8810cc6896c9584ae0ad12da947ea4495893a567eb44f92d89d3fbfc1530db9b5d9f1b22e4ad2724f4724eff2d91b4ecff379394646f14a3249592d7fbe48eb061a45c64bfe325bbb8d724e4721aae9052930d9396d9e344b92bc8e8a54742a5ae4654bb1c98a99f98e6f31e34450b55fe4667e5251d2459e5b9b8a107b8e9923e47b6aabc2d63ab919e33caf1aa33da355868af32633635fc2c86aea16c48d1c84b249899317bb90d46c86c1496a6eb1c2d2f6b8c7242d1d8e76fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_141 : CheckedBoard 0x8001020000000800000000000000000 0x2000000000002000200020207ffe20002222a2a0200000000000000 :=
  ⟨checkedBlock 10 9 18 0x2d45ac2c5f2164f52f42e1e9bcec4948d85b5c11754c055e3457240440a9c21495db60ad13690f1f44ec5eae2bc8c919232fd29630c1656951821ed9ad118af95088ccf49a9f24448bcf6034b1a2a6c3c4490f2334d9591b0ce46e9a19b2fa5a1f2b2564ae1fa36890f13a5f20223dde2f05202405ae19e32405f32d5abfc2fc5fc16564ac5a959d1a644c4b595a9c5490f5a8912d54f6b09acad6b098690f5345a9dc43d6a8fbe6024fc5f9d457941bf91f14a3fe7a3fe8ab5a5881294b97dc04c38ffa58ff0b6893e60a1f31f5fcac809012af0d988b5204489315793dad8af2fcd24c52b0d7f8f956caeaaf0d29a2d5f22bcae94d5790c9ad5e1b7b9dc3e2e52d0524e2be0a294892be96294b91ddf70116a4c61a1b466a4aa557c3c8794e2bd0512b7c8cd4c90f54ad4a18690120a7ccae3eff979171f22d57f2b2445290d4c92f15f0f5a89cd8c57c3d7f2518e2457284bee16d52428c8b5131629faa93e5ae3e6121f50d579194048090b8cb1462941356c6204c12160a1f452c14a08c518aaf87c05532b17e4ac7b12ac15392729ca95a87b2230b35453b04bf15230498aa54eaf14b95a3e4c55e609a6ba16ac11025085b3556b6316a5f84c3447cfd26ea75490d608a95f896aa496a956af97f8b5082548c11aa993690aff10520af95a89560a946a939878a560a4442a122d48100c2d5027c9445a94a857f86d294bf9396c6a8d53688290987ad582184879f54aaf1271ff7b16a5b8c88942486a72ff878a52d5f6678bb24959ae35c4356929b3b4261e2943aabe972b828b90d72dbec6b8a52770f35d6b2f0657dd1c9f8b95f884a770f212d7978a5a38ac9593a488495f3056b973492ba304a392b5ac15ae9917e35c60c26564bc82b5d2b2ff46af8590d2e53f2322365f4b3ec878b55290d6388790f86ad450afdaa17f4582884a0486aa592af1922bc868bf578788d21ad1218c911a68c3ef6346373b1222fe5616c52bed2f2645fabe0a3ec7d9f46ad24af64c9e2eb110d628c7435aa2155b2260a1b496a1a917c94d07d868a58cbfc688a5a6abc6a87d5290d7c92c19af91f3492d8a521ad5578f920a465fe4355f7f879645787d2ba2e295f23fc90a94548ffb1cfc95cc4f987c04238e28684161e2f285a2755a88914e3fc692527b9fc348283fc35aa5aaa422ea1086a9142c50b6b57fbe5923e47c8f93e9fc58c7f93c349659aa928444a757eb7127488fb6b87f88d3ee02b91929110b4de4a58b5d522d4911aa6116a4688d7e8ac5b8d75a8a91fed14288d2a9051af0b234fdba95c6491926ed10ea2d602235a2477f885bec64a55ae6d5285ccc46a8a50eb0d4a83aa95a3270fb82b5d4249cac9aa4ad27828bf889d47dc048c895588b52543e414889faa97db5c7d8ca3edaa911a246bfcfe46c4690b7fd8c488a17fd242a6922d4111fb499394998c5ca390549e560ea54942d113a27572b57fafc52a164850b6bbeccecf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_142 : CheckedBoard 0x8001020080800010000000000000000 0x2000000000000000000000007ffe20002222aaa0000000000000000 :=
  ⟨checkedBlock 9 9 14 0x8d152474596a911324435924f62a440a24351762b25220ce7d5a98c2f8c314a3f1a24296461b251a4c82d08aa5404879646197e30c8526684c360e44c62b0d4a9d0fa62a649e3e488a323441982786e1ea14290f4ea947c9867d339ac62a5644c89cae1e47505122d55f8d552c6491d5fc0cbe18a3e90a9119299378c914282a14997c8a127448a2f0f11d3791f2862f1920a48a07073454a0665f8d52325f0b261b247fd6ca58b90581a7512730a14e8c51524141c896492111cb20ec5f066878bea521e529cc5293f0768561a068d2321f4c6414b5355528922e1781314273198398c354a247f9f61e9d338a50ca6f18630e1e2f07a294ce2d552891422a90f1550a22468d2c2cc0c8b859808ff68a154a8d219ec07b0d4e89d6a89fc3c466063f45105fcee3a2d9fa34648d14690d0e31d4467e6d2244cbe58640c39cac4e9121467ec90861e4893194318a7918a46a873f6191318a3147ed6d432b39c3dfe3148190c5f98b1119254b54468c96abe5227f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_143 : CheckedBoard 0x8001020080800000000000000000000 0x2000000000000000000000007ffe20002222aab0000000000000000 :=
  ⟨checkedBlock 10 9 17 0x6721f1319a7919a209ec3e5226688d0cd28a0a7f0fe6b7f87f1868190e36650f22d512509245f91224532730ff5a8a51fa85508b50f6569050dc6930cfe65468ff11a1cd5510a8bc3d9a44d1756be439a9522592023fd6a3fc334de4348bc3d86850cd7f901299fd1a4ec61c14a51fcb55085fc0c215866f1fa45d7e73488ec3995a3345a86f7ea850a0ca45c5d5f90d50be5222943797ecd20a2fc971b14d124f11a3f8f615a890f92e85d2ca846ab24e63448c9033469a8941c8ea962fe4a1c442a84f62144f8388f85d8ea250782a743e42c86787a15420a18699d1a1ec7f64b5441c3dc3c989078e975420dc8d9bc32a141951317f333d99d1a43d1313cfefd618c311982bfc988de1960ad51aa20aff5f974448d29d11904d033d8c3359290f61131d9fb0c3782fa74a7033f86f0ca452521bd131d0598986b8dc04868d21a3460a46a659a274331ec449055f8893789d0d2259924f19cd656cf6c31124c8c9138a13265e1bc993f9cc26482b342e992ad39c0cfa1fcc92248990d45c3e6076319d1a0ba9590f6ac4c2fcca1955b033f94c6a90f2e85125a5d1f26908a2e91126af934b3458a157e44c83bf4298533895322ef932c35927348aa44688d3d8d523482afc1f49e6f1fa2086513c86afe7e13e0e6b04b3248699d1a4fcfe7b618d517e324d30d3f444c0655437b5437c46a7070c94e9ec893987b0fe991fa2648e8aa41e0a8d86889325ab3b0de4690586b3464889b5443daa356627386a44a61ac869ec3fad645cf7130ca45c7a1bd121ad323250d21a3494522c30a2828032aa5087d64d4c54daa64d348790d1a5255f8bf44d9317488d51926918705448a14c9cc64851286a64346a97f17899092270f112324e64348d48b5666537c88d44c828fec30915f852c15427325a215fa4920a428c3509174151a30c509cd230d21e29632848bf2b446ad61a22623676857e852cae0aff688c34145352253091648cd5f848b248bafea64145f93566d4c4ca570d37844c1489b244e7321a828de4157e2350d6686f4ac5f98ac92b4e67f11a6487fc14529432b2b47fa0ac9a5905379ee066d0c2414515f9011f417880a3acd2193f1f35f44cfeff5a8790ce4748799dfeb5528ff10f4059a4c4fab510fb188aa521e43cc3828671cd42a96a86529452c44d109e09a5d3982ebf4988afbf67af91fa1953941df32d6a98aa10de1b6621faa13f92b212ff1318387314cafd16261ce126f20e4f50da19fdf21cd8ac94883c83e9e4e6cd0e6414fac54c9052249a9198288e2db2464a4419ce65f9051aa4347b61b2419592194c98890782afcfe24a7d4caa53a63 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_144 : CheckedBoard 0x80008001020000800000080000000000000 0x2000000000000000000000007ffe2000a222aaa0000000000000000 :=
  ⟨checkedBlock 9 8 19 0x52a8452a0a22a9a2459247262fb0ff1ff054a9053edaa2453164aa48292b16b014695108b4b8c8cd2bc2db15f241462be462c34528a6a1af9468a54cabc52932bb99310339b793c8c94a7318a2be5a3fee64344fa58e73b15257e1b1b276fb648f91ff0125a8497ea58ff4c61a2d6032b20252bedaa2453f20a4a89598be4988c91932b86a3446aa27dc6562631aa3555d258d526446194a111acd1221f592951ff19318a11fa2359ad52988111a4a89118f45254c629b55122b442c748097e2356a0d26754b54f62a51111a5a850aa4c5969112229126b014e5f6d521a3547d2444a8fa354a66d548631aa3eaa4e6c99889518a35a420b24abf54319222b52822a73d2c462ab5f62356ad518ac9528fd1aab527a8f89527e254c643549313988d1ab3d272fda0b25f31315e5290d3548fa32a52584361ef99d88d43c5f88d8790d25b5446a76b13d8d51ec12d5e950c9249dcb6414670bf10f54e2cbb90f23b77b5a44be2a498a355ed51fa848962a47ca348911a234ee235539757b24a62630d2049f8b63f49640442a845ad2cbf3d969b5b54506bef98990f21ac9182325022d27b0521a7c92121b056a8911ab3164aa4509132b4a564c64e73320a41672568c57c91d0ff33c1492be562142628b55151b809f31d14a3fd2a3fcfb33c159303 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_145 : CheckedBoard 0x80008001020000800002000000000000000 0x2000000000000000000000007ffe2000a222aaa0080000000000000 :=
  ⟨checkedBlock 9 8 16 0x1cd130e61ce668996c80c3c414e62d47319a8e96e26215132261cd0b2b0b6314d1899052bce7012b6963f49d98e1eff0bf57a3a3e4c7808ff33857a847daa4e62d4af13f989314955e2be763d16a43ca10af40ad67a44c04578af15e1317e5b87a972b10249487a844aab57e14a296770f7d9ce862fc468bf88cb439a3e9abec96880afc80bfc8615a952dcfc5156a2d5f64aa948096af9898af26221c3c1cd5ea1222428af4048d638af15ea140afc578d22246d1c4a921ad666d50b65f8ff0854085b0ee5495f4b46c64408ff54afcb220462a064854a8d23e2188d4d468c7cb6a185b34479304a5a5c14408b61f88d0f227439bf54a812a55e1822a5136118b198fbec548d51ff4d469131ab054cafe024c44eb444ea94549125913a4b076318890ecb273262434b25b13b7d89d1ab2112a4351a850991faa5202f9508855f9cc92ac2354031ab21afabe8616c6a8775f21a50ab24346a9466343998bca19334ea965bd9a1e450e7641642951a266952993994b1fe254e6cd2191e1e234998ee46442a0b437f96ca691942531af8d511b0db391908e44bfc7f8f90e50a43502a12b2525fe8da18d550e770f2864ec432a61efb33b0ca1a3a16dfa11e1e2bc5a96c578c7a7ced2115e9d8a5a5cac61a6630c8c9fb138e99c57931286bf1fa86c6486bed862bc6890d8cb0e670f18ead4687320a63cec89d2c7f8474c439bfd5230c9d9316187c61bfc3992f618bc7b0f1fe3fd338799c889190249db1dfe7d91aad4a8c31fe469056893b7dcd45f8bf848c766ab532b1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_146 : CheckedBoard 0x80008001020000800000000000000000000 0x2000000000000000000000007ffe2000a222aaa2080000000000000 :=
  ⟨checkedBlock 10 9 17 0x2fc530e27318a1cd523052a14c7e9823e5aa11c46692c14a9cd020866b14d1ac91121946497c978332a44898a4f6493f21a97e2c877b20243449d4b0157c6df624486a3489c0454891988d521b1d29f0157c6c829016690d4a8fb24e66945225790d7e1aa314fb4885d4aa94335224a8fb3258a990914286641452a445e3fc2c9051fe52ce4ce852f8fb2555e8d2d8c51ab132637f0d54b48097e62435f2bf17e3061a62d2ca6214951225112a2884ad2c4a9fafb608c944a0486a0222448be4e232552991023444a9754f142908d128903192a89514281142857ea942650a0c9205aa42a4488a65f22048ea15823449919281448cc528fd29452923191221aaa514b8587d0cba3f452d6c87be5024344aa944e8919dbf592254578817ea9486a4252e1f297d89c8091243d4a4147c90d6aa044aca48ca944e891b7bf59212af90e2335a28913a86a057e4b3988511acd1042350ad112a1aac95487713a7921ad14687e9146486709d22c51422858a8510d8790f13a3c8fc5f2d8c50c23150a255530d21a3420448c9450b343ba1e9586a667e6d1424947fc661e465922744ec3c208af2330f80bf47d9948790aa112218a32c3cfb33a350246482c9c8c89c2fbec3b9f6678190128446c15a2a51fa96a0a44c8e2941c4988958f91d22c91927ecb6be2444c89164c361e3f424532cd5fbe4d6c315f2bf398d8910f2c30c31dcfcbe3344a88d2aaa458ad57e2d4469867908d1fa44662945055d649e4668a560a461e47421d0c48d2c469537c89560afc909311aa234a2466e6ff5289abfc7fce5830f578618917c8878d447606c506b43528a51f2c130d32ff11a6892b30c7eabf137c89121a9960abc2bc891f532bf2d8618a5878d51f244c8190362a87735296c40b4664c3c5e23444b547eff3381e8f2a520a4157e52a746494a3e4278a5578c921b1d60c9c64aa5327d1823c8589c48e4348c919828f92db048c893d246d00e1a6aafd92192ff33866a94f921a02f3cabd4a17e4f36d0e1e951f642592344368a1054ce34532a513d508ff64be5861946aac58e2844a8955291d50bfd82910b643ca18a18c91913a66a84fb878bc389821659a5f618d55489d23a20240484d6c6a9d6aa057e89398c31aa7d1f63357e8d0da324f231cfa5f0fa275861fe911fe3f50d1035327b0cdb3f2363fc46c0491a1a262447f9228d6489910f9d90d0361be464891334be12ac92449e3fc8cc4d8e11a236e2978951763230e4b438791b11b8197cc77da94d663 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_147 : CheckedBoard 0x88001020000c00000000000000000000 0x2000000000000000000080007ffe2000a222aaa0000000000000000 :=
  ⟨checkedBlock 9 9 17 0x11f23282b4494c4c324fa344829e4629f4b6344829033733c0c818c54848cc4e6e2068d198d123b29091819f2c923a2559280c14b6770763e44e26482b46862851d20ac547e067312a80919164255022f0d2404916393d27a957cb147cb0e1e3f47eb0487b54c309a464c305e6d2ea447c88180a6466a254240cf9112fd20644c6501648c5404828c552e6a50d5f174958c95f336270f0c52563280b242be02202404faaf20682b167a8d11a23446c15a22351d81ad4ee24466a42819e48083f48a3444c649ddf268abc808a14883f46b1cd66318a648c918268d4cc611a8918ad72566493d20ac53edbe063e52d2662646482877b7b043268621446a04664e54d18b0911b1d2323163ac923e4ab5cb6154448666339c0c468af5a86d0c346c060ad12064053a4146346b1e9618a8f8a152c3991cc7530638092d3446bb1e3f4308f8e6c97c90168c4ebe464958c2344469b56a3455e3998c262304b59a98c98a522d4c68d7c943405a31322652c8988d68d0cc6c3879ec8c95a3151b6091923218caf82d4c6aa7713958c31924f48139cec488918e8f25a89130c508a161cc5fa630a1398af334c60e6c14cb144e656314af1124ed9b5f318a10c71b9485a91f19e362d4af9d98ea68d7c91911982a76464af4ecc75318a7e93b18cc5276fd18b01878914a633136390112236c64a123e4d61eb50c65dcc18090f61c15a24bc958c38dc644ac6399cd782a3434482ac482b0d1a30c829f58a314e630cd7358ac464671426d488c71923267e2366f111232f6291d3244ac15821f4895a98e066f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_148 : CheckedBoard 0x88001020010800000000000000000000 0x2000000000000000000080007ffe2000a262aaa0000000000000000 :=
  ⟨checkedBlock 8 8 17 0x9911a9d94c569327312b032261aa289ce7644c8d4c92c4ab0c6aa524c87d2bca2a7652ca5c0c3fb0e52c0a542fd32d521eaf87f2348ca278fae93b30d1990a161a192c0a5481ad4a1b561230c46cedfa7b18e34446b1c688c9575aa1dd6b0d3f626435865f11a4359a1fd6a3168d12250c8d4a9312870d7eafc95895c35faa123a4aec2a1a06b5948648a13d8cd289cc9b86f21e953d8951fa812a35319a51398bf12a7b10a51a1cac5690a3db1e761cc2a57e50a5436c743f91acd4cbe44343f51a3f4a73b10d19a8d87a662632499232cd3f4434a14cc4d86464869198ed2cf9266073f0e61ccde1cdfa0ca3887f1f91921f4915eb52fe524ee0b0d28682bf52a41532c1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_149 : CheckedBoard 0x88001420000800000000000000000000 0x2000000000000000000080007ffe2000b262aaa0000000000000000 :=
  ⟨checkedBlock 9 8 16 0x109142811428288294ba690593cacf6415322121ee42c91f2426972b1924ae971b31d4c3d9420fe4b6f6c920a5f9f32b31d0c425923f431a8418c96d4df2c98db0c39a8616a4d49ad0462dace72b27266846b24bfa6c6c87ae232431cee3711282234c9a6c7df3011324e55da68bf265052a24e4a8a7337555f29898ea612a234ee9121e1749f994939dd927f24e3f662af17e47cbf64a021dcbf0ee3f9a43f662af0fe2a47f1b4d36b0fe1fd522a4ee5fb0d1a1313361e7f2bd2a4ac3691f7cb247ca85226312a2543890f4abe44acc5921ed5913331509ce8617e9527a5fbe464aaa4c6965f8964fc9687f9b88d5fbe48fa9a194bf3991fa59ecc75313232464c3cbf3d92b43c3992d8797e43cbf266ba47c64d4e12f911ac0cc4c7439dc343f88d11abf4c85f4883b83fc3cc62343dab676325330d1121ec8950bf55221eb8caca587b37c345497f114a86b2864b52a2fe02996391b1523f9dc3d861a448964889256fd5f90f21e4c6376713d908c98dd4c64cdebe6317e1fca22fc7f1423fa54913189521e43cc67f468891fb2b0ad878895f9ccf73b21a66969388911233727aaf87fa18c54f69f0f4697350a65f2242b6a549ea5a11d2dafd0c9dbf41ec1bd2a5b6187f3158ea10630ad5218e724353912a348692f921123717ca76a9218f921b4b1f261274b6c92965484315b111444487f868895498c325f25bafad67f13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_150 : CheckedBoard 0x88001020000800000000000000000000 0x2000000000000000000080007ffe6000b262aaa0000000000000000 :=
  ⟨checkedBlock 10 10 20 0x1fcc511243439c9d82950e6a90fd6085fb044357e95314e612a12b195f98a7329a049f8ee29a343148490321269464b2c14e88c8d25ac0d1210d3f90362be52a2bc9fa8643489a5cf48690d8f8f94acb64f4890fa3c94b628c54ac3e864de067f18a3f9ad1a194a197e9510d255830523a3bb1532630e68994b15b2d14243c6bb0687059590f15f2b54cbf14c0cc99629cc4eb042f87f328c589cfc628fa50c7d9390f0a68114316cbf12b1da853b6087f6298c6295f17e5560c14e695286256c218c2768689abc578a243a5857a8753938c27786886cac86d0c5a8be52d3b1311322619d2d8a7329652e562fca5c3c4e8bf3e83ec3ebb0da18ad274828632fe1a9539d3421a260fc9d34cfd5244c1f56a57d8a284c1152c52d52a2d5126316a517c9050dab514d1b53ac525e44e2250c4a95b295344c8ee2f895315425b0b516d1a33868732569d0beb525ec582d2e067b1f24495f26ec54fec652c9b83ec37264dec72121a1f4c9cc58b1f3f88d18b6357860d2ca9151a582b4c5534d20b399587caa454c7454c1636254254d2a90ce2da44314c64349121a95548ad25672f921a1c47c91a6754a724e431aa462a649331899191f2c51f244ab484a652912a4bc95d36f69b9310da6929a91256321b43da6431ad49554c349592a2d51260c16061b46341482aa2c12764c8a905a952262fa666240c31a22a97cb143153244ab4e66f202335123f66232487cc446663119f8cd0cd1fb0f3dc6480c7da21dc7b102910ca53632232c540a746083eaf8c58c91987a546893d43e7e19319544a6a5b0f3d8c910b190ca1967e464cea91dcbe8d2a643da21ec648993687b6896e7e1ccafc1464a6582a121e3244ac3e62bf8689bd444c8bf35c66c7d2b2d17e8fca5f22842f8a5cc5931116350be4474f60f68d50865649375f8a1152948c126542c935d2a4bc1929f97e9b191933762c344d4275932f2f850c9c3244eb5e9b1f4490d21a4670a9560c1486a323e6aa2351114248c7d0d8eb3606192808c97ccc425592152d1808955b6323248190364c7eb64644aa758305232808d117f017cb34969926baf63bbf6363247c9dc80901548a9324b0cd52a2a48125a43c4598a348788d98a75fa3f47ea3331152f96291d0955fbe59a284c11f2324da3e4c295142159354452afd102889110bc88c66627cb14889f2cdb898c2a6626b8a9648d1324bf4e89ebe42a662c92858a43c9a8f2f966a642fe6e50c40f2a95192c1286f986ca626c3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_151 : CheckedBoard 0x400008001022000800000000000000000000 0x2000000000000000000080087ffe2000a222aaa0000000000000000 :=
  ⟨checkedBlock 9 7 19 0xbf4649ca325f91b83d7c8090f29a0e8ccbc90a3244488e151b83b143f901af901245920f68550b544697e10a32662c5122cd9989913331132cd899dc82a6252d0f2975321f3126e23437dee1e3253754c546f6431e9312ab63105a9ce5279786f2bfa319d63adc1ca6ac658c73299313fafe1a21f319a931354afa1e57ccd5fc34929076abf67e17f0d21a4c9dc8790d2fcd657c42ae23b99cf73f1aa2362232485192d58693940643311aa82a26662fc4489164b54a98bf27a7487a1a2845fc36be232a0c46a73f0c97eb570789937272a7d4c80a25311aa4bcc92fcbe13ca994ca9d6e0f0d276648fd5f87110aa136913358daa41bca5408c54f4c141cbf17e17e333f868cd1830594839a945fb34628c53f8cd5fa6454c14548a54a51a244a54a5924457e53d1f829bc4343f90d26a8fd2d53194688d19aa911a9d5f8fea61bca92524044cb150da590d82b265f031524f48da7654c40d7e6e4dd32c506142bf542225922aa9aa447b2657ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_152 : CheckedBoard 0x8001022000800000000000000000000 0x2000000000000000000480087ffe2000a222aaa0000000000000000 :=
  ⟨checkedBlock 10 9 18 0x10708d359ec839a4326761b4549ec7e2fc3db24912073127a8c97e3fbba5f3520223503452024057f2515583a3241d25328a95f8c12968395d5887f46ca4839829929a49e0e4bc83cc6ea4f47b9a8bf4fc8fa7f63b58c124f079bced920cb3d6ba542fc329fca9468650ca1160f0d14a4647f26b1f7dd8d2229446afc5291ba6c0d0d8096711a3ed4332cfc9a9290fe50e5e9d9faced187b349d9ae2048693fa687d31c1c40a95222bc66c0c408914e90d0ce6d0f69d9d83ba45333f09197a94ca4bc369dc9fa1a40c9dc34da6f2943d92f1b47d9ed52489fc868fe4fd771f4868433ec1c3e9ed529925e47cf65290d0fe1fdf63f2d886891319ccde95648c91229e8911ee32811dc1fdf64de3219c34919409fc409be9a244954cc0c43486965922961f2146b144a8bf21f3b988650fc4aca67e23e49d332669d1fd349fca42793123e8dd34c62046ba5653770919f9317dcee1a204a693f9da349568bf432431aee6f0ff372940df3d4ab060646ca92364f294c1132234e301688890c12244494d5f8a125f2783a32c920f0f4ac84a489962a324d4c56b88933c0cb38a580b44e62a423267548a957a348787d2a4de4850f5f90f4c9cc46d3b378850ce57873c798e1e0731ee76952bd930715e2a8c91dc3fd1686c18690d3142fb5c468f64dcfe3f1f650cbc1f4ac9fd9232464c448788d8899321838cd1f63393b8794ba99ed12a917e818da1fc9a9a4548fb3987350b249dacf0f3da553b0521241e0a1ec368733d98c989273d9fd9243cc9263351319aa5432a7e27e7f0699f87f16a55921ee1e2244486d10d639fa44898494ab249fad70f19243d1219c629fe7e90cecc627b07496531123e3253383c15521dc64a541f495648df0513218cde1dd92888bf0e2255522548799d0b293dcfc648ee2343da5676234772be2a495649ee5243c531f63ed1a771926d97cc44088106b9793b88a349086f4de6295548a13ecafc7c7dc9437873097d65f66f5486f494ef290a8cfdf649d7f114893f2d6999bc1ce764fcc599cbca893bacc161f0786b544c94a14b1b80880aa455e6e5467695378398ba912730d0e69cb543795f548a5448a914a998091f6bc1435442b5c4ed2214c244c6436aaa41450ac5378d557cdd423343289c9b4e620439cecfe0df297e9350ff0d0e71b4a47e8a98686512c86dec3c88b350cafd1690d289bc99668fd23e1fe1a4a43b8e31b37b343fa65aa91122414fe122a966c057e27a2e9c45c4319c4af9f61a18c7d509bc3ea04a510d27a639a86f0de1bdaa7b226772263ea44379133b93c46d05838aac6c4898c90c14de735490d1c543608a9abebf2761be2224437c449dc15531f20b033fa543f83f8e6916aa25925ed63054c36531320e868c910b05298cd0ca40a5489318fd5a44ac367f3b1323f5822593b142511524ed0d42c14de2657f19b133f854c1c4a8cf6f226255699d9133fc6cc612a731326512a2f91b31b44ac91b44dfca1b162d86925494bf4c51d8d131984868c917cac8c9288ec98c36673db384ac4c83a270d0a93d9318693394a84839e67f5f0d54c8d50fe1fd533d9d8989124f61b5f0869fec73f8f93f26a80a7f3b90e3e1ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_153 : CheckedBoard 0x8001020000800000000000000000000 0x2000000000000000000080087ffe2020a222aaa0000000000000000 :=
  ⟨checkedBlock 7 10 13 0x2d46698e284e641caf1ce670f21e336be0c70f2028ead51a62a946b9212d51a2bc3c91ac7628d72bca58ec509cc3986f0de9504c95d2dae4348cdae3b5320e495198eccc8ec0d630508d21a9929486a97091533f1327c89910d4ca74ee53998c52a4f910921b4b21b0f82d0c868818ea5612ac12327f18a2a4c53fabe0a2a4890de549f32b28d4ce627486a544318a47532829cc8291a62a9606c9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_154 : CheckedBoard 0x8001022008000008000000000000000 0x2000000000000000000000007ffe200022a2aaa0000000000000000 :=
  ⟨checkedBlock 8 8 16 0x46aa44b1320f731549f2c907e254d12d8d12dc6a9131b25a443a8c59099e1d4cd6887535464a45f21bc5f95c7f97e3e4752262fe6e2fcea232b9131a22d45e5f91b67cc4c1c791b0ea15e0ad11a2356363e4679d4ae532fecf0f2452a1d49111a6888990f3ac352acf3289d10f4e8d559c912652a2657e373598c30a1a8287d1b59244c6129633ce30d5a90d21a4366275668754046a8751759e44aa51a2a43e992d5315223ec1b61a43466a52f95f863329d52a77 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_155 : CheckedBoard 0x8001020008000008000000000000000 0x2000000000000000000000007ffe202022a2aaa0000000000000000 :=
  ⟨checkedBlock 10 10 18 0xa1153274ec2b32e83d8c9687d0caff64a0a33c9523446a443e8991edfe67b265641483c7c82a64d18dd2c3b9322c5a232468b3e0e4e5478c8c51f450c1c1f53a33ca15a8cd20e7d4cc3425acf4e8755ab4460a565650527192ff1222360ecf20e33e4e41c285f2cfa5e8e365b19a324fa4ad3720a4666e414b56bb3cd54a8cf1aac94887d2848696246c9ba0e4dd1b67c2dae9514233d6e911d8c91429919e95359bc93a923b8869947720e3d98ea10de6d3a89d25683d8e3a435416487b41cb56aafc5f9531f4d532464bfc87adc5f858b45427b04cb1c3ec3e165b97e622d4572328d2c6244468ec68daef60b12a3248d5490b9c89c8f2d12d5fe46ca96bc3c8088d21e9521ed1829ab4b6789509582ce47b0d711b0f2574b4a922cf16ac960d0c464679dc7cc947fb447fb1e6f3182f16e324ff1dd9c23a6e5fb1e761822f21a4e90d21a7d469dc468b720e6f24a41e3a6ba6483a560ac7859050f9508d70de512a441d1a7d8286f616330b132235f2ff1fe1f5f24a462be47cac5420fa1f5328d1522fa860a22450c94d18cadc508653e85bc1d3a415320c550d05f24a61ac995883a4f0b7d84698c68bfc7d96e1f6a93d90d21ec911acf0b6b7318ff08d6798cef671423d9fe285aa2856ec710d21e7b1faff989052fd82424828c53eaa59223446a246899a7fcc56f2ba18ad18ac90d71626f3e68231df63f47c9d5051922fd4235d122fc6699467c14fb410655887b236fd64bed528d0cf334ee324828ad22b3c328cf3a96e7d5487b0eaff33da29d1924146abe5424144520a358d538aa450a043559e77948a1324649dcc6414a11f6ad68a646092b1f623707828fd869b47e90d3eb04de3f48d1faf920ac1165fe29f051fa8d11b4721a3b9073e496c360ad7252868758cab59e435392b5aa95a99cc5a8955f8954652b1faf923b073993b35c63a1a5f2562d468bf66ef917e37c1c7e886c9d6ac13189d13afb0ea839f2a10a15aafcf641c83a9f3720ea98992b8f949c4cc74c6265533dafc285f2b56a8fd1fa8d0e27b1322d49921e431a273378713dbe44c8f6c116a43cf60ee1dd330f142b57cb55fe3446a9043bd2c68c9c6b9223b9ac468a9234767b152434f906e344923d03521f2586cac444615a9fad708d2d61e771ae6b4a81ec3c370d1a5952771522a63aa597d3a1e49e8a154b55226324e888b12061a35c9590d6bac46b4a85b09d322c4205126b16c54858c35a28398c9e91d5a91b1a3378690d84d4cae8f9878ff2166149d6a4344c96d5b2b508a59ec8688185d4c4c89df6230ea4e84a8b17ed4cde18c7d264a9a862b44721a7785bec7dc651a73679094648d0d631463a1633e572d0c6b55085a99a3b469bc508de3fce61f23b1e454a7435a64c70f5bc4c43486e5d9e4353b1a247c5e3250533656629ee962a45a8a948adcff3797e26454ac47ca32284c90c78fdad3268bfc6481d60a7cac2a9142c7142d195adc46b3c508a91f63b6490d0751a30d7ccdd1912b0521ad51f2c97f89d21a649358d9dd9e20ec91a226592325f32b5bd4ce62d47b09e8993bc3e8252d6af926e8c87516af9378f93dac4354b15490f4a8fb2a47d9ec54c74469f2d7a98f9474aea5a153834ee1f0d24eb59587dd4c5a929468a9153513e6a61b3b8ff2d42a4469d4ef4712a508548f94ac3cea4e45d46cdc549bcc6cf1aa446322344cad52d378f91ab1f20f3b63c679ff2b87ade2653 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_156 : CheckedBoard 0x8001020008001002000000000000000 0x2000000000000000000000007ffe200022a2aaa8000000000000000 :=
  ⟨checkedBlock 10 8 20 0x892847c9925b8b257d42d51925086f4d5ab0d17e8690d688b763ab43aa0e3ed8ec51861c4793269a1dc6f162b717e3190d554ee18d8e71164b5a85aa234a112550b554a10c5f913226bf3b98ed54955a18c7db1d8b9317e2354a3558e688d5346123246accc68a5f3141e1a324988433793321ec39a82f5bb545f8d599ab5f357050c754a62b048690d266b77c8d52dc3e881257356a87562c3592324ad22e64b15f630c6b475434657e4f052ac61f4bf16c4dfa2fc6b2b47ea16619dc8993d9693d50592636a91711a6acccc30a1958d54698c4686318a9d64810e16bf325aa77868a51346a89d1922fd62d58689d929f4528c66b408a50ea52a84bf688d50ee354a243cc68d3ed8e3148694b30df2a10508fdaa42c810eec52a69d8afbe666d586b243e62630c50be5fa56afc9f3918a45daa3ec618c9afc74468c56490f98b54468eead868c518a7d18a4a4b1869dc389f63557ec7888a10fa4ac5950b55f244c8131c21871178a118e71a18c922e4f626a15bb543a9f63253b1f717408fb63b146898eada58c525a5f92b2725fc4df2d514a324c53ea048ba3245d8a47c50917628b72dcac6291b13318a132486c4e863e4a1c343bb15874b08d1aabf18ac91931909a31502325f268834aa4447f91f6ac3452b445bbe6ea2843161ac921a85bec4695abf186435f63557e07d40c3452b443e2047cb54b628486b246498efb1aabf06dd46a89a408bf7c8bf6895672324ad21a42d7ef90c6c717ed1202568c5436324359230cc77ddd4868c931d8a42cc96ace68b63b79845295a10d29ab47d8783a8c336c3461875c89dc618611d83e174de7118a7d64862ac631462b0c5e31476ff18685a524ccc323a0e47b87186327035b9886117419c345c485cc666175872d21a5ae5b0f7c83794c9690c37a34879d5fad5508c524b310c962a04c77d8752b57ea918a2fc6a94b838fb4697f0d3e8c3464bf16230df635442cea425aa1d5327d3159221664b546a9ac4c8b256d347fb057f0d3b90b267191421430d648c9143010a164c341a21a7fb1450b54674b0ea56afc649fa8bbed5327 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_157 : CheckedBoard 0x8001020008000402000000000000000 0x2000000000000000000000007ffe200022a2baa8000000000000000 :=
  ⟨checkedBlock 9 8 18 0x2c416ab12d8da1f49d354bf1ea647e9056790f20ac50fd448c319a1848a8917c048893980c84296fb2331380dbd4a31439b0ca127a198551cd8689242774e8b5162619c49c87328b2b18e0ea186a04408898430d0facd11266a9464b56222047fa248c9960a45c8bb0d1326a1f60b0d8083120a7d2242190d588fb678c922480b3dfa1f54a6505e6314a5f9424ac89568650ca89259bc43c3e9bc56c9ca61f4812fd12570fa5087d295921455a2c4a119f010a132bf410ab61a1d4508de536a97ce6534569ab2119e3251d2532119efbaa92132443e62a16ac34448329aaa121a7d3a94d25c14898a5668a129b2f828a6c161b013093b23b5321a4360244d0d354b27720a4090d9887567a84da18c86853989012324646694e621ce0f0f6193520acd7da8445cb7186ff808c387a253aa921a3551f0faa14091d354da22477112154ee6f5488ea847707d0a182c7531868a16aaa4a643ca107d529dc185426d1421f4771428697c50dc70ea921e41d621b57e294af9dc389b69628444a04c21f48088987a959a0fac95490c315420ab35142d5548d5264ee53899012ab0f17e52a0a37a843790f5b8be1844163a53508c94a4a5414fa14aff44aa4264c518a8694d426d398c90aebf41ca08c921a8bafe96324552dcac2fe5616cee6b8bf83c2c52c85a85aa18499878c516d920b23ea956b131421fed54c83e94b2fd060e354a95f9ccc6f90be1d5120ecfa1f5626a82b9f45f06245e327dab44b5287d0fa2fb55320ca993ec5fd0c1f46a571523b0fa1f5aa3ecbf548d51f6a51d882a1a3347d2aac4ef33218bf21a41d05529f41390d0ee756aa64c6c7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_158 : CheckedBoard 0x8001020008000002000000000000000 0x2000000000000000000000007ffe200022a2bea8000000000000000 :=
  ⟨checkedBlock 10 9 18 0x324b710544cb733dfea90615bb448b8d1222335867ca056a184ff3c9921867ca04c7628a116aff0fd39a3a41439964998ce0287a042bb1d6e54cfb54a94528a522f01285526390d18683c04d714228419c84fa1f5077d8730ee4ce0a7d0fa83b0e1ac91f6618d10c6cf509e433c80c5d8616cc618cc30fa83b24d716e3ba0e0c6a506361c3e2e33da23da5844a947d92c388c61c59e4760f0d93ad5029d1a2328878bc9ea5a54d6a27b016abe466b4542324648c39299a5b3b8fb32443486b562e4043bc344eb45863ecc939d347d91113b391aa54df64f898e6cf21a6195a33480afca16abe4a990f2850d998cf243617d88090d1aac726886b3e5333218fb266275f64f22e335a2571f677618d14c46aa1ef989d7c648d58b90d6790d324adc5ccf2986ad2d310cd87be6264cd132de3557e35486c3c7c89c771ed2c878a186b35877b1056890f8690d54e5643cc7988bf355f26338865202415a2a11922d45ac94b6669dc2d5058092b21eb50e6195f6cf14b262c32799a3ecca649de1a21e79222cd415a217ed5639c68631c6519263905689f464a24408fb1428120a414ead13e8e48698e1e4b1325f64ac6390235c0e3f0cd958be1e711f2414de3ed8e43c68cacc7a18c9294d50fa435aacd0de3542e7320a415f20ee5b28729868c77d8cd689c42b8bf63a2e32436994890b84f359566643192514fa1f76f6790d25aad6890235c56ce4cd2be83cb49cb24e24ac64b5c56b44f92ac4c15d42285fe2fd62435aa4149596325878a121a31e1eb16b9430eeb56498e1605b4147d9554a67c04318fb838ca16c2f99e83ad46538885b254230d4d3057e193130ca1aa750fb01194b63098c6184d0c6355885b17d92324325f7294866218729839c4ef0d9390515a4349d3bb3c80a942091129b011d4fa25e43ca98753bbee270d569010fb055290f21e650cd056ab24ada4a588734a489b543ea9592434c94046a94c73829bc9a8d10ea1d4ee204e23d66afd5299 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_159 : CheckedBoard 0x8001022008000000800000000000000 0x2000000000000000000000007ffe200022a2aaaa000000000000000 :=
  ⟨checkedBlock 8 8 13 0x5a992ff19240b14a923a325fe5d19a40467c2c86a0e715a9451ad7e424c164823952bf08186b2464886296c954c04fa1d4b544a6446e0245c1e5fa814358a0e249e0e7cc3485ace36889a1b147ea327ca959226438992f95fa442f9223f48c901335f6a50fa4069b0535482905448a580cd412e0a6ac85521b46a9829a8f4809016a9cc828ca195621d4a19f701678d598aa43a9fa3143aaa4b18386560a461a8d1297d97e2947f99f17828ff5347f9057d91acf103078690724b4124a94afdf2434435fa2c4588d485984437226d7c912bfa383a8fd3ca0483875349946a83d0d2fd355f244afd2295 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_160 : CheckedBoard 0x88001020008000000800000000000000 0x2000000000000000000000007ffe202022a2aaaa000000000000000 :=
  ⟨checkedBlock 9 8 17 0x48b24294a5c3cde4311a235223247ca350b6783322e5f91746895389333928e4aef642e862d632610fa42d7e354a537b34865b26e18a244953a99aa520acf958828910ea95529be363e44c8952d46a952c97c9095cd9f2b86867d5491435a22d4b88794a8a25044c6bebf122c92d44e4f4a94d4a5caca0a1b3721b548c92a2d49899a54931202c94662e8d0f2951a8c92d532a51a25a8fd1fb412d480a1ed5468fd344b51d52a34522cf1323e88d5a895869fac189880ad44a8953096a43c9911aa931e021922dc5c87b1e2668a945a8b5aa8d1239014e4a9468a52828d296b512c754a8d148b3e86632561332b14a688a595d0c33e5b13878a53e5922c49d5f901192325324ac6aa66027d4685fbe4a5dbc52c651b20286962405aa25406294d119a46c64a233ca5264d74308d5447c96c46a8a336489512a28e4d7f138b88d314270f9648a534727530c5448c9468cc234fa236026489526505324648954048a8d5288d14ac96098c8b9aa22e638d8fd0fa68c3e264144ab4632cfd19cc192235822359f0d958cf22445c87b3d1a58a543e4434689e3e4d531a445a99a4c45f99f53122639aa662644c6488d11a26592472fcaf53202265639592ce653 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_161 : CheckedBoard 0x8001020008000000800000000000000 0x2000000000000000000000087ffe202022a2aaaa000000000000000 :=
  ⟨checkedBlock 10 9 16 0x6f0d18b6b14a7c9ac7c88d1ad296494c5485b28e234b65f6a8c95285314a14d22c9282b57cc4c7c8d58293116a828c91fa272df4b415f30d95880a94bf0ca488938c1afc36624c54ac921a26682202a51aa29a45924accd5abe62635410d930d09924b0f6a86ac3d92a523208d5ac3592c1a198c0b546c3662252494e689a95f22644c84ec91326b15a2361a82a1e736a89d0d5324fa9921e38a448c92a2d48ca34951a9092d5aa1f49964a94ab8d116ac4d7c4e6b89945cd795866d043a8996aafc8b8a998b262625495c3c54b24e6f91924747ec4c2651a2659373a390597c1cc6554648c75286aa3523474dcb593919a8d13363a390d58e563e47cd055daf866be69e4323219ab53254a4dc4a88d5492b12b0d30e4c6496c5aa3363b78f9262d19312f93752d1ebe6310d648c97c8fd2d46a90e9e6b0b645c4e2446b8d51ae99ad8d464ac66ba275f0813351a2a430a54ba354d14ca944a8cd152a54690d505924ddaa4ac95a544cb5c68c644cb24a0e1edf0731d4c4899a324726b89512a71122435625290d21a992947b390c552b348620a16a52a64896490cd73337c2c13268a94d5488a9448d514a35522fd0fa488a9bee1a8d2d84344cdee6f0b0fd32522332d624452b247ca3672192913096c864650921b1d21a37c5c42448c76962c4a520a3aa54913790d294912dcac22e8d0ded78292b1856b1b1924656a3e4b54a8790f27d21a7ea33171f2b5468a9355231316a3ca1e4146121ea5ad52a1f480d2ca9468d148d0cc625480c5c4e92a254730d0a57e8954344ad2c730f0d74a9130521a448ad4c94ac9162688ad548990d2435624353250c96fb4a994859054850d21f0ba187d26ad7a98c90fa435931721e435aa99c18573548090d589f6da4045292a4047ea548afb20264840a55f27d20299a08b12642e9014c8b13eaa48690d56a54588b14e8a5202991627d548cc868a93e98cca8d398fd29ec1a344c972204825ae9615a913090c4a88d1aa3a828a912aac91c4e9921c49946c2c648d18cdac72254ad10d3eea627616c92789d11b1921a2760afb1f6125923263a4713a35cca434388fa3edaeb146c2c6bdac4e324868e452aa458a0a3244ccd61a1f5f28d15289198c9192810f29512a8cc5c96739989a8e62b48695a4e9d41bc2c666758ec1428b55528d1522786f0de548e6ad1d51a13c8d58a546a9124344a90d8ecd5331aa4aa82734686aad64d5f68d11ac954a64a6cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_162 : CheckedBoard 0x8001020008000400000000000000000 0x2000000000000000000000007ffe200022a2aaaa800000000000000 :=
  ⟨checkedBlock 10 8 17 0x64a8440592618c36786f21e1120282bec80b343f6027d528fd1aa7e85ea550c5c1a8532a90d2162de2f1318d550c33a8b756cd4284a614d9243d5ad52f93d203410a2650a9c8445e6b0132ab47e90182865202ad4161a7d6785cb550520a5087d1d8c354ca48fd2236da98a131d5430942d532c3464a0a43486b5505b990d2c66e325331424a61ad5267055bcae0e5547d8764062efd2b41a8d7405fa568cc3786a14c509bcea1d55ab70a9953aa9fe2182b0d12186ff0de1a8fb54d864b1fa4ae627d52aa4618762e4678fd61bec9d8da2fdff0d8b8d523286bfd0b958c314a41d0b6191c4ca172b14a4c587172590f232ff287470de6086f6acac678d335162354589827d958fb28467c662efd1aa958b17e88bac4589959e54c58933678a161d1e0f0d21a7f9058b9076ac44ea43c9a953183358690d465fecf22e33e1a5fb555a41482b04102fb20a1c6526586b3dae9506f44e1e3041f66e8c917264ca0cb3312a3d1724b1f64165e4644c9114ac1cda1f58212d4a471321c90735d4241d725f37c2c5f9fa4151d6091952bfd6241c3e86f3abf47f9331331f88a1b0f2528b90715a195531137c643e823a845087a7d53c992aa516561f44f549153639791e1f3383c156e3f4bf28a4d4991e90b5697c37a0a20a1d65e308faa15bc1c5089588a95aac718e414c72dc64b3e6610f4a94c648c9a9afe2e254b72fc638c7324fa3244ad4d9f07c189547c508c95fc4c298d71d98e43c64afe2e7db6921227012031f101142c98998c44ad645e0245d9254c96b71fa3f66e6b8d70c6c983c2c9892a35e0a2a5aacfa087e9935314a5156f50a1f971921c45f8fc5e192bf8998c4ccd7bba6a35d0f272a10fa4e542415aa415ae4ed93070a564a2435542ad3788797c28593410bf1731c2c2256b879923542fa5a1bc4aad2025692d5240487a848bb2502b7958c92a42261e9508914d0164a8462881528c91d92b2986ab257e7d19228afd17f4b9586aafe3e3544ad04a08816a86352952c989c5c9686343463ad64acc71387a65fef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_163 : CheckedBoard 0x8001020008000000000000000000000 0x2000000000000000000000007ffe200022a2aeaa800000000000000 :=
  ⟨checkedBlock 10 10 20 0x4342a8f949c7a1b449e024047b1d528a566a84809013e4ea4ad9220485b44688d193c0450917968811e94116f456894d1025b809d4c98290b0daf9324548a1688cf31e8b0d13d7c91754c955a1ae345f22c4f95bc14228726b95a7920a30e62a166886a0450be4638c785c3c85b25aa7d0f229452882c9548c942c50adc509332b2662858617e96b0c84adc9e4149294599c2e56abc343a9864647988b442c4facf295029d13d434969d5866a8fd0c73d10b66b4466a654a4b4a393b87b0e0e31c85c5c8b8c322ecfa0c3c7e962d722e42e5647d0b1e83d1f23bb18630c64114aa5867906a72d2123f69e2e60ed53a8f92c5af051fa2944ac5b7e894ea6ba84de1aaf921ac15f8c50b982c1c86a6a4160e990ae228fd1fb05336163f43796466ac63e6270f0757ec15fe1bc3192b669217fa2f0f6aa94445fa2944f2230d5694345c4090d3f4ded78284c5056898c989312bc5e1ecf0bf7c8bf8b8cf19e3d17e41e4241c83a9543b398c5286b3a9193e42e294af1787b0cf233cc766c838ba29495ac46793252907265624ada30b3147a1a2312c5530513a344391f235318c31f2a521b7d53cd1858d18b8d17f91734431986415a2470de6195253a387e8c2f910b68862495faa51f2d595a84278c30c27e8d5f260afc67861528d11732b0862c4d11c8b17d8d13c8d5344a51a8a6fd14ac53789ea0e41d4afd1fa294da7cc2d42186715f8d11fb071866a90b30be46a8f9129722570b1fe67d8c1ab0e0a31df66f0b1318f945d52bf3ac3c2990719e53878c30c7070e2619b486b057e294f2592aa1842a97331c1e0a42c58c147967b5cfa952265490526e164c2a10ad6290782a1e6f8596722e9541433532334591f4996390568a84b389518e3a90f204c71ad058a445526f7f8d121642cea204be4ac68d14cdb1a9456aa62b5fe4ad1318f078593a2570b8791742e3249e0aa122e17e160663e4311fa961e689e56e2dcff0818e8a9289643ed4d808bf7c8a92874d0a95293b01153398289d1fea58ec5c41482c5cf98ed4d861a254a944054a2a4d7829532823ab44829534154aa937bec1c452bf52a79678750fd1db148e86d898991f680901414fafd4ea059289 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_164 : CheckedBoard 0x8001020000000008000000000000000 0x2000000000000000000000007ffe20002aa2aaa0000000000000000 :=
  ⟨checkedBlock 10 9 18 0x7c9e4c707a7c8fa30ca9b3c7b20e4343ab0e3a1ed078890d4a5f2cd0ba1f298b3e4aad5f8b94148290544b0c829f4828d6414899943a9cc399ad72434cd489110d64a67efd23f056190d21acf08a358cd298fd0e6a0c1c86b3ceb5521a12e57053e9291f435b0d6abf0ca358d10fab54645acaca641482d041961a3ed4c4161a414fb2b0fac7398ad096cd20a1cd9e7d81847e0a891f5866f21a252ff05d864349487d669fe1f6863e6267395c3d1aa915a6aa06324c642464b5464ab4e62046aaa6414c28498c84c0c7e9298390d204c954df23e43aa1e56b45fe20f095c9cc8298e358c915b3b15a6f3987c8b17e9076ac3c33cd55f99c7ea12c9319f50a3248f8fd89b54928633e91321f256a896b555aa922618cf28cb1c56b452241432a44878ad3e56248b44679058188294589ac4764147cd4c82a7e530a66b548751bc39c146b639f51aa118639a3222298a827d22244b0d9214ca1569251f486b0c6a873186751624959f131625d86c74928cf3991f61c157e1ec5b0f6691fe3d9aca123216c679a56a3246188ead4c6bf4490750c0d021fa2846234962bf3245088927f135fd3c328b9878631d486ae43a9390ea1d4e62e51b1d444bf3106382a257e1b432a62bf64b0c3a8cf3e88122214696b911d414ea2c458ca4fd0ca4755b1142e26669f41f4889466241512c35fc955244c829f43fcfa46a0a5b63a74a9854ab4c564889828c30fa2a55a30d1b0d19a47c4490d6692d86222cd3195c3891d414fa1d4630c998b0c828510a30d98b35529d142334c6404d6815f905244ad0758295a45192334c338942810e6628cd41e0ac70d119af93e98cb6344891024ed8b298d118a4357e5abe5864c57f13a46c7ca4a4359227618d17fd0c7c8c38d8897fc4cc77b1fe17f0d3fc8ea1b3b42d8620419f3b8e93c2a63a4b602ff89cfc7f8f929eff2987d324849fe5321a7fc4ce63e444bfc4499273a1cae1e31cc52162a4ae638d662c4c414a62b44f2d50f21e6b89844a04c731b346498e1f4c762831c3e261f50f669cc2a8c931cfa38a44de99 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_165 : CheckedBoard 0x8001020000000000000000000000000 0x2000000000000000000000007ffe20002aa2aaa8000000000000000 :=
  ⟨checkedBlock 10 11 20 0x3b10c82905299fe3fe021ce1a6521a41495b460642ca68a6b45fe40c3ab4653052524343ad5505adbf4e641487a0ecd639f4808c243da22d4731fe188cf133eab463833b44689053450333aa4688810732eb460ac73e84322e7ec64d156a946884f4286f066591861999c8b9198284f23b19808cd113318cccf4523207c899112187d81c749e44c898cc958c3a7d8cceff20240c87af2f9318cd54b556a0cf0f4848593b09e173992131b1cf220487b1c3390115c66866465866740ad48b9118c9e4998bf23b11232ff355863547fc66061548783b5f94b2fd1f2f8bf2bbfc61b54e61bd0517e2fcaeff218ff1fb1963aa51a890819f2c36a8ad0fa54b5413c8e8f4ce815a93d25689919a9bf46487eac5a23f505325537c87ebe60f0907a649071711ec3e1a47c8793d8185aa98292941483b2487aa64f443e4a2f1f2c92790f23b3f8bccc8e953137e9090b41e88799c6e16c7486a06755a85f47d1922e3a8678c83195f83be5925b1926f62b0c8e88a49480bfc80b545e3560e45d051196186f8091711787be431c047b1d10f1ebf5021048b9177c8f97e90382bfcda3e4ada5636c15a2a520a4161a22efd15a7ec34898ca13d8924341256fd6490f3398df243c451fa94b247ec155244cb516587bf452c15a27d4289ac14379a2344ae6a90c86a0a464d10ce16c3502434829bcdac30863445299cc9408a5194da730fd225a243c83b247f9551763afd23a83c158620b030c92fcea434ff829ccfaa946a84318ea3e8732243a8753e912cd5f9010a633867aabf51a334434de848aa1cd0b92b1cd10863fca631c4d229136a913428c74342f91785a148bb16328d24a354899cd9e3562e21446a6aff24b0d54afd5a1ff0b1fe324e6a90c32d831d8c7632444bfc9592987be47f9177cb44e63e50b86a144a5a24748a21445d0aff08b0d7cab43fd92c525a47c9ea270f4b5869291f1fb0f3e88f9f489ac70f428c922e83cb49e93564c4c57e62ff13f0eb0f2990f4490f21ec32526f838338f94cd925d8fbf42ea1647c949bd923250f3ac3552d55086f18e2d18e31c228c731a24f30f09a50c3fcc3b1c3cc6476063e5a2a152a444e484b146a9f5924148292271468330a2414fa1f46648d2c30cd220e41e96b53e8ff32483b0d430f296244be1c49f8b588945862d46185f433196c618cf0d4a13e905389cc508c541499c6461905adc3c826719a33489398a1a24ce1ccc318630e12808c31870f33cfc33b3d4246446586a13c85f314a114b2031327a256b1718619f0d3e90d488c325e734f483986324e6a11c44742f8cf3f6186aa3aa0c1cfa3896c508fa1f56a33af8c320a437067d22486a469703408fd2b4810854c43246ac1c85278894fccf0f1aa476190720b01092fd0ce2260a811d4faa113f8782f44867051988ba43ca6a139a355240c668e207ca70f2358e9d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_166 : CheckedBoard 0x28001000000800080000000000000000 0x2000000000000000000000007ffe220022222220000000000000000 :=
  ⟨checkedBlock 10 10 18 0x630ca2a44a994819e9b4488913291f25454cdc48c0c6693e224144f93b3148cb359219ac988c3466ab303398811ccaf35c1c62a022a5fa1fc5b20240d129d20e2559a41d8a434868a991b153a4350724b245ea6a404aa791ae4bcb11924e9234b869358199622324928bc92af48db144485632457994548894f8ae222244fd4c3289512b3112a896489d1122f4f8ae5e33464cc432eb6370d1124bd3a46d8a5ec049e86586b1627b1b91bf62e46c2f0da404c61f46d64a242dc1c548ee254da15249efec98387718ca1449cc808d7819173255e3244ec0d226582a645484ec462e27c5e324ca3b91121a1cd52584e2773690d23e334e2a909127c308a921cc4ba1f43313e8d124888418093f31159fc18d3e2f59a18c26c341f9641759231a7cfe1fc31a7c3692a3f4896c3360232464a2e7f388810fe8d92fb5b2532734486d2a6414a9abb249b8aa9365e27a7c2353e21a43462c9158be13e368fd22192325059ca253a5b9f9051fb630ca3f4ba27d25346730df050714a8715093f1c4df299391b0b21342e964979b59225f27379cc1f911b19691428292f39c9d1b6490d5232454aaa2e9932f27f1166c34889522a53ebd83b54978cd19b038889ac7daa3548babc44a7479a691715e818bc829034165e5847757c6e462744e93f17cc64fc9f8627f26c342370d20e4120a2f10dac9fea60fc2f83e1241f8c9fe7ea921a13529579dc2a4fe4350597a3f03648a92c335153931524f66b530d59f8731ab071ab3f2a7015ea431121ab08bfd0c3497498c05aa4f5fa4c48c8cd4a8d554966224f4a9acc5e1e1cc39912819fdae7b07b9489ad3427963a6cfc549fe2246486a7f3b22235553318b8ac87b5866b29102262a132a324f49ed65fb171e86b0b616c7e650ca40cb66f032ca437c142d93f97c461a236060779486f8289513e230d40c870718a8190d1fc88b14e6514893d2363f67ebd40c3998a98a1e194a186d4a96c7b9f8650da5b1ee07116b883a8441542284d54460e434771aaa11e4be3696d3e85 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_167 : CheckedBoard 0x8001000000800082000000000000000 0x2000000000000000000000027ffe220022222220000000000000000 :=
  ⟨checkedBlock 8 10 17 0x650a9828a991a84578f92327f15283c6e4647e962bc762744e8d554d2c098b7239f89d2327f11cc616cd53bb2447cc60ec5bc5e361fc57a3677287172d8954642bcee4be06c91e48893b2775340d9246e32446874d226c29358194f0ee1fe071d0fa5b31a591113a274a190d39a26c91aa8d4a89d142735487323e3e5439da267f3187920e47ca8cee862a45e731dd4c9d9823c91143439ac31b52c19a1c5e1e4854b23e3b2271719b0321e2df0fa1c6e470121a23420f054687cbf45b90782a361b0f2cb446095b818952461a28d3255fb7cfcbe43c4ec8c4c91f91c0c8685ec3e36633f8bd0db0d218819fce6d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_168 : CheckedBoard 0x200008001000000800080000000000000000 0x2000000000000000000000027ffe220022222222000000000000000 :=
  ⟨checkedBlock 9 9 16 0x354f91ab0723eab8f9b7a6e5650301092d71ae3e454b5e1e3246a8d57cadc64c1c6a8897c91d83c3ea62de07130ba2048d178c16b91f304a790542c0cde41c41d5e2d29e469fc649947ca044b4fe334f25843cd3e2e284469fd3f011822347a2853eb91fa0fe895eb5e1e35c21a7c578d710d3e414649fe073b13e404fe25480b55123548090d6aa269b2f9b94c35c80be4ac9f307318d5239071f2374f83c91e2e284608d7a99bc2160e254af27c4e434f98bc3c37a5e4144abe46b82d3f37299cc5489f1423cc3d0a43c91bf58243c6f0dea905f8692f0f215c3d8a246285fa5f6ba143c879939237eb04861bc7ec3cc557879276355430d20a4f8553f52a5e8a1142556a8d5112a120aa95bc0454e0e5090f48c8e9e50a274a15bb14628da4ccfd60b5ce61cc7924e1bd4249d0d64839c15ae9515b37a749e88d4de0e2990543c55e1f0715e4fcdc579218fd0c8794e021bc174e6a15cb548690f8386fad9072e4e6b7318ec648f94e84fa7464a560a27d7a435177e9193f4a18de8c9fa950b2bd6091719245dfac12262367a49df21bd7a2867f4fa2e8911a49e0a7711a284c97ca43076a83b5b91722e9f14277222355926d21e4450a47c42c3cca1e4c9a785d1e4eef90859b90f0ef05b587313e47cbb5f21a99648635bc1ca18f910e0e3f47ca7d194296f236290520b1d23a60911a8d4c43c60a85aa9f2223060b0306d42af57227c81c448191982c8c8690a21a1fd2ac91faa14f91981b05ae5b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_169 : CheckedBoard 0x8001000000800080000000000000000 0x2000000000000000000200027ffe220022222222000000000000000 :=
  ⟨checkedBlock 10 10 19 0xd10e77326b0311a325aa3243c8829f18d82446624fc64c5e274321a6b8b95be46274d135468cc47e89f13f014cc8e864442fc6468a846ab247e9423f6476b898fc9fa2e0ff5323e77b58a127d111a25118a4490118abd0f2d14e91194a642752a34482a55fa35c6f5eb0646235233048094f9acbe06531434cc86923829829168adc44d0513e344a2539184fc8c79a19059786889f29c8c4f89f918a11f3491386536d0c86a632f7e91120a415fa46b069f0ca2aa44868f23e5423e646c5222415a247606b98389d1929526af90ca898952869da69f30d12afd21a4faf41a53e7c8a121a513986332b14628c582905468878fe9d0a2734fb453232497af48692a275ae3cd0c7c8d7829053244f923b1dbc86a5f4b4e8d71e57afd20a4e8fe4144eb5c64c044e9fca618473154649fc3c90543d922ba1cd58241c9ea0f0f0a61b60e14c29c1d3e49c53255f2c904d3e4a2a12224f415a25078796b0c71727b211619788918c2c9cc609b68683a7c34b3e448634e91f49e0ef96485321f3513e82ddc7c9131f193071924a9f5430120e1fd3e50ae5aa10a5ec6520e8bc345cc051a234868c1808839b4c187c1522d15bcec488c14644ec161a3e44c9dc7ca0a4bc97c85924bd23070b25bc644289f2d69913e13ec999be44f8debd83c8c8c85b5f59248c4d8a27441d1b05247171822651a9f68860c8c47e063143f9959248c9196d1a3f6b8a918262a5460afa41c97a0f0d2e8a29113a3f96418c7f609fad715e3560e47c83a0737b18471aa8387c2d97e1e434408b641c7e5b857c1ec6c51f23e53a6690d1532f26af948d8a2a5730f15e3542d9be1e41481c8c60be4ca18d0383c04b243c609f2548c65c89d20a85689746a945221f20bad560a444c85d6a82ebe499219233e4d5608688957cc3c298d1cbc8c4e3046289987867070f9cc8299a174c14896d3ea107348df23e49e8a915221ce63a88c1c54e3a41df2538694f27e4fcc7072dc548f910cc70f898a913ad52268b91787d3c4e8616090f13b05254a8cdc4a89d91e046098e7a3069e532463061a355f24bd031f23e4c31f1f343b18f9133171f3570fcb7cd9943558a2555281c1e02304819946094cb1a06988875721a2dcbdaec918a6a8c5688950ac6b90535c958f8fc6a83f62a7cda35c919329d132818d142c1cbe27c5c8d10b31718cca6d16e6b97cfe43d2f152b70852f60ed521e5260a2a4a6b921a367627439b3464b14468ca3f22e64adc1dc80a7c4fc3daa53c4ab4446606d715e1dc7e18c86ae4d12c8d54fa860a2049513a18c9f1fa778692f81c0592c11422de4635d17428b90b28c9032389f0fac11596e9d2d8c9444c12dcfe5f0fd5c8688fc47cb791ccc3f4b27f328d53b9112442dd8b3d1820f917183031f96e651aa77649b6966b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_170 : CheckedBoard 0x8001000100000080020000000000000 0x2000000000000000000000007ffe220022a22220000000000000000 :=
  ⟨checkedBlock 8 10 15 0x21444a44689aa0c6d521522fb0771b4d124643cd136c450a3ec7db3c88a25aa354344898290f6ac7d6e8d12a145aab50fb1f7233292131c235230d34481863c748e90d82dac68c8d1a1fc638f4ded71fa2556b136088d21a37b050a2823050d63a356e9d20a4891921a6390d31e3ac10eed5808fd18e1ddaa1fac787b048690d6ab3e262a448ca53121a2fb55f6a111a43481828c15a24449186a347ea1aa1608890ba234ef016a9052464aa345a8a944b55f60b6228ea4152a18ca096c7f5ab05ae9f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_171 : CheckedBoard 0x28001000100000080000000000000000 0x2000000000000000000000007ffe220022a22220020000000000000 :=
  ⟨checkedBlock 10 10 18 0x12e9f13e24454a7e22c504554af4548b5678bd20a4e58a40a848627c27e424b49ca5aa988b14175524b612b54b94c4f8912a44fa360a7305d4f92d25a9f888cf27d7a27c251951afd18a4154227c6f21225a97548a94256b11082aa56acf2989f13e46c14e62a450c15110a95e89f13f11152274fa458282890128ad15ea74ca1f44fc14bd2a7076294c4b8c7b18c58d963142430cac746c5627450aa448d520715221cec765b46289f82a5cb65f7e99c5a8cf4e8c7508fd5cd2a1023392f25f4f37a5c6290d589b47617432895588b554c44bdc2c46905508bc858a916297978ecc62f4a928454846aa4da3b398508a16b882a447ea0aa1152b1a54df4f43c2c4689953a1fca94a90540d612525a8a982c1d42cf1224e8815a89117a9c9234f8687f5d60a34440a1aa12c5fa40cc511a24c34589a223495a7c14a190d6bc2e0e9729858a745ea22a9222c709d5e8bd46c3c5e94241463bf47ea063f49faf482c0c9e4fd8e651527f6b8bc628bd1531b0f22a51b11138a14099c549058688120b3f40e0e7517a3f47a21a7f4a8751a2270d22f433bf61f110ea6f4e87f4bd6a204c50ca8d5096c7e86516a1fd1aa927e1952ab188837ac48398ea18298cbe850812797a236062848483b20ebd2e89e9f319a140c4b91b471222369e109bc9c91780a1a19f0d42a049fa823f48d4284353c9285f4707aa3886a0a6f09e615084f0de7f1852a970de2f43f1da25221bc8d1228393f284de2451b0d124ea4bd292f440c5c9887528e41ed74f948818bc34a79314960f1187aa48390d81886c3d52b520607a229f4828b440c252e17505508a1244444819c438a052e40d6b091418785ba38b60e4448490940a220b5224457a9744a7ca6435030de3888d2c85317a1b466630c63b06d88863448630e66d38a5c8d4886f11a2f3aaa48ed5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_172 : CheckedBoard 0x8001000100000080000000000000000 0x2000000000000000000000027ffe220022a22220020000000000000 :=
  ⟨checkedBlock 10 10 17 0x8e8cf2866e44686d72229190f4444eaf59e2d4435bcc7609051430f7e8cf09c60a7c9489f13ebd40e46434633799c4a8a12870520a235fb5311a5f548814f93e0e4f47e9bd111fb078994c19f032469f21e869054353e48e0707299cc5893e4163e33c60e1c818856297b2314248d0a2a48e41467af6870f6b8639e427d1ac115231ca92861efd0bd4e92a2a4b54f9231837b0de9088d0de89338d521a1bd1b0527aa45496a9f87c1c3a9126b854c748ec1e1f13298a12631f226c72327316a94e6c828c119e548c142a449f3bd7cc63b19e1bd2a234952f8bd1828eb1c63c0dae2f48790367b5e261d523182d50d55aa0b0304898e0e8788510a8d17483a560a97c3435e0a7eb1d4210d4690d8ca3e464679de26852dd6248c5d11a4a582435fa5321a6aa725f16a50ede2345f9b90591b5c3b93988840c1dab1f4f91d41486a7c40a845e9121cc894f89f5a89f50a3487a0a2244ba7d7ac51aa68adc7e89d9f8952f4a39fa5b9111aafd2def64f10f1ca369f868fd11a9f6892321b5f2de065f12e25e863451b20b112230d4685ac358a16a9f13a27d6b431426793a27c829bd472f95129a358217b1d18f0520aa12229f7eb5ca19237e98a4fc90ad488c34468b586b0487bf5af139d833c6094d422146a9d46a88d1ca7c5090d2260a1829f88c6e3e7719e86905285fa4642353e2253b0d3f48191a235222444a8c7298ef6b203592e8c75648cc34df0520a3f5a2cf60b5e965b232464ac9035669ecf828b52545a90d9094f81a5e2249427e3b1113a6889bc0e4b050812749f5a831d3a6f82c3582304971a331435fa41454af491842a848eaa60b21246244cf1d8428854ac14b61bc344de2b20a4ec5e8ae5e971aec0a4e49d4721a955087e922952f52e5b2790d33c5e92a25d5250b5c4eebe4152e214b69131dec628549bcb78290d12a4e45ba761a5b3a84145bd8d525310a4a52a4e96d233f16a4a905142392c89db084b897828365938a7e0e33c678c1ab98cc71ae314599f8d717b3f7ec1c7e9118c8d541d420a70d20ed75a9de270b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_173 : CheckedBoard 0x8001800000000080000000000000000 0x2000000000000000000000007ffe220122a22220000000000000000 :=
  ⟨checkedBlock 10 10 20 0x7d2242d9a2444fb0509e46e06254e62746b18a4a9ce4617c398d6278287f0533f923639354ea2486895399dd820ec67877609cc44512c7388730e61cda27742a344c87f2653a274858fe0767391b052a11a993ea5c4fd0b60a063046091134a5652444490c240ca8cec3f9bd82184f67d20e42c631ec921fc7b0f641e166932a544487b0f61ed1a1ecd3114a9b61a14c278ed030c58390d21b1f20e950a67d6096c81883a550afb4088113440a5c4084e3bc043188d12e631390b3b9030d2221291a436170321641c3b95cf643431c2c3190301218892067b204fe9510140861404c1a04278fb2f8fb429de1ac54c8bd254858671bcd217cda40d0d4084f42d2a42c8ec04fac12061fc161fcf635a653a4a43da7480a049491b8e8e24a48da06324a4951830985c0d4215c1d8ff1b0ba4344093e0e3b8992168513c9750890a0a4745ec461a853e94c6089531502304813f9ac8d861b693d41434c3483a052a46d42174750fe1ad0b8388d3ba55825b4fad4688657d86546886b04828852059e5318e7b4e84c6170d17a25c8d9cc20a67c34da1a442c357a63b790d21b058590d28b352665aa1d8411cda43c973990522248cb47d3f88d96b038587f223050766f0f6b52364c90319e46c6edf0d11b4b61b3132d3c5a8973260a25c4347e444b5279ec8298273468fb2370585c1c25d250657d8414bcd442c2e227c83dca42b92d27639c1c4b9fc4ba16871125a1ec7f46a660ad14a879234468e64458ed10fb398732d57a4bd1b09e329ec2d85b8d98e6a0e62da14998590d2d482b1c609cc5a8c11c96d1a953b91d23b07232234956787113af911ad1838b52343e96a344c746c8d330550ac444a222159e3f60e31d5326b37a1891c1c41dfaa10fe284c648d3ac5224a61131111c2858a4494ce632446821ab562cc62285142678cfcd8a141ccf87bf47641c7ea330f1029712a8d8fd63889284ae2b11a3b8c71b4f942897838ec5a8a17e8972261a28450a353a3f438ad4ae639070777ea8450a1a4ea347e9039287d2d6de970d846c44a18de2852587bf45a8c54bc1c7653246449421faa11428d4f90d819ce1643464a448897a4abf4838c520e95888c591a14508cf31c5631476670976290708efd21ac94aa642f64a654c92f45ead61a2169d12ec518ea121a8597a717e9254c486c1c4349f628fb1124b234292521a648b54b897398c94eb146289d46b4532531424d49725e4be72fd41e1a12a4353f629c44a8953698a850639de624ba644bcb124a64a5a2452a7125e46a161b078889510220e952d622990994abf652637d8851323e4a20ba991f691869232166e3e48ec1c7e8fd7cd053ac520e434869c48e95086a553242a34638c931d2a4bc811f2c71022f9f2fd12a85c1d0a6f1014c8c926442912bd868838ae9594ad4d6a9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_174 : CheckedBoard 0x20008001004000000080000000000000000 0x2000000000000000000000007ffea20122a22220000000000000000 :=
  ⟨checkedBlock 9 9 14 0x9925c3546a9fcf6a92bca78b59f88e91db7cfe16325233d87cc763647d4715e8921a355433f2020de8913a2542d86a5d522a75b57c44354df0b0fd54e3e2bc9154d3b237d94c5085a8fe9910a4de1ea140899485110fe19d424890f1fdaaa92963fadea61525793549c489bd0f21dec508c95796c488b64ee1f3f1d89110715aa46a96b0f1f2368a94890b0c241c5521be47b508f95aabc3ed223e4fb1f61fbf8a91ab019b9fcc647491adc8eaa464a6252c5bad55ba7abe2e6b08628497878f921e593f96b236f912e46c7bafa171d09abe43b8d9f70f0f63561e2a6367f2791d09d13a9564c448ea8e9dc1c3387b16696216531f685d0c649f67b868c91f70b1edaa41c33a0e6b9baa4649a213a7b12f0b8689d6aadc4baf67e4747db546a84335b24445f69718b42d0225cc9868c96aadcbd2467c89516f0d2624c66b018891d92ad62e5f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_175 : CheckedBoard 0x8001004000000080000000000000000 0x2000000000000000000020007ffea20122a22220000000000000000 :=
  ⟨checkedBlock 10 10 19 0x2c61d69e6f28e8e8b521aa90ac488fe7e4454520a218e70d0ce5850258e1a1c47f3f4fa5c274d197c8c5b89d16a3b4ba1e434a12464baf44a8eaaf4f93f15e4167f27a993f13e2549fc350ab527eb78596c57873192284e64f1922f6a6af4e82a67e3f48e767b09d142a93d8af142216aaf92f53e40490a1a4e45a985f219ab521a551987c6c4a81648c2163b0f0e2356b66f5492f5b8a113a5b4bc4e8e30f9f99b1ec54937578a9878a92f48796e54c465e2bcb593cec978f7231f25a88510a4354cfc7610c57b54b595384cdc0fd5e2d49d1cd33230e6435922046726e4362291b2486434a119286b555e25486934715a90d48d7b3b2467e899218afb0c2d3e102429336aaa50f1424ca7c7c8f9648f61443d9a27ca849ba5ac99d8a1122d585abcc66b1928792e4cd1b2172f142428770f2790f10a1d84ec3cce25486a1468adcbd2d8613dcec19c6a98429a5c378c305548974756f0b9f90d21e6123a3546a8cc866b21a154d6354c2a128230a5c408814289d1533b1c4d648c7cd545b8dad49c90a254888854ec2d2ebd4f97c9b89f848f94bd0a0b51cd3e99918355221c4d51aa6b50aa4828378ec509cce2af1524353eb58585b10a5085b5aa7c174b291abe3648cf67721625c2f99243602998b89913283c3c9385f8d90d409114eb252a4144085f86a02993b98b2224360e274428ecbe530c983a364edb483e0d3e324409fa6b1054d5aa2746ac9d925a9ec6486f0d351488433d8c9133210b29f1bce61646f4e891664489c44fc9e434e621b3f9db244f89f40ad622244b5139a7a141be6f0526616504a7993113f4494de494c988c35ab0722e244889ec318f6711f65e1c463879111229f22241451838ec4c8fa9d13244488e64e2810e24f89fac90700d22d5299190e29f2221c53f071320e24edb61a27d596a94cbe97122244ac8914bc44254319b4df0d6a8d52d4f6891222f89f3f9113344fa331b2992f0e2144d69f1dce6284648994b87334ceccd4ec8d5243c97c149290d41513070ee6d0d29d053488fa971aa1ccee4450d274be265121aa4a96c18430974fa3994d2e9f5e91b1a25109f39a5c6492f88897329058d8392a70f222c93989110220473b4a7cd7070c91d9116897a41cd62344055b88d3e2e2a4648914491183c34ee7b57bec4ec688f6b72d89946c634f96355d452220be7e5a86364a473b2b62dc86e5c4a895b989c8296b3f21a1d55e9f9d96c9d921648c954df31b2989f22e4fa644fa36631927b1aa3f49d3f8d58b93b2b2c91aa27a7c80c5cc6a912e41d3ebd13a448188c27d4b8c90e31125f0119225c7644942192509ec4ba66a69d2221bc82a7d2e244ac89548a1e970ba45dfaa19f8564de53e233f83b54a99131b5491148c4f8c9838973269f88c8480aa56a40483c6c649118b9ed5e5323688880a062e3549ac3c64911808711ec773b27635512415935913a43c9dcd6224d5aa41d0fa998c4eac64495391c5d522a4735791df61f2811023191c548f942cdc6a97a5a95e4f9111aa57c1c893989f0a13260e4331bec1ea22192fd5087c8bb01152918d8a90bb1b15b54e374b869ec0f98dd053e27d0713f1b4c89946cf61747ca846a9238b89a7b5796cef1f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_176 : CheckedBoard 0x8001000000000080000000000000000 0x2000000000000000000000007ffea24122a22220000000000000000 :=
  ⟨checkedBlock 10 11 21 0x56cb1246246b6a1182588752c486a84f74b1122549d919051052cc444a93a9920a85548750a982a256e3f4950ea2eb047b20aa912587add42444508a115e9186c142d95f2340cde6b11187943404b1949878afa2c16464460615e488a14ec8c66a0a97ad88d56c87c34829054891116e96ca494c361e40e465321a2856e4344f90524f237eabc4c942b72996e7627456e1a4eaa482adc488cd49cc14f905204c643c9299f23548755ba844e8a181882aa45096c4a89150abe766f3589f3f44ea5b1925a5549cc965251df224a9d48dfaa1142494af8693726f232dc5bcfeaa16c23653234fc16170722244552284d643d3b2bc80a1e48c878ea285525f4e9ec4e8a95b87b52c938675bbe5426b0ce0a6c791a8f0b7e8274777e9d47e94387abd7b1311225d2241c9717a7ea44e23f47ea74914c8fd0d69d1327e90725c4296c3b9cc9d468733caf53e21a7ea447ea744a8952166e25505246828ee17d2afd63883a4488c0448a22fd8693a8d11a164ea3f47e9d52a44a5d522168288d18e31cf6950c7469ddfa75588cd12a4068685c34809312b7018b90d85cbc4cc6c858771032f43c40a170786ca46793d4f9350c6970c7318b83d07127a7c83901214ca8186b544a8d50bb356653f051224084a9ed9e4c44b93f218cf81ca4839071d4c91924313f4b298773993c9882192e41ce32fac8431ac2ea2428a5cde4bc951ad929127e43c3a81ea451ac9949edaa15b4493d3029197b563612ac913c21464e052a1c59a73192324249f50a9d20e678cd49e724f47110392ce492a7eb21d4a489786855564a491a4a61a4f6fb4f24acdb1a44de1298692713a48c7cf73f64b5427cc6244de0de1bd9f6b449271aa1be9ecf4295927293ab24f491b5c360f1b8289119a344e619c9fa16416726493c870713a09a7105d1087a95275aa40a5ca3b1645c4ea4f1fa48d11ab3f839ec354689cc4fd9247c913190e0e45c4d5aa433d9ac838d538907469074a8c920e67b18829ec3260b7520a4152f492529191b82c1cfa3244299c97208c720e87ca48595f2829f9a907164ded59897c4f891435313d8432a71f1aa8112a1ce5e13e170d3460e354c9209ddfa32602a920a4692e41448a5264c360e234950ca2f06c4a91a5b0958b85e48cfd0e2b52553e2d44ac5e1e18e2ab3592530b54f917649ad3245d0524b0720e3f45d324ef0d19ad13dabc3890d4d491c5dfa8284d5177e96a851ee8e3f43d26445c72254b26322e214a3cfd2a7b8782561b0710a40a1afd64ac542fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_177 : CheckedBoard 0x8001000080800002000000000000000 0x2000000000000000000000007ffe2200222222a0000000000000000 :=
  ⟨checkedBlock 8 10 14 0x7f204a908790146d0d2ec159abf0e2536021cd4ad121a44c963347fc148295602648fd20a45e370f2aa3fc7fc8e0b0120a41632ad826bf3389489c9f89a529631720a808869948bc042aa90a58b89a164878b280c5ccad122e82919346b652e27033f8c51030318ad11a2cd3ca34918c9818c9468653188c9bcaf9217c8c6c9408378e70511a89c5c819231923b2891f14aa7c3d1b8ba04398b628489a0454a363c9fe1e6380a741425f276435fe32c151a409171fb232fca19293f8ff1433b1d90d11b3b2362361b438b8a5a9c3da22fca11025f99d8a85 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_178 : CheckedBoard 0x8001000080800000000000000000000 0x2000000000000000000000007ffe2200222222a2000000000000000 :=
  ⟨checkedBlock 10 9 20 0xa514b3914b0f0a531488afc688da3446d1b8a520b1913a44e63343454a609cc86860c14bf39a148dada7c378bf27b5b8688d0ff45e32414250ff178fb148690d36afd3e414bf68c0c3785145c50e0a50c9d8bc653e47c8f94227ca1a18508df0522e4cbf5227368c8c8389d4157e2fd0d398bf19b072026290d202c1b0860c0482414c5193038386ac346a99a354669bc77075f9cc838d5918628d50a2cd20a6f86c1c828c56a9b57e8518a0ed5b23a2861b0737a34275921ab0109d80b04a59e9fd3e1730f13ebf21a4370a1b494a952248410ac18fae44687f9f9830d878a5122b9436030519a5285f2848d86c5da33b0817c95310aff13a9f2063213a1fe229f23a26414502f94fc1d8a31446a73215c91117240a7da2192c50674e923104839cd923144ec1d7e81232868a523ebf09e1be1b074f883afcd1548c50caa93459a8d21ab38c5102bf22e4161a678ea166645cc9246464c98b99e261fa1954b010fe13c8f1317245d7e43c2ca160e60c3482a1a284da43c87b1446c0419a7919a6496e02419e88d11a9fa3e1e462c8e029d5f873102bf3360e9f08d7ea1a414828859892121f313fc357e246bf41e02a91023f50721a99c151746883c35171e88287f86a3460a053e14a86a348180b46761cca93445f9a26d11a215a2a509f68b043f622294cd4f8bf192b388d22ebf4be7e6d1a2c18686897e9f92cec548857e8b3aa71762a3e47c3c9029f68c8c8c9924a4c511a7eb461f13a59ac13c6491943cce891fe261928791f83987ad905344ce6f202404ce1f43ea74838547ea153e8193d48c4f9fa144289358b4d10a41d0345c838cd2e84726d347ca2f63489124521a1f29118a812070db389f277938f8afcee0e9d22e414d1435224486aca505838913e44ea2493c64b7c1e47a318a488c5888893447c925ab90a9f82a2f5b5f87c8818bbf440c7443486ae53d429132117e4751920245e4ef94085922e4746737afd121747c98d229d5090320a7c9311131140f170d10581c64a187cb55030113e3390d0a27ca0e9d40b1592731d8a51c468a064643e61ad11e47f919888dabf4295b48c4294a41482c8eb6d14699c27ca1c15a221ac50a53153e5d5089f17c2f8510bb055095f0dc1d7e2fc8b89e175425fb44668b23542e9c54257d7e3e5631a279324828ff8c85d80c8c6e1c4c913a7c8b83e17462b2468c5c28964428b2314e21b0ba1764a2fc5fc94a2284bf389051e4b2370b26489d3f5b20e508c50b4c90babf17e324528c60a4f2684e318ed22264a198cfa731a211f1da1b0510750afd3e20e9f2e61e2942fd3a391e44e89f429c440cda7d489052070753c83a0224482c35a3a320a21a27da3055cd6d1a6f2b6404824150d21a3171a92d0e320ca8d18a5289c7f93d5c60a2457f5b0c54c88da2345271f2c91a2344f264d6cc67f2dc6c37a62235726888d20a93afc8296c8689d0c9899f5017c8a7ab705689bc878d1324de6321e3f8ca5498a22444cd427489b34aa87f89c34c57c9b44884ed15f90d0d53fa2437b451b5325e3fc528ce47d0d2bec1b44df052de1cd19af90da5b24274738387c87364e3f5f8295388afeb62750f13a48891aab14529057f8a52790f33a348689d1b66a21af92bf0739afe869f18a17e230fe2fc5f4f90f0fea9cb87f0fe8d688c7430fe64d6e1a1fc57d934380c5e362962534b68a341bc37aa51a1bd0a34468a944f9bcc9a5cccd64b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_179 : CheckedBoard 0x8001000880000002000000000000000 0x2000000000000000000000007ffe220022a222a0000000000000000 :=
  ⟨checkedBlock 8 9 14 0x1c48983b0713e96444c8a45cfa38c3d0140ad44ba1244c42a4a16e2e6acfc9daa694c1e1a19c8120ea586347e2697245f256d632a71727a87c143a8fd48b147e887bf62e829631fb314348b9cd228d68a841d90d929012034d3a82ec94fa1a43a95cb7bfce24447fc048b8db0d1fe7120a2b9f52e45d1129a4fe0e1fd5b9c939ab8a120f5b0cd233212770db390d9fd247646c31242434d64f2371780c151a1f44323a49d0f82a14508713e896495230e3130ae44ea6c7d2c3fcee1e464a6c34ea80a5c888be1bc898924369a670be7f4483ea04d68d5a91331e44cfa9722e46c8c91991dac8bc748086b328c986cd4ea3450daa8a117e0a8d0b2868d64743ad6cff20e2f2329ab248b992414af795088d2267d48a15faa9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_180 : CheckedBoard 0x8001000880000000000000000000000 0x2000000000000000000000007ffe220022a222a2000000000000000 :=
  ⟨checkedBlock 10 10 21 0x3e468c7c62a242f84b368d14ecd644c347c84f8690d27e40e364b0fa5b688c6570b643467247013590155c6344a042d8c52330b11f23217c93d8e0317919ac399014ec45e034135a25020fa1630313e1b0b21a8195b0e21448ec0e2613e1af98d92cb6a3e6b36a7445eae494fd4144ea66023f51da590313a1897c4889189be48993121ad11f4b9c588199c86b253a24b414c8ac9f90db98923e45cbf482c643a931648750eab927c353a3f5354151a5a92c21973a590d328b9172d1a08c9467166b8594b20a196626d13a4148ba35121b436994208be44db61a4150d20b01689ae7620a1d4fd21a38be482a253a5a92e36a90be688ff11f869b49ebe60641442a7f0d20a434856a8815a848c443694cd138c1c509014e907184714297e765548cb442f89d8b8ea3446ac5c663443f1058ccd482c7d1a73105548ff1fe3562e8fb34b54690c226329191f141a6c1c89a9892b348fc5ce67f9170d59e8c522ed52e4bf231a30709d1fe2722e7316a6791a042a59a89808bb8219ceae138d18fa323560e9fa34338923fd3a8982ccc1f5323fda22a51217c3f6328d1523f4ad973194690c7e88d2f9a24f91d2c6690141c8497e823544d6b72310568c1c369012886d09eda26a731490127e83db65b0d2786a9e4ada67352630d338cd5c4d11a3071b48f8d1808d12f8d1838db4105fad90168d5d024941b19a8d21a0acde436964f19cfa5152128b0d44cecd6314962743b17223448ae476430e2668c54e89d2852241c6120e714296c5c89d3887110d1a244b94492c8399a41d6a7f82d0e28c85113af9628d1669612d4d118b19a090d7fa049189d2626d8683b6360e8d2787faa45c84f1726d86a0e8d219ac334a18fc59e472916b0910a4884b44c16323e48911a264aea108649df23b1333587d25851216da5f206989277cc961a678590d22ef92323460e27483a44a2a85f273080be42fcecb64648cc8c4889150be51f13a244d138c1ce621a7333e2c274e223435218894c48288980901a397cce1b47ca444e905379f42460a4944e9c5f21723248602315f2414d11a2f918a2751142885469444e91a4287e5f38846c1cd55c8ece6142f91aa2690313a3cbe4839b4e2910d183a14b75b26a2d9478885b8686d21a57c929c466c7df20e283c7c169110a2158a244793888ca7488942852f96ce7438da7c444ff45c38917c5881464be9f13e3a8994458ad1a191713e239177fc46b62a63551db38d51f36d07f258f94910325212d58b94c629a35b8188520a4145ca47162647329c34ada9a59e224250121240622d51228eb160e4062e1aa8791192888ad48ed267e6586a043a875a29aa1cd094350220e41e1a4d429110da4468a9130635523012224fca7073890d27e3149d80a1a812fa7c878e24f850c344fa1b111430562b46761f421c1462a049f87e40cce9f2da52d3e24481338653fc3427c870728e8b8819d846d1c3e8c583ced3e1b42f99489ace5b67e20486a64a9b08b27d1e4ce4350f164fe2b10d508c54f919142314869945a81338ec4285925a92a05f249c48891938915cd9cf9122272a11d8919292988972812e65cc761d481929729f868a1222850e230972818c96e16345730c93e89d1230d8b9270ff0d9fa062d41f57305206a7917a184894d43929055cc343f69e62c8689d9297e2e03c4d5224507107287052df252f9f42e4be794fc2c9697 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_181 : CheckedBoard 0x8001000080000000000000000000000 0x2000000000000000000000007ffe220822a222a0000000000000000 :=
  ⟨checkedBlock 10 11 18 0xa51faa114a7f25c40d192588910a339230f910a5127b247c99d3a464a152a0448caf50b44f629e2b1fec912d2ec520a2a64623437a246ac8c8bced3e27c23112ff868a120a7f8c7336be1cc5cd547fd14c711aa50f2cd20a7f96c82c3e969f15e43c8e7b142172398b954a347f8facd0e67fbf4808730794494d8cbfe0b5b4f8a910a6f2bcf72314240482a94fe43c27d43878a580c1682414529f487a84f73b6886d19aa5917918c927f3b37a04448c5528f231486c8542d11aaa78ff6894b1bc5ca52265fe29494c34a5b4452b149f0f1aa404c5202a98bc8d1a43d4f246a590f40532815a9fe266b2024f89713e86aa49966827d5f055290d0e70b15244899579234fc1482a5c0e64b9ec39c2e0a25c4b8c721b3b489ec1bcbf0b6694c4f8c718e334c739a7d1a2bcf26b3e89114149c0c959549451faa9a097e0a9f10d8294521608d3efd2fa1446873858d64b64aa55089f1924f942414830d13e91c0c3e905378f9278851f22143788d408e440a853e972d8a094512f0d97933346fe9f39c2c57d6d11a234764f11a285f3414f8c71b20628481be43e942c92889d3e4c6405a27b2324bcd1286f9918758993f20a7ca072320713ad89f54c4f8818e90513e8297ce30d11d48a470315e3450337882b45034b903919ee76244f91322d5f23250516b4513244505b0c853a23b1917c48c944ba248286f273972d9c61a9f8594c279125cc86dfca091988a045a92f102b5b88d5829bca29a22347cb36be3e4408994ece6832320a378b5246f9a284e9136d86c2ca288d86ced3e47437abe1926fb5be450b44f66b628c511a6f21e6aa06a113e819a29708d25e3567e915490d1121f52f050de07d9f9298ed957f829457ea3482919474ac89b0586b153f0b2062a616346021a2970e6a084f3cc1463c8c8285d12e59869a24344661a1f45b0de54d060a4144b52a5e7e23523bfc2c1523f51948ce68d0e6a1a86bf1b4f97d7307 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_182 : CheckedBoard 0x8001001008000000000000000000000 0x2000000000000000000000007ffe2200a22222a0000000000000000 :=
  ⟨checkedBlock 9 10 16 0x12a638e33d18ebf921b689f45e7a8d21e236950e6a54f898a54839414687529446c8d927363bf44ba12b520a49d930d1fa4349dbf62e31c828654082e86f4bc442ea061a45c88c358e95488fd64a9c8694a0df0d12a710a54fa1a8d8288d2371731eb249c6d0eea10d67e8633d87e91b3e8fec764a649da5c8e9928289bc766a3f86b1b43d8fb7e8c93fa658ea520a1ad2306d82c6daa2848d91b2598efd24e194ff05528771fa414c618cee3d1fa4b4ca543f8e2448fd113050de1eca4bf53246512657d84c92a63132255f6fd4baf54f010911f6246c65da686d0e6424911f76f379767a205474048f8f90ee3786f4fc1437bee3640c9c9d898a3e791bdf641482d0e0e3e68e446027310221e817da5dfa264912223791b4892780a5432c342549ad8c8da6a4b378fb1f7010d23fa24359117d87147e361adfe1acfe449e53e3ecff1f658cd66f52d23050595393e2244d5127b27c7a9cc3caaa8629e761ec8128a951587b1023d89580a9d07319432272310240497a8a957ebec8e975e87b0f7130ee538f7193ec4882a8f67712226abd0d67d9fc9180a54de49c3ba7d5d508bd1421ee66634bc154ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_183 : CheckedBoard 0x8001400008000000000000000000000 0x2000000000000000000000007ffe2210a22222a0000000000000000 :=
  ⟨checkedBlock 10 10 17 0x45c49ce24d4fe9d85e8ec7e8fd0c21871e1f4bd13a44ee2543e8fd3a9dcfe5b8d9351d43887d9887d50a44f685be421e20450bf522f90e29aaf4f72306190922234c911b4b3e88d0dc4891d4cc6c2fa870b28e46e1e264da1dc3fb348797e6e95989270fe1cc610fe813a8fd29c139fd222623e9fd331b0ea154fa3f47f489edf2142530fa8d1fb3308d4c6763242b1de17432877f4bc3488a161230d18c4b89d0e2c9205232728f0b7c8f94750b11aa48fda39279d86385c357a49c388fd11b0f39c6c48c2d2b0729a2643d942358a189c8c50a5e2e1ec86a040bcc686a648b91b3f91f1a41dd6c1e9fd2213c91c5d327109a48c1ed5522244ae399233f9ad7a204990ff230c6939644c81e646277058f88120f3d2cd9d31938991229d9a9c44d52e51502a17c907204838bd7cc6c3e6371727617a14d45a5c6e2e7f276974a8469ec8f8998b8999abe45e8fe2644cc4c44e96530914857a4d5f35b3dc8c45c668fef948d2a1ecf91fa545f21ee46bd4890d1f2868b429b471f4cc6cee4c41de261dc289fd8e5dd138bc8c9187d4bc7f3303fafd17919353254a6b0c6445234693a18c7f142997c899132264a723638179fe63286c712e45cd60dca650d173fc8c508bf1dd7a3248d86c4e967b05f93e4650d6b839393358e4c4918a2a5246fd0fe649fb4f2fe2e4e49ca0a4c64743546422fc50899284ee4452b318686d62c9b87f18ca657e27277cc6c468fe107349f44c94a7f17e734a9077c840a6a3d1029113a248512947a48a849187f7cb24d6254a1a04528c9319fe361c49a8fe1c52e6317e3f8655145f9fc878fa50d422f1662e234f986a048882f23e2711a3b5f8336468d3faf4f73b53c042067645c3dcecc9b091b10f52c5c77a786352ca7c6e6e13a7f22f5b12214e963f9353e4469fb17ad9ec8b87e142234469b4f31711a633d863b5cec56c5522e45e4620491e2d2ebd3dccc7ca3a48c7cd16720ec40a54e647439be74627448a471717a1fc39a053af9a5c6d7e25c2f11a2352e978c929e80a5cf73b192368c93d9f31b0ee4094712f0f14c3493598c6d2a1426048dd452b3121242d2a40a5d1a42c3748afe1a246404639d9ec64c2c43d7e42d2e42c3789e46cc6733c90b46cee950de919429e89f88a044b93b8286b25e638894743e124ecadc8c98c6df3530e63253e4a8c91924689c13a0223553536b7233d87747496b26162348e9457c966372125e3266e2044aa8e9727c27c4fddd026b0bf829ee76193210ef371fb2d8593d0e7778dc360e4ec39c6c298b59bc767b1f2416228789e3e45ea0a4edf2639e92f21f1b0f72329887af50d32d4c48e761044bc74f71714d48d0d276f93d8235fe2f45ea44f63b8d848a0a2061a7c9ec41677431f21edff1ba9840cec5e8530a73b56d434b9013f5227b8bafc878f94f92317f53316919bcf612a9f8dc1c2962e12e21961bfd6c8b9012dd0cf657c7ccdc839f30517a1d5f23e662bf8d9de3e20e20ea2a05926b20e1445e4348b9fa4050738afc83a8522434489111230191af51a7b0f61ac8da343dafcc64f4538b6bf8b9fe26c5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_184 : CheckedBoard 0x8001000008010000000000000000000 0x2000000000000000000000007ffe6210a22222a0000000000000000 :=
  ⟨checkedBlock 10 10 19 0x86c2c5324648d0d3ebf48121a4351a41c82b34e2771ec4d4a57e883b1e0a21b910ef0526a8b92382a1a41d1726b0d247053ba542aa62a53ace4399238288126a8393d8bbf491c152a205635aa7c4f91a1ec97ca44a8be2052efd8b92518ea7bf6170f25e4c5291359d8cafd14a2246b868657e92e2e2221cd030d0cafd26a4345520f056390554b343b90d2a9311faa121a899aa34829faa56487741435a74a548a9c7c8ff879233b8bd19343638ff49c2882317a513d83b9ecd74d2224363b3120a45f0a3fc52af687230c791c4e9641496c4d1f0fe222c935cdca19cc91a5e2f6c253c31a5d4b868953268b170e683891359071cc5e4f9d90524ef92443e87d638c7a294ac90c63b8f90eefd52a8443486d145a4147fa63678fa36362d49891b2e6204aaa525dfa4f4555ac5c468c76bcaa52c14528a58b88d8bdac89d9dc8c5292b4d829178684a8c79acf44a902b998514a4d6773da6c5ca1ae65353a4f6369ac8dfaa77dc044962e40486c5c962844720a4962e710fafd2d82b2863e54220ea186c2c4b3187121a630c6b50ca4347f9f60a2221c4ae7d66aa48786580aa61c501278650ca48c44839017e92e1a15c87bec7d0963ec3652bd1423e90d494aa21a848ab1149448d157a404631848ba256a813d87ea4481334bd1f686838a4431c057a2045e9013195d6a7b3584492a25444c34971b0b5869ec48d023ecd61533b3ed292989544c869928922243d2b31a190512afd2967c9477ec34928f93ee97018d8408cd898bd809c42b8b517b358d8bd89a24f7170f93590b12a7d2764eeaef9158f6633f886c5d231930b1122f44bbece25b1921944368ab589891948bd26aff29a50e230d7e90d1f65a901409c43a98e4a7b04916a1d5fa4364a7b89895222a98c9a19171ecaf0d7d94c3347cbf47e9354e6627cc3492a1afb3a9172850d22e508f9868b4b18f915f471f0bd5490d0dc8b92d4f618090d3fc2b87122a0abd48c6ceebf26242df64c4ca5f8a09f53a1fc7f9f61a17efd0fd7d8ff103075f8fda08f59a41c838775091b1438d8f7415fbf43d87f4ec368e3f47c9e5070fd3c8fd9894afb20a0885526b4b0aa1a90d8290d92b357e4d4a5508bd1fb31295f67b24a8291f24b316690b26a4959b1726a3f626f95f9fc414a222483cbe764947e90531a9c9aa4a4d4c65317e7f8f913c4cf644438c5df6972864961a19a9526afd435f64351b5387b20e41e474312a7ebec8d92586897524957d9434354f171390729cbf318839e58e4b07b12f255f8a12fcd60f639c160e46c1fd3b2526a4d61afb8b867a0efb0f27b639d61e0e6fb1f21fc9a3692c751febf0d64b6466516d548a71f52ea511b828779383f8f7590fe7f9ac8dbed7e47c7b4baf41565a1fc32a5e4a82925236bf112654ec345f89a9353cbecbf9187da3e9d4b8a2a5d23888fb1237d89ad14ca9567bf6021ac650ca2fc9efd20a2787fbe4389ec12e8e3d9fd7e3f52ebd20a2a4caa54883586b66c141ce0a2f59e42c6b1fa41696fb2fa5446d7a3f47ecd47a1ccf90e7074060a770fa41cc61ac2da0a31e170724682905c09359cbedfa3f47e9dc48e0b0766a84448ee1d4bd7da5d3ed1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_185 : CheckedBoard 0x8001000008000002000000000000000 0x2000000000000000000000007ffe6210a22322a0000000000000000 :=
  ⟨checkedBlock 10 10 18 0x62b2443445648bc80b447d8fb3587910164b1c808f263539fc22e5b23aa291d7f8bdaaccd8a2f62645cc9538bd1924758aff5f91322654d024e53317f137cb147f9133b919a38ff20abf87b46d62522c57e53c5beb691c9d438094387c5c5fc15f64048f95f203331794514b3d48c86c3d1d8b8c916c808ec688c99e89ca1c3cc6a79da5c869198b8b2474ff22f235ad1b278c9898a913a204a125e2e86b15f62847faa42057a97689252371d1fed14347c91b2371d236f92baf57e910ca87864a2e98aa50d5088bc8c5e93526afb14b6f8b91b918bd668f2a7808fb40432c5c8291780af47fc357e8d0eebb8632462a58e8924231a36d63e67625c4bc144ea1246c8d92e0a0ea9dc76a6bd17a3b8509238e8c99da752e3244bd5461d9291ced02f911f4bd2d9da370d6289740425d2225e1efd1524b9531c4548c697878c531d23050f94eb3da23f454e5e4ec9d31d223148964c1486891688913460acf7d8318fd548a968e1b1d0c609c5d1bd530521a25a4648c8ec371e4351318a89be4adc8e8e9706f06f82a348e9a24089ea68918a3587d21ac540a457f0718e195318c9174491754c31e628d152892c8a94340cac71fa3482a25924949d9f2a50fabd1023ec9624654b242f63a97328a9204fa9d192829055e94a2f4823ca245e8fd8b9312f44e9524d57b1713b4b9317dc345e4d5922a59a3ca36023e43f061538409dd2ebd11a2f48d898a71cc8d919645a8c641c6f40945152fb0a553c32c662e31a9c45d4a5be1a56dfe774b83b8fb9a9055ec5ca7c351b0111a13a2754e14cc6294ee97225f21ac8683e87d436763b20a319754e47c82c34ee9754b244e89d25c4b93b970daa97d8fb1f75b3fc1682d3794b0b29715c4b010b225e1b253b90d21a13d3a3fbec86b24d691629171844095337830c36024061ebd192669dc868c92034d9a90182aa49d8a910854a34cd1d85b21a1fa9d7a56c9645cadccc3187346c348994d46a6a2d5f37f41e0248c8bbed533fe1e414829dc468845490d468ed929721a0ac898966f8e9178785e8bd10d560a11480c149aa4a4060aa754a2440913868813e830b148995480a1e5552586871949257c8c54b95c628c518b253ea057a3147d1c51a915f87d13a918a70a69d3fe86275f69711f1c57a890d63f8f22a4629523168a44dfe7713a3c8c55148696676a7152bf4b8bd17a3ed3a1e686639fca944c05a311 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_186 : CheckedBoard 0x8001000008000000000000000000000 0x2000000000000000000000007ffe6210a22322a2000000000000000 :=
  ⟨checkedBlock 10 10 19 0xfb222553343e60a2043ca7c398f246cdecf0ea1d50227ce6977d93517a7921e275f69789a5448a0a25e8d8da2a4732021d6366f13e7967bec3a89f39a5d2a25d01669dc2549112a7727c4a89182b445152a48af4168e62ea0a977d8fb10219616205f69789b147c93d898a1cd43a8cd40c5c85d6c6493e57cee29877a987327289957cfd0ca2873b0c6e2e2443288d25d233d9ac8c9a9293bcc5f6a11222464a628778991b859010fb8ba5446c3abec405f6952462e7f0d28091b1b5220ea95469de462c448c7446c3a9fe26f9989270b74315216d3a45d0139bed2ebf2768e88d368811018da342850245c688818bc052a236774697e4643c8292c68a768ba544e5a2917c943404234958689d434f9346765b4ba9c4f9921ac299dc4f9ce0a4a61225266d6482b261a21a82a7d0f9085b27482896c710d46b244a84b5ec3d4e14435aa49d0a9508f2951922744689072324611027785a5c192f9408974883b9d481c088d2b2812768db2442d1146c144691d63d030f12e4755246d9227c88b265a1231182eb48593a3243b9d5224152b813188590bc0ace771b88dbe5fb0d11d8584f8ba24e9f2890f31c44f9a688d43c8689bd65f68da7e0a4143bc6c285f2813ac84469221dc9d9117d88d2488d4e9bd3e41431c3d4ebd62894a44730bd4885ec453e124952c6308fd3293b5e90d62a44ae94f0f829bc4153e06b46d3ebd4a905489e44f89f8289f3989f3f4488a253122a70814f8950ea9182becb69768891be473344828a1192817c86388d516b24dc5494e3a0ef6f919bc9198f775389133491a54289e5a31b06b408953992e0de7913e7e86f0ca28a5ca65b20a6b688d10d617862be45b1f31b31ded4f3b808811a24ec25dbc9d84a96edf271024888d829937b278159acc66f11a4ee8e3294711c469935327881319cc7c911878f9859117d831c2cfbc7831a430ba3a5d7f07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_187 : CheckedBoard 0x8001800000800002000000000000000 0x2000000000000000000000007ffe2200aa2222a0000000000000000 :=
  ⟨checkedBlock 10 9 17 0x4b8c55ec8c8f8c71f89d0e6630cac7af87f31f4f05206314a0a029718aa19ec74648c9808c518ec98289d20a5451ac72133f918bd25df72f1fe31e3a5e86892a648d1468ff12a6d9ab1c9287f368bd1398e9d8287f1f6b186c6c34468831c9cca992361122f9e4448d1bca64e663af43f88c8fe6f232975e9192658e9d0da4ee6a3ee4e2364bce67f98c8f93d7dcfe862be9398c76958291926b130fe36834a5ca2a24995e9275447de044b8aa3b4ac146486112e9ad443f8de9ec9e76f9869194d49720663c148c8711fc449e42ca5e0a264aabd0633e91950a963ac123e50e1e3fe062544abecff9f8ff11b2710d93e8c1d92f8c87f8fc8ca9c4c9f9924fcc98991f91d6c928b62560a4bc628fe631623b2061a4e21f477050a6c98691f23b0f40cec5e8c54090d0b2c5128878a59aaf486adec532897b145eca482294409f43146f5ea0665b09452f632fb4b8464f2bd1a28e90f1e57a990ca39873a18fb48d350e72d50cfe9529e40ede2946d2331d2e868c3e5a8d6388c9f46892f051f627e7f21b194b839c1432cd512bd1924d439b1c7fd0cfe4149993a55831120a1d851182fb14a898c8f923e205329705e86943190acc352197bed8a2f48c8d1a6868c654b05232435a247e2646c919b42ca46d129a58d2e816294a534689b49e9760b1120a5e8d1436221b4ce0cb0d63a651a2549190550e368d2328dbec4b8bd91840a744e905868ff2eebd8897432ac4a220a6f3eccf033fa1449d921bd4327e2758f1f18f298786f21b270de31e530f18ec9888c743c63e8e3a0c21288e5261e2767f1f8290f2770d1fe8caa21846884a8dc0894c64c92ce8fa33052031da5b1c7f8738798e36324a1d2c4b8977f89c2f92d12f5b7f9278d98e2613b3f31c4692a43d8e2f6c24fd758cc45f6fd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_188 : CheckedBoard 0x400008001000000800002000000000000000 0x2000000000000000000000007ffea200aa2222a0000000000000000 :=
  ⟨checkedBlock 10 10 16 0xfe2a4964d71e4fe4abd22e8d97afd23666be4286362662241489a04429f31b2264d49dd544e44ca937c457a4447712e25c7f4ca044ba85aa05922d2c42c6d0546c348684e8988d88657d2e2f48299a8d448ec46d1a27a98ad99c5b1527344cc70721a25d0d0fc42a1a215126f5e9173fdfa44e0f1917a828d517e819f8bf318bf8da0645c37c1c8d9f2bf898a11aa6f8686b2071324e25cde2f41be1a3f8386f13aa918c5ebf66645d1189d6e3217e17437a75430d0c6208fd409053e8379fa8106f889953a41d1b4fc5f8bf2fbfc838bf8fa6a0721a1fd0d2a3038f90d9a8fd32a90ce20440861919f488903034352e772221bc63408378c681c1c4ea26a890d2765340e0e4ed2388dad2ef9648a92967ea0441d02f92c656e5e44cc2335522f4978bd8ca054a2a6818a29bdf2811922845087f1f81c360e18cbd1f27322e47e4645e26ff7ea5c8699a25d0d12e5d184cd888288ce8110288af50a8d2c8bf3e44c84c885134b8992271b5faa45ea3e15297ad91f4666641e363b1191fa2feaf13ad8bf8dc5c47c5e9177f8812661b5b4b897428973f48fb548f9fef91fa3fe32a99188d8d9dc96c50d65f8c70a920ac7a4cbc54ace638c73fc7c264fe2f45ec6440a34763fceebf918a924643499549dc9998e263246397a8fc8e0631c668c917ea94c98e6b2a63f44ec658e0bd549dd7f2318245c97b269f0322e48c5eb54548c6fdb58d52a645d7e7fabc4e964951324abf22e45c735fd5ca98bfa2a07071aa89881c4c3fafed65146340e0e48488d4c5ec1e5e2f10745e5e25e1be0e3baf95f919331aa2068a3b5f99c4bd23838c51323149740b54a28d55ec1d7f639d98b28464a2e49c9db2497cc4a74b57c469055495962cfe354869177ea348b8c554a66cebf13b57d925bc775fc4c649450df13af88d152275fc1e3701 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_189 : CheckedBoard 0x8008001000000800002000000000000000 0x2000000000000000000400007ffea200aa2222a0000000000000000 :=
  ⟨checkedBlock 10 10 17 0x17c7e8fdc78a1cbe2247e0b593fc3f48f98f0526a25dfaf9ac9ff2321a1faff31c4c47e0a284a98b88391f4ac147ea4b171d9532cf1f2987f1faa10e6a7c146693d509fa214988b48d86c5c7ebfe864d4c119aa98fd50be6271b22612a8d14286a65fa3f6121ad432362358e4fcdf1f1828dc360a4348da0a3051b86a33438b9112bf1b22e45c5e7f892c5c7ebfe364c647430bd7e8c727e6f82c7c235fb132c90d54ca990d8b8bc7e9fc45c9fc368663e3e10b0d89a34639bc974b21a838457e9311fb8f19a639c49aa74f210b0d5091b23f2109c86b1c31c8fc847641c83a34d6304a5a1d7caaa872f828a7cd62e4d4c722e908ec7e9ac82a624d5f3430762f442bf46098f05af8468ecdf1f10a38929828c788c1c9a8a3132ccec638de59c6a86f39a731f4beb231dfe494688bd3f47650c9a9931f63d646aa0aff9190d0d57f98e26284648957eb1c649fa57c64939b59057fd3ece3f62e3b2a62228cd4c7ec5c8cbfe9e54e3e5314fb08d525b231e58e4152da98669e56131e2e254688d1b0c1463b55ff431aa7cc4e3654c64aa7232670510512e63b546391782a1a5b7f8c7978a5247090fe3f492975a2536c35958d024bcff2b25659323b5d0c929fe4c555286b7c5e374f26a3561a4d6a691c4e964d51b41d0521a83cbcb7e3c6692e1bd1f23e15a5f11548cd20e2389d35c14838f20bd3247e238f2a250e232f138672232f14c6ac4caf91b20488cbe864d6267f31d4c3999a355693451a19d42415614365e27511234a182c9551aa5236669e42872650e9a9cbf69f179dc049f93f20f09a9846cc463d848393b1933d4ac34254deb0c26be54c6399b3b2122c9828caf43f8bd8c9445e9532386527e9da5c9faf45e18c99484fe4c49dcfcc713b2caf4de271fa9a93d4fc83a033b26a4ac257a90cbe2224a9a9358692563d0c8694b5324254c972a62fa68992036fb4cec6a886cd4ba50d6f0ca296035fc9cc46a96f5650240460ab2fd2093b4449d1aafd14a4d42090afd202a59da0443532c732d84528819d97a57d9a3545093f9dcd44cd661a4d492d649a91ad588a249290d98c662efb1233ec54e267d9fc5ea15aa41c9dc4e1a534b1a8723286828b3d649cbe531868fd11a9ca623f69e5380c6ca48d5868cd202215fabdac8d51ab5198bec4c4a193f2634f50e6b0d26b016a8a91a30d8dcee2e1fb3321aa8a235359c4362e4d56721b177ea234b1523f63289c6dfebf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_190 : CheckedBoard 0x108001000000800002000000000000000 0x2000000000000000000408007ffea200aa2222a0000000000000000 :=
  ⟨checkedBlock 10 10 20 0x47ca6afc5e877af86ac1d7e6b50c8f895609056a882b46b2414f9668bf0ff8f9cc4313a3557e41d1f35468bfe0a182ffa6d4c761ff1f17a7faa4ee47c3fb34ff1327fc158f23246549392d899132670bf5eaa4ee3547fdbc6a8d583afcc7132222f51f91c0ca690541d9320a4692f1fa54ac74f238ec3e58e45d4231cfd338c945cff40917324829423f59a672dd0c4b5ff13af93120a31daa60863b550233bfd079188d12af945c4aa2e7322e4160e4c5322472120b072a8552249917a1551a4cdacc211a3e7463b3382eb2a952231739aa4918fda78d5c584e7f5fc6c44a0a2fe2e24f1145c93c7c7f92f56468bfe3f4d1fec2cc4a659c63bfc7fc5c8b88da6a06863451703f8b98e354acc15173f94c688ff5488d54cfe6b1fe414d54b8ff2043fda2518b86aa646a9447fe6d8f430d51aa6b8b8ee354991aa4c5527718a314f31727b8b132408866bb3afe463253545c8cb2e3c91f306d63fc64d350231c6e3fcc7aad0c6493123eff18a81548cd3c89528a1bc1fa7c158e6b9995317ec798ca9982bd19a444bba5cc18689925d52ff1aa2f4d53bc8c608a191897b78ff1453f6327f35c5e2609721ac9a7c452381d2c4c8997e84ecd43893a4ba549eb049c8513f43fd86121fc4cd849ab263ec76a8951e46a8d5a5aa6972367eaa431e322949d354ca4689928a8128a4218a9926aa92557e7f246516b23569a3543568b579a92328ad5a08972fe624d46a87f92a94a68c7ac9632366afd2593514a296829ad1446cc4b31f8b89292366982bd0fec71aa27b5f4d4a1a1b21b38a52a4bf8bc9c6494a45c4a895939bd1f608c76ad160a23625e2e48c3cb3f172365edbea648c1fe2648d312cc5d35abafc9a84bb168a3f66245c5355924aa5297138bd5c9a898cd49353258c764c7e2241460c344ea0a669fca9953889bcb7aee435325457a111a2d0c66d4e2e57c772ef45829534d50391cf4628a5a282fa7464c84329ac629e53222f0506f5ec35836123684c665efb26a8389520440c1d7e54ca2e9c40dbc4b94b4c94d52e6abf8b91f0777b0fe32892e153aa521a43583358286f35e5447ed9e3eb7c5d03919115846687f6aafc408c586a5c4b98a4160e8d0fe45eae4c483a5d7e2fe478f2461f8d526a918ec91a062e2044335923a18fd315f617e82c5c219ac4bd0c25d7efb0187f1bc41468a968a2fe1a9720a3fa24334d11a25c4b8e6c50fed55f897839c439abe1191712f075f91f9196cb23f441482897196cec51d8bf2264d63f5f31be48f95240c3503649253550724620440a47556a91f18e0ebf1711fc869356aafc898bbec46a0e1fc225aab5c7df63141383b39b557e590a5c363e59c33636bf107a9d7c88d05f22fd039190397b26c63046292ebf2674f226548fe22697a78a546ca1a1b11978afc1482a862f5f64d52fa79275fc4439b54775314a2f4a2bf5f62a52515311223135f997b789717aa5a7c5c25552414fb32639afcfe1173f9525ebed079798c8391b41d1388925314c15bdf691c0c5e19244716315f66f2363cafc448d51ea8a3f583671f644df22a4838d589a0b5f5f85b0fe5e6325e275513156f7da47030a188d2c879b087e2a48294b933fbee5ea7c5ccf3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_191 : CheckedBoard 0x8001000000800002000000000000000 0x2000000000000000000408107ffea200aa2222a0000000000000000 :=
  ⟨checkedBlock 10 11 18 0x1242491b838f91a5aa6d1073fcaa9920e41c6e319327310924e4d606414a8397c90d233091fe4344ac46065f0d5289bce69d13f4be0e434ff47e863fc839ff1f9180fc825381899a3e638986348c82a8483a46d54344ecbc868fd8c9215547ec647e434a6aab11be911222a940c7e926a243486a6486b5542ff10235542414829f5528691941e06899beb63fd234d489c347f89997c0e9618c829f24127e3e4c763222868f940ca24360a6f21a40d0d17cbe769725e18e3646c32c160646d3f40c9da7ec5cf42a482c6e06531522a5fa469963e2a41a553118c9fc4d48d98f3d4a935536322742882b9a9bc9f903948a99dcbc8c899262a9979fe1a2542892a9d10d9d90d83aa58a4fc9dcbc26552c50c746c65fa31c548772fcbc549431f2223c854c7d8e398a917c629828384cde4648391b93aa4c11fa548c9822a58a4fd3d2a52a31c2f4c9fc4e93b86837a74763ba260a27f1112f3991125e7f232c18187d46c3fa75524f4a8cec4aa131963c1431e7ea28c7152a1829194d612cd2529a87f2758efd9191120e4a89537895414ff3f06f27b3b1530520f094a91f0fc9acc512c709512b0512a255533f3792946cff0d6abec839313e4e641482c1c83a7f1107618c1f60a0ee224d20676314fd89c347fa0e204518984a83bafc7c1fc1d119dbe52e1f486994829057fa1a43432c149936a54434618887d7ea34208f90d23198b0d24902970da3189dd5466ca47f98f8398d2a735495f1f72311f0d78f0f91912a868a988c7c6ac6ea62721a50e4e43622355f6354e6633fafc5ea5a415191425b20a41e766faf911143190970d10d20f2f09d82cec76416066f4b90509233636316070d21a25aa44353b8b9578186aaa454a744ea6432881629353343e91521548a92053a8d0ba45e864d47e9aa5d548fd40a867e5f20e9492320f3b4a4629120399a2b9f92756c7e885209079789d9f93f81aa48c8654eb1e0a49c86cd48db1c8290263cfdaa6f0c52f8cd448cd0b71910266a2442a74ca2be449058db1cc9a5f03379fdf61bc62be45490786a146297b1126653e3653e4f6b0d2435432917a86862a3486c845e9f62361b6b888fb21b337e933142fb94d9c4b87cc1c41d52fb21b33af889ccdfe63152414964ccd5c78998f98dc3519af9212270d1aaf97f9dc4467623454d360a22426434549aafb1f723afcfd7e247132330d25e44cde31452ac48c94391b352e46513233235fc445fa46f92462c632868c514ab12fc5f8c691b347f8fd9197e2248c89afdf35b1fe9187cc35423347fa145e9114a7463b5fc6da246c408ec7c96c54a1a43416626417fa5c4b9058187d0ca9d548d5409bc4689f99432a355219b033b88698a83c0c5489931c564148c8b723af841e06a92065f3f2f88940c416362a48d226475f08981cbcfe194811526395f6aa3463a24defb1aa315133b90d4d47fa22c510521aff62a644d5fa8d54862a4635489d1676977cafd9267 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_192 : CheckedBoard 0x200008001000000800000800000000000000 0x2000000000000000000000007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 11 17 0x234c14846286f1f33718a378c546d348fbfd225e4379421bd235fd8c83a0a2fc4697e6f93a7d0a28450bf5824310a1bcd21eb1c50a5e9b8915f8508832320a7cafd3e6713e4284fc144154ac15088513efd3149b9273f63280a864613f2712317b274f9028509127c8afd5f9cc4688d0fa353798c4887114a91688714660247441c4ac7c66822a157b554fb444c8910fe995299b010d14c89933b14f235482c1c990631f27148c9c669831923a8bbf4428cd4344a87352c644a8cd125326320e7c85d4cbf53e18c31be522d106f42ae44c8511fea54884661a5142b15421c4cd31c8ea033709f4284fc7c42abe57d3e6f1a290a960e3547944c14428854f9fa45ca127a2666e7f80c8ca48c50c54f97ca54288513e48c9c52b360f194688ea52fd122c52020e53e3fca2214de5f13e27d321bc669c52209c4a974fef919a175aa27c6a932244de35388fe895f96c529fa225fe3547f31c8ba6e27c83b16b641c83a144898b5b6696e0a2a4c528652551a5c0468923079190110b19182435398388516c868cd434528839c59a3f5f35b14eaa916889580c14de334c51f22542d21a65368712271d4049e2f4c533aa44a8c547ca23151d20317249fc2630d29af945d22434fed50a1a7dfe2be2542da46869f7c9172334391bf57e4b2628b90d4bc839c43794a8bb34328654c95f9bc960a315132de8fd9c47d4acd8890d2522143fb3c4440c8197e4374eafd660b251123543893763c1ca582b36aa1825fc5c608855fc348fc46c63f4868a582b343c9fc8690d1fafc7e97f632628b90d18b45262638895f246adc9e0a484851125b18c98a335f194fe48d0d2be3f5fce4ce31c86927182bd9ecbc2969a3050d31eb24be4f050fd17ecd2593121a60c0cbd9786d37c44534a6d4e7a306c2295571aa86923c490590d7cfe27afd5fc5e0229444aa4548c5428a924f355f92c7e91118230476855e94a3f42f0a2174a941c2eb045ed50760a5428ecbb05508d51fa1464e145223147e97c7614497235f9cc8186aa84e21b532125828da4160e51512bd29450a4648e2e4c61a88d8c8b90d246d52960a5be23394285d17a792231908f9cc88cc52afd6096c6a88121ab69318fa32492e85b3c9fd3efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_193 : CheckedBoard 0x200008001000000800008000000000000000 0x2000000000000000000000007ffe2200aa2222a2800000000000000 :=
  ⟨checkedBlock 10 11 16 0x45ca9132c535c404896a8494ca34688ff609e4688d11ab7b1a2a54651b1308e47c80c9435c8253e3ac13789918a0f1ae9f18b8f9ae6f6482d3544f9016aa33314682d2352f08d6b8797fa5e63202b38c9182256c3012f8813243cc041ba7c5ca9931aba869f8796b35c3544c61f3b1ba34354465663e13e87a16766f2764a94f6a8d520a2e50a405aa89a6cbe6e40c6890d369010d8811114c83df3175f94c6a8ca35462629ae18c210ca5d0b2313167617d7e2653b13f0f0954ccdc4ec9bbe46bb253e6f10281afca6731324046b8d14f8d727ed2fd2784ab04689229914a2f5124c984389014cc9d031f225468be4c1218854de4627cd135c8688968d44688d78f8a581a472513ef9ad9be0a4d46297d05287231a24458a4148cb16462e54a851a23450a4d54afd1724a90d21ac540480c14a1c8e7ad54689513af912a2fc351929e8190d1f32740c7e8994ad3ca63e5271fa9893da589552c7a2649ed2e4f5119e870110518ea520a9560b5d9217c274d23e44ca627cc355b13c5c489aa2a6273f5f26f5f96c87880a54638f8f9a790d112d114f6b89f13ed768c944fbe6b6265512a48289d6a8f9528a913e7cb547ca94821cc9922e1e91713a5b44b5439a4e43e7b0d4ad0c6a8d52c86aa74da20a9911260b54ba354988db0d1324723e6f4a94c4a880d651d828952031d528c718f0120a279054ac3463a95321f4a514a9f7eb5c7c8f9ac8a64150d9e82998c80c8c6ba9532404298a52da7dfac56491f124428d73258e345018b97c7e95b68a94808d51f8c53f6332321e828494a91347c86a92535454ac05aa894696121ac92523e6275321e3446488e1a80c5c3894f4062ed51f2fd5f92c829112cf059095f0cac113432a962e2449f13e5fc863e294829bcd727c998192f1bc3f22e315013f61e48482a7cc737904a99058690d24a1651b054290d7ec646aa1e435924bc99324929ab1f4f92710d6ae044aa946aaae52a362e8923e3f44cc16be18a8120b2124ed51aa448a97ed5e2ebf2588d2029090f8b90443e1a2646aa962e40606891824161a81c645146aa6512bf06913991c644ea1a89afb1c8790137923828a5628d5178c520aa4b04628fd4aa963245c20c448b9176a93d4ac34afa9a296723564ea881f48c7992c15129f2d882a74b390d536a656c5f2a70f979053547ecc63f3d0a2255110bf05648910df2521a80911c292464a6452448d461a566224d53d26b172c64d4db11988954454a5d07e4d61e49ca231cde416a91126232c344fc14988c94a88696ce7510de4f90d11c9d828909ca4f0560c64c6fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_194 : CheckedBoard 0x200008001000000800000080000000000000 0x2000000000000000000000007ffe2200aa2222aa800000000000000 :=
  ⟨checkedBlock 10 10 19 0x910fa3e6262049e398afcdd22630b6909228d21afd0e62894a24454cbc7e2f488b1c8690da98869767a31c989b4bd8886d2360a63091546222460aa94490511a7eb1c6493f0d83bec2f5024a47c93e7d7e8bd10586a451abf082c7c86175122850218d05152891422265e2a48982d651148ae43e60e434aa436324346ba85fa40c8196c5e8b43e5fa35cfb5e9cc828fa40606c73c8c920e951f2d5464889f2fd08e829052540bcfa4bc82b5d0721a415a2435f35b1d9057d98cba41c47299cc2d8c72383b1f2fd4a9e52214c86b2486a22fb408794347f8bd80c145e85d488818ec82becda2075b206fb398bd614ff446324344ab5e6a6344b0441d1a4044f978c931c93a7c4ab04a4a260a888f940444aa48ca74449294e89d1e48d152898288988bec5c8c12a84ea048d2789d2258e53159070aa91152812344a8cd4e8ac348145aabf40945468c90d48d4883d5493c4490718ec91f231154195f6648628919a68a352243258bd0d71f58e33592951fa3259a8d0d24d5aa1f2d59888184b7c9a466a24794a85f20e4f8bd80b551a9d20a3c90546834a74838630ba9f44b552a2548d68832626bf19a4b53a8906a7f9e5f2912d9c427c4ea25f62744ea248d298c707e8d21a288f998a74962441a89f4899305154b622482b1c828ec639019c96c21a6d63d446482ea253e244810c9af98df2405651cd7b2717a89889334988bd86c45f73508956c4488e1a436262aabd9114167a08a24a4a1b077daa5aa3e49f19a3e4fa3e6ce18c532bf3b4f8ec898fa5b0c96a93b4ce0a24468c9c6a8693b0b63f1a2631a2416b686c1c9ac8cda52a346b8c714c460cb0f1ce76354a53e4c62a43694a9d5ea05fa6721a435727c8f94a486907255a30520ab19052853e1b4a133afd523f5290fd23122415315c91f68c1c5087a5f468c720a4165e639053e4288fd206b241552438f9533e60e9f26241d318799c82871608fd98b5c338d71528921f07829075eae44f9119d8aba7c414cf3b83afc562544a8a69f1ae5e93e44c5e9f4bfa58912fd2b191a27d96233931445aa475554157e2550713983939ad9f50d18e414562f51399c46322446b93c8384a4146aa252a414869137715a7e4e711aa529f21aa1ca4452b5ef6254f91ae4f17a7c89e2b1d8a51423ec7a295af0f1af1d639071424a8ac5f8f98f93b8394c5f907a4a1afb4fbf46889f8e871338d526afd948a521f0705cb442fb1e0e2430752d6463b560a1726d1a297a265f1c47e1c4fb1b57a8d2d82f35c8289f838ac8190786bec3057a868bf1822b43c82b5e9627c15afd2b1917e3453e6b85113ebd1aa7ca84449074893e5c95568c14762f45e88940e4f0520b0d7daa42d8f94ec7cc144aaf4763ed3b20e1f55216c2b298a17dc14bd4fbf4e641c44c34638c11198f8bd28a7cc715c44328950a6d14f891122518c8f92544e9f64f18e2288933cd44f8bd289392560f1938827e4efb345522947d8916ad24f97ec1427e0e1a30f988c720b197d8d14445ca47052f5ae17c68933246d64163b0786a349685 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_195 : CheckedBoard 0x200008001000000800000000000000000000 0x2000000000000000000000007ffe2200aa2222aa880000000000000 :=
  ⟨checkedBlock 10 9 19 0x35483b14628714494440468b34549f431c38a14a88b93f6475f83912fb2a22160e41e461f1f8a1a2463c1eae8d145ab88920a548b47a224d51f66d55e6a1f4d521afc829a227446a5ed50aa6a8c9639c512294528ec2ebf441e1a175fafb20e1db147f8fb888ff10c62d6e623f48983afc9b8a11424d1c60e0ec50a94512e95f2b65f3149b9fb0766a350a3ec2fb449120e17d07429328d20a2345617c4e9450a713c96c278bb9445f4e85120e3fd9a48eae8d1fe368a191a0ebf1f2838ff1b5075fb150a3f5291f23e60f3b25243c628c554afdf22b1522092d021549a99a8d11aa14494c4d5fa13afb464be0b61758f054760e3ec8893a445076aa34a114219a8d11b076ad54638a235482a751a71448f91054ea070707e49c7daf487bfd2a1f682af512c10cd20e8d7e99c344952d89d41df6993c8c71228d1223b20a1524b4c9aa0da99354562944693289464448ba225335b2a6286be6aa0707338d54642e9276490d6ac1c9efb0ce3fc95159116adf610c33b54770f3e98c2f47ca3244a04489012fa94762fcb93ec5fb5617f5b2623e54b938f8ec3620a7dc7cc61925b0f917c6098cb63e45fb47018f8edfe50d011a34b47c289053ee3e4fbb9051f24b0958396c6292248cfb428ec344428ec82c1e767dc3c7d8851d8815fac664c3e54b4f3ee1e43cfb80c7c7d8a79058c92746464cc61a951aa2648e2335791aa46b8d7305f6bd27cbc7d8fb4884f7710f3042644e314608ec648be87012d863101a1a965f91e3effa98369c42549ab15aa3e482905355f26d38a44868a9354be465273ee4641454b44256432383a146a90d13a68c8c274e2f928a04868fd1aa3b20e7d1a2857c90710af98e85285b2085296dfa3f5528501096ce291828f91f2938b6d10b62fbf4839f5321076a85f2a471828d17ca147ca44a23343e8528a5bc9aa5b14a7dcdcba3e47db54e291318513547d9a28690748df28540a8466907485323f49935d191aa5f86bb0438877072dc346a886f94891921b3b1521f237628aa510a26aa8502c92023e50a17d075f90f0f87e8fd31b044449e710be13495285fa38a14264c609c6338a44b64147fb352727643d022f48390f7c9072ab44d7429072476f60bf42d8ce631d8854452718c2f85d3887120a6ba54c65bad9190e24a9272089988af47e94b357d9e53e1aa4b5fabf1fa56e4648ca1bf61e9c90f10a1c96c98afe1ad121e3f4a6294cd1830521e338d5102ffcb8c13c89f528817eb24a48318914fd44b6a1a18d55fc0422444c3c5f90f2fc9e2fa543c8d5318be214c91797e9f2d93126ac2a546ac04fd112428b17eafc6095b584bf2fabbee2e214893044710197cdc4f88583afc315f2294852646b98a798289135d9227d075f85d10a27c9c6b899238c56489c4c89935c94a0ebf42a7ca65b0c66090518b394067a31440a2480cf4be48d350baa10bc91c65074f89f113718f891a7d075fbec7d8811781e31a6a8c905122fb18a33a3e415aeff23b17428ee0673 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_196 : CheckedBoard 0x2000000028001000000800000000000000000000 0x2000000000000000000200007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 10 19 0x1b5922bf433f8c70c1a19fcfa4f487c1d4327e9bc94338c587c846393f7e8911229731e0f1f888fd54c87d0e2f632de2feae2244ea7a9f9790d12ec506718a9f4de5e3164a718389ccbd1760c0c25c6392e2553e991fac112e0bc44a7d323f5822b88891122609fc989177ec3c8198f4f87f222354a9b0d452715a265e45c8bcbeaf4b1729b8c12befd379112fc91a253e31cc13f46390d21b6f0cb1f9e93512b05448975fc44889fa27c5e4497222446a5492a5ccb231f831d7c44afc84b1c3f885324c724e574e2d5208468cf232223264e4153133dbc444bf0f4488899d7e9f17e8790f5ea5e8649c950f2bd40c3f87f4f97ad510d3f89d10a98c34562760625c80a357a2f0672227f6a9531aa446de1fcb21fd0a9f2225ea5e8613f4313e9917ad5af8850fc4f8648a531a7eded593a246b87d5e85e8bd17b3da8a344297afd888bd5293d222630c70d3f9965e31c38c9c1f86907e3549e9138a3431e0a7918e4151223444c364e31422e048290552e0d0a326066724e2149ccfe1a10b25638952144e8fa40c81b350ac5888c7446466f0de87862c457a27ec581a5e0e5b1022145ea645e98e7e356622f486b5448bf447d8e7f6089118248b1cbd528c727e3fe4c7e902888fe3f6622f54a405832f21e5e91763d0ee61f4992a44fa84a5923548bd214fd3c9429d0de3f54a988c121e8550b1c4f87f206672154a811fa4bcfd4c90f2044091163b541fa654a4150d25e43d0b4313ab3bf43fa06435636ac9d8257d1f919967a21a7d294a993e5ecbc66a1a3550d09d21a993e89942db55211a435926727f2d10a4fc958a54ca996d0fa1c4497b361bd3e21494aa437c349790d62c46722be4a67f0d1431f1e5930520a316072383867222235aa43419d1ad536cc410a92c0c5e96e222f42b82c1c27daa3f9051723f0cf0781c8d7e6b21e5a65e1bcce13f1124e4e98e81c144aa02bd18efd6089928645e02d518efd9884c8c1af8c11835f1d99e4622f0f21aaf917878ac828d54c440887176487f13e85378808b3174b88140cbd21aa886f3f90a325025eb041da06970b85d40c8b8970da0437a14072f2469290d28a2049e25ea681c0440b265e25c6a8f4294d5b9aa72f8799c5e1fc6aa4b2f1325f0b20189933a5d2320a57c3799d2243d32c7182435523fc0c3792f4caf43790d97a3e19ec64345e888aa50317cbc4bcda2f60a6f809431532f21a245fa6f648c71fa4bedf1721a14a955be2e4458f3187cf4888c180880a625e9111faa50d554cc61f2f21e4bd525299e2e2230f21e6763dccca1826f25f0f0fe2065e204409927123e1fe5e9906f97b06022a4609bcce26a50e5e4bc9acc61b1714a4b5695ec461e2b091378d547ce203448a1c8c33a245e8971922153e2ba18bd10ab5a7cced55f8cd5b44ac146489f2560a57e52fd1fa88d0c25491ce60a84d24879118fd4c43d3254c9f979391935331ca999caca7e0a28b532fc9f88c3443486d449c99a5567a91a4ac588c0e0e73 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_197 : CheckedBoard 0x2000000008001000000800000000200000000000 0x2000000000000000000200027ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 10 19 0x7358c4691f4bb5c8188d278bf43c4cc9438c7d2e43ce78f0da40464b0491c9c868fd6897e85399012246b8d58fb24fe9f20a3e4f2314469b45fa7cd720a868d71f29fb78d72531f43476fd4290121e4f9fc254f2324fefd609bc142c7172d1828c51fc8fa345c90d3e89548c1462afe221a466a344a9230512ebf1f217d2e405139186531d9223e3e8d1d1b5e0afd3890121ac925c3f8fd112bf26a62b253a63a7c4b89f21b3735d8d3240480c1482a548087f3449287627602d7828a5a0b1123e416de9586cd4808d14b90d13b016487f82bf5823f17e35d8e31c97319052fc8694f5e841638c70bcc6fd2024443fc9481c066a7eb04de1930d10ac5182305930317e2fcc52025fa75f26322657daec71f86ad943cafc2266e1aa895fc353e672a6324d73f91147d7e47c8fb5c25ea66331c3f8c954d7e91a3e27bb8d111144c34888c97c90592d6c13279172671ce0323082bb84c87f35c833d1723f646d1c38d56143fb466e112225927f2029b8c51f25d289cca649c6085f64dbc9a9aa17e0b3715c7c448792943fb0489138511aa6b0da07cfe8d1f28f8731fe02c92988d2152333c3c1c5121ccc56a93142afd3e224c71aa96a5c0fe63878c9193631125f0bf19289202a56a9fa3f4f8f91935b63c7c3f8bd2b6d5a9c4c3f48d20a61d127f19d3e3458f23af8d51fa80d3c929136aafcb083fce50da78c95fc15231fa1993586c3e2f4320a17e854f905379050e6bf0e6994a8730e6d56488925c4f9cc326be2fd3e32491398bf3eb54c640486b249c89f8f89f1946aaa2958890d64c1486d7c5eab6274892153e2fe073717e3243320a1b762428bd3e7323e43e5a27c98c3eb227d2721f6b8289f20b0f21e5552d2a7054fafc978886327c44c05921e4d120abd5ec68b1e47433884f9c43489f4cce48e91d87881a66463796b27e2f4ca43c5ed54138b37d2893f27cbf115f8c1923819bd2e852223252a2744b82740ce64053a950de637c86f0de975e9f46492248c271cd324750a79629050634b90556d312853aa2be50d0de8697ab9404216b227c4fd14c7918799688551496c3e0ad17e8d513e8ed4c49c6aa44973884fc3d0b0d26e91c0c428620e21da145286742ce58e41448a224460a713553e445034bae4379234e86fa993723a9981c048f9274f943879271c442a1a9129231c6398eba31d2b0f1730182b451b0709f6a943878d5244609318792e7f9e91d22231e0a67a787ea95374b45057a52452a358f0517ad524e235034ba6311839431934d223311aa25d1f28745a8c5c529826ac84b9977a18449fac126f3186905304a694e429f20e0c6295324dd827f29efd4b9051aa83c451abd20e9bc0e0243486c3caea8641e1a1830d2e60230460d0eab0515d12e6690d93c060a50c96c1e1f11688c711b3f43c63a4a31c63cc53f27f0d8886f18f495ce3afd24231c37c3c9118e7d7eb05af2f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_198 : CheckedBoard 0x2000000008001000000800000000000000000000 0x2000000000000000000200027ffe2200aa2222a2000200000000000 :=
  ⟨checkedBlock 10 10 16 0x13541d011a22653e4c44288563b45f250cb98bbf444d731d091a5439bf5f23f62ec513e4751148dae244a1c3c3f58e4fc562965ed78f86d0c63987f27d3a99809231f2274d138c044ea46c583c147e907255823f50a31c8fc8c63c1c4a8d112232a7452a54fec121a3457213cc718e7d17a53207571fb2f6ba160a6f18a445724c69e4454f0ce1650b311aa3562ea53284c6c71d4060e3f49a93e1fd8a31c8fcfdfb116891121f1f10a638c73390f47eb24046898f0f88887b1c8537c1c6ba0e35dfaa58294352489cfc8190f33a86314a49018bb545c89d4c9137e9b4a73d2861b5fa49c29bf486d11aa2757b6894581c1e468d25e3e4a62147cc3c9f1aa91838f91aa3790731c3e2643c4094c40a070722f133390f19427d0227df24de0707398d5286630811596b18e6e9f4bc3047ec5e1f4f22e2749e4dc4f978de19c6ade481cdc60a769e48ca1c3c6087d6abe6e66515d13a27daa4dcc7272a44a952c57cc1e02474d51aac113a295aa31d82651fa3558a415c87920e528fd408fd45c7a23522850e660a65a2a11aa7c90f1aaf92987121b030f947502a9102a98813e454c353e8199c4f89f255f248e06738393f43c8199e263549f1aa8106940be4378f2c109f608fd20b7348cda354f9246c19b86389cf49b87ec5e1f4f105548334814a9fdaa205fa23ef940d826518a548a90d51f67a3f5524d6067f4e89d27a45d52fd3e5024115227ce6334f24088181c1e022047e9f44cb144089d3e87ec4d8b3d11a4054a3f440c35034c90113b0d21afd609949189d7e90d21afd6094daec920a4163e13b01122244ba32902f99e89f2ee27e3e18a819abe64e3e43c9a22761a40a7c86b24299fc3c89f8699e220a65acb5937319327f0fe917c91791c04488195227f7cc35aa3444890d6a9b50a27c6a89c4e92780d14a9905bd977938cd20a4caa4bbc9d3e4344faa61f3324b030c510aa9c788d27e811f23e6c2316129918a49d22d54f88513f4510219b37a2846a147763af99c4089f125289aa8138881429ce0ebf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_199 : CheckedBoard 0x80080028001000000800000000000000000000 0x2000000000000002000200007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 8 10 13 0x32494dcd5b2528512e27ea54f8a514b013268621a9fadb54ad93e29496c114a354408cd92294c114a19b245612a6ab249e12a6a8a10ed22c90ce494560acdaa54f9cc80949292c99fa064348287386b26b76f25a25c44b3448b161a436525851119a88c3d0a2b652ae44d55b86cf5fa0e25cbf5835912754d4a1b44fcd487d0e224d49a919bf889303711133593b245fc3b56454b261e076c993d0caea73538689912ad513f3b8c94d51258c3452c059b312a2818ba89fbbc042d99b0da18993564a53431476c197ba890d50d0ca5c0ec213e27e4e730c51ddecbbd7ca890daf8a8af6c99fd4c98901bdc0e7b45 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_200 : CheckedBoard 0x80028001000000800000000000000000000 0x2000000000000002080200007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 10 18 0x3544ccc432932a519a1fe3e52e6a828bf26b053142fcd64d54ad58891f7eb247e99a356630f152808851933d2fc64a961faa5304852f4a9219dc9e8c5b24468c689202318c925cf52a7f6a8235aa42c7c448c96a88948435513010589e90aa535860c648d259fd8e3f2724150d112d5548c12a7391829c97d113b89aa24868f46ac44868e2c11aa428d544a353e4149a8031157c6aa2235440a261a26b311e8a5afb24fe5ce1e27b3f27e9119b0f18a4055bb792918b5313f5b102314ee7f88a643f83fc36c60fea59390191b54d6272809537310a808d5548d51930daf9dd0f3987f2f42d90335a1e9924a8120a48dfa2d8409fd311fa3592e7e4c55387dcc828c6938fe27d5326a2864aa52b656d9a4c6a63242d9fe4f0d24e64c15aa0f2258ff27609250fe16d3e8695ba2cd6228909d939015e8c986929252a4dcc7f2524a493b06c658eb73f14527ebf237e9312c6336a62b28a52b162319bf8fd35498a8a5f1fa20a2b9c8c9192412f9ac6a86adcc98d4c7e91a4b918d55646288911ad51586513a99359350046a98ec925c4428b191023cc96c6fd9f9fc969192046a961496c67e9027f9fc3eae6717a49dfa2858a49c8249449cb7050b6264ba16cc70d4486b0d61f0be3f44cb347ea158e5b28a5094520a9d2f5826ac92a475d28ab4ce5fa9faf83b8a5608ec4288d1d90d4b8a51fa8d4f8fd3f92c3b8fe1fcda33463a14be6b046b1e722748d21a989194947ea86c68514292c9d3e4347e8c71950b391fb273f96c18a8cbf53e31ca92329f14ac164dee7e16c92c347ea1a6389740486c966a306435926a4959b31878c910a412c658d52971824f1822048da68c7989052622268ad5182fd648fd11a5b3393154c98a4232531ab9cf262249ab546a88c9096c6b2f625486b54fd2d8d6c720a435192491166d4c2d90d3f466d4d1a264669fac71fa816499e7e7f2024d61a4356121a3f58325486b24446384aa9622d5089468959fa4a60c36630f1021fea21fd11202c12089541440bf632274a289d82b043682e96c2f64cfed5448990c1a29730514afd3c85f18e31cfe8928a4d4d544a33110fa36bf51a9f09fc3662133252e6b22a43f902d53f59207c889cd3ebf158a5202fd54ca594b63d6c7e8672318e1ddfa49431c42dddfaa527b23a29390d5b1c96629f0ee828b091212e5f32c344e4b6c78889713e4ab1c1ac2f638a54892e6710d358c91594fb1e7a997e8fd18f57232194468b6c73f8a521a8912d3f63428fd0b663d8c36aa222488cc498d4cfe3b85b50a7c489051b5122242253e5b2624c4b6c73f8eec96acfc3693221a85338505512db546a90d4cc44fe3543193f2f85b334ff0d1ab05c296313e31c9113e855292efd8cdfc34a9616ec648c4296d3e27d92bf1f8fd0fa2707c7e839a67263f464c641ad2acd1aa57cf3259f9352061e7f0770e69fd15fa236229f272928c71ce2231513808470ce5b18e64cfc39a7d4b230b6192a98ac638922544ab26a24e64a5b21a3f6c629452c8e02294f22546159d935f3f94b1dc529e48094b7e8a53f41b508951dc5292aa164afe730ee294ce4b4f8632627f87b042f43 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_201 : CheckedBoard 0x2000028001000000800000000000000000000 0x2000000000000002000280007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 9 18 0x80899828be2050521464bf67e2e642a913260865255aebd099828d52f87eb267e2e44ab557a326437b13e8c93735c33a753212b053345e83f4c8512460ec517a35d8a98c662231432cbd0730593031722f5aa2e4d53f8c51fa1fe2265b58a93343f4fe232fd4fc4413ebf5eb54ce40c66a44818fd3553e6783d8c416a62e52744e7e19c899fc3f9071f47f82d7c354c93fc7d8e32441d8f059086757c3ba3f015e90917b0120e1ab27548c71ab27808c718ec16bc148292f3f4be4667e3f46a9fd8e90b26f62f494c242f53f0107f27e245fa6099c93c1c2f8674edc53e3546ac9e022743fb05af051aa417123f49d17ed54fa7e1fd0590b2420b53485521dd1f27ed75e81e9fc3f88d1fe0b5f08d3fc7d8e1ab551ae6aaf46090321bd90c2617b0128a2a67f1118e3569a31d9ac923227e668fd5c9fe236b18e668fd4045fd3e1958ed5848bd4647ee2c9f953a89b47ea66226729257d1f63a4307b192c5c90781880a64aea332509d4fb157a47c63a64bd6689d1192329f9fb1dfa2f45165e4fd015ecdc27d196089f7e9271aebd24e226fa40e4a9f3392713f2183a744fdae304bd40d3eb92be57dae2350111ab293f7e99eb210b4508d9c99e0ec7828c52549f182838672de2669b4341dfa2659ac709941d8e2653a31d197eca5922649383fc2c249f9011bebe4f842592586be3fa18468ce9f83b1c4249ac9e5e0ee216129520a9aa2449d3a4250a8d4faf5aa5b0c718ec91fa484508a59cd160a2f47ee4c6aeae129faf8d525d7e4f46baf45e8bd3250524a41693733b953151a9c0e7b4517a27d218cae48489719b5327d7ad51123f6120f29f1130188871232c9286d72867e9ab2713ea4d160a2f45ea32c1112d52880e5e18e239bc5e8bda1a7c7e95317a979dc9623e2c4489f4e92724f096a9357e89d0e244af49393584b544f89f9abf42b5f0bd415ab491fa81851202bd24f03279350fa770fa4b4fa64ce264c90a113b191424e9c4c54f8c954c147e838c143eaa4648a12560afdaf8fda1b1c4f99a93c0e0e73 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_202 : CheckedBoard 0x10028001000000800000000000000000000 0x2000000000000002002280007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 12 17 0x992264f2430f25a8297a35d0a6f23e47d824d54b2a3372587722489a3ec723303488bd26f516b8fc2f43789c84a7c63b267a27e623546a8bd6688931f21a8cf46acc4c63550d2a4828c7668cd98c642d84fe4d0f90b167e2350f4248789f2e6a3299bc1c5491222490d5d0718283a7e1e4f49ac64668fc60c0c668bd9a8bd2c70d2631919351c992c8698a4c6325b2064660e2243fb172648483d1464c26a23559387a7c9490f21f2d4658ba79f99c668bd5f90d5fcb8885be951b9c1c9a88996ab30f4fd0c92992528c9388d7428891fc9a8bd8c93743eb220691a2cfcce3349ec7d9729a496b30f26ec98396141cb0963819fd6f17aa5afc638c7808fd89c7c464318c164d144de73599f97e4a4bd17ab98f9bc7e43c3fcdc9eac73f2262266e5667e6f1352023f58244b1c48ae63e2f5135f91f35c8c8cd9a9255663f639f8fc49486b167e23e304decba46b307c78fd2247eae4629130d27a48442b166e355899fc1c1bd8a243513f67e6721a41e6e556421e64b4324a4ff02324c141c83b149fcd66e4a44658b2581d148c9722149ac34899ba86d74fdac989434b886b24648b6ab8974cdc42185ba1af48c8de54cc6464650ca6b17a449294fa64c1339311ae2babc0e7e4fc9fae4354864c46ab2457578f84288586992d7921a9afc4fa4a5160a5ec7e0f772123149f4868a31462da466cb49a92250e0227ec56b9961a28a4c6030d25a54a1a41d250ca6bcf49e8814b95383d1490c272ec524a1dc32cc42dc1e1b6d13950e1afdd393520f0306386901409dc649127fc18a9c0ccd12b0d14a2253a52e8652caeaeb355493965d4326b3186b54a595b263198695b9abf4869fac11820ca634e90d2a46b90f48a129727a90a958a2a4950c70d66935145acc35737ea66e25849aa7ac92a250c86cf5014c84fc360f4511290860ae48c9cd3ed7828356d2fd1ab5920e4fe867e91928646696c998919255af0d2a30320e5cc865230454a34304b6892d211260da68b5521a56e6e56cb9232734f8651fa2e5593696d8b9f8c14643072625cc155ea273a9b5c4f8864649e93daccfcacc1cb65cc44cd4e70f21a2247ea94c1acc057b2f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_203 : CheckedBoard 0x28001000000800000000000000000000 0x2000000000000002002290007ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 8 17 0x1310a1939612e73187c1c57c4fc9d9d8385f96c348a1142c1a7e4f07b58a8907a986d5fa7c5f907123714fddc2f60e2fc9b93f93c1ed66f258c71279893d389fc49c93cf69249c9f1530f838c143cda9113e3f8c120ea19383f265529506d48895245428d648912b3511224dcbe27d13a1cc4338bfbba5e6b0d1534fcee2f465bf93531c5fa7c9a94b5dc3fd9493a7c8d86b26861230d17a6511a1c48d2461ac911aa583c24a688987925849092748d55431444c96130f1825253584a1f015e89718371182bd2965356f608a10c92e9014b8db27a1aa6770e6409274895350e1e50c48d6493ca6aa2549fa444c84cd0ce64889966c9d930728618c7712a1a95b469bc2e90a18c569f0973b97d29b7b2ab6b3785b1b42ed853f6f0ee739392d5345ecd4a186580aaa6992a24878fd4b90f9895b63cc920e3267e404c9a1971ada845e87712e64deedecd939292aac7c9e5b3d8693147c8793d1930712241d42779494b20e87ca6624a45252983b264f0d54cbc2969a49c50cf5ae57c4febe2fc89acc36720e309212410fe49d924b8bd1929f33a24ad9019e90d35ed62427f0bd4a53464a9467449cc225ae4d4d713ac92c501868a94063e659791f27e56e9a434bd5febe2f45ec340ecbd869723fb58b921abd0bd9086f2f6d6554adb270d39848dae076f28a1bd4552e1b0197c9c9294d2f4ac89d64a26424bc9789564c9e1b432424e86b0ec8697a671925c92a42452ca57a86cbcaba5f1fafc658232480d6464dad2f2be9484e6b61cc4497b6bc999c648890e6c94fd0c648c14fc6299b5b9c9394f49780cbe4f0d1824958f096a86ba6b27212304a993c64638c14e9290e297489354fc7dfa57c9cd0d3f18e2a4de2145b54c86aa21af273f10b434f8c564c842e58e27ce71f26e9cc94226fa3249b9ad5213ec913f2f155125c0d649c93966b26be3046087728672c997d6c378951c4ae932488c1beca5936b868a92b650450d6ebe2143ea76aa1cc891c6e29f286275125849d4cb264327232a888caa6acdf48ca945e9274692152889bedc53e2948cab373142436b343243532e72f9cd160f05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_204 : CheckedBoard 0x20000000000008001000000800000000000000000000 0x2000000000000002000200027ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 9 19 0x2fc48afe354914f848b557f070fd7f8c14fb44628b982b5c6b8c14f8c50e27d288d727cd24644f93ad12e5422a4f9464d7648911aa8127c6a93e670916a854a460b075f9cc19a48a7e0e514469c47fd348289d60899276e29f1323344f99cff46ce5a21222448546b457213e38b05ae5b2ae314fe3445e9a309bd8c519ca120ebd1a23547e2fd7a24f071af8120e794cc244c866b451b114f8d11a2992f46289968a7c465a26b99c928bf9b9ab57b39251a31f1fa504858ca3f7f8bd8c338bd7e9530fa549ab2113e27e32bd8388110af910a414c97c9dc5f8bfc78992221be0a4855d46a744e8e6cd4f89f3f4992421be9ea964897c35230705f4090745d0b196288bafc468bf18e7ea3446a960a31d5431e0a4157e2fc7ca4483a1b714c8a50735e9e5829f22220f119196711a9f8cce5a24149f3146a8db0d0a58291d2948ba7252bf4c18c8c13461a675c91f2232f18a25f0d23efd1fac132b25af331ae9b90520ac55f91d18a85509172952306d6b923050671fafc918bf9290586a662218c991524f88520632bd1377c8bf9389d4dcc62357a2fc4099211a585024d4fc8d3217e3f26ebb99c88a450ac51237c922d18390d0f2215721bda29a8d18cc1486b2583030ce3f54a3460e41c488ce6b96e464647e8d54e6861f26383a444692248d328b99d423f47ecf48699c4ca064e44cc0d2210c7fa6a354de8154b1593131a234460a7cd59188cc8c415820e62f583234fb468644d0523e3546bc164a346df23226326471710d6b84309ed791cbc4153931cda528bf3553e64d0c7e2fc68c448cb0440905488c18c88b8c14fb463f230da64c4ca647c8f90513a8d245a32313286aaa2fd926b8ff4e46a9a23451946a7c6a92ac90ff27da26b8fc60a72649056b85e465dd6717f1722e446324e44ca7da26b8fe67431a227d0535cff1f8ff2222347e9f20ad791cbcb74b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_205 : CheckedBoard 0x8001000000800000000000000000000 0x2000000000020002000200027ffe2200aa2222a2000000000000000 :=
  ⟨checkedBlock 10 11 19 0x344468c94cc051910a2746391ad5808fd6b8fc1f8828e285204563fc714dc6890d8c91927daea7cbc344d51fd5c864bc8c8c93ba7c4f88e1029fa18ace6c12022fda243486bfc8c99329a1cc47faae2347745e3e415ae3f44291910abf284e2414a146a743889d46b549e4148ca7c6a8c16b8c11aa8d5e9591fe19d0e2f013f89127487a04246aa3564a2f5fa2e6e23f9611a2b09057fa64d5a1c045faa655e2e45d511fe5349f4368c7c415a292b5c346021e43fb34a992a5e22ebf17f1f6a9447e8fe414bd1fe41542d1a1892af45ec05aec12988d2b3171327e92fafb444044fbfc8a1dc3fa65920e71f40480b54a22f45e8a168a65834314a3464a464d1132bd60b5c2f231325497a354a209ec92858231cff1a25be2252a344a8fd63b247e45c6f19a31d923f192d743eae2847fb24868fd68899246354fe8d809923f14a4046a9227f919924b0fe57e470fa1c4c8c90d17f1dbf89d1fc62c74246468bafc62a842fd0d26a4fe1ac9bf9015cd3f110a54dd238090568cbd32324d721a5090d82c6583031324d52517a5f9a31123a7fbf52e21a9124631bf4de2545913e9f9131a32342bf413ed11a313918c952a644a89f7e87f25602214fd1fe0a264649f44f9c542c1359011fb1f23a2fc5fc745fa7ca791d20337a88c94066a99888bd35c42a031960c0c888ee7e8771fcb11fa69608bd13f591fe6396f1130f35d7a94c4c809fa4060b1f918c5247014148c97ea6a4653d134cc442f4d710a80c64e2c181daca62fc6490f17b019a8c9192c11a22349acf5518790d64a6496af5fa4c535262c72f5aaff17e2fcee3fd1980863132771fec764c447f8c1808975444bb15925dd5112ac95fc5c6b97f11ad117a3f6333f0fe348c97eb1dfe4041cd0b05122639c4275a2345fa17b356aa348c8d58089547c80a258ec94f887cfc6a8d14f919272d11ab017fddc32482e9c68901899018cdedff678b8ff1fe8d13c7f89f0f0ff52b5c608e608d7f9dc3e57d4527b44878d57f86b6290143da20a3015ec5c64a22324afc5c6aabeff80b1c2e354389e51f14aff122414e22350ad10f2b90bd13e31ea227c4ccf51ad522efd809ae7f1a21c44688d82bf4bd9f8991aa7fc062e971fc8c3c89e3fc4f27d4a608c92fc608d11a2414baa1222bf42a7ce627c8690d469012345eff09cc63fc4ca1e4b0bcbf18c4f4b87721e971ff7759c609011a2c1bbc5c2e4444f1aa68a94336324d11ab01bbbfe2e9713e45c6ad55fe631fcce8625c4490d2e8d19a89f54e3227cc6c11174bb543989f9a9095861a435738f9ae47c80ae44ccb5a34d22e1cf2e8c9015ca9e6bddc868ff6890f286d54489721e99b490d43c4a8d75e9bd82171018b9fe354d73444fb04d63f19a8c8972035f6890513e8ccd41f90512efd305fe4955d88b468650ca1c648c8fdaf231252360245d379ac0e5e5b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_206 : CheckedBoard 0xa00008001000000080000000000000000000 0x2000000000000000000000007ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 9 10 16 0x1370c517a6f4298c8298a49cc518a2357a294d55cd7c66731422345d14d2b9fe858298a12a999057e90586b0482b55723fc264ff7cb156a5b1fa50cc5889250fe3e66e30572304a514acd4684337b446ab160a4b12954c9aa8452b25fa1fc990379fca61bcee4a8ff2856a46572c1153a587f2d9430c63b29616cae7742a960a4c45762c82a6610d271d8c52342fa949a9feb52de1c5aa9a4be0a56d192d57a2548292289868d1306433788b5c324bd153210de1bea213c46dfcc1528851dd7ad1152244938ccee2354ab910d0b777c3b5e0a14ca50b62a59216d6ac57cc1c3b93d54972978c114abd10a41d225aa84b920ea09352d49b937b8b4460afaa13b8bd27b07142c114a4f60e244fe77a993d3049a92da08a75bbbd644496a2958341cef27828fd0e6bd17aa517a52b1490ae622fb0a62f52aaf8791588909d1594d1a234298faf92a89d1448294c4887ec1d425a96ce2284869aa41457071fa29ab64a6625a96d0a3f4d50a91229088d3890b5982c1c3c92250812e0e284d11e46a911aa8138be4e63f5291223f486c044ab34b56a8c519a5096d32f91aa2147c954b92da24eebf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_207 : CheckedBoard 0x800008001000000080000000000000000000 0x2000000000000000000200007ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 10 19 0xc111a7e901868d581ae48194c5c91d344f92864bd4a5ac8c29c0d82d710a449171795b222b51f8f91f2d581afc868c523a43446a860a25c82a34c5389aab918386ad4be22450c1c6889512efd83b04829077e8838d17e8a513b21a1c1482c8d82b921a608c12992783ad5ae1a5072648bada40507279c43885731886a5c2454986d0daa154731aa8e9f2c5122949c60ea109112f216aae57f3b1723560e279394945ccbc7cc1ce641c862e48c8c12e4609518299a8d182a1688d55f9ce8645c3993560b5cfe2d439c8c1ce4654b4492afc4157e918b517e444a9c164e2fe864f17e7338c1c44a4e3fc91246bd6887350d72c114120abd83972d5998732248e96a2f6470724e49e4a355234760e35eaebf20a48daab9818b52f45e8bd208bd928bd0e617305fa3fc222cd4a9110e6fd1c60abd4cb443691a3f47ec9492c053214daabf11a415a22a64a4049e95168a34235a31960b5c60905b4850e0a63b06024147f922514ffaaaf45c9453fc97873a1c147f943a2c35825147fc14a94ca3460a85a2294809832314ac921ab56b911102b5355431fa6a953b5a623545b448fd7f33246465824be1a2d48091d21b3914c416bf5746b05ae09b234957f03a592f2465a84f1fa5b608bd80c1c29a46639fa234a94c9f45e89d4be0a64a2448d321fc50a454a275171821d9274bcde3cc157ad120a2d42f86882c349197a86b551250c7e8fd11b4382b05a2b921a9a893d2e4a3e5aa102d513a436a24164e414e2244bd6acce0e35457a185c9075a9c4b620e50caed539afe766b0fd6b8c11f9190fd433f42e8e240daa949dcbf5c860a5e83919182444c146b446aafe8635cfe7358c9b9233f8b9496d648c6aafe0e29c0c52a460e723688d55cccc6088c9ce5e0e2469cc5295fa1c3da23246f6b91712f9993317b250e6fd6083989d2a94382af532d11aa3f4d51fafc54882a3482c6582d791860a33231aabf24b6b17e3f94c82cbe074b3592c63868a7afd132314ff250a5315fa4864b591a2214b96296b3b888fd2224442ea25aac52846acc43f653270e6318c11f49d468733546a8e6354fa9762af42053235542b521254c9d8aca8ad4426a64250115952c5122aca86463546ab144b9aa3f5a25fcec9a89127b0927a212319f88d9ab558a54c3b86139a5d7ebd0fa1c45b2793562ad6224ecb52fd936b2985e8912945eae4bf94b54469534b987399452bb3fac8a294590d7e4e4ed232462154a731825baa85c9fad10a935b1ca2927526769198ebdb18a9122c764c1425452ae4a098e3057b236ac24688c5098b52e4b6484d5398c51ab5917aa89522f4a9b4cec9dafe2f52a2f5a235d4c562245489daa5aa2f5724eda2972822fea6639a2731aa5f96cc7118396b29b4b12e7e93520a3251503839cc4494a4b22e7e9179d8a29014b9cc54d2e3b0da355690fa354df934b90954c4ca5ce62b0a9a2480c0d2e635e9835a94ca6a2e404a9818a5096404fd17b096a8d52968a97398fd294a5d045ad15027719241c3bc05aa404fd1fad56091740464c15521ab015aa847e9352a6c528b4b16e2240b444ba324160e40c818b6896a9211aa416327320e8290545dfa5ae322b6091920b111a244582fd0b6d535ae65efb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_208 : CheckedBoard 0x28001400000080000000000000000000 0x2000000000000000000800007ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 10 17 0x4452720e13c732990333a44449071fb634d483c464693a14223078487126a732233d21244607074889127a48a1a279c50a8d1222444891136c949544892d641788b1120b013e91141c146122225c6870982a24a093722622809f4be505794048507a1d49798c76808531f4754a90d5452512a449190730a5e42491122614a923564be89202168851349195186d1c3ec0482993ba5c3260a25c8bcf69225d12122c927e64c5c3792f1dc1438bf4ee1fcd60fe8917c1b57a27883925a5c14829721a1be0ac9ac891122711125f0fe1cd224d4d6c99daa44087341cfa2a51212c2f8c6972c27312e44488b246645d112099c8b8894692e445525d3b92520244592494ce912824f40b98e2253603350be8087f27a899d93d1233b4051b1735a94808719490d45eda11a86964889114b9232473545e027111a82881869f49e1e48090131c9c464b4448972f8c592c44429354b9053994926b25237012aa8891b80d6ca627aa8c4492c16072322286ca48b83aa458a2bb432964b885276469ab141c52325888912224684ba35133d82d148387951e4a23439d1c399120ce91b1a029d9192382891496530922243cce48d11a186124a3a96c4890909b43919cc41d226b1258899d8a0a7010d639c44388674b871404e6444d63918a4b880c8cd658c76274689fa0e2250792c44888e32931cec44ac61cd7721492c26b241c809011199c829dca490538a020fd2a7320ab191240e026b91947202404da44c6e2e06f83a5653275eafc8897a45c62881424824b4ba3d24b0517a1fe821c47f1bc9e7d0ba4097d2e424a95a84b1bc46cc437a13230fd39c5c84923524d64b54945dfa0e26ba1b3c4685337833a345535944888fa16c7217c84c0ce21c4868810e671a49351a22238a34c697071206bca9a4f4691760d02b55f82eac2972122442d0e64c4bb0912e6f8697a8d10dc1a04338733786f072134de4f4b9275a9f440881244de1cc40a5d1a1bc915e8810e68d81a54469498196d11a6f11a0de8d88af462ac3034b846a5d6a1d5110de815497c564acc364e43486a36061f5030f24087318c8d4a88d38c252e25c7d40d6abf839110c62950516c5c8492782c0c37836aa48b92d5349fc5e4a0e3099da5ca616c369c57e910d66286f18cc52d8952fc80804318792fd0c248fa174849b47d29b1431c9d2e14c6d21a3799d52bd44ae44492f2864d5992fce3171434be6b0f9e8894f49a9350a8cfa4a451a4c4afaa4a531c809015e67a50c9ec8d7e48c91afd72246bf12e534a412ebf38cf49a8b69f983499394325f3d9dc5c5497f0f2524c491aa58f077e9272633519e8119e41e1e41c8da4448a5e6e41d92a924e49e62b927241f064c454a5eb241c54a5f3117f271fa1bc33a155241e8625c3b9c64e24442891b1afcb52d8991224cd8c71398e68e2150f10a2548225522970e22fc989dc724f44296c9ecf9a9312fd932919217f7f0765855b20cd4814b8c944858d2e469523917ec91529385b28727bf8719fd1e62262325355f99f431032f9dc5e1a2e50127b231493eb24838bf24f0720e6fac88564e0c8391a868c9b88711123b1ac67a36b21cc639ac83e0e763148d0a248d931727f0d5f8fd0e681ab237afc86c1d72911824a467c6c93c06b264db440ca98dd060aa1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_209 : CheckedBoard 0x28001000000090000000000000000000 0x2000000000000000000800007ffe6200aaa222a0000000000000000 :=
  ⟨checkedBlock 9 9 16 0xd117f350e62fcfa850d124b0d4b8929f48525a428813a88d2626735c357e9d21a40c42b26224f480bf4bf9189145d110534b502399dc7ea1649439aa61cdae17889f52ec50d631e0e4b9370044e923356284ea157f0518a314e61cc39aa4a5b14fa35c2e9114285f4eb15124450120a892544285b22213e46839c4854e8e6c5222489114490112afd12242c8c3ea5c4286b4ab04e6d14686b20a0519e0ee736098e9510a304711352b97c889226b3993ad13c8fd19c3e92518a8d24a7d4b9290fa90c949542c341c5039283918d0a4b88886382a143e92e91869252148099e36570ce828f2104319a4849b4339c5120b44f05644420c14ce891e4d69d5faf43b86341c9e1ac5ea362742095c94e0c4448297929c415c5f31a557e215092230b414888810c85d15c81208ee970be424fe40c8d8ab521a4482d8e47ec6c314ce3149499c952d9291fa2fb24c65718a814292d1030d252082392061a5865e8dcd48692927c156aa1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_210 : CheckedBoard 0x28001001000080000000000000000000 0x2000000000000000000800007ffe6200aaa322a0000000000000000 :=
  ⟨checkedBlock 9 9 16 0x3998c489fc868823f48516a3f4df3d8d884e147e770f2909252375349d7a2f5055a90b13b05a1c1c8c88d8589d202389038d9114061a5b82a249484adb6222544aa349497e2e11a45236819278ba54a18f32182840a222362e9528abec161a28f4b44427c143ac956a3f44088d7e8738294c7e88d11a1e5fac71de14869297e8951bc7ee0c67a224460a4f0deb8d051a484973f47e9b4f25f08d8688d6792148e0a71839010ea9125c3f88141dfaa52022760ab5b0837c1482a7475232acd0512b92ba256da24473246446364ea557a404fd236a195588911a08fd31c4aa831148e0e8d071398711cd0a4691111a4a484c46867309a1de2237c6d2a23512bd0ea25cfe468573b88d5ca960a21442a5c88a344460a8911a1ae0ab986b443a8fd4144161a415fb074688d8e61cc4a954b688548936333d0da4f4909ae4d2526ba0a34a083995cee41c398d68d63bf54a41452a373d4356aa1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_211 : CheckedBoard 0x28001000000080000000000000000000 0x2000000000000000000800007ffe6210aaa322a0000000000000000 :=
  ⟨checkedBlock 10 10 18 0x93a46a10c23c8b94097c3a86f25d8a1a46791182a34c5103615c88d5e94c829426282f91ba4c15721e43c97d7ad1246445055c8cf26b3126b01246b9548bd0e62e68a514facf246648b9b88d26d4888d0e6275727d2852ebf17e508452a4399a2975e8812163e8a540a5d8a46cda7720a948734b8912230509748a344ba22c55c8814141f4eb992236d12e45d050fa6d2b3232789748b1552464bf13a2752a5f0f21dc68dbc46da3a11293493514994dc523a28a3c6daebf4889a972910e69d46b3c41429c8ce62e4f22e51a6d5e9c411b0554868afd7a1f44158a415429118a81928a517f0b1a24e90d92a46da29452a044694a7d12e3452224543055c90311a524c72422443ab1d1b598288d18a48c1492891829052458a4b88ae444502b692d1743986f1a52244c141cc299b522c962aa48590910250e1311212c9192909054be0c9e32505b6ad43c88d40cb224505144de1bc93b45112d48190335903678bf12cda910d65c496444de893389512b112d4919212cf5982c9c4655988c0cb61d492a244494c4a89530a0654b5d8ebd38c1c9092f8c919a38a112c468bf24502acc2e5231c3edb46bdec52a1a28485d649da0d8c91a32549232854a7317e15c49d7e671aec7b189521abf2b246a844a8e2639b4b62f45e963548bdac9bc5098ec929e0c2f8972fb0d5e8c711a67af4b56b92e0a33e121b41cb3c2dab28111268af4a88564eebd2a4de0b51a1dc8d112468512b3512526f234eebd0ee1cd1aa9b193d1129114a3992333cee1f43b9126326a713791abd2d5ae17c6888d3b868a3481a0f3da0a94b55090724e3b99c6485d46a46275520e3235e9cc648cf5e8bd20e6f324e25b5fc1636465050c9193359db148d286399458697f24a48d25a2a7492919a2c358a49490cdc9192a7331dae1dc39895286514f2712b94320b7531afc18cf24bc8cd14ee971b435cba18d19a290d18b094e98e899a8c531c6293d918ec398d1828d11e49eafd12344a19439aafd9e7128a1cc7967a5636bd1ae1a2573ba4a17c7d12e15cee2a512d182a948387d4b90912b1b5f9452fc4a9193eb5d290da8124a1c66abd27ad62225c629a24a6da5f1235fc948388dcd6925448db5caad14a4a22d120f195f92324759629c46889d629091a29d2228cc352e1a4949451a27939afc3b8d115a5d9e4a4d1233052825fb3e0e951924c4c522ed1a48bf929111dc1449acc53a444e6bf11162b24e21bc8398ac919291222d13eaa482a461d8632528d988fa4fc9892946c349fc144bc5c414972b93526b25254e7235fa848285723693c5c6b9f4ee18e1b682a10c7232829078593520f0b2bd0543252fa95fa85 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_212 : CheckedBoard 0x200808001000000080000000000000000000 0x2000000000000000000800027ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 10 21 0x4348cb341c4b22f4c121652482ae64e416c64368e716be3d0f1723168224eb9232629c57e671276b93754da2315f27719e54e1a1c47caa57e3e4ee344a921ab92a62559e255f341159cc4698a3454a5c90b0de62c14ee434489054290539882cecb7876b98c388856b8f9ab88521f0d18a66afcce2145ac34ee23486ae4378755c8d135c7a911ae234d748b0437a523e5a23454a1c46f0de771aea5c0a145f8bf338b520ad13bb34b634482905b3a43810e24a4cd8c90b17e716baa44688d48cce234eea539e2c5f8fa2fd7241542314b928e4ec8eaa4aebf1528ecdc3f50b5708d5cdb45c93a1fa43e4a9b9055fa850a60d04561422368e314764166e8512246ac2b98592322482872a10fabd1fa41632415a224481ac248d0b6baaa622653b1aa7e83d1c9921651a4a5022b16a4b3e88516b470e6234468cf2ab550a4a466a32cf408ac428fd648854096d42bf16a4157e8187eb5448daa356069ca3454a24564a4415a32393ae47e9928c98d10a21503252c63e606710963e5033890f929f57ec533923086549646893754a14939036b923246f9268c5aa8b994ad44a4c1206b52da84ee2848298eb920a468893258a3157b0f3187112c3e6cf3b123102f908d96c16ae41438a76762b10b0b1fa5265a214b582a164164620a8923a4860ac120a4164ed51fa3f57a2a50590a932315249cb5c2e1a2a60b375c8fd1fb05152f911a3e4428a3477e8ac4290db590d7ec2d7e1522a6fa608cd292a6a14a4a35fa214a14ac1442942f968e3c50599549f21f49c8d5254ea345122b5cc3cde530e2314a52e46299a3f482ce6825b2f8f9142d1246b91020fa910e281169050fafd2c85b20a9dd350abf21a3f57241482b4440afc851f2cdabb3ca62fc2157e469f4869a2af93310542d043260a7c96d7ea112a90a948290520ad1434b2b93993d2943c90519ae4324d12f61e5335cc610a4b11a7310a1225b508f95a8918cd828b28d12aa16887ea0b615cd7cef431439ea4a2f4b917acd17b2d938631532131c6b9235145f9aebd938bd11a21e358a5b11a318e635c398c6c52185fd7cde6392e3a1c49396cc12aa918d73c945be92480b34548389bc4d5f92310b0b6bd249395fa292399a1657d6306f549cc37ae69248ca1c9d41a9b444a9331a3372178142838a46bd18a5c98c4690aa59c83b17ec954c844685bb386f14d52294a95c89cc8daec782864c9c516875f0b55e993371bc6b97f554a10d19b8b917ebe6fac89164c149b8c92f4c66b57249daf1d8687d284938debd23a4094a2a54255c4099c2fa656ac524a628338891bd3abd0dea93892518a434cafdf35b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_213 : CheckedBoard 0x2808001000000080000000000000000000 0x2000000000000000000a00027ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 9 10 15 0x4655b32482871ad838a452f0d12e244ee3e4429dce61cc9935cdc9b8a2c95f21bc8ca044aa14469ac778693120b211653ab524aa510a2161a214969fa4449142c352ebd112494c97e8fd0914bc358a584c7085888c791a34b08c14a8770fb65414a3a672d86a5d7a49494c143592a21438a54378c9909f6da1f4951df070d13a8690d3eaf56a56c92a54929214e88e96d4231d128552b5c428c70bb370c27e9be0a0bf0511afd508c735c1f4ac8733b8faa109a284e68d82a154a3f488c34795eb449987227f413e442bf6c241491bf44a8c520a0b9c512244eb610e21c60a26622855e8751656a24acd0e22159a7e8997ca8488842a86427cad468a4abd082214e2688a299c938d1469ac92a73115e86f5aa76522446b1f46890550905284a62548c91948a22bd122a1668a117a414a1ac98c4a95f9b91a6fc1a1492952488bd1524e9f4828d7a4a46c2087111425b4150a998690d12ea9152585f2710b611a94a861a8540afc9093b2d44bd0d2a08d121bc9126225c82b3e8695105a1a24a611b0d143ac88d52c147e90d46a84be2f44bc148284bc158a5e85c5aa222f4fd9189117ba3829644e8c6244a62fc86a34512244690525f2d34523392d85d20a24d8c9489e2b20a16b294161a5b0a6314391d98d2e6f0de1d51a50b1ce2b9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_214 : CheckedBoard 0x808001000000080000000000000000000 0x2000000000000000000a02027ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 12 17 0x2b57c948b24c501af8ec63881868c72530d46d0c3c84f4688d5e92d86bf4918bd142b4c944bc8df24761a2e45e8858ebe61e2f4888b9204851288c4b96a868ee7ec5097628978690521a414e28d5c8c552b447e8850d58799c3786f9292a97628c528440964449223f482c35826f2063460a40d0d0b4436a868bf54360a5c488894b8fd1432786850c8e06675c8f91f36d50482a5b3f24e3388d31606b95a94c3a853648534a8c91aa5ad548e9057ca84e213c4490d21a3d14216d16e66731884c9c428d524b0d48a831d12b0506f0e23b449414450abd2223e54140ad58a1f30912a25622446aa0e6d564c9c688952227193ca686bf0f26488082d12a5f246256a38b1d8a1299bc6390d1d98d1a24446a86414b51d96425cbf6287510d3aa34c5080905a4a36461e57ebd23a86ad4765cc828916282b31ee75f119bc82905628c75e97e633890515982c34c742b5c4884d102670fa4dd02c9218de24a8121aab9c56a20446922d55289113713c8c27523469bd7a4056518c889114260686a345e93ac51f248d7a205271251a93cde23446b14b211ab5848d50dea911ab52467ca22bdb48a927a245522356b031222253abd809c450c5ab15f22d61a2f4388b562be462c36c21c4810c544af45aa8612995f87ec95012028917e4152f379fa1f480a356d5456a16a815496d43460891be6c24965286af4b622305639c49399e5f8b518b2321a65ae41486827be53abd0f21025b5f9529921a9194ac1689ac8294a4458f54c5aa8232466ad622534d561e0a5b27e20486cbc9e1745b6a9bd8a49cc91bdae324485aa6f0de2056a2457a275322e3216ac457e3158123ac09523149baa6f62fe875719e606134116a10d524144e85b62c4e8fb9726a642749e71628a96bbe45494ad11ae13c2f912c5344b6112244928b4e2bf338914f44ea3480871b1880c9cc521afdaabd918c91cc408be204b6b52f4808b5245525ea644889113abd469232473764b544749e2d4bd17a1bea71d3e53a2a4e62d5091236292719eee1c6129d4c88ea44809273c8c52249111a7933911122c52daf446ad5aabf1234686f24f235a8bf266d3ad4b63988d18ab51528690c734c88960b5e062845ea24918ec829235e90d2d48298a869055c8c6bd1d923639c49390523ac51da145c923079393444f2022f5731daf90d20a4464b8b16a828bd5063a1d4429be475f62862939a4c8e865f2465a973272346c691d9c8e96b3f6292d21a48c8eab30d20ad138ae64e43482b46865327e2f62217cb57c8bd2846ab263a222d1968912235523a4283386faf8ed7ac506f7c89bbe63a3e612a125ab890ad79386292d68c4686bf11a4dc80a36122c36520473389113e488d5488d0caf8892030954c1657b559399c736a8c92f48197e4365e9111220592a9206475095f91daf88e8faa9102b521840ad4912d8e699152af89d076815f8bf2d53727e5a97cb62a4e6716291d18f5109f2724e4be664750d11a57c768698ebd2d9c44e97e2d52321a65ae24e88a1abd09d5e9235fa648294ac1689ae775b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_215 : CheckedBoard 0x8001800000080000000000000000000 0x2000000000000000000800827ffe2200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 9 17 0x3e48e97a50d7e5b17e2fc4ea0b61345f216c9515297678f915250ca99aafe6214cb93261b0b17e2fc952f905082964829533539afc82839c966b4b67c6c4b8f96489782882a5da33b222929212beaea3490a4e464c74e91b012ba4b92b258281be023fd1a4ec161a4644a8f250cb93b87f6888d07f4be46346373d1fe48636778088d1dc689ad0324250c2c3b8a12bc6e330520a0ff213b8818c88d50c754a49c4ea5c92a048ca122365b468814bc0c46a7a46e330d11a2c8cf4087f21a4f209211ff0d494ee9512ea15a8ff0ae6f1237f9352032399a3491a5c3f88221aff504ee4ed8b2223893b80b44a19de0a1c53d276c591b4f56a4151b0191a54236631c60a0c24ecd49792f7f92714e362748e9144e96d1b05232416b21bd3a97809350de4bc34a751a2586a257ac1286378954b91a494a15a92f3e54a1ff437e81e63289232a52d47f98e4de621dc62a5e4a16a4dd7b198685fad498aeb1916a3f23247446c343f5adc45a90d5faf45e87721a815ab3e6a232bd102b50bd8cc34ff111a249c928cf2764e5350d7e64bf61617e4d56ac51824d58b19143528bd0a54897b3717a2f5955f939a1d2646246bd5b6ee48c919bc3797f1d82dd0ceea51425e8a5182950c7412bad41ce462aafe4b0528e1ce863448d1c49aa3aa19891952bf43b8be10c7d2341c51a4dd7ebd0fa2fd7ab52993d2969ead6b70d8d85f96ac53e4fd16a508bf4e8c644485abf4320b2f2d87f273273f637252162566e1131b828530a71b5fc3676850bd0f254dee4642462983032067f046cdd7a7316b9bc347e4c4c9182b50c55f8798289d1a32f1f325809012a663231521fc91a056a3c88960c0e964a4488d17eaa47fa5e3fd7eb517e0fa974ddf250d2917f2d7e8772224eafc3ba5d7a25d42204218c635afd6b250ea1dd8a52d8b12727891125a593efe535f8914c592584610fa2b0fa224572f0d61f496a353729afc5fc157a25c62afd6b0d858cf1fa4464a2a65e9717e434a62fc5eb1c9bc34566317e2fd6a4947d298bf206ae3265e314b51925a94c468c95496a2d503573f8b50b529a04866b9d88096a3c866771921dc795e9cc6898c928d19b9475f88d2f4918895e96a7f1126398c5633c5f9dc2fd8b4118a48c665faf4b52594c9b8c62fd0d24648c919e4ee5faf431877314feb525d6e3699 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_216 : CheckedBoard 0x8001000000080000000000000000000 0x2000000000000000000800827ffea200aaa222a0000000000000000 :=
  ⟨checkedBlock 10 12 19 0x2f52312366a8466889629531113a2758a2761650862a1ebd8895b12b2982a643892e46c8d9bd0a1f2712e4d22446289950c6cb94a84cc8c91acf1ba2bf48ead64fcd61fe398854c488a24428b526440da52e4447fa26622b2dd0e66254a918a8d17a3486367ad49b8b55eb349a89d9686b50c9118a1de6a42af4a1ad66e204cf2152a5649bc748eca4a59591431d9b89bd768e072245025b28e63bf9472d7372a3293394c4488119e52d9a15e627729894cc52a564acd8e8b431120a4812994b4de0607f4b50e8a6b92a649fabe2a46292a770d1549d696254509d66a285271f21d6521f34592a447c9f4ce234938ff2a33598a8488a9292d550afd8590b4dc1ad1db5895a1c9c52cfa4090326f430692f56a19d125b42c44a18cf3987cdac5c93c40ad4669cee28183d40c678d62147ca858a5304e3e47caf58a25c36a24c7432db567624454a645e84296ceecf2164d49168cc445d2a2a6164ec9e4d4da2840fd330b1321cd022b7cd9c7c9321ab314296a4949a922244fafd0ee17cb685338cf1423e522d50be67a14e7431fa2845a95f48b55f221442b15123143bbe446ad4988be859b8ee370d08d2ae998810feb64cc3cceccf3510cd61c4772964eccfb587921ad4b63147ca4ea10d63e55762cdc628b5244d644a749985318a819ad939dc364a31449d6a5b122316c2678d82444e8a148912679ddac998f94ce8a49ca61ceae49d451226492126b23abc0c9396e6e2042356a2705a3e68a234468c65929daee62446305911a894e8b51335aa34f20fc99ad49a6718a10c7320639d251a4ed2253ad88189e13cc6af90318a4495c575724e26a8d91846a9b23bf94e966b11d54d37103ab88d11b6b2d64f2316a29d2cd64b079448f928a5091259b38915c4cf86955274b511d48a844ecc4e22635b1239390d206b3c9c565317aa892d1a0e65092736a458b1b6a814d3a266e214d232327a17c7698c6d737ec049ba661c45d23a6323aa918a1e448a557a972865acc6161045f28a50c5ba5a46bd668c52ae2f66e3fc53a18a11dc1458e6e55e862d4591da225f0a23fd6a4461b3120a2550d1c57a898d88d2865b222414bd918852aea4a1a732923392c5ba1c6dfb19 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_217 : CheckedBoard 0x2808001000000000000000000000000000 0x2000000000000000000000007ffe2200aaaa22a0000000000000000 :=
  ⟨checkedBlock 10 12 18 0x2a44885fac647051fa46572508b92b62d4a39cc968955c8715498c76d71924c63a928d512c2d9aa5259373938a912224496b99b9dc648b97e8b9204b651c82c745c8b516b6f4a83ea7552d728e4148cccdae4f1d8c520a4aac448a8416ad71d9052d4b6711297d896d53bd3cde4e4bd20ab912d29882a5562d71ae39becadb4e2c4b5a64e619355516c69983b09a265425b10a62ccc9e354b10fb5898c9c8b999c14de77292516c67d8b50ca710969118ac9c08a11af317e8a6ae652524a3cb46b8d7cbdcc5e9923ef2e9996c5e9929294798bf529278bd05327a44aca3251df62f47dad69558b5c8cd8cc77b1112c5ae4b48635cb6416c627649e9e7eb5d471722f437ad5ae6496c888b15149d94558b5e5a25496aa5639398ef7a39788513cb78811d99c254a110265428a14c8812e4765b1025c8962767ed1ca6264fd7d88113c2793b6497c96b167d8812e4765bb3dec9292a35d72548bd1119dc7440b24ae4b494d0d27b793b3249dd1c64dcc409925328e51d5217b473abeef64752d17292d7c92b5a4c9fb471625174616433a14a73710b33c798d7f0d23a35c712822a57f1d12d5eb558a2f41f97ab99292728621473b68850b649f069d27a82d72823bce45285cb5e5e19d7ebd1322e63a35592a9829113248298c5f8855c96a4f0856b8c523ab95a9dc82aaa4484f648d71ae6a8d7588d75c93cef99089319293b98a5c94735431a657e1d45c97e9ebd86c849c8a9488d5174868d58294a6f0ee4a8d53f5413a8b25e8952654a5f10a228bd4ce8e3550d3784caf4be5b10d0df1d44c1c46a90c769109138965524356a53628a9152504778f21a2056a5b17a7e92c8e8b5a29aa23a8cd246aa561a1531d7ed1c2e8954084498d5210b1d5a95d7e0ee4f0ee3eaf4278bf5e9525920a54942414829dc8cac44747dd8daaa9276bd2997e915ccfc91ada48450945529dc3b8538299e723546aa946f2427e94f8693d416483b82d9dc829278690d6289d2de8c763f62618b0d12a52c169e6f6b86728e9924a8121a4498c218565846321a99308531fa3f6e75f93a8425ad45092240ac57ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_218 : CheckedBoard 0x2008001000000000000000000000000000 0x2000000000000000000000807ffe2200aaaa22a0000000000000000 :=
  ⟨checkedBlock 10 11 19 0x22658be47d8fb4886ba4585868bf24b137c98c5490d7d9cc2c57e2fd2a0b986ac57a35df28518a435722fc5fbec5c8bf4352ad71f6494998639bc35356b8bd2663498c7dc3d7eb517e879629d42c443e9038690d2c49f8b1259dc3b8fd314fa18d0d5faa5f621b2517e628bf0eed792ad46b8eea189a645c87f224a4905818fa95162f96bb049b8b63166a59e061dc9b9043ba07250fed51645ca7e476221dcb14c9aa910d552532c98694b41494ce49389924eb59b96f96c444b572fd0b62fe964348190d3bc144cafca0ac74743e9e51f162f56110ab098e6f25206b2a4616a7d0fabd60c65ae26486ae43490d4949fb15aa3140b4caa4948fd26b4f54a844a97218b351724fe9efd5491190c3c9b9222d4ee184fd24a58a643eb057a31467937888c5297257ea6552d77d8bf17a3f5ae3f5725b1ae2a58a434c50bcd7428d7608aaaf45725aff24e4d4ef4f7e877132d71fc7c8c58ed3e4b7b1727c8bd0ed9f678994c5e9251ab0326ed5ae62b26e2668e2044e5b16a224488c640a85aa1d48d215fa3b868cf29eb390367d6c298c11dcdc7eccc5a98a2f4a5168a529e398a699142c1b28a956c2d8f996e8c67ccdfb250bd48ca61f4ccaf583196b9471322656b6320467890c9492c457e18a7d52af462ab64dc5f92e4a53d2556dfa56cacd249293f93b15aaa97d9391fbab17e2ff56284cf3b8891fabf13df235d3517e9929fab54dec1118690d7eb3dae53d8b67898bd162409995e9f2b52945a8530a6a92d61a27eb88ff25c4c9fa1e43642fb6286321aad8639b92dae40c6ba843e96235ca3d9c63b79475cc9cc4c9dbee1a0fc25c366ebf1f70f92a64549499f9390df055085c63a2044098d430d5fb54464a64654a4348144942c1c999c2d66a1fb3f1fa0b92922e45e4a4abf4a39fed59c9d4494b1935320b6b91947ea55623547750a443566e4a8d5264b1b69fec98688b8bd4c9aa5f048d667ea7aa487ad486a224c5fa43486c444353afdb789917a486df0f5a88b947318b1b793994c944950f25271a5bf552bf1aa43c5312533a05fa3556f1aa4a8ce3f563391aa918690d3064243c398910ef496a9d552a110a2f6922132d2d6fd9fa2e2fc8b87f168e23f5625094d22b97d8c521a99ae45f850becee17eb1077172bf5894d22315922a45f8772c4b67517ec9388bf18a21a775f96ccefd266a790d92933488a90ee45e4a056670967554afc2fdf21febf7ea8672314548bf62bf5929914a5cb062616cc50a52dbf451d023fcc69918a2e45a8bf31a55353e64a1cd371f3312de4a4ee1f3373194f39c95322e452925206524953af9125529294ed525ecd5fa414928fa44af492be583676bd0c5e8bd272774c9aa0ef1120a1de1b3943c9a93f277398694f82b548687da49172730d3b9392730da7bf5522230f5a93f20b0d0ee2a4e67507360c39bf552671aa53dfa2c533471fb0f508a95543f62f4f21b3711c9091965e7e14b598bc3d722a4bd17a4ec96973a2a561a652623044c94ca9868bd82a2460c64ad8672547e434c1183191d9371526f29e3c2d8ff299251f70d21a436225314a508caac9254c5a3299054cc974f14f193310fd96c461a53e437321a4348160c66f64f1f62f66a16acf4661a3142584fb98ff449630d21a24a1d5230d62aa532153354341d4aaaf49892d88dee1b737e9ddaf2f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_219 : CheckedBoard 0x80028001000000000000000000000000000 0x2000000000000000000002007ffe2200aaaa22a0000000000000000 :=
  ⟨checkedBlock 10 10 16 0x10d1232dbf4d50763545e2a4e217e472da448685097ed505b5fa65236318a7e8fd0a9988bf4e5fa4c56592cd61a3f488b546a9cd730f12507750cd5aa2843b90d68943354cc04609523557235490935a6b14be2a46aae59e4346a8d539ae49a9014fdaa35448492ad4ae4b5c97c7e9312b2fd868636aafe1e21b2535438982d13a8ac5c87f0febf4a895173251c45f87f2e5aa4b549420fd1a36f4caa48fa6a4ca86023146a9fa356c2408b29aaa4a79fa20532a18785cd8c71065288b96a92ca112a4343658d72b111a4449a94f62a6462b55523546aa65430f062a9699548b950c0686530d59f94a2fc4b162d117ea97e84b18a344b3d45fb35868c517ea90fe284779fb541c486ac486aa57e2745faa25ba1bf68e0fa40c7cb1902bf23e86b44265135f8fab5276464d11aa955fe3e354eea51273f57e8fa860248d050e23f50d6292318b25a1b547e8bf868951dc1c8713b93f319fac56a91340aa4354773448ea50a3dd44350afd4aac5222545293533458bf52a4710d7ea22102d51321949525c45015a84abf51158afc6a9591fbaf1ab7f1327ed0d7ea1879ec66a0a4d49d7e90519a773054a2a43194a1c552cf1521d4fd2d97c6a88653508811fa88ce4548a910a8109e8d9cb3c5ea6264dab0f139548a540efe3547ec3e922047e8fd4292cda5f081258d525a911fb0fa49030b2fd3691d720811588111a138bd73391fa4ed21809412e67235441102539f97c5499a20489102a7b54fdb88b9222fd8cc3d8a671a24ed7250962354d11a3691ab3118aa52c48e43452b14a13b8c518a2b102315327110a4160639ae49d8b9172fd1fb3b2fa94ce27458c34b9a4e2fa842f8f652b14ea275352828123253e8a52c40944a698daa19c7b4ea94a5932b50c631462b5453e6a3145e7752952a110d9ca6a33462a649d52b445e8952d452a9a5f8f88128b11338a6c6582b9808a1a022e5fa4f622445435297c529122d454ac2a1c95721c486c05435914a549112a57221acd68cc61f2f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_220 : CheckedBoard 0x28001000000000000000000000000000 0x2000000000000000000082007ffe2200aaaa22a0000000000000000 :=
  ⟨checkedBlock 10 11 20 0xa11435116a1ec329f4a1928b50fa7f50ca387d28f2f6bc65830d27249492c35096b8a5152950a6205195ea1ab928e51ee64d6a6bf87bf4928bd84901608b91a34509d9c9392f69d258671736b2dc4c5c8b168c25fb2325e26501668911219e8cdb48bd96a04653f4929ed8a34454dae8f8e6405251029c95387cf532c53f4fa3f4408761fd8a16c2d91a3fa05ae204ee7b4a8978819f90afd305720c6434bac507321e819db348083ba05229a87d0e61ccfa2510143c89a96bf96a043286516c358a434388712e8713eb149aa1ad166881404d10ba7d52a646692d44c71628409324057ac52fe1a2f6527b1320fa5557233496cee1ac518a94a54e2fd5488690d2d92942a5486bf43f9197e97e32ae45e88d49491252fd4a85f1c44a91abd5cc3c9691a2fe6a548411642666a4d497924eed121246a548cae57ad75887eb44468c5378cd9aaa4214689f4bea517a3f57e2549ab349a92583afc4094758c40cecfac5548d15284291a23462a157a1f4629c552fd17b255cc3c348c53d9250a6c523f6f4c97a2f4c51a2c15c8d11a251182b952c053a5bc2099c869ec9d90d10532c52e44c52a3e8a940e6e2a4c50ee1de9a1f12a2a6b23eaf43e92f2558a4658f18c8ccbcbfa99ec42952254822a60e1dc97b14a94c8a926295589192a57a6508531871262854683da55623b86889152388bd44a648683da34b08658690d468b68a40cfac521a2f8bd9f97b21a692861c4fa6293e5f07408a90ac3f9b54d10ab792f46c352d5cb5c628f63147b20e3dd8e7e2647b18241c62a0e4fc18d73da564218d2912a2666a81202466524eafd7b0f5ac44a68bd5c88686f349c43acdd5230460a54c55291f17b7514a284a65714a2957ac7827f273daa4b1152344589961a773787b2c462cfd7f0712a388bd2a5731118a2a4573f8b15fa66c63f47eca483ae4328d24bd2910abf222b93187721a911270cb2d24e8583ae51a50c6896d16cca5461a7b0693891b0721ac14aac46092f17e4644a8b68a234fb1126e2fe4b5911a3d93f839823b2e61ab50fe3444aaf5824c8950c6999b8951743e97a853f572a518218b07908fd1fab90fd46afc5ca257a4645f97a9981a75ae61471304628b96160e50d82d71422fc9fcf64a4dc3db5cb12e6222848cb169560c0c468f631452ca446ae4864a52f9a88d41cde254710ca83cdc38ae52227519232276430718a314e2993aaa4388bf8385097f25338bf6b92d13b88afcb906f3a97241d7ea90dea9982a148c36721fc68c8c68c7c3b9a20ee73345523156a50cbc1dd4a2fd525847f5361b2523e869212b73548c779783156b0d14a47ece2a4a69d889ec5c8d1286731a2b9528b914abd4e90d50b0603050a6c94b9a723397d8a4e92324ab95a87d0fa24673055088112780a1ebf0c6829295c8fd24f052d4ee40502a18688924f010ea80a34b95e881113110f618c3dd1ce24487b125379c41164a494444de635ea24a6495115e433905a886531cdc37899929c4ee9107121a3892323a55227504094b119dc3c81a46868bd20498a4e1c6522f48697ac527ea3c1e2248c408e33b7e886c9c1fd1b3b8294d2244488929262949294de5a1b64b1129cfc9889110448c1e530d87ae40e3298790f21f3b12a298e60f41e9c4f60de773aca61a1bc92c348187b2285124e41d9a33929a78cd8f94ec69182a8552d5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_221 : CheckedBoard 0x8001000000000000000002000000000 0x2000000000000000000002027ffe2200aaaa22a0000000000000000 :=
  ⟨checkedBlock 9 10 18 0x31afc5f0ff1ff231f23fd72fd6b97e324c63b9054951f1ae5c8d18885ed24631fe5e8ff2f8ad8216abf4cc4e7e40462a962f431a22e56240c2e182ff48daf2f11d4bd8a3f47ea8e7510d4892189aa482952a529e2d50d978ff2333312a3f6675307b031aaa58fb14ee40c868c1a4881629f43f95386927496069510728b25a18af9534edee2647e06a51a24151320a415a244e1a9546ac5ae47cfd1fb195242e9fb2523a6bad4928e6255258faa45e9075a9111fa5b0b64f1222d9def7135f881b14468fd51cea4047ea5486c4d525288121ab516a86cbcb192f3fc7ec9c6483eb26fa928e43f42d279d666356061bc27a054b1f629dc689250fe5ec750241c8120ec5081928811028d838ca950ea1ff23629dd6a414688a790d839251a9558b5c8891122292c84b12d9174744926acd152fd7f91358cff202d52264e5fea90ea11c92a04ff4a8cab191afeb62047e886a92c45bc3abfe02124d54a9170b67ca4a8152b14528a915301bcc4c2f4628fd87be5023f4474e8bd2270d0fe952656a50c7f26562d718a406226a8ff4647ec04a1c9552344990ff68bf5621fa770cab50ca4452a1784f21b1710f7e915523e45ec456b79252434869ddfac989afe967b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_222 : CheckedBoard 0x8001000000000002000000000000000 0x2000000000000000000002027ffe2200aaaa22a0000002000000000 :=
  ⟨checkedBlock 10 12 18 0xfd21b190763f5522a61a40a444a83abfd4b012223f60217b192d7118e91722e8ec468a3446494afd7f8954fc4a9f24062ea52f5aa474ff14abd0c725202128c97f851869015e9013fd4afd2963243e922a91fe90a96b711998b54946486d2925148880a475b52b5606c51023fcea3f6461d4a91fabd162408cd88c646790d48cb6723f47fa96031324a8087121e954360a509621924fd027d07e34468cbe461be26474c92862065f2344ed6414c92746490325ec94e89134464cb61a6f282a88954050db38c93186aa467f1f9daa480af58a2f50324a9123a2f52b5325ed3905b692fc5a070d1032066f91b5454923247034c97a2a4bd3790124763a286f2d4244de58c632d623338695f12240e3f236ad6c2052219b01416b6d13bc1c88a469d8c50c924b1f4e867a4f3f4a4ff88a0a7d232929a60620e469f41b549494fa531073e9255c53d82d6c3ea4b4b10241cd21b482c1c8399e4aa34fb3b23a4ec9e96b3bcb6231386895494ad87654e9e94919232497fc443f87f318814ec046289d27a7f928c51d4838ff2343e2641c62c4e064fc8ec3c256c72920a2058a9d9d87f09d0eec989bf696f92464e9117f905304814a90f18a2f27677212768c9117f8f94e88d4946091181bfe0ad152911304690611bc88a0281469f43b93b50ec61dca98ca0ee323150f4a91944cef114093aa55e91111a8c88d91af47fa943f88d40c20a8761328868e2413b9230ca4ed258290525e4ee272d869b62248d2d25b0d14a1a30591d7cb7c9c398d11a32382d0e0e9520a0b4e240e324ca8562d70ce10345628f93448b9353244d5f2649351d7fc4d331fe3449cc4df228f251f2c94ce1b6b0ff265a35b7e92522f011fa908c524e9fd0d4b8692149602951f23243acfc2987c83d298ed2a9298e1a335250f29169e033b1227c8f91fb171fa9180c8daa50c82ccc7ca531320a3e5298998c928c93152a35454e722068a254868b67ec5287277c90d415a33b24668d6e0e0ea1c60a1f62241dfa952f49192568875389948caa69989554c4ac467619ad14ccc63f62e7324a41c92a4f43b58649617c882c7ea295155324314a8c980c4480a66761334922e5d09588b244aa4b2189c343f8cd9486544c629c462a430d0ca66ca622314918c53085c628e640480af4af1f83a0482a02ac8a58c911b1448a56262551923a8f91d12a773893d25b0d64c4c8b9133891f0ba772b6511dccdfaff548712230721e4353325aa2c8e0a41c83a34899191d975aa93b0822e8ed926bc3622951523e52a49486a346b8fe8696c2ca32235096ba1e95091998227788886913548b6654caf422295496865f43bc9646324888f95095c3b8d14292aff8989520f9710da68953892992d0c7f891d192992c8c9c939389f23fc488eaf986c4ed62f4aaa5468a2f2313968a2effadbf5622047f1524a8ca14262c75024747cd1e1b070ca196b62047f226c520e31502956b9191ff4387c444c87550b54628c51030d21e57278810815e91386b5c54a763fe870f888716a9f49287d0fb130ca46502711e8b217a9921b076b8d5054ff3a9a56abf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block4_223 : CheckedBoard 0x8001000000000000000000000000000 0x2000000000000000000002027ffe2200aaaa22a2000002000000000 :=
  ⟨checkedBlock 10 11 17 0x21a9383e6a67d7e9111fefd1fb8542afc476225f1ae35482e5e3e17235d6ac11fa2d582bd1925896a998987f8ff3463e7726a3eb5e46344808ff1a3019ab5ca99193fe6e4654920b234fdae2d46a9de3f0316a2fe221625aafd3235c4cac57a2f51d3f44c87142afc6b8d78197c7f13bf94c5e9292d47fae6fd4448891198d9c64ad317869119290f3fdae3242b8f96b1ae2764a57e82fd0bd6bb0435d7a2b3a735d1921b2d7e90d21a35d2d7ecd67eff0995f8bf648bd1de03111a22c4b49d57e4d4868f950afd924447780c5e2657c5ebfc52a220f14a2f572344ff8f8d109d7f299dc469010fe278ef055e89e8e3057cb5e47431fe26b01608239f8b540c8080c3299a5c962d121a435fe4645eb464629b5cef2f21e3f488c0d8a4355921a4152a27543351351633986a345ca1a3f8bd2566a414952261961a4345ca0444af4a6434ceb50faa542c446892910f8999d4a2957afd6b95b20618e26672442f4b9138d109dada4e691f8c518a813390d2d533110ce18c4094d428fb557e247171179c92218cd13144296a998889d0810eb313196b0d6aafcb794721efd21f112792344eced7a191f23f0520632481a05f22b68982b1419c4f20b5bafc9c6a891868851b419d7a4b61b11046a157b054eae4808678688ec0d5147c856b9030be8693f1026f222bf81a158a3241a593052046293260cafa348e91132b150235cc53252b0338ad4688b927a33be5fa2850a204c135460b448188140d32c51723546acc44098b3d7cbf4bea5838a51fa4142f60b4320afd4e9035a90d21e43c775d21e9692d9c905575fb3f40cbeb92223290550d8243482b44e213abd435fa10d688ec83d448690d83c9c5e9424954afd9f886842a95a23b172939071a2285fb5b1d9bc4f31b5e5f3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem closed4 : ClosedState 218 (0x8001000000000000000000000000000, 0x2000000000000000000000007ffe000022222020000000000000000) :=
  (br 69
  (br 125
  (br 88
  (br 101
  block4_0.closed
  (br 105
  block4_1.closed
  block4_2.closed))
  (br 106
  block4_3.closed
  (br 100
  block4_4.closed
  (br 103
  (br 87
  block4_5.closed
  block4_6.closed)
  (br 107
  block4_7.closed
  block4_8.closed)))))
  (br 129
  (br 107
  (br 101
  block4_9.closed
  (br 131
  block4_10.closed
  block4_11.closed))
  (br 103
  block4_12.closed
  (br 101
  (br 127
  block4_13.closed
  (br 139
  block4_14.closed
  (br 91
  block4_15.closed
  block4_16.closed)))
  (br 97
  (br 131
  block4_17.closed
  block4_18.closed)
  (br 95
  (br 55
  block4_19.closed
  (br 79
  block4_20.closed
  (br 91
  (br 57
  block4_21.closed
  block4_22.closed)
  block4_23.closed)))
  block4_24.closed)))))
  (br 101
  (br 97
  (br 141
  block4_25.closed
  (br 137
  block4_26.closed
  (br 153
  (br 104
  block4_27.closed
  (br 144
  block4_28.closed
  (br 139
  block4_29.closed
  block4_30.closed)))
  (br 157
  block4_31.closed
  (br 155
  block4_32.closed
  block4_33.closed)))))
  (br 137
  (br 67
  block4_34.closed
  (br 127
  block4_35.closed
  (br 91
  block4_36.closed
  block4_37.closed)))
  (br 153
  (br 105
  block4_38.closed
  (br 33
  block4_39.closed
  (br 41
  block4_40.closed
  block4_41.closed)))
  (br 161
  (br 105
  block4_42.closed
  (br 57
  block4_43.closed
  block4_44.closed))
  (br 105
  block4_45.closed
  (br 57
  block4_46.closed
  block4_47.closed))))))
  (br 97
  (br 59
  (br 92
  block4_48.closed
  (br 107
  block4_49.closed
  block4_50.closed))
  (br 107
  (br 61
  block4_51.closed
  (br 66
  block4_52.closed
  block4_53.closed))
  (br 95
  (br 141
  (br 137
  block4_54.closed
  (br 161
  block4_55.closed
  (br 17
  block4_56.closed
  block4_57.closed)))
  (br 131
  (br 133
  block4_58.closed
  (br 157
  block4_59.closed
  block4_60.closed))
  (br 106
  block4_61.closed
  (br 126
  block4_62.closed
  block4_63.closed))))
  (br 53
  block4_64.closed
  block4_65.closed))))
  (br 83
  block4_66.closed
  (br 79
  block4_67.closed
  (br 91
  block4_68.closed
  (br 75
  block4_69.closed
  (br 95
  block4_70.closed
  block4_71.closed)))))))))
  (br 105
  (br 83
  (br 79
  (br 125
  block4_72.closed
  block4_73.closed)
  (br 145
  block4_74.closed
  (br 67
  block4_75.closed
  (br 91
  block4_76.closed
  (br 97
  block4_77.closed
  block4_78.closed)))))
  (br 79
  (br 71
  (br 61
  block4_79.closed
  (br 45
  block4_80.closed
  block4_81.closed))
  (br 59
  block4_82.closed
  (br 107
  block4_83.closed
  (br 95
  (br 127
  block4_84.closed
  block4_85.closed)
  block4_86.closed))))
  (br 71
  (br 75
  block4_87.closed
  (br 91
  block4_88.closed
  (br 95
  block4_89.closed
  block4_90.closed)))
  (br 67
  (br 91
  block4_91.closed
  block4_92.closed)
  (br 75
  (br 101
  block4_93.closed
  (br 61
  block4_94.closed
  (br 53
  block4_95.closed
  (br 57
  block4_96.closed
  block4_97.closed))))
  (br 63
  block4_98.closed
  block4_99.closed))))))
  (br 101
  (br 75
  (br 129
  (br 91
  block4_100.closed
  (br 133
  block4_101.closed
  (br 139
  block4_102.closed
  block4_103.closed)))
  (br 57
  (br 59
  block4_104.closed
  (br 149
  block4_105.closed
  (br 139
  block4_106.closed
  (br 19
  block4_107.closed
  block4_108.closed))))
  (br 41
  (br 137
  block4_109.closed
  (br 97
  (br 133
  block4_110.closed
  block4_111.closed)
  block4_112.closed))
  (br 97
  (br 61
  (br 78
  block4_113.closed
  (br 106
  block4_114.closed
  block4_115.closed))
  (br 37
  (br 139
  block4_116.closed
  (br 59
  block4_117.closed
  block4_118.closed))
  block4_119.closed))
  (br 33
  block4_120.closed
  block4_121.closed)))))
  (br 67
  (br 71
  (br 57
  block4_122.closed
  block4_123.closed)
  (br 83
  (br 57
  block4_124.closed
  (br 39
  block4_125.closed
  block4_126.closed))
  (br 91
  block4_127.closed
  (br 87
  block4_128.closed
  block4_129.closed))))
  (br 71
  (br 129
  (br 61
  block4_130.closed
  (br 53
  block4_131.closed
  (br 57
  block4_132.closed
  block4_133.closed)))
  (br 153
  (br 57
  block4_134.closed
  block4_135.closed)
  (br 137
  (br 91
  block4_136.closed
  block4_137.closed)
  (br 57
  (br 169
  block4_138.closed
  block4_139.closed)
  (br 169
  block4_140.closed
  block4_141.closed)))))
  (br 83
  (br 91
  (br 64
  block4_142.closed
  block4_143.closed)
  (br 139
  (br 55
  block4_144.closed
  (br 61
  block4_145.closed
  block4_146.closed))
  (br 127
  (br 82
  block4_147.closed
  (br 88
  block4_148.closed
  (br 106
  block4_149.closed
  block4_150.closed)))
  (br 97
  (br 142
  block4_151.closed
  block4_152.closed)
  block4_153.closed))))
  (br 87
  (br 63
  (br 97
  block4_154.closed
  block4_155.closed)
  (br 61
  (br 72
  block4_156.closed
  (br 70
  block4_157.closed
  block4_158.closed))
  (br 59
  (br 97
  block4_159.closed
  (br 127
  block4_160.closed
  block4_161.closed))
  (br 70
  block4_162.closed
  block4_163.closed))))
  (br 63
  block4_164.closed
  block4_165.closed))))))
  (br 67
  (br 83
  (br 125
  block4_166.closed
  (br 61
  block4_167.closed
  (br 141
  block4_168.closed
  block4_169.closed)))
  (br 92
  (br 53
  block4_170.closed
  (br 125
  block4_171.closed
  block4_172.closed))
  (br 107
  block4_173.closed
  (br 98
  (br 137
  block4_174.closed
  block4_175.closed)
  block4_176.closed))))
  (br 91
  (br 83
  (br 61
  block4_177.closed
  block4_178.closed)
  (br 95
  (br 61
  block4_179.closed
  block4_180.closed)
  block4_181.closed))
  (br 87
  (br 96
  block4_182.closed
  (br 106
  block4_183.closed
  (br 76
  block4_184.closed
  (br 61
  block4_185.closed
  block4_186.closed))))
  (br 83
  (br 61
  (br 107
  block4_187.closed
  (br 142
  block4_188.closed
  (br 135
  block4_189.closed
  (br 128
  block4_190.closed
  block4_191.closed))))
  (br 141
  (br 59
  block4_192.closed
  (br 63
  block4_193.closed
  (br 55
  block4_194.closed
  block4_195.closed)))
  (br 157
  (br 125
  block4_196.closed
  (br 45
  block4_197.closed
  block4_198.closed))
  (br 125
  (br 139
  (br 151
  block4_199.closed
  block4_200.closed)
  (br 145
  block4_201.closed
  (br 136
  block4_202.closed
  block4_203.closed)))
  (br 173
  block4_204.closed
  block4_205.closed)))))
  (br 79
  (br 143
  (br 141
  block4_206.closed
  block4_207.closed)
  (br 125
  (br 106
  block4_208.closed
  (br 76
  block4_209.closed
  (br 96
  block4_210.closed
  block4_211.closed)))
  (br 131
  (br 141
  block4_212.closed
  (br 133
  block4_213.closed
  block4_214.closed))
  (br 107
  block4_215.closed
  block4_216.closed))))
  (br 133
  (br 131
  block4_217.closed
  block4_218.closed)
  (br 125
  (br 139
  block4_219.closed
  block4_220.closed)
  (br 37
  block4_221.closed
  (br 61
  block4_222.closed
  block4_223.closed))))))))))))

end BlueRun123Block4

open BlueRun123Block4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro r h108 h123 gap h85 h89 h77 h65 h81 h73 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have endpoint : c 217 = false := by simp [c]
  have between (i : Nat) (hl : 108 < i) (hu : i < 123) : c i = false :=
    (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ hl hu)
  apply endpoint_blocked_blue r c agree endpoint noRed noBlue
  change Goal 218 c
  by_contra hn
  have red := fact_or (atPoint (c := c) (p := 108) ((agree 108).trans h108))
    (atPoint (c := c) (p := 123) ((agree 123).trans h123))
  have blank := fact_or (atGap between) (atPoint (c := c) (p := 217) endpoint)
  have base := fact_or (fact_or (fact_or blank (atPoint (c := c) (p := 85) ((agree 85).trans h85)))
    (atPoint (c := c) (p := 89) ((agree 89).trans h89)))
    (atPoint (c := c) (p := 77) ((agree 77).trans h77))
  have blue := fact_or (fact_or (fact_or base (atPoint (c := c) (p := 65) ((agree 65).trans h65)))
    (atPoint (c := c) (p := 81) ((agree 81).trans h81)))
    (atPoint (c := c) (p := 73) ((agree 73).trans h73))
  exact closed4 c hn red blue
