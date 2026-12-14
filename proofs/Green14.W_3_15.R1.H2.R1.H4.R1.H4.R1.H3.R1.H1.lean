import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H3_R1

/-! The bit-parallel progression lemmas and binary tree decoder are adapted from the
merged proof proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean by Michael Siebert.
The endpoint argument is adapted from proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H1.lean by Cole Dexter.
Both sources are Apache-2.0. The branch trees and their propagation bounds are
computed for the red anchors in the present step. -/

namespace OMA.EndGapSIMD1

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
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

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

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let state := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land state.1 state.2) M
    let active := Nat.land (tiles g 1) (low (512 * z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private lemma reject_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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


private lemma chk (g r0 h c : Nat) {s : Nat × Nat}
    (hk : reject 218 g r0 h c s = true) : ClosedState 218 s :=
  reject_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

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

/- Each completed block has its own kernel-checked certificate. -/
private structure CheckedBlock (red blue : Nat) : Type where
  valid : ClosedState 218 (red, blue)

set_option maxHeartbeats 8000000 in
private def l84_0 : CheckedBlock 0x2c000500001000000000000000000000 0x2000000000000000000000003fff000000000000000000000000000 :=
  ⟨chk 9 9 15 0x3044187513d3ad644ccd5873114a4c59216d9ecfcbd9473161c3cadada4fd8a43c4b6b6c59a857706c314661b26630d2729b8c910ec3878c114696abe9f93c249684fb1d03618650659fa4441d3ec72d220e77468b6cfd074dccac3020cdac3528329b41cd3ec708d276236d66db6b0e7f390ca48841d073b639074d4566763093f0db073893f0e2a54d92f4ed076d61cb61a2ec468a34b831edaa9b0cda25ec94de62153c6cfc48d1c5d98e8f0c71266d17636a3eda712bea98c799a0e0f0d84ca410d9ce0c195fa08931995469f608fd28c9c9fa4e4fd32a7d8a1943f54339142235475715d5188957462bf6e220f3510c9fb149e8727a62821d8afd218526bb3d043bf672c551ced86147b6cdc4de1b3f26709948fd27ac74a4ae8addb67a94b0e37110524db5d4a45d92f61cb60e252c314694cf40f5264fd7661d76221b42f91a632be2675fa988d4ae7e30c9d1872db3ca42753e488c3369d6132307323d673188f9588724622e5e6f62927122abc8c20d834f256458959bc36a465253c1b5070d41d0e8f095d0e630f5d88f037d0d0e2fe8747a0ebb6389dcc496a1a4c4fe1fd8f292af230fd3b893bdcbd870b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_1 : CheckedBlock 0x302c000400001000000000000000000000 0x2000000000000000000000003fff100000000000000000000000000 :=
  ⟨chk 7 8 12 0x4d52d49c3f65e0c37ecbe6a9724a25ecd15d61c94da4bc46ab5224a45f30dfa28657697258784792f53b248789352512bb9588f14ec311e21c43a3cdebb136266952670f5589b28663619b44d6524d61e8963cc4588bd31abe26d6507755c449996b48cd448cae5f2305eccc134c34ec96922a63abf44d91f25328cd0c7aecc592c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_2 : CheckedBlock 0x1102c000400001000000000000000000000 0x2000000000000000000002003fff100000000000000000000000000 :=
  ⟨chk 8 8 13 0x133267070f2aba66182fd1fab69e441eda8d978b192d244ce0e50c99d264ac711a28d92258831629b66892c1c4c54e2bea4a9cbdae82f6c33311b4392cbc60976335254a4e32349841a6725060d25fa14960bf6ba4cc36b064b2f18a64a524957b234f95d11b250c9ae846d464a871fb2908d29e4abd61cfc3f6fa4cd5d2fb514b95f5c67e2cacd2e33f06d64d7662644a8a44a1c3c2937db6cce0e1519bcfc5467e99c1e521949f86d4a8ab0b26166a364b35 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_3 : CheckedBlock 0x102c000400001000000000000000000000 0x2000000000000000000012003fff100000000000000000000000000 :=
  ⟨chk 9 10 14 0x4e4a3a6a1654cb2464de54f312b2838acac4619614d687719f85e91e32532931316486d30526a3151a9a62ab95c3c15ba4df66632595519351519aa5c9ac1ca8a6264a8d5607ed2e624b69228f31b2c34a4a6698cd44b4669825f57b4911a2659331b98b289196dc6873f49c9c6097d488b0af77d99830ea28d196a18bea3587310865458654667079a849b0656136bd266205829f046dc535a1965305772fb5f99a4c9a8936589b56eae1035b518712978f2bf7d20e930bd2873146cd61ec39fc94a39fa31a65495262669f63853b0d6d64864d846399271a88c917a9348935544616a30d4484989127e5ebd0fd38b0d2e4d4fd165468998a3dd64f6164c36620b5d0d272f098a36a258c58d2391a3c94aa8b6ccc99cbe9e54c30ea654d93610c9618c332963599f8831861d5927112a3aac531a3824d769127ec728f33a8c360f2917a669251fc629615ea444e66e2352ba4a8c99933a48bd0bd32563670c39497a5f15d61c966a2b4c32521fd864b29225a53a3a6e077f4f9335243342457a1fd9a6f17a9f5892524b7d0fecd98cd464939618bb1224d60e33458afb25aba6cde4cc4d935839fc56a8d3f03af89b266cd56c55d829c957576632b05edf4aec94a4b35621935d19b5798cd65e4a4c111abd0cd9cd54245763aa14518be4b4b162846a457a28c2f6fb2560a7c29d3aae85ed964a1335724a50e527f3882f6fb2560b0e7f23 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_4 : CheckedBlock 0x1002c000408001000000000000000000000 0x2000000000000000000001003fff100000000000000000000000000 :=
  ⟨chk 8 8 12 0xc32f6a64345e93b8689dc35129f9985b4e2ad0ab488f24cc9f27ec330c360f51091868c39fce44fe0e42c57e66abb494728652d7c14b0ba1c3c0a6754f93d61830eca6d41cfeba30c99c1ea24ccaeced0b0da9d97ac360c9415698c3c43d0f839d82930b9ccdc559574396f4f94f21898a6b0f51ced862ac4f88713f0761cec30d822ac98a0eae2acc3262bb9ccdea628c589135f162448c5226736915f54ed257c5a6bf3b0b155d3ebb31051d7d3ec199c7420e8e43ca7cc5564a44a52a475136925253eba2534fa9cc45289b2aa89368895eb05871b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_5 : CheckedBlock 0x1402c000400001000000000000000000000 0x2000000000000000000001003fff108000000000000000000000000 :=
  ⟨chk 8 9 13 0x9dcc549131a98c90c948ded26cd10627c4c4cb7351d743155644852b26c29a860b2466a177d07513f7364d76933310630c61cc417a93b98bd61d267e4f417b5b4b8bd60aba17b3f17ac1b9d2666fd13e334c630cc543899b14cd558aa986890a564b16773928e4b821a779161961326662ab0727e5e86561a249b865d1e662442257b339f93f1619fb0ca393baa861996c2cb83986a21944dd868918630d4a30d133f9cca43267a0a564d3eba5a4ab98255e0f3b2be57c11f475ea5ed260ccea252463262c92a65cd1660c62aac5198da9d7e6e0c555d1c62d3c4488962d7e67699cc742a369a38544fd37d3d861335ed4c618975589abf49b5ed1d3e194c51e4334c630d7a30c526fb3355a5c62956a506d558c9aea6a7ecc4a4b065f1b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_6 : CheckedBlock 0x1002c000400001000000000000000000000 0x2000000000000000000005003fff108000000000000000000000000 :=
  ⟨chk 9 9 14 0xc120e41d5d3089315d99c1f332f0ab99c8c83ca44dc7ed549b8a8b04aea24c2a1ac8b154465ccc5558337b4c741828f8595554c112c3abb065e4dc44b0c5a66e54d229f153a8844b0d8255caedee472f8d92f156468a89c4f225f519282264651ed279aedfe66267530449be369707944b05fb490a39289b31429546c91064b1062c536cd978fd4ec2bb339dc945099a11ebda18bd2ec519febf2308d29d9619497588cd6088d10799a8450b34494da4f42ef5dccc9666650baa867a4cc8b65d4d7b2f49836a9cb114e224a309b4498cca4bc3f87f4d94f5f9e9492769b7eb049e8a714f3d525fa4f646c50f22a35d928469cc448e69b36850c952214c9112229d29039895432599a4cc226f297eaf53e26c891fa7306d53d4d4317520ec9b8a1c525fa4c4cb3b292bd2ba9e85a5368716936af6a32508d24aae9b57b230649b4bda893d54c9dd24a9dcdfb2961cfc469076495f43c616673fb49312f40c3075ea8417a898d85ea2444c1d438904c6170fa18b130e7e196224c351e0d338e899a2417a89a3b0c50d870f8dda4568da1b55609552ac63a4746d0daa58db26ba13ea9ccca9c6caacbc5e99a24b69252c93889bca5133f09b947bfaf44cd7ab14f9374ee1e236c32674f051d56932fad850af49525e9dcce7e9704ed3f1d2d2ab8ab87a5497977836189dc740abbda46be27ac92c2c387cbea615dbeaac32f07254a66707a88a1c3c8e929a1d1c8ea9499855b0c2acda48d1e3618ca7a8c60edb5531a52d7e5f5b25f3f9c8892869ea921853f9cb0c20c6152b240a9c3ed3372a6bd44c74a9937a3965bf8a1a7ac3878c90c2c397c6c528a3186a59d9334589fb248a0a1a7e7ebd236c330ca5fb35 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_7 : CheckedBlock 0x2c000400001000000000000000000000 0x2000000000000000000011003fff100000000000000000000000000 :=
  ⟨chk 9 9 14 0x4084798eba081b89be570b2764ce4f0d27619c61d5d3b4189b0b28f02c9fd86952929709da4861a549d2ca0ca21034956c44a469d98c9910d448992789918b61b6863c2c22606c3abda4f218c9f0a3498c74fc0d431d12a126953a8959dc23b0f499d52e10d99c752304f9358e7518f3b4188312b49c3c4ae1e9186f1061068161b1e3a6312b87a464ec40881618751021d506c337b1e3a3daa88121afd55486b0d2304d98ca79589398e1a2944cc344794f2bb4c2cca10b66a4c8ea7f5f1234f83bcad273b2569f95d1270b28e95c75fa7550cc44fe6a31493b061643d0b7e88190350c8c214999e90b2930320627cb6e3495a4ceea2c18e8c30aea4d460a336a4d4f2b14e2ad6232c5f1262ef3b2fd442545fa8b0e6b1d27251852d5d49ded4e4e455e0410687aea96365749ca44558ab1ea8e4e09d9b666c70c14acf42ac2ad2a2965f5faeac63b0d12287847abb359184f926b157457ea624c4f9267fc18ab30d8e23c23ea69395d463b072c62be930a749b2c2448b378b147aae1a19aab91863d4455ac424e1a30c2668f55ac706650936590f4795f31e72a78e897a4c0e35136891cbc498a89b4a8cbc868f4aaae570b98b244ae62256c783865038c1d3132865ba9861a10bb4922975e83a9233791b12341c1ed23d28c5d9479f855c2e0ec71331233f42d4a12f37aac4893f99a4e0ecb968858a11270b83ab413f030834f9fc256eac783c740419b61b615289ac2e47391861950b21a8da454a30c0ea4f0ea1d49e5112627c75279861b6d021a4d86652365256199a449fa6a23506a183bf59329 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_8 : CheckedBlock 0xc000510001000000000000000000000 0x2000000000000000000000023fff000000000000000000000000000 :=
  ⟨chk 9 8 15 0x10794899c1cc617c48e6f2b47923063478124d6754b6466d53abc296a786a5a4a49b98d4a2564ae926f83b1c4a65a42c23e9551e5283b1d27030fe444970caa54193f48e06a311f046c254e0bf09265472325247d4a40c11a4f84a9e474b21a878046b1e0f6d96c365208352ce49e8a78fc3e2228caec7d0f91cecd61473b4d40bec59fc3c12e87ce4fd9793d4a667114589daf64f0973f94221483984529fd069f0a9c7c8fa344ba0e62a70954b8fd28d0a2843692e1b4fd3aa9d1a1d4ff0279b497979fea70614b8977e98e9f418ec3f8574eaff28d2a1fe1d47e4f132a88c72fa7d061bc9b9fc4a81cd451a6d06d41c8c7f87f9a86f1fece975392c3fd2a1958a4a47ed341d5fb830eaff4b8469fc32a554a8b8d83166f0f21a429324344acb652a5222949234a732930953f833b1c969fd1a255111269cc341bc8d87cb4da21e4f91a9e16c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_9 : CheckedBlock 0x100c000410001000000000000000000000 0x2000000000000000000000023fff100000000000000000000000000 :=
  ⟨chk 8 9 13 0x4fcc52a71f13f29d2e838ab98ca42ae1f1104babe1a8881d67e83ca5862630f10f10f3697d5a08b1c4bf0f61cfc54e0e6045360f618690723c25a4f4bb0e7f331315593156852cabbdcc61b2b97b2c4ac8b196c34b8cb83c0c41c60cad265344a69b3125aa5983036184a4da58b3443c974a8cd58cad5723081c9e6a40e564bc9495753296939550abaac9c58d76233521e43d2f53897a5a955590f21ead4b5972b9892f25f2b14331a0625ea795abc4bd9a4bc66ac656ab206c39189acdc66875336622666aa72467eb0d830b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_10 : CheckedBlock 0x1000c000410001000000000000000000000 0x2000000000000000000001023fff100000000000000000000000000 :=
  ⟨chk 9 9 16 0x27a2961b1b0fd55c2c50c8ea94a1cc66b0f19646e1e2ac24d570b1fecb52d3c9195f18d0641d8e27253e530d9b937518af88fa9894ac67e936584ab1c63ca454e1e10d4aa448690d9ba94a7abe43d8f3141e16ab0abaf852a635f86857a9412655d7d4b37a9b2cde1ff0d06593e6b0f094bf61a1973587a9517331353050e21f5d1169730415dafd4cda4cc8b4b84a98d830d1299987560b1e160a4cfc3ad74be58cec9fbfc399260b1b0d76630b65a9c949296590f25e4761ecb9d91b4a44591b94e1c47d1b9d89fcef3647c1b6a30b03fceea24fdfb9ba789f0db2929e46e3f3bc3a0c10f5d3688d985fa1b6da25f0b0830933691a3fbbced4e971faae942ab11f08b85d3ea33715d8d8a98c1ab89762c6d0e22c4298c3f92e3f13d8d91f3181fe7b1b1fddc18c4ba2e3a184c58da1e760da950a52163ac555c3e6a2533925f0b053bf66a9ec6c46d0e5b44cd170b9ccde1a29c545825260ebd91f4bec6832ac2850620cfe1828353c6c539570b07f1b54a4c4a894f1b2630b9c88742ca8ced833714e43a1629d0b10e06db0d452a539ae762944f6670755c3d8ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_11 : CheckedBlock 0x1000000c000410001000000000000000000000 0x2000000000000000000011023fff100000000000000000000000000 :=
  ⟨chk 8 10 15 0x13b09599db531052ccec22924fec3330b11876199a965acb13722d5e0e2918684ce9ea726737958b0c345866a2c44cd236186cb49ad441b61a2c4618254db3348d865a4d495c76a3695282558f1d25e28769a7943999692373355b36620daa7156af4ae470b12232d57196435569196841cb413f2d4caac568912ad0d28f3f96b2e6627f1d42c46a6b5514f526a2276658c6cec9ea89c6da1d43a90e0d66d2789550d841866b51abcb5870712242ccb26425e166f2c265cfc41e1a91852d0c5454acb85abc8390d41a929588345a7e6612ecb13f6b15a1175723ab6ccc127078e994e351051a352d91a0ea161c0c53907558972ad96065a5ca530ccc09e9f13eab9d93f4cc9f8ca9365c1c29d2e1070d52c2d8610732e1a11f0bb0ccc8d885b2c8dd354a4ce0eaf4890b10b0ea8361c1d42fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_12 : CheckedBlock 0xc000410001000000000000000000000 0x2000000000000000010011023fff100000000000000000000000000 :=
  ⟨chk 9 8 13 0x10f18aa50c248d3d538a74a88b10e859b58a912162ac55d8586216a70eec34ba84658618aac54b9790cbbccccff13b858659b58b3548895c2c9aa06a325e9d8a74f636c360c344ed4e6589186893a575b21a25b35b0a9616fd18a42c62c0e4610ebaa3e2926a30ccb52d84818a73152e81a8830b0c8593b6197c62a5d4212b332a24ac2c254a1999518da8c369531470342c87a173b10b3c83f36d2442c3d3ccf52a18542c360c7429e5e2bb3b14e1175d52cbe1a29c3194f0f10631b1dfe41c4ce1f3b083116c552841a969f2f12a958418c538d760f2355895d74368adaec3c87853ceea229d631d2be9580e2a586d7428a7a2158b1d4caac269464591b23646cda630b18790f36a8d4eff6588b2564cd5a9912ac70be43c87dfcce30431ea26d47887cac6690f63d7c43d1f3b0659e8379b656999c85461e48cac87b1e5ea721e12a1b4e30f0ee3892b878cd48d3d322374f1160da658ea3c22d1e22d06af31c87a0f2b99aacaf887aae562a63febb0d0adae8c521e62a965b2b4c846a4495c3c2569387d745466a2a3358786326755379b4958aacace62564d49a5d4ecb85897c3c127079dc749e8a355cceac236c1c18e1f1b20e8d9570ba891b08720b1451ab43f8c64ee7e6d2a69e91b236cb62c1c12f0f628bfb163a25f7b06d31c3d4f0baecd44f55b2ae3a0d71d0a78ec3e7611aa741c5454e28cea5290f31bfe360a54aaac2063a2768d8da9e16c7032cf407a65aeb163a4b487837d3e16631060e283628833149d88362d74caa58dc358731 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_13 : CheckedBlock 0x900c000400001000000000000000000000 0x2000000000000000000000023fff010000000000000000000000000 :=
  ⟨chk 8 9 13 0x2f67f5147e66c325a8692d4d6860ab22d1b359293320e9fa5c29b619f8b12444bcfe872d21a50c36cae7e4fca8cae0e790194be9acfe5a4450d1112224449f074b84994e9725aa8a22732fcfe66c31076394b28c989476395aad972f0732b683a194354c1cd332b4785ea2492a343b8de4b446a247e4fc99478a5d7e0e834989954c9f890a0e4d275061134320cde53aed861dc29a5158c945fef617677a5cc5211214ccb68c341cd60f530bb4aa421772ee6a98d2d632b55c8c24ca19372b67997a245d8b149d4d8e2233125a2875f46c8c44523468a1c4523aeb0da2097a1ac45891b2505e9964ac106199430e86a58b1d36a28d92cc40a7b3d36960b15e99459e96a6a364a30c266fe2629546aee87239a9390ab9a9a32330497893265961969348d5629c54526c729e59686bb46cc6570b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_14 : CheckedBlock 0x100001800c000400001000000000000000000000 0x2000000000000000000001023fff010000000000000000000000000 :=
  ⟨chk 8 9 10 0x11223a893caec9d9437fb2c3fe760bb44d4e161fe4f54b218dd3c42d421127952856d12ab13d4dd4ac7a99432870b286cb9accc318c1438a9a468d5d898cec98bfd9618f534d616a710b509232ab3b4845229452a469511a14ac74aaec98a6a32d7a895586d0b6af5124f56dc89945295620c5ea052e2b49faf45e9951298d5420e460aa8717aab27e8b4484fd174f3f431a164dd16bd4ba858ac3042c31c8cee8d5d829eba6d025cda877eb1586d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_15 : CheckedBlock 0x1800c000400001000000000000000000000 0x2000000000000001000001023fff010000000000000000000000000 :=
  ⟨chk 9 9 14 0x4f48d27f2512e42c85c959a184da17b2516266cc6fa5845e9564fec3253c898b0c55b3483af5435d182186c1688cb9f8c1134608cb9fcf66a25e9fd74c5075235a246e9eb0830ccd41a0485865618c34ba86bb3d98bf4388c113b2ae0e60b0c494c360c2d435119a4cc306671b63861b0531688ab2349daa64ee0e58d44225776093d98bf66a17a68cf432e7683cd49e8106c39dc1e6a3d10717b43928d11a3559e9e485a462f491aae0ea1ae9253442f67a1a33daf8c35749dbfcbdbe9e448d560c360cf55d27a79182bd8da8643891a21a2fd608cbae8d142c22582c39b95d0fd9a9432ee99cec1b676d113ba1cd6bb1b98830eca52a62ff0a56395d17a9ad45873314a2875d6881b49712f6bae923439ac2cae95d9fc8e4a187434ec438cbaf95d9dab448eaa24e6a48d252775d20eab3892308b6284bc6cc2c350af6422c461cdd5115f998c317b99d3e7608361ced51a9b1c9d88348d7610661ced973f11629c9bc6d4642ea609f95c45a7e8783850a266f3b2aa4ecc1d5e631b61859d2e18eb3aaf1b5199cd44de3617ba8d3e77218eda466907ae93708955cce3a24a475127905ea4e664ed87070a19b5060c37ec6c46d06ab3290b14e8950cc41070761883cecab9993715660cce3b536386394e2ee4b5d1822ec46cf662fd6893b061a0e46bb2ba2f66698a3acb9f9372464946161d0c30e8691cee4359 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_16 : CheckedBlock 0x800c000400001000000000000000000000 0x2000000000000000000011023fff010000000000000000000000000 :=
  ⟨chk 9 8 14 0x1438d91b50cd4958993345daf66b2318e24e570b24aab935b0935164a24fd2e1339b9770b1773f3c8c30555386153e6b0b50c7429e5e3fd764748ed85870d0b4b0e7630c4f586fd09dc744ebf5875521623abb14bbdc2e4a4ec4ee377b48c2764a494531d61da66a09d93cc70cb7b61c6e1a4ac7ea564ad0ea30a54e832de5fa14d32c6e1a9fb0d2e276a74aca3043dec8d89d13a877ec2e6ac350cc418d1b42c29eb228a7610b3d28637cd49f86fa188d14f2badc9533235d813541c36ef1b236ff25a496ee60c2c4689ea66b24fc4ba7e9992c8d860c65a67626f1b50cff4d6160beb12bb35918226870b14e4c8a194395df65b2346aec15d45d2ca8a73378d841a5e50ca5a86999ac6dfe29c4cd4f591434181b6e75953d744b41653b69ae83aa75422872d46c9453a6a1bc9da2d420de8b14fbdd653b0d22ba8b4c8a1a773d286fd31cd5071b85841d745750653cec4bd9e46c398b444d58a3054e29452a65562877d1373c8a596a643065095555f2b319bc6d864ac83d749f931a1c9456e7692aacaaa0e20c5ea5c98cee7ec365931126a70b493d41a96af3725e9b92f53937abdf42854e29f2d14aab182a1abcd452853dcd4f4981c506a52d210769c18295168331cc4a7cfd86cb13529d060c541a6460a9d462949a862a654b535584f418e6b699bd5d4f15555e632f29e53d4f5361c6e3a27e4fd4699028d8aa54ca0c305264954625ea565cac4a8e631c53ea6a541852a0d96474063c4cee9ea711618cbb53d444b93b988a192cd5464f49e93150d9c2a68352a722e31d98d3d871b7f83caac389062b7318eaec3186f5da9c0ad9467a83056e7a834c9bd76d12622edfe2cea1de420d7628ebeff4a8bb2a71b27646ecf3153b0e4721 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_17 : CheckedBlock 0x200000c000400001000000000000000000000 0x2000000000000000000008023fff010000000000000000000000000 :=
  ⟨chk 9 9 15 0x55c3fd2d0b61841d5e915d851aee573114e425764e58642484aecbfa5ec3a48618a384aee7f1108f518479ff3b216b6c9457cde23e0e29cacc96172d368ff27c59e16ada9c7f90b5383fe1769498a9d351f25f0b84832a4cb386b84a9e5a6d06b5393e46d11113092fa8d86d11fe266bd2132b9784dd07351232b5790915590ab47f92b90b060627b211212490762890cdc93c2425369b0c957a6f0af2126684bc53095ea4423e0733318af212c50ff818fec137c2d3615f9ca43031fe3fe071d0a4c6e4214990bfc849324844cc24d7034fb154614741888decca222895e90317b35bf9219785392c90af428e9268a432f7fc6c888ff20e663fcff0b242484ea242753383ab441d4ce5ec843e0834e9443b9a49097a81278511111957a811fe8d9a47fa36771462beff90c0cfe4841ff213a9dc3389219c961e490cf51f29c0cde9b61a5c0e6c1858c55182f49ed6e43030930febd0ca4e97a6f60c9462b45363fc20e7fa0e429f0bd90921979217f8ec398932533540c499299a92981926670b13e2744a1577fc84ea08399a7e760ee8f9bc56a7e5213f11033a226f9bc857a9b61a841bc37d4e6609f23c839996992b344798a13dadb16662929f2f587218395b2bc4f91ac303c9c55e0e37f9297f4cc46cbd87490e217aa162862cbd8721888c5146b10832bec34e92f0da991235f15e1dd374796c844d890abc679baf49688d6192b1bc2366a3b0b132a6d7b25252236561d57a223490e33599b3612ab (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_18 : CheckedBlock 0xc000400001000000000000000000000 0x2000000000000000002008023fff010000000000000000000000000 :=
  ⟨chk 9 10 14 0x14e22e7711051a6e422533f15ba9ce45ec844f67ea39fe9b26a0f2bd306433b1699a8318c2bd306431b88b0c0f247af44dd6c26d7ac190845af53f94c0c3f53114392987699a87ec4457586037b1d869d09363bf5133168897222fd0ea0ff115ea560ff5f0fe331bc76c72064bd8e20c81ccc8e89397b1c76c318630d8e21cfd68830e37358887f1a2618bd4ac66c79ca6d830b1322669785862916a5052b165ea34cc1338dc768e25e6fad8c31fb1b2d31d988acb1432e6729099da532aec754b0d9086f0898690d98ca49a89aa3e4e127274b8c354c9a88d92b1e630b84885c9432e8e32c2a26537b161a52445dfd7b3323646d16236894fb0c5d98612199b14fd14f45c34dea513e0dac318630d170b2be32ea733378a30da18c378da958686d0e36562b0d2e2a7331768b09731a3e48490c7432c34dec352d6c99a1230d0918684a2692494fd2a7099a9391471b292196cdb4947335173306562b0e1b3188aac4cd0d425623fc4cd3e53c53cc5ff3b10648b444ec9dccdff0342d8a123034949492b8393f24248ccc95c2e12936596713b4993b94c344dd361469b99851d4f41a6636ff0cb908fd19693486524cd3185c249084f4d90d9d9210c5a6a42fd8d8449370d10726e1b3b1160bf3fb6c0c9092137a071b94b458625c83c0c3fe362361d6beff4b830a8e00b51661b4a8f2937c6e0ec323626a1bd2b1b11f5b5870394824b0749b1c2758e9490797b0e16d15084ce0e990b3d658a23ea56189998aa5061a9667298688fb0d2b4ce0f212b290883c859608d86c1e522c448a569701976f7ed4e573185c25572d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_19 : CheckedBlock 0x8c000100001000000000000000000000 0x2000000000000000000000003fff400000000000000000000000000 :=
  ⟨chk 9 9 16 0x4a4c111e23ca3695f8aec442472992899cde228f5aa6c5f9232d66224b0b24abf2665303057617118788706b41831c2c31a0ccabf4cacc4d827ca29b10629f2935c2d7e4bd391661694a6169d92995324356908f328928ea9d0973e996d3356093743431d0a8d15d9e89da6c8908713657aec3d1eb5136234d629b1562886a6c895a87d4c89b43447995836988b4c24287cd48d5d8bb08d4188d59c3e221335f90d5a8710e32581a6c4e88d40c5a92508da4db647298d89dc3e22bb47859ccc5dc845d92b0f32f0fa872372159c3c1670f19a5261f2502cd070f4053b35ae89a8bb4ec6e43234cac42628dc461e26aa6cc43688da6c8cae8469d66b0f11b075acace1efd08ab4e9a3f4a587c450a21497c349d04ecc488ccd7efd02fe379594843dfa836289d27a274e26d2232152da4888418971a74d809f49aa76722230f7e887cc40834ecc61f5909d4191187bf6fa2869d10f20d3b1b44418a8398831507315fbf4368833e92521f354ece6d2652369288da764249480ce48dbf69a0dad32024c44feb3959ec3e22792368787f4d45234e8e1b47f3b81d6631b05a53a22ef6b3858a18a1d672b318da230f7ea353224a4063ed307d69cd4145365a432cd5a6a504cbf61e09b3ed343ea949969c4582c31151118da5c46d2e7161820c87b0e7a116c310659c8e9b311662e2c39ec545754957e1646d4d6182ce7b0f21f3913e216b336c55a71111b8a90b10e22b493ac3d66fd4284c616c54788685993d35c8e1f3108510fcab0c858b329d866d98c6c4cd6685830d6630cdb33808618c397c3e7b1111f5989190f2694eb30a78da1a2173788b0e7a2564194eb3059c361646ece0fe8d45b0e533911b4b81ac16a5c9b0f59bf532c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_20 : CheckedBlock 0x8c000040001000000000000000000000 0x2000000000000000000000003fff500000000000000000000000000 :=
  ⟨chk 9 9 15 0x6589ac95428d12212594a464699197010999992f34e1a8a9352d567112326089711153b0616095c96469711e46c8dca64699559191261d52f0f599252cc20655a0e2ab51822ad6649492c46030f092aac122612920839f946a28d92ca62a6089323449a9d671965ac44953e4c9151359ba9c4452e9912b0794ae732f53b04306330349849c541aca4a025257f8cc96468f5586b12e1ad57190d71106b4889fa6627e4d94a5e22990d685901248929330b4fb05a60a72ba9397c446992640d4f191398790334e520b597a2c80a9c458fd11b4d1635d53cfe328921e21f254685665f0f9f892c3c31ad6022d469c465223446a9c9792fa6a52b50b1a48a781c96331512524a7f4981e6329910fb2c941de322223b9b64a9369b0596bd0814f92b12d95a173316b151332355845944811425a9168709711b88a544b84b9ad0f333e91106b216633aa5c46d428753b05660c197c2c8b182b315642cab33860aceae52cab479ac22c4ce229756897609d5a6c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_21 : CheckedBlock 0x18c000010001000000000000000000000 0x2000000000000000000000003fff540000000000000000000000000 :=
  ⟨chk 8 8 14 0x4bc23d82d31822cc30e9a52e3ac19986306b55acc61b0430d2aa38d8c1146d3133438a76098629cc114e6b51c6ea6c701f5870f65897c3e66115a6a3ac1918aea8cc111dae83aa8d0f96a6426596266433589ea3a28d4396a64c14ad84468c128edeb129a2ad1617c96c649691a754ca1636223331334b86b60b4c4bc97a3d82cb5e82ce23330c659837b0d821869551c6d8f4915d2bb3b09ba2e3b3314618e8752cd6c16985ac644c91e265470f1a611ab5096d3e1e3b51cec455539d98d973f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_22 : CheckedBlock 0x1008c000010001000000000000000000000 0x2000000000000000000000103fff540000000000000000000000000 :=
  ⟨chk 8 9 13 0x4bd3729c359823053ed3156518b54388528d06262a1acc59853ace160deab61c3d2a20c29d6629a8361853a8c43ace1f1b0a759c2ea6c72d610faecbd961873115fae95194d0cae9222ae1f2f8592f10a7d2534d2e24e4b2d76622fb5b97c3e3615654c55d9430d0b4d8dc3e6610b47ccc0fa8f608a711ec139b2c9c887cbeba26e9799b4d7a15ab30c1699bc2361e46d66a712a304559470f8d88d25e9585b0d8f4915143d1621c43d5d2f2babb93d574b2574ea56ca48ea524b3692a33799a2c5ce933b6995f11e22c589fd873705ed461e2644cad43bc3ebb2f1a623446abe2c56a3b518c73b65cfc9495d69859ca44de7a53e53398580d74f94a94af845d3d1f310eab30c1be8a345b0c3a91f9d9399b8c1216491d494929308ea8bb4b4e670d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_23 : CheckedBlock 0x10008c000010001000000000000000000000 0x2000000000000000000010103fff540000000000000000000000000 :=
  ⟨chk 9 9 15 0x20c4be16306362c506b312e5084bc2d82d307d1d42b66315388a31fc0caa3599d48d8fe46d47154095115b7121cc2196b312e32d673f139b8865af6a3150b5c0e2a2cc81c54fe2cc4199632dfa69234eb4d0b345652216d310eb3358cb146830a3236fd59d24eb2fa7a2c43d2996861166fd4094d059d2636fd0a5236522c2a5308cb1974d6292910a1973f62dc6eb2d488cb184599d5822b45995c98c2c65a16c10da102cb98869946cb6082f8c136b2cfe304c379087aad2e1062ad2e8198b16ba4a49ca441852265acc9c9662ce5e2a71b11d81cb6c34d1666591a8ecfc5290b3a869a04a562887b2e723143aa349598b1d96cc428c9a2cc5e91d87a3d96c1a7a641659ccac2a6a7cc503b791f31c54e624698cd71b5189c88750b043586388b3292331cd72b07618e6b31c6d468d59887c2c910a3568a3123038a9677108611ce628cfe468244e773103b0cdc85c3cc61230321e20891b79ccde6d65a9c28e6e106b3156c5116ad1562ad5195a8e5e146b129a131accb6068316621d0351a9e3618b4d1323888f27e5f6296331011eab8ecc41b4e21026d42d36561466d1472b256639fd442c428d8a23ac531d5ca698a6d98831a3cb152848985672d08d18e8642e1a534b12533181c559629c9494d4892db0c6c4fe6e8d859dc656cb7ead4304cb858854a6362369698e1e10b1b7e8ab0ab4f8215074da991529a8522a8da4c6c558ad3048da4c2d8e0ad26475a1a2c3f88d03a9c4be855186721e5f0ee751315361e7f45b2e7e3045f65e19761272c11624e5821fc5c2e1a11f8a94b9fab455e16c105ad2e7e14a8b182a39bb2c8a8cb22aad98829d8f4d9c94d0cb0a338a149b711965268f2996c6e06c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_24 : CheckedBlock 0x1000008c000010001000000000000000000000 0x2000000000000000000110103fff540000000000000000000000000 :=
  ⟨chk 8 8 11 0x2aefd48c21643489632d24629e2abd030e16ad59851c6c568ad4b636c38ab1c97a6616b4b48c97cec30e6e9d931a5b2e2b3f0b3658ab8d92385cac57d3b085a5ce2adb08b5d852b2c216a839d95ad30a5968a5cc55b0b978519666192b2c258cb5155ade46192b5189cc2d6642e2b6b65865a9465acc1b48199859cce17617ec344c4a1cb6164ec91caca1c6d4612d45dad1522a4b5670b143524a4cb6171b14e48e6613323618619b51516627e47614091d16646b0c9b9fd43395695f0812bacca5a9c5384c9dc9595d676b29642c45c566e27f5f52ef22bf3fb5b0d9703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_25 : CheckedBlock 0x10000008c000010001000000000000000000000 0x2000000000000000010110103fff540000000000000000000000000 :=
  ⟨chk 9 8 14 0x43da653de416a8316a794f49a43c61c358a21ec538887934b521e30e1ac540d7469932538a6c3d439589d9399593b4aebb0f0a1d76572397a8c6182ce172d1672b879032bac30b330cd27f29218749aed662a1669929c22cc329ca240d3f2473b2070bb08a726d9440d4e61c567229c9d869cee1b1529634d379cd3c85859a6430d8b0da993b21d46246c31322658ad33884d1472330c264d6d30ea2ccef0b40d765ead04d4c9622ac990fe2c51ac342841cccb31064f8b155b0c30d66ad0638790f61a8d8e29ea714e1a4715a98c538aee0c53d36a2526870f12ab4ab63144ba5546ab132132635384caac0b5a6a350a6387ace562fc15a792591d85b0c3145f98a6b5189945971162955a8a3146858a39d9e42774f5198d4e29ab361cb44ed4614bbccb56a314a5cb4add35872381c6c478a51664fd3459c3442d66754c92b21f1b11b918961d546b35389f4bd4b24629c918a725a569a544998e82475d3ca555b1b11daf92314ead3a90d1d5330b61b04598b3a791b14387a372f16646c59c3eb30b10228ca562c749d859c2e562950f4f4c58e85998a53553a1cac37c0e374f4c835a0411b0f9dcfc8f2be4fe1e6312b39969819bc3a8be304c61bc4a98cda23c330996298d4657c58c3d675d1328d8c1518735980da9516d84c6085a66d30337d3d4e454162a38acec8a915a198c5890b8e834d57accee2b0d27e18ab8cb6368ac0c434a686a31450d333d546a71b96825e6da88b129a10a6dae9a686a30feb387cad6a12f9fc54bd8fe87897c561b0b29aa591d4e62b030fe11a79879531174b81c6d86cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_26 : CheckedBlock 0x8c000010001000000000000000000000 0x2000000000000000110110103fff540000000000000000000000000 :=
  ⟨chk 9 9 14 0x4b440c548d8cb9798645a942071545af456859ccd1547dfb650cb9eaca2c365568a32062ccc396a851a32c4ca2a8b5ed64568d3206674b9962cc8b43891ab4c14c84f84bab516d332d7b1d2067e9862f456b0c8f8c38abf41327d5984761eb3293231285ec8c10f65a655ab330d85023f45290b7edc4469160cb5290b4cbf6e34f10f47dfb3348899aac96acc8f11643cab61a8c46d664b48da8d0f8e8bd30e2acba884f94987d94a48d34ccc3a5856e074f21e2558749afd45151668fa2a8ec35826b16623a47582cb4c8c1065d7cc64ac87c6d0eb3182255469914a59a2e9e09781a8caf8a31827d319234ad1b43ace6622a568adb0a04434c243456c3e2ac125a254cb11d8589fc759663af88eb0471a6d45867f09a569512b4545468dac838d469a0c3a5c6c5e8bd60c8c30e473f043a8d8229ebd4b61625aa3a8c0e2a47c4ac81c55834d868afa8c5e942196bd858a332ebf6105ea3f812a62935f2f4c361b2a2ac10a381871a68c129265c2ebe206cb5ed463a146cb11585b0c658a146acdfaa7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_27 : CheckedBlock 0x18c000004001000000000000000000000 0x2000000000000000000000003fff550000000000000000000000000 :=
  ⟨chk 7 8 11 0x4be1ecb2c46092f176292992ae5f232924c42669ea5558a712d4cb0e471b8ec84888a317e55ccd4a0fb0f2ac96956cb58b1c4ee1e99899588d31a6aea6496a23335582ad4a2ae472d12355a8d1132d873515653869d449994f7f88846e43194c8c31159db4d96bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_28 : CheckedBlock 0x1008c000004001000000000000000000000 0x2000000000000000000000103fff550000000000000000000000000 :=
  ⟨chk 8 9 13 0x9dad485b0c20e1a2ac609b66a16aa8c342ae1b6d26a137579fd6e3a2d41b4a523d3625d569f1322ad46c390ccc4ed6a1321b4cb690ce16b51484e2ab0b4dfe42bd99d7c19d862d5961472f24258ad4b5b4e76435158589f27ea8850af6429b242484a8a42a34faac4f61a2d63a27ec313eab56e42d30b511f3186c2e6737186a88bd16a20d873f65a1653498a932f4d6371913f9b885bf6921494dce6bd538a8ac56a4c42967b211535dc2c1dc99518b15a85dcfc85ac463aad06cba78b1163352d29aaac525fb0b055a773d476a2d39988dd344ced24be334915621637352d32109b20d9626f1d99cfd870f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_29 : CheckedBlock 0x8c000004001000000000000000000000 0x2000000000000000000010103fff550000000000000000000000000 :=
  ⟨chk 9 11 16 0x9b0d226c871366f3cc749b851bf4f29914626487a8cf22fe1ab12ba2ecd3099b49e63a58852ac45e90f58c345ac0c21b63096a3588b581d5d9628cb516a2f69ed316b2b11d99cb42d546698b595c3c61a569f82acc33a8ab96c76932397830d331d13b4c93b2650eb10ea4797914f4b841cceeeab8ecc44c853f12c303ad3d56998ea9455e76183654b456933186adb2af42656230c26557673c8759789996c76922645ed4cad8594f2c3a48bd53d9e7b2314a52448e92ad5e826647532a6c30c3abcc66a30cabaa73d12d978c3a9d24618a3bb93da9d3e3b0f8d8295471d156cb08d93398b0c8d91b4ba6453e3629f6199a963b2d7ec844097a588bd15681146b10b1609fa4d9b8b1162a541812ea38eac430692fd2ee28d632d1a648485a467ecdd561967560869a169acbc18d361349a98d577f176419a6242d38fcdc418a33a823da68120e1ecb5282c49b351464197abb26204f47934a541b2cbf5d1a62c546296d33f66e4191b32d8242cfd0ab97a377f0635d903a390f85cdc54d06146ab3b88ea0c4190b69c3d1ecb52d3d320e69910696c6ccb15a2857665af54e196812644c88ab28cb196998eac56a0a5a5a0c86ad4296170f4b44debb2112147646a314d2266a4c43acb498d345893a53a5a51ca790cd5322c42652ea716225d4e7d51c6c4857afd22a3f53e46e4219c4fc2c34d0b4fcbe6e53ab4132b5518bd8a8770ee9b0ee1dc1dca2674da0d4a2c45ed34ad44b2d8719 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_30 : CheckedBlock 0x8c000003001000000000000000000000 0x2000000000000000000000003fff554000000000000000000000000 :=
  ⟨chk 9 9 13 0x7f2431d13f1dcfe4be42bd286524a317b2197c6c40e620b33cd24ff0b14623aa6a944be42bd91837af448d7a26a7538d243e8fd5987d25a6636167492931b85c6442c2ee4224c1da175fb4c8c51a17193a91104931926bb0675d86f1b42544a6c09330da63a54d25999358082ae675dcde432310b3a897126bb0fa44a6eb2224fd47623195ea8424d7646d8e465110da22526bd12628d8e57063a4d7a71a498b1fc8eadaa1ac323031a6c93338713fb2e7e13349272bb0a7c76622f6731b9084fe3a909212933f5ec8ca1936102bd194c617c6359c6c0cb6f9ac2d2e1462b3318d959466167507942d2e18cbb225361bc85cbc4d99d26bd50c3c4a9465d9331ad030d72f25c4cc112bda4b1e5e9f85819e731d14a524456934388d34444f2a69018e8a18793bc04fa990529bc1bd122ba186f978690d2bb04914a653e9126b33af536d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_31 : CheckedBlock 0x8c000001401000000000000000000000 0x2000000000000000000000003fff556000000000000000000000000 :=
  ⟨chk 8 8 13 0x5a51924303121818819f412e46a78ca6c4443ca232523a888714463223c76a785901207372463ea560c730a1e07254d89191e23d272509bd6cc647a9d76a117625c4bccc46d0e2368714ea191aeccb31852622284a1ce64a26d3225c4daf66753c2c3b86753a4acb49c3c0debb4793b4b826d431d23b010674d83ca7d358f901136a18ec4431cd62ae8f16947a7d366f12f4b901097cfcaea14d9f6661422860213e33a6c9db2cee14359143113ca4c18c9b50a1c358bb26c979699db2d264641e9c50e26c6581e964974dd948c8f311479bc0af014d93f4852e5945dc84f20252b9769b509031436505da84d22848a97c8440d7719ac9151371d26b0b889f64a4e443e334d21661051121399951e9d22254cfa0ae1ad1ebb27d1d8cc0532d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_32 : CheckedBlock 0x8c000001001000000000000000000000 0x2000000000000000000000003fff556400000000000000000000000 :=
  ⟨chk 9 10 13 0x2ec5d98c358c62050ed30ca4a83b12f010f24543a8c4066a2230b216bf28c308fa4eb4e721f50109babcc41f5a7113c81ccc434e3b21be834d36146bf1d17e26c135371d69c444ac4bc0d3626c4dd6da66f18e88a0617cbf061439e44857e695192129a2fc4431911309e5a67db4ccc69a321c4499053a216bf7e847c66221370f0874dc643a9694650ed30951e9e63a11d81a6c9092f0f01b5033098d36bf10e2730305143cd4c21348c8874d9b622d33784e93b90afc80939243694e9949cc7425e1f4d27229b0317ea38ca0411d51c3c85890d74b2d3b490b8cc44fb250359666a34cbfb48206169b2425d8812ba8c3e93ad307d3594697328256627529a90c04f232c49997010bb32da628cbb5f95c4b826a6da624c1d69a4eb4d972f049a76ba888b4c0c75a6c2c40da634d2680c76329911b599211dd460a3b4955321467d5290b0beb34282cd0e7d4761a22292881a6cdea514b0d03bc3c995988710f332664ce066f4da752e4cc4ee422649dc86670321626caeb320607d90c0d320aec84fa994daed7eb1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_33 : CheckedBlock 0x18c000000001000000000000000000000 0x2000000000000000000000003fff555000000000000000000000000 :=
  ⟨chk 7 9 13 0x52c6b91c6cae86b9f95343c3593da9c8e36bb123486fe16936cec5a836d766b23b29151768a8b427d169288999dfe22d304f4b14dad64623290c6c26d7e1198dad642a50bb32a3625c55d0f4666a650ee8d9c89727ab590c8d862472509b92ad52106199a7256e424cc9dce6229769a64454ae953529498ac6e3253c9798652c6c30d124962a27f255ad0e1e1658ac94909214488d8aceda6cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_34 : CheckedBlock 0x1008c000000001000000000000000000000 0x2000000000000000000000103fff555000000000000000000000000 :=
  ⟨chk 9 9 14 0x990c3aea6c8f91523e2d09792aa66146831e86ad23d3f3b097a8929168459d447a3e89bf9251421b52e57512ad30ccc9ca665fe1a2bb3392c2c2863b4b936217159292149492c2d96196932a6871264da948590b9d8359864a974cd7c619254896a4949fd653622d2513f45b0c4da4ad36595324cb588ac864ad39d84bafc48512ad063479264fc5a51d0d2beb5a5c8f9374dbf88b1169fa6cad84dd5e42ad30b4e664e4fd0c334ed25a8b57ed345a61aa88b5da4b49334dc3672972725a9391332d652fda6869ce41e4b24e63b0d24b35b4a9453d1a2d2b5ce63b1585cdca88b5b59255749fd6536494d3092b4e7f2f6594312e730994b89932d4ac38d8ad0b565a949b9379c95d117390ae976b565d454b7f85c6429cad858658945acf54a23a4751b498a824d96250c3575a73d0b11335b4d61661a5c16d8ca3c4a9ea9454686ae9698ec545a0a761c6c1362952b4cb11862244be2a9b08aa6e5f3b69ab4a195d0b1a4c945765f3b8a8c313b69a6c30e869352b2c8e2eca1a5e90b2c54e6614f85cde334d0c38da5c55933699262d42cce5320adcf6bb2f46c9ad0d96a5136979962d24e66f4985c56fe13669d6c46964b11a624c61aba8b2b6bb448288a4d0d16d32bb0b8aab4b48979e6ba34e4234ca1a4c9dab72152826ed62d7698ed2469c862a2d44d93cae8b1a4c9497cee7ecb3088e9358da6650c99d2465a971a750cba18adaae6650ca7157333991d14f0b29b3349a248ec55fb0f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_35 : CheckedBlock 0x10008c000000001000000000000000000000 0x2000000000000000000010103fff555000000000000000000000000 :=
  ⟨chk 9 9 14 0x97a6c8a9772323b031262ee062ae4612f031625ac8d3613f0b12f4db4e877f14f818a7c0e5634e865748ed44489b69a1a6571a640c836912677528a1c2c25c4b91a6d9bc0e2a2aea4c54246922c26dabce647651434585262a8b242b5388878de48e92bb5385d8af0316a3b95648d766d2862875791d264b1b1362949086b2fc8d860d75369869835cfd772311d09b36da67e91c0c4d8b1235772b20640cb0c2d4a2ae4ece6477f929210b1a1b0c61a1e30d2992a94618576872558a53238da640dad306da6d85025946989948dc45090214229a8145896e2899c88b186d310337a4431da622c63b4d022fd236124a5852581a862a26c46e46c3123619dc29e47531762a73924735819238ddfc8184be92c39185dce451e73038ad9642ad069a3c5a847ad5a77fae8b54892f0a763d4c9bc0c6196a2d46a48869ad49b95395d74e34ba89211269d11aa7242b5040b4eba5460657446a9c2d606c3a5a267e1d4252895ad4469869a3c2269aab20ac21569d586724bcb50b545d4c5a98677a8a041b5a622469d456a91153ae8a3ce6ca46e6a9fc854a2d497a2c9794e11e44b4d6b51049a34de5aa4461c842d4e213610eca57143b2d264ab18ab2c4961e2a6a514a11a414895390b2e56524cb21f4312e2cb298a9cc4869229d32495295282b64b498ab0e36fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_36 : CheckedBlock 0x8c000000001000000000000000000000 0x2000000000000000000110103fff555000000000000000000000000 :=
  ⟨chk 8 9 15 0x1151158d8a1c5596b51032652e40ccb8acdc4fd2e156978a8a4c56372327a9d881d951e56c55eb73322b3b22b25568a7ced9614f9d933bf89dc564aabab49fb2ebe1632504dc96077f23a1632581a3c26b65479fa30c24a6f81986b509b81b4d96a51a67e9534be5632c3f5134f1fb338695955c495659cab44954a2a68b69b2e075b1a6494cb95cfc25eb2a3f25698a7a4aad08f26da6cb81c566e186948bf17699b4ca20d6d32ecf24cd42136d397ab42b4979e5862ac999673cb0eda29ca494e999ec6e4627f2f0e253e722b75d97b4c2ac0ef2f9fa4d972b1a65da564ae5f2315353c973984d596a5618bb30c30d333d91c6e1f21 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_37 : CheckedBlock 0x200c000110001000000000000000000000 0x2000000000000000000000083fff400000000000000000000000000 :=
  ⟨chk 9 9 14 0x2cc49b1c49893938938389359d7c12f8aa4d8e27c34e2ac712a69869a552729968295069f08336a4e1a31c934e4638c59cc1dfa711159e8a4c45fa077b8cb43a895ce62afd2769e8b327c8a9669397c458e162c308d524fe2c41fd1a6541acc3f5161315261e4187ea3586b30a4c55fa8bb89d418f374f822a692f8eac345cee368505ac356257852c3442bf5165448ab1c63a348abf43f93726f2b07e9bede4bc254873725f4bb9c558f3b21a4c54e8a8aac344acb60f294993d2468d15d9880c75d49b1e2b3b14a4356b2901da4c4b6932f94c1da68f25221e94d4e2243c57247498d824e7aa50a72cd1a073290722cea73d5297c314aa8b18a106fb4d60e52cee1a2ca9b8b38d9b498869c8e7a26629c53b0e1f3d8dc4418a88a96721d52b316630dae89ec8d0d09ec35672904f506a52475707391a9d8615c524ae9129d671b0c36291b04ccae8d94d24d7079688521e2bcd41ce7b1126a88c344b63618b0d9cc1dfa99 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_38 : CheckedBlock 0x300c000010001000000000000000000000 0x2000000000000000000000083fff500000000000000000000000000 :=
  ⟨chk 9 10 15 0x24d5b39047b4c508286666d39887a336540a4e72c12222b5662f44dd7aad8a8afd0c9bc644792624ceb2f60899c4456acc5eb06a6c724e32cfd5587eca494d0c65c642b58e465563f420e9620d162557f4394ddc1faab93d6d664dc4ddfb2717a17a8f31eef196094b123190da18e2ad1f6326e133378798f5d8ccbc9790f31eba2ac55dec54eab3793c466217a1fe6e2ab392ae556727f94ab46697a2af8d9bb06473526a949224a6620c74dc9ba4d7a45450b36533913991a2a08f5ec54b363a532f5685f0a7478a72669f9b8bd63b4c29d1e21f2f9b8a994ebd63a4d822cc556a25a897cc4b387a4f6f0ab12216b3147dbc99a634f8cd4c4d45ecf5822a2d38acdc25d5a2f66f296584be1e53854eee9165acc093bdc3e6ac17ecac45502455265981c6a222b3750ca44557a2ab2326f1594a042af372ce52c79c93126f3526f331264e62ac760931263272be2ae755386f2be973f933132ad57cdc4b92d598af8aca59703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_39 : CheckedBlock 0x1600c000010001000000000000000000000 0x2000000000000000000001083fff500000000000000000000000000 :=
  ⟨chk 9 8 14 0x27aacc12cc59ca4ae91612f694c424df66197c5d4fe8b9b9755ccaed7e762eac58c81575d529495ecf4bab165e54d4f065cee0e25ec30c3bbced4b5594ce4167779e8c113d12675aec1df626ead0cbb0966fd4e44dd31a98b0897b2a645aa3e9f69949374d4a795d52ce45a66e615392ff5daf8c12ee8b195b48aeac45a54a657da3e9e2d28fa3cc63a5742525fa0cad2523ab2eeeb329e53d664e55d36cc49c97a18532c18cccc2d6de2cb3313147a7e92574aea942cd4e26659a9ca7810cbb4d1c5a4b4d969f2913153cdf390ea29cfe2cd6a7e8599693f6ba75a7d26be272c10b4d9667312669c88b166d208b98a3d574f12e4e662305691836599d266e1967514abd0b5ce52f29055cbd66388b3568b565d6c599495ac1eab2726a2f6b6186cb5292f32d6616952d3c9ca6251d97330c79c96960b0e6e4e44e532b32cac127226eaba7cc6331b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_40 : CheckedBlock 0x40001200c000010001000000000000000000000 0x2000000000000000000005083fff500000000000000000000000000 :=
  ⟨chk 8 8 13 0xab59a868307155d6c2ad6615155ded9608559a0d174f0934b8cb59a9c9796f4ee3629f3b20f399489ed4458e0c41cdeb1d5d56c31261fb53a78b109e9b6b64f5075161cdc9995358458c6ca1cc6ba304554c58d8bf63dde73191336393329e7d5591b065af66661ded8201dd4e669318259986c72a62a2c332e7b1bbb8a9987372d6182bd998bd1fac35768623ac39bc6ed253c46c69a194f5d98c3ca186dae9615a42c59663849ddea70f1262528f65897aaeb64a6d2fd2aaadce54a12f55b0c7325254d29b4ce4294575068fb09675853994cce0efb2662bb19bb9194dd8298863d76de1b4c10da4c6ba8f2673d08f52841cdd82524a8cdede15d47af45293360c76fe251564c55a60b353e16683b1c63d74608c79cc64a8bed37978fb295334dc526671914960847d26ee98cbe1ed3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_41 : CheckedBlock 0x1200c000010001000000000000000000000 0x2000000000000000400005083fff500000000000000000000000000 :=
  ⟨chk 9 9 13 0xaaa0e4e6b67111622c32e8e8f3182668e8f498fb2fd5b21ddc49869a3d9653d1d11ecbb489ec76b64f49eb36464f455b360f6126e4cd377da5246ca892399923b0cde7a591561d542478bd30d260a5454de931267525e30c6d42aad2a023e3367a8ccc6089398cec498a459d854e41c17a9360cdc4995f2ae6e6f06b4795659ad4ae96648a9c5750a13337a560e122a725235830cdc98a9cc68f69beea6c7266266ada88c6ab5153f4e62bc264bf232e30f25e91a1ec309999891b095e360fa53ea37d2ca1fb5d3a93c4c8936584cec2cb4b84b9f497a9f5b22ccf0f03aa648b4288b0ea913eafd5616b1546ca38937d9159493756d23b09cc2861f582636589b98c4ba2ac5698c14a41643d36894c5427cd775389332a347a9becb0a9d268f0e211e71629273ed33b489707d47becb25748b20efbb0aad7a4bc69a349b9c4182939dac35d1378a96611ed32cebab50b3568b30c149af4546322ce1e6dae82f5830f9eccc428369cd2a0c68d17a234de6b08d47a9da6fb1264bc499570f4a88546b0d8f49 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_42 : CheckedBlock 0x10200c000010001000000000000000000000 0x2000000000000000000011083fff500000000000000000000000000 :=
  ⟨chk 9 10 13 0x17f122b32ba4d4cdb0c8cb09398690f2b30d21e86a5677aecc491894c0e2a2052325315a492320657663159b88522a9308f918b2a6e4d98a64498a7a2e2abd9c88126f23053caea226f2bb8c546995d34e6e16a23d8e532342c29336bed4f3197ab44a62a2952226e2162a9f5a8b2cc419b23299232630d41ccc4c84790d98a0d4a574aeaf6475355855cb4588ea8d2464b429c36629909f9188b293298aab586434468914c894c555b4911a31a9d671b11b4b84552681334a9a6e214a79cc749cc348a849b1d1d9c93727eae630c39b9d6be2ba4e53757702093a9cdd4b6511e2ba83669840fe36d96ba754c836ce445553a4bec0c7359c458496819ca9c1f68f358fb49b4d7ac1061a0c9e4cc41c0cde26a912065ad44da0fb869bc3ed22ab25626b1b096a45334731a3eae2c4949625910a1fc4cabea615e20a44b14693314796c6c2b6c258c3456a3a2675f4be5b2930ddd6621ac32a75d15d4ccac8d854d33574de3b3921e436be57d8612f03161afd4cdf3323a0db0d23d4a10f49a9c29ea28f5ee14164ea2663a23d1d0db0d5283aa5d5a10f5451e6321a11f33a9a4d7b77609532870f2369c939a3c34488556368d539513f896a641be3654e6ea757c0c39a52267539c887d742aebab521a8d97cae622ad2926e94af42365210aab4a56b2b02b51a6fb2853a34a79d44baf6362be53030ea6093998c362acb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_43 : CheckedBlock 0x1000204c000010001000000000000000000000 0x2000000000000000000111083fff500000000000000000000000000 :=
  ⟨chk 8 8 12 0x10d12655d963ec7dcd50db4a946188fab89a9949a9875752826b337da4d7b0714fa595714f4ba487d96395d262a4f48ad24a48719c89ad264efb8393325d4b1860d69f2f5f707b0a0406f3eec271658a7d2c57e665866acb13306b9990e5a0ea4cd567d5c43eaa60ea4db8a66974959895d262a1cca490c266cbab89996b810bfd9e6777a4cb44e6a617b754f6924f4296c30d37854ec3330cbc0a066afb83a444196630d430fa53acc7d893a7861bed07079a88acde56a1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_44 : CheckedBlock 0x1000200c000010001000000000000000000000 0x20000000000000000001110c3fff500000000000000000000000000 :=
  ⟨chk 9 8 15 0x1494752d0fb2f9319dc3455c30a75a49859acce5b61186126bd17b351570dbf91d26657e770d4ace49a88d13325efb9dc342a6ab5892d2a6fb498b51399e93986bef22950833e87dc34bd25b6138d260e8f25643422c3aaae932d5990d9893913d489035ada45a99b23157618a1b0cda40c55846e066b4948cb6360a7c36624d4d366da4a7a1a07d9ab36c24a83eec33b38ce49a8b887dc087555d25232d83a644ce6224d535381dcda40cc6ea50c9ba865a4dd492927706198f559ba84a4a0e3ec27ede43492c3638978b32866fa592c40b0d6b318a853beca1c0c20461038c1f1b91aaa5b491154a898a552b83e1c2cd6a27c97d2cd3059cbc9f309366634c7da5f159b88dcc54e352364cd6612b49bee0f53a8840ec240d4e81126818bd4087da07518a849893bfd460e71116455262076118e81c566ea19cab4a7986106af0d68fb48811868315f69598ab132af8387111a61ac62a3eca70afb0e86b3093939354e69f070afba846dd56315061a3562236622f52db0a7211586bec5ed3ce217b074c5336929e2cd8653d0737d5cfe5849ace4454c6455622bcb159a9c5e90d0a554e1b079c8aac362afb10d37852c36761667d0df6b96a65222631d1318e9c41854a54e3b610d33ee0e1bd2ead037c0caa837d4ebf0db0823d4b539d953474839c6a3391034345790dafda54a4be0e5243ed8497ac42b6c35159cb66625d0312b52a3c95cbc4ad1e1226f838ab2064cc9e6f4b9c49e90d3791b11e7f9887196a643b8573f89737ab56acb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_45 : CheckedBlock 0x10000200c000030001000000000000000000000 0x2000000000000000010111083fff500000000000000000000000000 :=
  ⟨chk 8 8 11 0xad47497aac10a8d3188798d32215571b1959d8ab069c3e7761a896925ea70abb1bee4e58c3f89e93e1e11b0fb4b0c3893b879375a4b1a770f53d76373512f5a83aa6443e725acb6de41d1da9cac18b37272fb096a66ceab16a18a914ad336f478fb0917daac318a59e86f3ecbe4b4ea99578b9bee5e18c97ad4b0a9d650d30a5a9cce731dafc34246364dc469331b5391b0da22aad4bcdcfe11a4dcc6a70ea4347596a655f03 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_46 : CheckedBlock 0x10000200c000010001000000000000000000000 0x2000000000000000010111083fff520000000000000000000000000 :=
  ⟨chk 9 8 13 0x18f2b1039bc54ae8c72ce562ba7db1e2ac10a75258e8690d31c63d0c1bda621ea749a3e7611e87b1423e669b9353225654e7a6d3340a142c758e86d7c595f611ec711f518e821ac37db1e2b3b08f33423e3a3351d37a6e4db290d9ea65833921a43f0204f40c9c93ad4526570fae9652570f9c93708aa4d1e4556b0d1a60eb5d8ab1d5a4dcb2c347dc3c24e7a61b1d832f1220858aa7d6a0fe3354e6309a1066b3190f53a65662ccb113d36b044698225ea756896c0caa88563d741826daea0c2b65b49b89d48e845c0d4907f29ab51a14ec19ecec8690fae841d76d22975d4349e045d2c5ac3706c5328831e41069faecd54e9961891096d4cdec706daecd41233322ab586a3c4358a1b43156b0d3293519b6526b3d25a7548a65571b0ab8d84f922c586848aac3995349bec23783a8b0e6a2ba6695da9c9c61c6c2a2fb19a91558c38ddfc9a95f4d6962d636304277397dd662a1d493b04668cd9e87f3aa66ff0d418c3186830feb30c33189322b0daf849b0e762b1a6598a7c342866f49b1d863b1517d97118e4756285264de3ed331517d95320d6ab147aac5455a30cfb609152a72bb888dd2d692a2c3063b48adaebee6b910995f8c38d89317eab63860d74a7b0c9922a6d1333d86dfd2a095d765a0e3150718aad63b6f151568a892b3fbeca8ad63b5316f9592b8ab1c4cd8e265662fc96c55871b25a5a9353a8c1588ad8ac369307 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_47 : CheckedBlock 0x200c000010001000000000000000000000 0x2000000000000000110111083fff500000000000000000000000000 :=
  ⟨chk 9 9 14 0x41ca127a21466de49a265230c753de49ea842b56683d472a4505e6369948859a0e6350a3418e361872d6388da9d7a12f63a9c63bee564ad3729e53c5251b2d31c6e071513d31d6611ab39696125ab31567dc1e4e4ac56e56c78abf46399a4ad1b0c381b1d5a2c25296159c9c2b70f378b35095331cabbeee32b7ed944f63646ea614ea11f63ed8f159591b81a1b5929255846eef3b19663e0eacb16c20ad8d9849186d30d56c5b895b2b72b41ea2116bd1324b6762ae48cb58b613061a1234321a5095314359dc6cb2b2a61572d5986183841d1ea1b4c9dfb3526e2167a48d3721e23c7e97e0e32d233f4a7c3d2e1073ecd50d52b144290723c83af47dd241f5970d12899a646591e7d29287836a6566ad308fd21e23cfd838bd1fa7d2922a9dd2f8562a049e91e569357e87dd4c23d8b3583a86c22a75b276585f73510755a074f20e5ecf423d9623c7d0b38798e795691b2371529707388ad3ec2b57b6b1f61563ebee0e8f17a4288f3ecf45755a7940d26a25244a9f631e1e0c2c318f0f3c8934354b61085a4933a9d44b2886cf42158ea118f0fb0899b1ea26311e308933f859d261e9908f3188f13e61698869c4a12644798e31c7187942a749af486915a78c718f0f1f715a494f1f631d2a46c618a734df6c73cd26a21f7650cad2449d2d8e16fa4d2d1f51b0ced831d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_48 : CheckedBlock 0x1000c000210001000000000000000000000 0x2000000000000000000002083fff400000000000000000000000000 :=
  ⟨chk 9 9 15 0x14b2f0bd52d4c17d862f4994f90f13e61d6ce62f4a50bd2fd4d1f3727e5245e9c65f2915d131a9c265ecb043c358623c4294630c7612f35b0d06a52cd160ee4a5199fa3c9f8a99be1a4fd1f2f658c59bc23cb341ea70f0519a63e28c4b9bc9ac3e3b5f10fa98c78394925d672f04cc7c6faf90f14683c7c22e3e69a98cb2a29e94987d6c438df07979d44c89bd4c9947897c1c57ea654c52c757acb37a4c47a0e4be921f46d07d65a948f92f87c1e6a41c1c5173986b15573303e96a8f0ea2661e27cb55ed2557231154c53e29ca394814f3d99b04518a3498ca47c14e9351c9eab5d0873454659d319982354ea3aace61a0a34188353a7c28da253a4d8e0bec31a217d469f147291392f89756c340dead4bcbe1854a8f45847c7445a9c5e89fa5ea386d741be1a43d1f3365822eba8acbc54d96458a54ca4c97aa623e9723ec3293399aa1ac555cec23b0f638a508da4cfc9fa9d1e23c11e629b67ea79785ea3c9f93f8690f2533f47cec4cd8230423cbe4888f99b2c7629c5f14e28cbf0d11e23d823b9f8a545cbd2651c2b498a3ea631e8f290c79d8a9b1e731d18e31c56d44ae8b0d768f199f8a32768f5288311f7f2a71960ccc47a761269da3ea202fa3d6aa798830a3d3952820ef68f435832f4f813e99a9cbd1d27e4beae0da8723a71879cc9f91a39ca4978c110eb511a4a50ea39fc3428d0e1069fca4a74f853a348787b1d86fb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_49 : CheckedBlock 0x1002c000110001000000000000000000000 0x2000000000000000000002083fff600000000000000000000000000 :=
  ⟨chk 7 7 11 0x27e8a8b108d58ca447c8c47cbd468711a03b329172f57a4c8388d063ce51b0721aa5b6851d6c8d90d9992341ebe7ed1cb294a4365399094a360e0e33952db4ca29463a14fd8aa7c9790d0a586ca4fd388c718f3b429290da43d0b3d26b0d3f5322fd0718e7e9154a86518e7eded1a46d0d6297c4695d86a9448ef63f91b8784699449979b546c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_50 : CheckedBlock 0x1002c000018001000000000000000000000 0x2000000000000000000002083fff700000000000000000000000000 :=
  ⟨chk 7 8 10 0x4fc17d1a11aa530a8c8a91b2376327e60cccc6085b0c1c9fa668f9d9070da41ca747ad4589079da16a6474244e26307152ac43c9066b51a7c4a907a9852a1451a563a20d3e57cbf3a820c439dc1d62ab13ba188706b4550ead949158e8a7106439473fe3c51e2a558ff4f8d93f25220c54d073f35a7e0e08d8ecec06d429bd2aab11aa72625245ae771d8aa1e1ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_51 : CheckedBlock 0x1402c000010001000000000000000000000 0x2000000000000000000002083fff708000000000000000000000000 :=
  ⟨chk 8 8 12 0x61d4c23d3f3313f191264f8759489329329bb8aabf49ca36772f2722bf5d4e65e146619394ccbc619394cd4e3619b694e4949c466a44db312524bc97a4462830cbd3faa91d13e8dcd531b49b6722af311631915627227ebf3b11698aaccb2f0755583aaaccb1bae8c54640e2ab196cb351220c3add86373d0cb99861d944ed1f619fca5faa5054ebe23e8f338e85e83c88357e4ea73314f3f9784ed066514ead14999af53e3f4978fd8da729961b042a7351699ab0e726363a2f4cd13f5d27a08f3baad9a1d53daeccc54ce64d5465b57399ce65f07 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_52 : CheckedBlock 0x1002c000010001000000000000000000000 0x2000000000000000000006083fff708000000000000000000000000 :=
  ⟨chk 9 10 14 0x27ccb2464f63a464918544db61576662bb3352cf51e20e7edb55194a4c3163a0d7379190f19694cce0eab09f9b89360933918cb0289b6ea2a27908736dd4b21fb2913e94c54e293478cd2464dd238ec5427e663a91d49c1d5749028d3eafcf44f93d518c0ce686739189eaf41063f7e8fd22d3251a7c9e9657eb0c51856a7b5f2a62fd1c2f6ea28cbf2f4989928ead266066ad3692c5e88b56a1d3e21c438a1cbcca771fa3f6eaa71fa28e8d5fc55867394821ad43085f18d4ea30a4c8e2a253152a60e72f3baf59648c4398c1f9c54e930a31269dccd43978aed253d9185ea4c9ea0c2c632a7a989313da3a0ca8a9c5f6a251d617ed265222c9327a56c8e6e9f47cfc5445ed6b49d4e5e9b8569cc5a6a6c313e27d7b339491d23b1b1374a51b0908f49b341562acb8c6e7aa1ae9654dcb8ca6126d988bd2c45ed4c4beb64c61eab15627aab118cb5e85ea7c9eaaccb1b23256e3a475198da53390ca2ad1b3a95b4dc5c455d86b71b9e84fd84b4c6d3794bf54a28c4cd3e2f55149cbc4f8b6ccd275326629f3328828f0751041d3ef733b08546fb334f848d4410f8f39c3ca79512fe4f96381b083370309052e44eb5db6ccea6276a3058d46c2c321e43ce7538eaac54e66186ada885b4e2ad9cca60f35 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_53 : CheckedBlock 0x1000c000030001000000000000000000000 0x20000000000000000000020a3fff600000000000000000000000000 :=
  ⟨chk 8 10 16 0xa7d4c8f2ba43d3213d2fcfc9acdc9bc3e132f13594814b1db3c36be54c2c4e7292ba23a51afc34fe4dd1e4fc4fe923ac3483860c661a6f21e8f97ccc4551a2664ce0f295e90f08643d46a74cd1e2731d27e57e4ea702c67ea35383aa9eab5d03b2625d6a66fb3cce1b3b1062731d4c858c356a41c83d4c27a5e56e3a06baf9271d30b2f4a41acde8cd4d4a83cd414aafa98aed4e321233125caf0975784babece7714a2955f53afc34a8a3247452a932f87ace664bc97ccc43e76a798c09e6b97acc23d6a29e9123e33538daac4fc8690d5acbe7653c458b35acbe3627e7f0df2f9b82ccc115194cfccb33020d330d14e8d97c6e3225e9dcd459a76ab097dbc4dcc6295173b9ac6e1ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_54 : CheckedBlock 0x1000c000012001000000000000000000000 0x20000000000000000000020a3fff620000000000000000000000000 :=
  ⟨chk 9 8 16 0x13f0b6a65475309f2654a5b53f2da4fdfb199496d28c59c661a8b036966958788512f4ac3c9e15c8ea142561f35099b3c34ca41c9758841cd70f23e51a330d62aac21c9955c8ca893527aa33f65210794ce53786846a9c498a7979bc4690a1c6f647d2fb1a0c47d828acdc83860cf6660858a8ad0e51846c54a3568952354f0f6389acdc4a6729bc351604193ce2a50a387c1c9cc3428c42946bdc3d2ac71464bac4838858e91d9ca1ac555cec2657e17c46afc2357f1525ea717e4bcbe878ec2feae8b3984d55855a1c27d0a831fb1910a2cd0f0f156538a72ac9491a838c8ab28c255668787d4c41860d465e306324e4c1151a7c566e1668711aa787d258e106c12ba25c62d6caea0e3e3f56f2a32fa493c56d3b8f95bb1845a94c1c1994528bf18aabad8fd0ab8ed4692276a898a58a14c141d5c608c141897acd2ea72fa588c106da6a94a693d36a0ea337162574c59cc64468715582632f54f468703ea1d8229d2e5350ede535770b3bbcf44c52a536a2b13150a0fe8514e970a62c4760fab11eb045466ea59dc3e6a1fb35182b12c2588c1c19949c92f0c13ecf5faa718218b694d4ca4d54f3725e5353e4bc3f506a5307061833729a16260c7f0683328132c13097caeac47eb154f198687d4bc629c49a9670f1378a939454bd93f2308b8acde9a1fc62a7c1fa692fa2e768511a22a8798d0a11aa712a538a793f3731d3446ca4963151529516a3098cf61e234fd5389b9253d434fd62a65a31b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_55 : CheckedBlock 0x1000c000010001000000000000000000000 0x20000000000000000000020a3fff622000000000000000000000000 :=
  ⟨chk 8 9 15 0x4396a2d4a6c251e08eded6b0f26423d3e03c90d3e8f5aaf692ab18229c53a1f5d2f8a747853c7c7ecde1a6390f087ae6472fa2cc797a462948ca64aeccc4c69a48a5e2d4535fb379dc344dd4ac72769189dc354a1ad232baa5ab842a0c20ca4cde76fd8ab453e2c3491228ca5c0a7aecc6324f53387d4caea3287c8d662548c90631a9443d6638843acd0a7d07ecbe1e3f498c647ecf61a13e9754cb32b69ed745261f339aa641b51e43c87a140867147af69247c8fbf61a20c528d28563ad42cd3291841a9459a2c245667d166135aea970628c38966fd3287148a66a60b3a9a2cd21468b11657566990834c98e1fa834551622c7ea6566571662cc9e3e9a65e7509121cfa25d6ab107136852ccd1614b339a8fd1fa9912eb526ea7a631986b15571b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_56 : CheckedBlock 0x40010c000010001000000000000000000000 0x2000000000000000000012083fff400000000000000000000000000 :=
  ⟨chk 8 8 15 0x5095328d2d08f5ead60eab14e1235ae932f5983f54b32887043bda3c7eb157b5313229eb58a9235ed25571b15660897b04b594b97bf6362be2ae95a684aa1ea6c112a29450cbca37e89512a8760c6d8e156fd0a8b058e264fd55d6c4dd3241d57230ab7e95725aab83cee6ac314d296529a88f11e415e93511f5397857eba5f0411c57a5286f4bea68f0a7d4d7b299d89329f350bda4c6c2f4478a306bb0d4cda9e8586be10b51979aeb6a52ce6b335592d0afc1e762a32f55cd586cb15f618afb0c21d874b99896ca461b1e0e12f2965851d3c2156a096a0e76b551a7c2d45aced3e59c8c4c8969c7124b42fc8ef64b6a2c38dc0c10ec7063a1d862468f08fa5586c7a6d2cd617a8f05857ac147ccc1673599aad9648c2d6474b32ca99538f91f91aae0ed3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_57 : CheckedBlock 0x50000c000010001000000000000000000000 0x2000000000000000000012183fff400000000000000000000000000 :=
  ⟨chk 8 8 14 0x12303ea658648e566b0c761beca88a8c0e574d0a8d4d0d99a9a087d5d4a43d8b312c52d1f751559573ec2cebe55e7f0361b2c27f53116a727ecb998d330cad10e458b19989914e69a1cab10ea6cfe575d86858d84b0c8ca5957315440a99b48149d457a2655d86b05f72f0b0cd42cd562cd8753998c7196629821562ad8acb98cce1a43459a8c98aa24cd1618e61545834b27e1473f86b2e0621a9920614799c349792fa8d4c9b310c5aba0625e47a9c5866b57a9c8df73912f958fbb085e824df6bdaa8fb2932b30d9582fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_58 : CheckedBlock 0x1040000c000010001000000000000000000000 0x2000000000000000000112183fff400000000000000000000000000 :=
  ⟨chk 8 7 12 0x8dc0c569fab32364e5f707065c0e5ab108d8d3b69c43f526cb1467da36c783859849bec2f5f68183bf6921873314759e661f66d5280ff8d52bee0e52c7dc1d033986852ccb86da41975f61acc4eebe28e9f32df64ee5a071afcec9dcb56b0781d840e3550a397c6c5a8a7a4ce2cb95861c6e922929fb0c18630eaaada4c6c34c4fd26ab2b1499d8a12b44392f4a93b569c656fb8386998e9f4cc8d82b53f471262935f51cee0efb12a1aeae2a62fedf1b2362935f9dc1d464fd960c78facc46e931517e0d75723ea338c1d5ac381d4483851cac9f94795c1e2a4cd070a4cee0f15af92b0cb13e56711879593b27ec327ab41f7536199703051cee9e2ea9faab3b46d864ad612565a9c4a9a56ad7dc1ea331 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_59 : CheckedBlock 0x10040020c000010001000000000000000000000 0x2000000000000000010112183fff400000000000000000000000000 :=
  ⟨chk 7 8 10 0x1f7532a6a304ad6eaec112b86c1cb7a9f1b1824e54621afb8396f8de0c969392369c936ca4b42fc5ada52da9b0c83855d7ec38dc8d8a9912b639232472d62830c9263cb6f61812cf95a9b0c618c3186ad14eb163cb6a34d2d29f8fb0d6c7ab853d8f515183eea2ad1630d0fb5189309757a78fb5fb1d8231cb3d260e17ec30bf61c1c5181bd4e5361d3e373b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_60 : CheckedBlock 0x10040000c000010001000000000000000000000 0x2000000000000000010112383fff400000000000000000000000000 :=
  ⟨chk 9 11 15 0xcb4dc958afbee6e3ee725745395b0ab35a8d3f61cec53cae5ec70b530e5e0a395cbd5629ec39dc6c14f3b7d8c342861ced5a28cc38d8ad94b3b1471b978cb15655e471b11b9d93b8a8adceda6c7a493b4de7e00db95a7a3d79b0cec1338da5cbca5c6c0518c569d3d1f619d810a4d55a76c30fb559a6375101fcdb1b2375161b066b0f27eab8991326d9e861ced5f5895a11eab15362c6c30e3619630d2a6d9eb06d20fb9dd5c618fb52ac4295624ecbdabf0f157529571558a995595f61b2c5a93252d8610f9daac43e76c3bdc6ca68fbaf861d7d32079bdab4af8d3254dac125624cafa6582186c121eafa6487a4d4a4db295711e8708361a9428d0e11e3d38ad4518c3608c17dd7d620999fb0c30ef71b15ad325669a5c0e29926a958b2fae8a315399849cccdecb0951bd96d321e19767998b0ccd3f69cf469a3634c9f5384c995860a7cee66d34b84c99421eab4c9c54ac59cc3456855b2c65ab50210f40b2d8a292ab276a9b2c54d5662c6e9e48c546a71b16648d622aefe9511b10ea35691b8a92358d24a78772566f978b387b2d6a43c4569228c87aad0d65cec43ca4d3e762d551a98abd4c8790acb62c6d86214255822362538d444ad568dc5454d1555b2c4ad0e10daf95fbfa0d3e7f0b0cec979a753a88a32a35395869ce53d86a4c868cbb090d21b613891b2c3835252b2a628e572f09595c550a4348a84ab1ea33b60ac5f707 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_61 : CheckedBlock 0x40000c000010001000000000000000000000 0x2000000000000000110112183fff400000000000000000000000000 :=
  ⟨chk 9 9 14 0x83a7f3d23e9e883af4ca6123656df62071b4bb14818c340e464d54a30d0310e21d864795348c51ced3232c4388786bec51a1ac32fc1ca4a0e156558682ac360697196838559157a86a958a214838fba48479f61a250cb498839a68f1facb3e90306d4cacd5a6121e3f46197e0e43cfd4b83f50e91a5c6199632d352f9fa25e1f07c2b15023ec8391b1f63ecc30763d4c1571f878558857db160f3515a0a331c6d8b0350d845ad2d6381ad874b9f88a8c79fcec1c54a1c4b399b4cfb063cfe764eda67dab459b2c5393d978951949994ac5559871b87830ebe22b5f9d9497d830d499dc555ac709db0d2d63c6e062cc6998aab18e32cab09535b1d4601f6f35f9db1ccb818c7167a9c3e36c30a9c3ec259f1a5848f368ab15627d4628d873b6395f0a313ec363cee06fb83d448d90d9e9374547d8fb8781f58e8a9867749285a62a68fa076510ab59f650cf70226a26a872b45b69246e6a6d30856b1d1f81d942667db1ebe46cfb10a7dc3e9243ca3c9c4a84ab0da64ccc36587d7dd7e1b3db0907069b0e062930322a2f549819ae76c726640c5388fcce06930a19f88dd3d1f81b0d8f4b14e29da632d2634d33978c74f40fa616388f4927e9e863ced1ba48a44aa376161c3c30d8e15a53c83d844ad2586c79dbeea2c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_62 : CheckedBlock 0xc000012001000000000000000000000 0x2000000000000000000412083fff400000000000000000000000000 :=
  ⟨chk 8 9 13 0x4049c92f1d66b0913f5390f29c1f532676090f47e5f4b0c18c80da7553ab612fb1575189faa84fb044fa72a3819039d93927260868ce51a28c1d4ff574543aa2a8156c25f73708d7d88abec9d8a1205157dce55a1a36d2040d1b6a8c5b546bf9cbee0f29097c050f4c86b1011b49e75109368a143e5ea30b3d56029c869c065a10f4cc053921f09a983ece451a932d94c1e6aab26a13283bd898cd4b50d141ded8a4ecfe1fc9893128cb50da68dc53250e525f26a15b2936a86fe4b44b602d114735978629cc50da250e7b39107296ba0eda2524a759cc468c061e26b2d2033d2530720225da3672fe31501ae99420cb315641a7e622ce325ecab0e62c556b313539a7e5b5707fa4846d26ae1fd5a284d151c557f1b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_63 : CheckedBlock 0xc000010001000000000000000000000 0x2000000000000000000412083fff402000000000000000000000000 :=
  ⟨chk 9 9 14 0x2368f182047cbd82a735b4c5889fca44a5a64b958594ff3915a4bd03090b13fca44c51a5895a8f7d90f21f5340e36a30a38782fa64d61095685192a578fcae5219b01157a1853cc66b0f8dacc97826522b310f608d397a9c97a3ea694883ca42b652d39d8a721e12d84c3d1ed30d128f0997a0737212212a39c88d27258c260f29958236bf392724e67e97c242c4ff2915a4e443c266e2c6528f0425473f4782f6675309fa668fa9c265ea725e4e65215b0781897ccc57e724ae5f0925e4bcd707a9abdf6932666088130499c1cd627733042c567a1e4730c535a44a6c565ad112d8db260b58dd345a91556a06770351856a6f1516a4e52f8488490997cdc2d53156ca4972b698a123241e6a41cfb5d11b8acf403694e6ead4081ad5a81578a19426d0bd50b0457ea6142ad94c1ce6932368c91a424b1c982b673092331b15a3288d2b4760d68d2fca6ce15b2913994c1e76a37da7c848fb143093691f2130f9588089b0f10112a6d27898c259a40496dac5b496dae935314ab313396a7b8b87cd41b447b361287866c266f2b0a5879f62635343e1245484875212a19b9b656a397835c048790f4c89f3ecc55ed244be620ea55d075d335f7358d8489625ac3c3aa64a6a52bd09f4b6025ac20cceb318a66a7d327d8a30914cb346681adac66c269ab19490f1f696ac41067194949335327da7e373527258cac132754aeba1329ca567a4cc2feba2b9d458ad49a89aa3d62fb668fb284245334cb345e88f66ad6522f49aa3c08f36c3c8a992ba988cd94ad60218a42a850f1313ad3413f01aa9f44a6621c562cd27219b35b69352528f4acacbd84d4e0eab (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_64 : CheckedBlock 0x200c000102001000000000000000000000 0x2000000000000000000000083fff410000000000000000000000000 :=
  ⟨chk 9 9 14 0x10721a3e91b5351b1108308394dfd839982750645cccca2af390c794cb5f631c31c8352ca424d4b11699fa7114b87841c3c63d46369190f11b2089d10e29c970facbf56613ec70bf8d93932bf60e22b4d0755f8aad350fc1a2b31069b1eb24cc5665a536472598c1d4a48c2369b2d4541fd7e5749dcb446cd61f3122a3ed1b31e5a2fcc798c1d6213e9ad3422a879e8d3a69cc2261e3f48acdcb5c8e9a4dc2c4a5aec3e771b11522a4566f2f6995d7d835a9c3891537a1e1ec72667d9378dc362285022e6eb0a764a0da9aafe36436225349d29b31444f21b486a749a83ba973214a9d69a1e17f0d21ac5106868bf27c87ace6a9db499410f8dcf6227925210f88cf43fca4e6167474ea36721670f43498845a3446acc14f319ec461f1b7e87310f8d8b34e83fdc6628d06d3148785f42a7672a507e82595ece314cabf8dd3448d3a05f4ea3446a9e3643c1954a17d3e14387a0ca759a76733514a266bf8d869846aff1b3355e0f2996a6427e4609f4eb4e6a08392da432cc54a21c87a1a9b22a8521a46e7a99086a9b65b4a9622c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_65 : CheckedBlock 0x200c000006001000000000000000000000 0x2000000000000000000000083fff510000000000000000000000000 :=
  ⟨chk 7 7 11 0x14d9191335052a744c61f379a8b58689accd0f13553646b125a2d61b318da645a915b09354554213e4cb4c265a6a798ab45a824d754a274a725f0d40e624c4b51312f52d9ac3d62cb0aaa5e724650f1153e91540afe3643c9708136bf55647436c6e6a17f37262106bf4ccccfd05fc6ed253e333986c4487a060bd4fc4481cccaec3ce6464bd4e843d961426d88cd55709 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_66 : CheckedBlock 0x200c000003001000000000000000000000 0x2000000000000000000000083fff514000000000000000000000000 :=
  ⟨chk 9 9 15 0x11923a8ca5c444798789d216331b1260fe8107f46c9aa74652e2228793f3904ba061f1b3caf49c84ccc4a104ccc697692624c6d31d878bfc8cb32d331139878a5998d35a57b19b08d30932faec3f869cbeae14311a897b223510fa988bd8cda443836d46f6818798c56542464fe9f9b813b315881d492635293c5984467a6327a50d3b98bf49e5d99427d3b19020d4a9d878a59116587e98e770f328bd8ca5c18cda20e1e3f427769c1c3cea18c4b95143c3c3f50e9f5ea8637350cb9b80f3374faf542273571694264a27eaf3769c0c8d831a1c4fa4d095e957889118c8bd11b378b138a9c21cea10e632334b5ea861e4744754e7f092cee2251d3b8e9115ea7c2d71d4654e2225ec9452e76ada731d3cd25f606387a849517a255358781454a9537a4c4e4b5c3e3a2b41450b0f88a9c43889318879b87dcdc929110819cc766e53b587321c494969b94eae24ca494f7314a8ad6e5e9f69b1c888133399bda63a083b4c741f54a4ce232f698a6a734f27252d1c4b93f3713e1fd7a10a222d35e98d0f3308894b2f69b1e330d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_67 : CheckedBlock 0x200c000002001000000000000000000000 0x2000000000000000000000083fff515000000000000000000000000 :=
  ⟨chk 9 9 14 0x991f6cb07f4e89d5291b17e9d17f39409692bb2358881236206732318e3b90d4a45f95ebe43c5fd3cc717e772a28da48c718f2550c555a126a52baa88979dd2e25c3bd454a81102ae8938aac597190e2a893d9c88d11a31e1ead8a87729487ce66a16a8d169839c61a32c919199ac6c4555ac7ae8b1053d26ce0ca9b4591b1235fd24ee9920ead20e175469662a0a7408fe650ee8d9a9195461acb1692324634d13391374367241d6217f3994a6450aa2247290a13690f1a6c7aea267213e4087918e8da6d262aad0abae8779c8fb43e2a838930ee58a3487aae6a41e1acbbf9232533913d52523ae90d2af299ca64a8863c1c87c8e7217e4683cc74fb498aab48a92f7d915878973ee1acb309290c72defb4e49da9f29a4c55fb1124a446920b19299497a9c94a224a45fa076140c8d3228499d1c8c81e4ff03918459fe2a8109f9182fd032581ca44469a4dc2066f03222a18ab1d5a207191199bc3c446b62ac979acbd9709 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_68 : CheckedBlock 0x1000c000102001000000000000000000000 0x2000000000000000000002083fff410000000000000000000000000 :=
  ⟨chk 9 8 13 0x4e6da8d09fccc4ed4654e66d345d344688d2666643c9fc8d7624246a1c4f87d90a65f6730bba68fb1f4246951fcee8d4853234ca111a235f6731a6236765b5f66551ca452a9a1134d129a69a4a13e8c518b550836294462a84997e88acf523115264fa7eafc52942574c11823f7064f2465554b6d9d93d13d292c1809e5330f2b852d74808839a84dd06bfa69f40ff471f735b6a349a901879317dbf4ca3147eacc99c3c23529a7bec46860db532a6cdc2356687894a0c60a7df7532520ff6d4866e305291fa60a65f74713328d7e9488d0a1ce6da106579ec3d332339c6c5189da0e365b44cc6d219b9394dc18a5f519554dcbc47e9a11646c1c9491aa39f821d47539bccda64fc9ca7e46921becbc316d24693913962c6cca9925e4bcee06d52cdece12fb6a964329032ce49cbf65e90cedf70d09faed1a13d4291b1b0fd14897a1c4294a9bbd821662fdb0cee1e08552a6da610a8714a9e9fb3b10a4350f9dc841b54b1b046b4c9f51ca5f6c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_69 : CheckedBlock 0x1000c000006001000000000000000000000 0x2000000000000000000002083fff510000000000000000000000000 :=
  ⟨chk 9 11 14 0x4bc8fccc41e673b20e41d7d97bec4ce7f1929a4744a21c43e0e52a2d7a13d7dd5c9d89ecbdf70f9fce432c13d1945c3c4fbee7efd1a627df60bd9fbed49288fd21e8b5093d3f491d9491a931d5ac8422d3222b4d3ec45a133319622e667dd4c5189f106574c8bd7dc8e7e3ec5ec266a4fc2f6435b10ebb01bd16bd4bb2ca98a1908cb5ae7f3312f6993f5dc8c546b615a999088921d7a142bd17b239fbece629465ce491a2b4917a3ecce65cfc97cd42b50e22c25d966d5e87d8fb26d7b492889fab542594cb22aad2a62165e65c756b2140cdc0df232ab2f3f4e2658979b42261e1dc891f52ecba4883c3c8381dda6a323c7c5a63f3923e15397943071538fda61e8cccc12f1d8789c96b2aa97a8cbeb613ea343c9ccbe0efb9a88f8b53ecf426eb51f7559788b5fc747d996bd26e7d969528b513243a8e47651557dbf642ab196142ad918bf116ab52887b2c204a2bf10f368fd4c90f102fd65a5e92534aacf48529a5559623f4dc89692adf642ce66a13ebd4bc2f4c2fb0fd2889958828b2cfd5e84c8bd97cdc9a865d54a709250af65efbada5c18cbf3091d3ec87d44a24f4448f487af6aaa521e5092f656aa27b3b1555eab48e96a993088ea649b8a11b6daabb2c8e431b0a39fa3a22c45a8e3e295212b629b39b5852ce63a0a5519976951e433308b8f89928d3e4c4a55f8a6aa2655ac6e6e1965acdc5aa72294226d3219bc742d69290a732f137be93d6449b9fb7d4b94a2949b14b3513e1fd51a3cded31b7d828ea24c55625d168705fd4c899893152832bf42f5329f4bc6c9a8565fb3f97bee330d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_70 : CheckedBlock 0x1000c000003001000000000000000000000 0x2000000000000000000002083fff514000000000000000000000000 :=
  ⟨chk 9 9 14 0x41d070f08fc8cd6d32129d93b2920f3499ea66424842fa4d7afb091ded3227c1fd3f2332e9a0fa992a33b9a83fa7c919a62b83fa6c1ae46614fcfc4d9519dcd57a1217da149993f7dac4177230adcbcc6fb9090c438fb32cc63ed3f4739828cc73b0c66993b9a891d96420a6d3029b4d3f239fa6c99890ced674fe1ecb17b4c83e98c1f5336590824ea72f1bc49897659370f5ebed0337089808870e69f91a1e29df625f1910ea9953c7c3c27eb629c4fbecf20c6309fc1fa6f10f4de3c9a810927dd6d2ebda482f53f690ad26650af5122f5631904cacd060bd31a0459ccd2e03fda6773707d58acc5e9fa97ca8990fab10ca369fc1f50ea105e98caa17a63a89497ea5ef70f9a8554932f0c6132b3ca9490ae7fbd8448f52e21c21edaa30bd2caada4a04f30f14a1b4fd10b3d081a49e53211287a5c449bcfd5ebec4395a08924a9d7aa190c6c20d0e658a521443ccc97bf4529333f57a978d921147552d647c8fa6ed227e878cccda65444e4ca7ecbc4ac844a939b49391fa58c6e322325a637312d33932a6411349979fabd7dc344387713c9ba02875e8a4b4c569028721e22443a7da6bd998a720c3389541dec4f8a109e419422913f41e3a5265f7b8786727c40a9c4189e14b0f3390f3114a205375e985a69b9d8bd11241c644384f112874d81a50f7b508b1255070f8d8a793151d3e26c53881518a61e43c98a7c2f8c6a383cec27835a7c3c8619b94f5344af5f6c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_71 : CheckedBlock 0x1000c000002001000000000000000000000 0x2000000000000000000002083fff515000000000000000000000000 :=
  ⟨chk 9 9 15 0xa599852c6e03190a78a9390a6ccd0246c8dd3cdb9180c3c2933f14f1b9490f8abec4392930821c6f4d88945b4e6611610fbfd4d561370f21f1f63a242ae4687c06ba2526391f99b4c55a532308955c3e721f7492c43ed2645a244fc7d93fb4b4e1a34c27df634eda89639864205a96d8cca5014da95fa711022041b4cb2969836a1c4dcfe5721e439c4655a8469fafb0aa4688d3288d8cc8c0ad98e5efb4091b07ecfeb2fb32a5d4e11a970972c9fc5704b3c90121e35c1d166505157536133809947f4ba057e2031b1e49a91b390ca838b13b921bd84086b83a1ca7a991c27e3625ca70ca9b1a646e1ebb9cdfcfa990817d89ba6c24c6138bed421029302852625a8985a60da0a19f9b50329918388fb045c84e2a4b4caa1c449b4c92a84db29838498e27711b53b1c46e1e41c83c7ca1c3da68b0961028dc3c4088187b4d161b4c75d8509b421e1f537ddfcb686a04ddf721aab4c0e73749a84da18ed318e79286ba614483ec84509b41174390d1c9d93ba4887d0c36c8e7e812462843ecc355908fb48e7f2903fa2d7f1b10e29d121a68910ea11f61ae7623c784db4caec78aab44bcde25e6f08945a7e7f5a93f156112a6d1e9297c6c2ad4b338c88909b31cec8ca5e4fe660ff7b1028b9dcdc1173b14e7ed352e4854b1b8789fa3439a2483912ab09fc348621f2f454e69310f3ea7e4fc8d93590adb2f3b82432f3bdb4f22049493fb09f4a727a5df6cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_72 : CheckedBlock 0xc000006001000000000000000000000 0x2000000000000000000012083fff410000000000000000000000000 :=
  ⟨chk 9 10 18 0x81099206ae7903d52a8c2648186891a8e2b2f161aa89dc3d4a14b378ab2c26e99a39372a6570e30d5292f4dc4bc0eb643e471b1622374f24617f538dcd4e2273530aba9afc0cebd5fc6c5ecbdaaea6156c7aa7357dcbeb643c55aa60e69740cbd9707096a5cea4ec528834ebecafcb5960f4cb9c89d10d3a8bd6592d045b4d7b3983d647d9070751dc6d2eb13888dcf48dc0c434878135074925c6d6213a79b0a5c2765a274f2a52c248ca53887912f7d897becee5f116529c6b62d597074c8a1112869bc839d491a649b91541da622a9b1363a93b553c96a81569843ed9628e409e4b54c83c9c4274f299528a9c6c979538dd24518abafe370391d94818a58790308b0dea59bc3eae2649da840f54aa332e72454569330f295239789bc3cbd805fd1cd6d3379da4615b5fc8e075725a25c10b8387a866a43e46a78d90383cc454e0e51cfb262a393b2769b52cb636fd1321032317a89569332670d161abbee5e43d3f55c4c69e25e7f033ed96197313edfb191964edfa243232771b12191a060e264fd48c9d899bcc1c90a47370cb3f50220ebf4ca74264167bc9e532bf9184ee46bf1334b81c6cbe46cfd2361a6409c446d6299a38ab2650703ca66cea394797c6e472119652c2665b4714b5fc8e3703132266464bd9648ca383cd52e28c8c96d90bf48d8fd2a6ab4e89d40c32b2c5187790aad2e711197e9330fe1567db09045fc0c276db2196a654b01 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_73 : CheckedBlock 0x10c000003001000000000000000000000 0x2000000000000000000012083fff414000000000000000000000000 :=
  ⟨chk 6 9 10 0x2be46c90cf712bd00debd4dd553a27490cbe364bc2373db893749af5432309d1e4d60e23ed5431d261c88741f12a15e932d30a33e89b95399d749ad84aed253a26b3325d6319 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_74 : CheckedBlock 0x10000c000003001000000000000000000000 0x2000000000000000000012183fff414000000000000000000000000 :=
  ⟨chk 6 8 10 0x5e86725ed343aae4bc63cd4fd2be5190f62e5f0d4d9570ee9765ccd230b5cfc65cce1a31d4227e9d31da70309d4ca624e64624643d265753b5315387c365efb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_75 : CheckedBlock 0xc000003001000000000000000000000 0x2000000000000000000112183fff414000000000000000000000000 :=
  ⟨chk 9 10 15 0x43c44af43ee8e27413b3b7dd1ec2274a513a2c29d87a5c21f0d41beebe07187a744e89487955a65123613b23f4b81b1da61033b2361033b63c0df610f918fb81c6c43d7ac7b49e44387d10f376389d5d81e4df2331d0f8da8421e83ac81d507595287db1c3aa947d957055e779541cd61e9d5888118e8308321d629d036a7a9d4189b18e1f69b40934c6a507dac58e2a2d340843ac427f0f41aba754e84d90f419354a3daa8878fb2bf3756a0443e462a6fb81c6c8dabe29451ac67625456a05a609a810819d95ca58b2a06773f87b1cf22463f4df712b227625c39c1c3e6a43e463b10f8d84997c87d653abb11b236a737851d8e9f81bed433109ba753617a794be3655c4fd7663da420ebb4ec8c18e7a526aa55d532774f2762ab539aa4795b4c6c28e76555678d93ba7a5c15aa331e760ff672d2c7081cad44214ad40dee3679878207579d8aba7491a0ebf3d5644bdfa42897bf52b4913a4ed6241cc746cea4ed2e4e4afc8c3aabf372073b378951fc4dc9d498a49d52b952469718e48e364ed3d137a9a4c27ebf234e94a8328da49ba464deb225e812365b65ebd23617a770ee419b44ed5d5197946935524625ebd25f238d8428bdc7d2426ab5023071b04ac0d4b3b639e5f629e8aad2791153ca8c7d93b9b841aec9dcfd3a57cb4d3d2381d5c258a4a050d7d8a3292fbaa89d9f70f3ccbc54d3a8190d2a3537dc1da609ee54a22af531ca74274722893b13a932af23c4937acbec43e6a1fa4c6b2fb153acc3cde2ec87cee471b049a6f235d92310ea7c3e363ec21d3a8dc3eca7eaf54321 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_76 : CheckedBlock 0xc000002001000000000000000000000 0x2000000000000000000012083fff415000000000000000000000000 :=
  ⟨chk 9 10 16 0xcb41d151367dd442ac8bad897c8cee24caacd5f648c7d9350e2a5b490f91c6c3e89ad6c1f6b13cd249a2fce3074c897bec81c8c9ba5f1527248c8dcd47dcbeb626c77a4c1d5a3ec46e770f083cbdf646e1f550b138ad5962d49ca6c7d8d38688b4ed6c48d6a9cd245a8879e54e99112089b4cd6aa22cfb10d3ac1c5260e51698892469f10745b4c37c3cf222c22b37459bc4be6e9350ab45a6360e69325e4ca5df608795ce29b5ab2cc20932d54a712360a4c8d631b3c838c6c65a056a9904cc6c8da06819192f26f398aab6ca4cc56e0e2930797a76fb7ec849c929246b112381d864a3ec40c8d5a4a449a9421a25c4b9fe07519fa04a6ac5963edfb190a9d1e5246e462feba4d48da5e7725261908295152932fa5c6c2957ea6ccc8c97e839c5fa1fb1903fc6e461fd4a46c40a941fe372308191c1d7eb54c9032d74f22b2f14f99c659701 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_77 : CheckedBlock 0x300c000000401000000000000000000000 0x2000000000000000000000083fff412000000000000000000000000 :=
  ⟨chk 9 8 14 0x2b4fd9ac9c5466e1519acde4f1108d2455a2d4d316a2d447a45a7270af1965855cdc2a6fd1567e96a2d496812b66f2788d3487a065c46593592c0cd39b869b2d5649d19044bf5168126e1128145a3c4793eab21e34e6e2670f3f4ca24b2943c498ad69cdd1a2444cac6333505ac94cb9b8a19975f2ce246c33794c0e9a9715694929b084d16a392336148840ca5424d499cdca6ca5620d32aeff3721e2ed6a24cff498884d59b370576e319588599489d09340c0ec325161a688105f3c98a8fa4c45322a7111769109146943290d349a045d8d3498d34fa3d5b2316a52562258b5292b116a4b9186d1a6c7498b2a847d103b29039b903a5d444988d10312c649b714089b81a77fb3cde4749889251119183ca06334909369aae0a149a3cfe234a148cdcabaa24ad431575089329a8d48cde07292225d8a11031981846a7da6c7568d33ecb2c644a5377dc459715143286c7ae9539e85d92508144b2cc626e894f99432cd632d264c826a04a3196988f46424c24ecf959bc3c5366611f497dbf52e11e31e4a93087b1d371383aa9c11ea7b2945273512563c4542c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_78 : CheckedBlock 0x1600c000000401000000000000000000000 0x2000000000000000000001083fff412000000000000000000000000 :=
  ⟨chk 7 8 11 0x25c55d3cfb16a5f88f2d4bba7860d45f63f4c139d4c113398c9f693156525362d54a22432d6ac70995257e3f56a9ba698207da8b042d6a2578cb5287d22583698c94f21cb4a9466c1c3c8cb8c8655467a25e97a4b05f733047a96a2305377d8bf2a2fb17eb511e628b44e5825f949979845a423ea2b55283ea3c224c29f6092f83dfe66d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_79 : CheckedBlock 0x40001200c000000401000000000000000000000 0x2000000000000000000005083fff412000000000000000000000000 :=
  ⟨chk 8 8 12 0x9954440a5eab04ca7e9b290814ca947dc1c284da18c4da04cac10ad408e2574aeda48d4c86d126975395d12f53d45f62d1f64dc87ce42ae335da6869a2c43e9e4644b3913d928d311efb659335d528b4889aebec5597ed38392524b690ea496df0f11e23cfa4cb4d837f1a6576d20cb69528d356822d7ed30c7aebee0e2ec9992624a9b2ed430f26621c286a33792b4d82610389f5562fcbba18ab3043eec622e1e97398972feab12e5a5570f0839c556fb99899a5cab1824da870f2a6a892927c83d4e66fb49abca1860ccd69a495b2a694da5f63eca6994a10bf4c90f7dda66e1f68dd4ca49f733c89374a450b059afd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_80 : CheckedBlock 0x10000001200c000000401000000000000000000000 0x2000000000000000400005083fff412000000000000000000000000 :=
  ⟨chk 9 9 16 0x23da73b2a33322b2926645653912762d45ad7666b1266252d34cdf6576473d12524b0f12623c9365bee2a09bdd62afb7e8fd11e83ccc57858bec40a2d1e43a6ccb07eab6c2162a7409191968194a4d2e1238cccc0fa83d86668b1338780c6b13ea3e4725031a3e464dc5fd1f33b488aa3c4cebab1a7bed560896398c3397611e5db2c9708623cbb65c54c6b11fa8788f15d87d352e4a60f3304f86711b33ac4c77f4788f5d822458da6fe8f55c8d6a24d0f0b538aac49922c70fb4698a0b563a3d0e2d1262f8c71333d8792f2bb3345418f33a6a5f752473d478c705363a3c9ba669f12f63ddd0e24c5f15663c3c5598e9f2a2546325a8b54c8510b337b4a3c4b7f115b08b59489f63985a63525226c4da7c31e1e43cfb469cc5fa4a455577d8fb18f25b19251519795194bee7663a18fd43c46d0fae94f1fb0fa6a5c31ebb079990f1f68f11e1c53ebf12999ad48790f31aec0a7257d92f0b1bfda56aab9189f13e5f21c2d246454a3d466e4556920f33b089f1332d5128f63dfc4b8b59489f63985a64f0639843e8933ee3a185a6c1b492711d7d88ebeda6c1a89270c75ad347db05fb532ae6293721f2318f953154e31c919566392387c6eba43c089c2c3ea62a70f4c9669e49c8ca6c6590f534bfc65371b1239e969246b49669b531a68390f53b1e6739 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_81 : CheckedBlock 0x1200c000000401000000000000000000000 0x2000000000000100400005083fff412000000000000000000000000 :=
  ⟨chk 8 7 12 0x50c8cccd3913d698318fe9b09ecbda68f5a88f7db2c18d3643d264f487a4c52b0a9c50d0e286870d92f43c11f7f979699db4c16aa5878c1455f74327a2059683847bec4391ed360ccc6a50d33115a1a66fb14352c3c47b4c9f252a2534839335d10fbbd3e72253232bb1920ea6d3e6634c41c45ce4e2abad8c715b5b1764989333893585320d67db4d1ea509ea85260d6c769834e731da3b042ed2213f6b9383ece77f1f6af12618d1e0d68f5fb4cbfaae67239b89ebecc55385a9fc318466677f699331f6d32fa3d9753 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_82 : CheckedBlock 0x10200c000000401000000000000000000000 0x2000000000000000000011083fff412000000000000000000000000 :=
  ⟨chk 9 10 15 0x206aea04576c226f4d0d241091b4a0729a8a949489acceba57450a76732307d1565a9c49193c91a6897d34a4ca6c218e81a0452855a4d035d0b2e2e572912e4ae8f4da8891d1c4982bcde068109bda52634e8e252536066d28f4991d94498a7cde062aea791abee3150bf8a89f12f7716abb5895d2bc4d9569709b81c550213aa117e4d17e7d14d58ad4bb0449c6661637f0a735928712d414cd72540aae4625cb50e254d6aab10392a2d4b1b12620493a68aec9424d3a710b5b4a454a123371024e95d588a6a4581948b126a9d26b3926a23b3358d76c32516207d7e2bd771b91a64ae849a9ea221a934b8b8a8428526811425d8a14f854c9b3349ce64634c790f3510a13884dd853f23137a7891a68bdcdee294a4c929a6136a14380a7c6dc6968d28526818aab4638a7409537d8ad21aa74b856dfcfb0e23aa9d4221c3e87d29c3ed26d24b11ea112f53a92102c72764a15d92cce3afb4d857cac49a8426d4a285270f5d88f1519288f0a4a764a93b2bec4b89724df681036a4c8111e7d26a65a6c112e60829d1263258a725c7db05024bc63c3c9793587bed2629b2f21efb529511f64a5631512e7db045a0c746cdca3ad423e6e4dcfb49c5424cf21329369b040da6369854cd3a6d456a1533897c9a9028f7da96fe29d0d13949a442d5220c740a3cbba8a947d85a94a8f14e93a88b548c5412f7da3cc61e44ba9ca9bed2612ea70c718f25a8bed0221b2b24b5d043d02559ce041951e9d4cb06cacb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_83 : CheckedBlock 0x200c000000401000000000000000000000 0x2000000000000000000111083fff412000000000000000000000000 :=
  ⟨chk 7 9 10 0x9311d49b1c63cac24ac749aa79520626cfe46c4dd272b87a5c09f81c8c18647359288f0c70f5d81e6a7370e21c4a2144c32518e2a71d3366e0a6791da9d26a112b49843cac23ea7955d88f06143dc58e48d6918f3524f0d049a3cf2126c750c7666d31334797e22a8f559076588abed2624a65d466a2344ca5c8a9331b24a66c1e4729 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_84 : CheckedBlock 0x200c000100001000000000000000000000 0x2000000000000000000000083fff412400000000000000000000000 :=
  ⟨chk 8 11 12 0x27c9310e49aec8790f23443e62579bd7645446a6a1558e13e37d36372d17e4958e3ee1a4ac3285fa358f4d96a2b318382d69b1b2347dc36228512613a5122a1e4379266243623370a4c54fa48ca6d248aafe367149536445254542256b4d08d9284ec56362d4bf1fca4869154e9449311a48caba251588891ad60e875da3c5f90f598b326288c3cf23145d9354ea365f1770713ab30bf5986f24e0f290b346837c3e361fe0e17f33a6cc65a24c3ca6d9a99 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_85 : CheckedBlock 0x200c000000001000000000000000000000 0x2000000000000000000000083fff512400000000000000000000000 :=
  ⟨chk 9 10 14 0x11b4d446e6611ec77dc742ed0620e764c8bb27eb2137333ee1a650ca3ec87df44d8e2a58e9e45f846ed30f9a88f1f6c70b3639e63a06531cccbb292a8bee1b1118e9a89bafe9a2e248ebb35125082a4cd4a37d4ec2429ce25f9374189321e8f06f9986f1e6bac71e888d4d0f196c726847d5c63bec4798e4d5291d0cb2be3b51053d463a4d532371fc7db1c10687ae9f6a5868992062be1a9b0c263dbc5d95e8518e2ed0a2ec0dd329b579bc5989ac3d06873e88722b6120640eae494be9d62b5f052ccc0de675db082d24f5da0d0e2ae5fda45fd7465977834ccd4478b387a5626c574aea666a5a44f89f52d866683abc753b1910f9a863b042664660cd63226441b048a932ab4469a2142ad2e9914a1eb2c919154d597099691b32c46e667910f4d823d06c101d5835799d7452cb59719089659339aa2b118e86529a2645aaae3626d823048f29a912664ccaf7d97c489d5971910e4669b1186b148690d4d90d05f53a4c466360df2983a6c4969a1c42465e1be36839a841c8c435f7118392eab4c89313583cb44486f96ad450c2366ab38790f14f9992f25f3355c1d157dc449a86f204c718f0fa68c70c79abec2d69a89988ab26f038a863899a4d570f59c244986f818a9c24e61bc936392b2569318e3c91aa726a1262d4e2c7a6a2662156932530d09ba9c4698eaf37c0e2a14e8d20c195060eec787a4c0653ba4e12ab59c65960f27f26288becb49694b89ac26570f135288a8c35353ec6e01966751869e4fe26a9d87c6582cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_86 : CheckedBlock 0xc000000003000000000000000000000 0x2000000000000000000002083fff412000000000000000000000000 :=
  ⟨chk 9 9 15 0x2d48a9538ea5efb1494758aa690152ccc2844fa2c1135d97c3c43e76135a9c865e932a6226525fcc615f292da795883393f7f322af97ccdf643c5b6a72f6981d65e2d563334a42c547998b6ac6532114d588a13e8526db337d86f27c895ad4e464649793b87ad4a98a9c3e9a46444ad54b332923225ad26a654e3a4d454e6eadc754a26f1d8abedfa7114f41ca7a930f9992521f1525da60a7ccdf7079790125e1f499934589c5f707a9843c87cce7b0112f66cdc58b1654d7e16b53133b5c044bac65e0f24318a6d4fd26464049705ac75a71512f699330869322a717dc1c4de722bb339e88d153998cd36cbcc509797ac69323168931352031d0eeb111a6d99a5c4de8f4d272336124e49a1631926658ad4e24645327a66ad6022a66719a1b4589364a316125310e2251a1622c65f5d4e6327d04f8ea1e5d82f64f2498c449029758ad6920fa2d6ce4261f490fa474b5b390950cde4323bf883bec3e8a606b1c6a72f7dccc3b8633e8a723578a993b8abec9bccdfa8f0a5a9824ea6fb9d88c873a9bf66626693a78bfc7434e3a9726634e76a9d343ecd39dc551e08152b1c58863d3c9bb4e3a2c4aea0f1d169332671d7ecee1e2243aa5c4498c4cc4bbece6770c769a371515b31e6617b99a5df669c1e5ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_87 : CheckedBlock 0xc000000001080000000000000000000 0x2000000000000000000002083fff412002000000000000000000000 :=
  ⟨chk 8 10 13 0x15f0706b47cec41ce247d0c838c54c87e93c838094ca4f44ccc2460e0719fbf513534798c7e8ad4b9cc2a6afab6662867ea2cca285150eec126e7e871a193597ab4e6454a9a8e455fb3f050a8f7fbac8d1e9306314e6e4850d11652bf4e22668b4c8438b51c9341124b319c47e8a50de38a26668b47823e76630c13188f9dccd8e46c48c8c3892524b2f0a224ce2a19f84f11e6506138a86466d04d151269b51ec139a6c3c86d5681832f36bed1e0faad1368f628426a623cb5b5cdc4be1a2128947ccc369262023924e465ad330119b453479095ace7239b824ed72f10e3a8933896b97ccd8e9b0c69f915a3836a4c18d8e04f18eba8947d1e6648490c34a99824fc7117d128f97beefe1c44d916650ca4bca49293b8a84bcce1a2532322afb1234d89fcbdf7213989b63ab4398734cdf60ca89868fb10e9b63b04c2d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_88 : CheckedBlock 0xc000000001002000000000000000000 0x2000000000000000000002083fff412002080000000000000000000 :=
  ⟨chk 9 9 13 0x6711b290de21f09a9a7e8f12e0ee45a5e5e10d8ea5c4352f2f9988b27ec7149b68a4c1cae13f1fa944fcda8dccccc23b35458577326f29d8f3b87b2c4784258e9b0e64258e459095deda0bf3fa9b2e5e11e4fe5e21e8faea648aa3a31ebe4866f259d887c748793f479149faa75d2524bd1f9fc9428647d4d77099190f32c8f48c1e58232c9b9e90794cbc1bd36116a51826f1024fc665f6595d918cb0f299136305966f9d8b41dcca1dc3ba3d96435177f0579793b21e4fd0f97b2cbe54d2f15365a5f0d08ea950f0d72f65b1cde6199b4ca995399860ccc1fb332a73765d3cde27e4fd973312999bf51e41c4cea68388ea969e4cc4cd975353e1a6f08ea2e6f0f2a643c8eccc5a53c5867f2927e437ea3e762bc8e81e6f6b199a3c57e6e41caf2fe8f58c84bda6628673af95f532a64cc4f6a63f0a990d4f7f47cfe46243232473714999c3423e4a41d9677090ca4af83a2c4ce4a154ca196973983f4caa715192b2cbe197730a7b0ccc3b94e5f8687314c0daa7508b13290c92865659dd1f3f0c1868919c51e10738a3c48d1f7b20ecb3b886c1d176d2be1e49ec8eda4fc91d264206521a3c27a8f99c8ec21e499c1c56a2d5e15d8cccc2c4368b4e616199a2c4ceb2732f86d2667347cfc9088d242999bd170765d4e5efb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_89 : CheckedBlock 0xc000000001000000000000000000000 0x2000000000000000000002083fff412002082000000000000000000 :=
  ⟨chk 8 9 15 0x39d5c8d9dcb4c744b91b2333360ac4398ee4dc9e46cafcde3a2864f08f4bdb563211622371d3988f3b91b26efb23623ceeb19087dabc19d1229d5e732868fa9aec9793394aa6d308793f23d633327e9b843478b546c1c5428106d06d9f98c671124f5a8a105090c5093e7e8398ce28f99cbc0a190c6e5e2431b3782c47119c04338ac6f64f5adfd1f234d829454ce34fa1c3c5a8879e456a34e654d3f21e2870f5884300f693432f6948714ccfc86b15a87da251b7f47c8d7618e23aab9867f330bb4789ba6d8f0f0994757626d021dca98d60e753bfaed1f2306b3052e13c92b1c36836ad58e29430ad5324d0ea04f63a26fe05727c1cc2714dcbda687 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_90 : CheckedBlock 0x64000500001000000000000000000000 0x200000000000000000000000bfff000000000000000000000000000 :=
  ⟨chk 8 9 11 0x8ea4c5260e4c455967a7cb52a10f98aae661833d8b855a54a32b64c4854191711787c6d1b3d88aecab89f6084c9e4aca267256d470a360c762e46cc1030e573f9ea1c4ee661573346d17ada8e222ac55c3c9f831a7d821572d83a2c438ae9952610f3310e49a267e22295a4d82a309e4367229296d1d5912d93dc61224c41926c12129fa1c3693932a8e229797b144bcde213118780d68ba9c3d6e0953790f43638878b8a56573d4249692d9789331c25b575da0d2a1ccc331cf34960855a54b894b31e2f2d25a4b6b22ec5dd5e971d83849c9c87cbd491334be9226a45c770648a568725608344cbe2213345a5a651422dccb4b8e93d17695a4d3393a56630b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_91 : CheckedBlock 0x64000410001000000000000000000000 0x200000000000000000000000bfff100000000000000000000000000 :=
  ⟨chk 8 10 11 0x11622e4e40d86a524e9fc1c06588a8e5222ca49d44beca28caaa232f3a92f4fccd82a708b88a0e43d8214560c3e5e41c878309967b1127a31e92c13c895c450766c2c4a54621c51a4428e5317b08539871b12621c94c5e362c243ca46161a8e2221c8584590e9f031c5ec21392f904daa394a444cd0f4588b246b646c8b9784ce3645cbd0e0cb3d1163f8f44ee669c8c26d0da4a6c29151c454a065cf52250ca60ec5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_92 : CheckedBlock 0x1064000400001000000000000000000000 0x200000000000000000000000bfff110000000000000000000000000 :=
  ⟨chk 8 8 11 0x45d254e5641d4a399abda4c6526c112d83843eb72d4989903aa654f2d2a65266651a7d82c51262265e304a35d895a8c304998ea97a48cb2f62c4451535888a39230d4b8499e44bd26910c5618c311b45ac8c514e62d965f119f897a460e1275b947ba94b16f2f2eb11a2a3663292224bc93cd487b1d2e0b7a7a4f3521e2932721d7a2bb0f61cbc4d64e2ea8d28ea795b36622574512b66994257714acb5830b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_93 : CheckedBlock 0x64000400001000000000000000000000 0x200000000000000000000100bfff110000000000000000000000000 :=
  ⟨chk 9 9 14 0x13125e4be7e4fd2f50b141595ecc63b330bd4985e94f3f0bd9fd2d0e10e5192f14bb0a4e7e975091b21a4ae9e187759fd2c9f93f53cbc0b7a5dd48b868086a749b0e7ea398ca48d897c6d29519491bd1b236875e8ab21c4389386a8d8a43c46e6f0d10f8d91721f1b46cf410f8dc5d1aa35d8618c311a9506561a8d4f29063a7e362ab1b9789322e8351b1409facccd0e28d8e4f44d98e830be4a53e2669f8da8d8a899f82b3478dca44ae1f0b094cbe3643c52453a2e668dcbd7a2372f2668dc358b5b25e2b2ad9952b618236520ff2951b0d4e56c9d93f3309a26cda4a44338b0c3695913e4cd0f1b97832a4c979d4245264cd0e679da8d8b3f4b93f334c48a3af93531c61a5d0699cf48d92a5194f4ac2ae368d9eaec4acbd99887b36c620c66af44f52abb45c2c9788b2f6664f4a4cbe361424ad46c318e4bc9ad6c46f277561a9e7f29988a312b618c321e30cfe7963c2c26e4ce3289ab9294a84aa2c1fd2a619e94f29e4f61f1b51aec46e5e27e2eb331172ba4c650e4648ea528c99546c552c442de36ac851cce3a1d4959952d24f2f0654c8756392723d0f4be56950ca26c87a9e56cd85820c49d4e9397b14518ac9599f8b29361a4fd06a7292116a7869463ca7e5f338c84aa844fd06448c3509949589fd7c9fd66324653f330a34f506bb2564cc526669f9782573d50a4c3298e9f51b14a4a1e30e3a4c4a4887e25433d95c2e22c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_94 : CheckedBlock 0x224000404001000000000000000000000 0x200000000000000000000004bfff000000000000000000000000000 :=
  ⟨chk 8 8 12 0x48c288ab9beb648cc74185125a498f692d117af91294d81a9fd2623a4761e6f09938897196a225b1d689fd8623a6184ca471d4eb448bbe67a791f23e4be294fe2847cc3c4367e8797c68922284aa3fc8d2622412d3aa4cbea12ae87864c5c8b8435276d94cfd0f2fb45863249123a8b8930ea0991f996668391b053ea30fe20e1fe2e9b378a196c7f0fea349832e7a6f0e241cec244a20e29307149ced2e23a5e995135123a43460c76a245c52b2d2b96c64436a225a83132c112d306b27591c253eb1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_95 : CheckedBlock 0x224000400201000000000000000000000 0x200000000000000000000004bfff004000000000000000000000000 :=
  ⟨chk 8 9 12 0x469f30716e5e85ea7f2925a4b632f9a89c414796c1e3ad11177c8a3a4c7943cbe08946884ca4a3cb5f35104998e8d949078eb44fe23496be411e619e63ac125a31c27f23b6cb6522532d8eb46b2950fe4789f96e23e46d19488921e9b9299fa4c7c8f987adea2a3133918448c75469f2d8e84796ec10b3da68f170bd4785e949496ae6f99c8e3206f4cc352d092af51e37cce120bd91c244490712691c261a1695ba9449a2f07093a3cfe5a7f17a14796ade4607fa3a4c48ade0e8f94ac443e3a2db174748ece5a216f0728f0d28e8f049a468f3f08d9f93f91b465254cb5c5c2a8b75e93506fb5c5ea29122e45e1e1471792b05f33d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_96 : CheckedBlock 0x224000400001000000000000000000000 0x200000000000000000000004bfff004200000000000000000000000 :=
  ⟨chk 9 9 14 0xc110f1911e4393e1bc9f6090f27d8ef9047a7d824a88c85bb0af42f51e9366c8c51a0e1428727d7a51c246121514ac260f5f0d1213450a131883d44ca7f4aa3c48a7d6e5449f04aad70d83cfc4a89f3890d689b44a93e2549f9fd144a9a22a295329fcaf93e2be196570d2849588d84b467ea3618930fec327e142f91f28f5ea1c30d8e45d0e4fc8d9fc61b1da33d031cde7161a5a0dec3688c3186f950a553b2922e31c83d463a157a4c749ab349f84f9273b13e2ae719598ec18ed44b4a2f2d13e1bd9a14747847b04decdb48a5093bfa775112520d1e48cde23c5ea6c5ea0d254fb063b338c85bd5c9fc352d20e57d1e26b5f32cde2f4ac9d4c1c953f33848b72f4550cb27d7b3f1335e899a0d2617a9f106939da5c63860c5bceccb690f264b1e3a18e7986c1c5284d12e7518e714f89f20e09f528f6d2499fc20d12a32461fca3d653e14652a7ca38feb7b789f9fb2cca0835b9944a8919fd0620d8e11e951070716ea5658f5232d0754f8bd9f849cfd2e27e4cd225468e9f25ab78389b9fcafd1c9293f3f91c2652b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_97 : CheckedBlock 0x1024000440001000000000000000000000 0x200000000000000000000024bfff000000000000000000000000000 :=
  ⟨chk 8 8 13 0x1232368313f919fcc7135558bd0815ed44c1978bd2a7310dec19183697a32488af425e3264b042f62225c25e326322d836f49cbc9787fa992712f2f25e51cfd272353897063c1c9738aac4d946232bd13fac84baf6936f4984bc1d572f1492937f4d89b1367fa993527e6524a9912ebd4994923d5355c8d63331061fc9a8a7be4ff2393855845aae6b4f12332c96b05f27f1114b5f32f9984aaacaf9367f63849686494e6c7064aae862aca1d8c6729625eaa992c607abd3ba0e6a24d4f29e573109795b044aeca4494310664d7555989270abb2c466a272c196be61f0b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_98 : CheckedBlock 0x1024000400001000000000000000000000 0x200000000000000000000024bfff040000000000000000000000000 :=
  ⟨chk 9 10 15 0x264e243d86f912d38c2c4ce524ae7e4cc5b9fc5ea4a43e57118388d2a27111a92c45f24fc99c349693594c2c43499a0e5220e4fd7b3111a9192a1ef9a5a1c2365211a8983844a35f21e4e24880fe6546ca416e7f46c1c2fc8da251421b2946a2446be4569c42251b1112326685ca65ad1ac85b9fd0b2a24c44c5272726729868a3cc65af9a5a5427f23868ad16f0d13f2577546c443f88f2ae664fc3aab49f95593c3653234485bd7c9490d61cfc23455daea288c3df2a3032af5565ae7e43c85af50d21a888bd85dd487a1a1955d5ea26621330ca9526725a3a4cb7112a4c460e4fc1bd3251e530d2522ab298688dd257a9128c8693f2ad1e28f3f27e27e8f5ed7cbe29ecb10d08f5ed3d975337cce46b104b4ca9f292b191939093b8cb65e1b49909996a541be460854cc34feb1a38c92c46487312d051d249b194cc354e16553d24b15ecbc8892717a2da2c970caa30bdac88caf692b197a7c17b49979761fd2f0fe9b2eea61f209796a9e5e9fa6486d7c12e6b97af52625c2661a1943ac6427f1941a5d7ab10891069986a8d3f239981a230ebf7d28a74619332d24e11625cc74999af46493a22453a4c7c9d42730fb890f564ea9996a54ae90f96899d257ab185b042eb33588838bd4b596b19487ca22832369f8bd9887988ac68e1d446a8e5f17a588ea6f25c2c61b310bd24f5f58c1c58827e66b183c44628c551be55625683d6487be49f83f46d0714e29ce257cff3f083cfd77594a82354f3f51ca58615792be40fd8624a756090f4b496b06b2951124b5962f4e611155b2c5edd66260ac616c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_99 : CheckedBlock 0x24000440001000000000000000000000 0x200000000000000000000124bfff000000000000000000000000000 :=
  ⟨chk 9 11 13 0x919bc91847af5f3191925ba461925ba8df21829986923246f908b11e5253997b05270d99a9c5180a39e98ccb0d918a38b89b123aec34102a39ec5d9227f230bad2647338cac41267f8687f2569348d9206f99a2c2f61a9709b3fa0e918b72668b49b26620a8cbcc69b0de4aaac31957230b73f853ccc5ea629797a4df30b0c109737c8e320a3556632f24607331a8c4187560cbe62c915341898adede7f87fa0d494d67f11088af431a5c1935110d8cc467e87978c11822f67f117fccd4e22ea308ba9d2225e833ab25332466389728cc11572399c64106654886f60897a6c9989fbfd0e834bc45631b0c118299498305f2632c6112756088bcc40feb731be4835f12699518931bc4fdfe60c446084bee35331e5af94195b5746586496ec151c5c9f8f24be0e32497aec4562156f9305310a34391128c0c9b0c467e3e49fa8c1d4069760a4e5e256c125af927e4fcc15084fcab6538c45fea7049cfe3230421e7a2f5ff3f4d49f8973c92560da40f2714bd7622b1999194c41bd82f906f33d4c1f28ca247fa9adc2a695b04ce05eb06a6835ba4c264a1d8d179884ee6b318886712f889e4448c7b888b9bcc798cb5f2cb12b2c622234672c495cb41c6aa9d988c912e338de254f31125a932629d7caae170f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_100 : CheckedBlock 0x8024000408001000000000000000000000 0x200000000000000000000124bfff040000000000000000000000000 :=
  ⟨chk 9 9 13 0x30cff0a1b0e17111f25458a3e5861f2bb7fa8c2728d5187cd4c50e6241e224b5f2c31061071b438f91f37351bfc7c8892bf114a83e4f28713188c6dff335d8ff1862333b3cd443e57661a672d1a2888496bf3350e621574361a5617590a37f8f9037a266226a837cb0c8c8a326b739891b11d9cc65124c5f2ff4cd7623a4d5f2ff0ff4ce324cd177ca1d8a3e49d12a538951f2bd43b0e174b11d8b9fe192acaac46ca3c1bfe661834332c738590b276267592627385cb44c5563262e54c989ce1625c4b9768328dff518c8c11830b2ba9993b4d49b510890cb988f6ba25cc1858813048caba89a8af622b11a2305862ec5da1dfe21d2d04b4e6aba1d6cc1858186831bd4f1714f0b0955887512ac33054ec914642d22236a1a0dfed19891b1e48d8f2231462ae0e1773f157071465ccbb9f8ab8388f1f5120e4c4aa5e883aec5da347b4513f9888d2bf3143957398890b287532873b0a39da172715b0a353d4428d4e83988cb20d0ba18a788c5df33d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_101 : CheckedBlock 0x8024000401001000000000000000000000 0x200000000000000000000124bfff048000000000000000000000000 :=
  ⟨chk 9 8 16 0x12d27286c74466b31112a969394c63a2f622c30794783ca5586435464452d23b31b989323c4b4c624cf2952c6a6ff0a37f89fc669612d3191ea302de635bc1a0d63171f227e4b4a353cbe72146b11766f146ff183979761d43aa843cac54693a8b1458886b2464a22b1538a1cc4a1c45761518888349686bb3787cb1486a22a727e2c6562c445cec2165a1d4c951a644ac42a565f2d8854592b478b151e0d4f2f498930859786386a0c215269506531917a5a8c7c91d2227ca0c9686541a56a650c7ca0c1d506a38baec978a325a838b86588ac56e13997c349da56f907f31917a586f0de7f42a54408ea45e96a327220e2e1328bcb5f210b5517a7988aed873d27e4fd4e3e4869f206747cec9610b190c986ce532a7978968a1339622865e932562f4f28daec959164fe5e15996cfcaccad26a37fccc25b3d2c5061632b037a667a4bc4ccf5f339498475929313b222952c6a60b6b18ba0d6e4649cc74499120bd95a4d1f3d0fe23d2645e629504b5132b4993141ac5763e52b2572f0bd4988ec44714492d45d06792225a512273254e9178e959097acce44eeb2f996a55870b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_102 : CheckedBlock 0x8024000400001000000000000000000000 0x200000000000000000000124bfff049000000000000000000000000 :=
  ⟨chk 8 9 12 0x10ea5c753f13d4d6362ac55913512bb554b63a474a1cf62e25ab129622563371fe30d6e276d60ca2772689a1a561731133588297537fd467e42c95861a9d0b512a2475fe85d2c4feb299a8c8590b5648e91d21a45d964d14a26a2b198c644c63641ea20898dd4c46d125767eff15d295170b0f2838aea167f51ac88dc5c8ba0f5111713155a1d1622f5b2baa522f318dd54ae8afce507268d1095a149a5157a89aa9e49c84cea71ba294a4fd2b83a367b11054dff2d0c396cd6a24d42ae6a91519334fc2630d42883a1e6b5111613186a16a31906da9a664cd0b98cb6b24649aa4425617310879a8cb1c6324e55d4d430e6b5f98d46965847fa2f0d15350d1737cb42ae55e6b0d089a988942cb6a2910ac8df395390b938a8d6ca88afadd5146d0e2e1337fd665b3104d13fafaa2859c82e28da1cfd2b8bc467af9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_103 : CheckedBlock 0x24000400001000000000000000000000 0x200000000000000000000924bfff040000000000000000000000000 :=
  ⟨chk 9 9 16 0x459bc41a7c18c31b0c98a8e2e1fd3e26c4cb0c264c38ba8e7e30c20e23451924762230d36a39789c9195ecbc1fd3295132a399a9c0c67f8b888d1c88852c5c324a58bded119e9fc0752752ebd2d92360cff334f90d5b9691fc2057b1107f419171538b9254e1fe233d0fe27d0d1fe975eccd3609953826add071702dccb5d8bc444c9ff3351ac4222c3a3898a4e4c51d12a854b6a3698b9172464cd628323a2cf234c8889e62e7fa791917b110a1a8c3294e7f9ec5e7e29c3f8b137d4c3f8994ab0c1e52dacccc45e5a5e87f37828e3a8912d3fc5cbd3cd45febb0bb8e9194c91912f4193658886a0cff51a653e14aa321b118bb144ce224b483cf45da0f67948968b188d0d33a394711143aed861432c662831761227541d62ab8b843c44438a5a3ca429420cded1263115dc5cfe2c414abb3fcf4112bb3fa1c27a875da2e2753d948870a7a3ca4948a728e859ec5cfec39f82ac25d7a83a3c44619294194e28f53196305074f10650a1d8b3d28c4760e17b1112d448ff296588891d83a248892d25a9194b2cc653c7f07f9fa0ecb4188927ecb05ed4e7e5ad2e4458283a395d1464a53132d075126296929262c917b11a8dd44190218c7fa891128ca1996839fcf62eb14f8518a3263119ea9c06c4b112a7099af62250e6227417e2e851194e9c6a296a7d062878314e21e233d51ac4a493d44a6a9893d0794397d4a12ac326c1e58683a2210a2c62f5198a0da224b530aca0cb1a9cc430e7f478caec41896d44a8af632106bd0b15ecfc43899906bd4bd14c188b15fec7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_104 : CheckedBlock 0xa4000100001000000000000000000000 0x200000000000000000000000bfff400000000000000000000000000 :=
  ⟨chk 9 8 14 0xa50ea52cf43154ac1028ac41d587294e9110b15dca61a2942750661ac50a60c1c2766688826a2653aab99c1c9fc4562cd20e4c5762224acdc4bd074cb144fe5e0ea4ccfe0f2961860c74839074eca4888cac552b4c5f8c75583a8834cb0cc79496d129b6c844c51741a145b9565a8ab88b35622c4d30c3698cd225572109fcf6228513d948a590888aad9a99242c162890a22c30835889ec441bd06b142b1c266a609998d4d2a4785ba545b933210de9b61b4d771b2723355d2ac5259b3b27f21888c98e9332c6544b59fa66b1058a0d3a4cc99ac61ac718e5f992d3948439860c3529fd92484649873d368b114ad33ec450a12b1b0fb1111d8b8932c7170b598c760e16a7d88ac458b345a992d34781425acf622434909431d13db1c44ea5442d67b1b58aec9c96a28421e96b58e8a4c2c4745d93e4266cdc335274388992d35b898a42c32944ee422dc9314abf267218e849b4d9b1160c544189ca95a62ec9d26620d0b5d042ac6b33d0296db3d9ac8417739988bb2622eeb7214cc7636224c30838d9311538ece512bb139528526731d98c2c6485acc63a14b1d9cc556e17e9ec2c2351b20d76b11a60879ea9536c90bb9eb0c3f844ad61620d6222e41ac5768f09eac556315a627a9ccc5769914a6186334cab1a7315d852a2c087aea265ed38587f30c476868b27a8e85dcde42d38aade222ec4748ec2e22d312a4b93242e22c311d88a95830f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_105 : CheckedBlock 0x24000110001000000000000000000000 0x200000000000000000000008bfff400000000000000000000000000 :=
  ⟨chk 9 8 15 0x41c23ca346c244a88ea560e434469867f51c0c7e886c6cfd61829586c71866d11b2fd8627d6afd888b71178d98ea520e5b91b236b55191b236a3619b48d939a5bf63a08f9ec44518a31471169a945b847adda69549c542560e132af10d8aadda62de124dc63d2455c1dfa1b50716f0f13d888c7063a56226d8ac245f8795aa0efd3f85791d454f2fd08f848c33c9072724e51eb74ab4d270b0ab398a523b51223155193d15ea545422a838b842c54476a28ac5d1e0858ac5d471b23a8781d6530d8ac1d8e28c4362ab722e5448a9c63b078190d26a85a14252b697d1a28d159ec4612b10619b67a45e3608769a95324bc476231515691c241273907f8da963b0304f9c67246e2a22b1d43622d3518949331d103455470d0d34c821da71d07f34891222691a6873bc354626444434c7f328f3398e93b1226910e3f834e7ec3499de1aa32fd6c84869a4c69a1e3a15e9321c24e965b2ac438a32d9565f10e1a6931e92936d843f87f4390349d3e1a42424e0621d1b69c749a9154265242caec76730dad843a0655c7445652446724d6130db69c60e15b4389bcad27110c68b3934f2ab8e851822ece7955c767210e6d2141565199afc27e6e46ce655a8e231505195f1d9cc1dfac5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_106 : CheckedBlock 0x24000102001000000000000000000000 0x200000000000000000000008bfff410000000000000000000000000 :=
  ⟨chk 9 9 14 0x20f2120f032064ac49932d331e0e9d131484b77e850a54a4cf412a9d1e7132160889207294e44a6ea297719ccb43f889207294e4cab7028a558e0ea514eb054b151423f4c10e265182a14a9211218abf437926c14e83c91b609fc2dd830f4c89522487912b721e36a6483bf51abb24246d077e8d32fc8d86369a8d4a236a3c0c4be36fd0518ff1b81a94a3a73231fa4b52194851c0c9cbf6b7074cb149481fd2b035b8a39212764ee5b6183c0ce217e2fe0f034cac418eb1b6883aecfd9a9072b72d05fc0e0e60d463a1823f696304f296c762a10b1b20f030c112b3d3f8658182c56e60d653d87aec07f528b15bdd49eb063b1598862c745db1c5d9829d0bb4e8b16393c47636295073f58a48d075ddb42dcb097bada0e52b04fd8ec5642236b717613f2fa94529c60ec7146468a39f8399fd7e24c49a8c43afe0f0394c5c28d1a087a254aa311b14b219ea15623f444a5484ac45b88d18e7fa78c710b090fe2fa2f1b9f88d9333f1833713f6388c558f61f3d0fa28c51d145bc251b295d90923606586cfc243692cc6d2efd0930ca43512a35292114b1b23a654cb4d8a1f498bf44a8fd3690f3ec84558f243cfd31c8b3d036cf45f946aa0fe4fd373ed54bf32a944a82fa8cfab18ac446091116295d5c5b9fe9e0e73784820d3b4f156957e84fb050908710746d24c18e89f88bf58e20ebf4bc868c18e8bf88c5494831e628d88c25a634c4d5fa12b33bf5562dcd39b88712afd63cc42c56e4acab31e23150a54e8a563b061f0b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_107 : CheckedBlock 0x24000100001000000000000000000000 0x200000000000000000000008bfff412000000000000000000000000 :=
  ⟨chk 9 9 14 0x41a8e362be1228ca587ac48488f4a9624745aac446aac15f43879178dcc5231322843ea3cd2c19e9210a2a0e41eea8f46c2652bb1fa4792128432a54698435aa963a23666a0c42a36a311e9326e1b51b9e884a554221eab5aaecd246c18cfe5d8ca7d23632b35631501e4fa8f11e23e2a15657a3d1252c3c4567a27b150be91a351f098888899a09d99a4d115dc560e1fa87c440ea4cc747ecbc933110f5dac44c622cd1678e87d5891d25e59d2f83a6f2d69ca44987f222fd0b194c55063348d2ec8a9d5a624c4b5117e8b18aa0c25e87529153ab4c923344459a831627e866a4c91a0e4e4a4cd69d6c4459b3732c342961e43c8789922a6b7ec5cfe25458abd2612a4ca0d160838ad5d0f08617c8d0be99418305fa4949a5448e122527d0b54a9233ec762ab15d8469ac26488da4da931321372dded5743d0ebb69a3c6692622c2251683878fd1fb2f2ba474937ea54115aba1f113ab355e4548ac3c23b159e854d5efd498af42646955daad6f0b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_108 : CheckedBlock 0x2024000050001000000000000000000000 0x200000000000000000000000bfff500000000000000000000000000 :=
  ⟨chk 9 8 15 0x107434544b15596e0ea815685696f612ca41c14e7d4d8979e517619ea72c186be44dc5bcf6ca0bf4548c26526d3978993064a16e8315e58aae0e4ac5bbe44352621a9369cbc26cfe639570716863d9486b04b708b2bb4b14f4586cbc699832525cc44d84dc34de2bc57ac55624c18cfe8691128663d45f36518e45e624360e18f513e62275568d3117498bd69dac838ab9cd556e34c499438babc3a892afc9b3295a81069a4caf9268a15e999bc409fcf33713345bfc98a730d60c5424d5614e9babc444ea24d6eab26e95b4cda26c9345c588938bade2a50c409bc931a62bd26b77c84e5029b12b9ca4d830f13613360be42f56b609354f5329339857c8c26e1f2521e24cfe1328b0752564d6089956a4d5e15a93126bd093c8e6a9ea656f3740887cc4369d443d26b75598f09063dc6561659bce62212f99c3486d149b8b0a064b09608af26e0efd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_109 : CheckedBlock 0x40024000050001000000000000000000000 0x200000000000000000000200bfff500000000000000000000000000 :=
  ⟨chk 9 8 12 0x81c8c479495bc441473f8d9257f91b2b33f8493d1fe28d8f4988a9c4fd0d848c727ea77f892bfc84ce40b337af8c71a775a38c79ccac28d8e21c43a548646cff0b32b1fec7ccd2623650b722c459239b93f7fa8c91857c462e4fcbd0a384c8c5b8af88c5e6e9327e212a39181bee3258b9172135f34caf52622a72f8b716e31e236529684a8c4fe367f87fcfe222dda618f11222ff21c8d9feb751a9c7e88b9be22273230ca50c466e9336a345189fdd50dac86093f434e3598487126f250e256e7aaac6c26e0e869894f446dd637598b851cfc9fc95fe13f4191aa315e51a3c47841a8c41a3ea24ac8dad31798994929258b89310721a6c28c5198c9332a3e5645c95d96621462fa1c23d6a450864d9d6927188ac48b893d3c834989ba0d624dd5a1aca3add519c89394591adc51546ff2325174227683a8d0c205fe228b716f230df3b1235ba9c436769338ce5821d4ba91b3915e2bc4793f51e766e4fd4715e10e9b3f8afc1c8e8a1bc146ca87087db6ca9316e27f2343843d7e56a79c9c622f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_110 : CheckedBlock 0x24000050001000000000000000000000 0x200000000000000000004200bfff500000000000000000000000000 :=
  ⟨chk 9 9 13 0x2c28f698bd49cbc319734d5271711b88bfc8687328e1e132a38d8b71428d11e848751a68d8dcbc4bd6e56e1e2851a6d88cc48788f5b884cfd0f11e98ade5e2377721e46c7388cbe2ec121a4444794608727a8d6f2f3fe3723048adc2dc20d7a7db0b061a023e632f69adcc1256b08c723e6311878b725e4356ec10c123e5e1a75f5bc9c5b847a627397c4612f90d34787310d51cee5e15e1951f2f25f0d11b314991b7f89d90da9a3c4fd1e5261b2f2ca28e22ff6085686925eb295a9da8cda870c11cd5e16131cfc9fabd2747a4e46043c8e1224c9da8e1f391fe48e131113f8c90d8497b4644786f60c364f2f7cccc0f947adc24d829b31e4e41cc131e363045ba9ef910d4384990d6e7f818ab14e20e233121243e2307127418559e50f88be49f87542441c6c84855c6d071198911157098390921a83a1e84995f2a311e23d5e2bc3e55e8d498ff11b988657ca9d46b710618eca3e86f1f53649b067a0fe46d462bd567f823d5621c5791eab21c26230727e84855a6a146ab93a0caa8ab42551247619a9c60e1472f0e29e8d4544e29e82ad1f6598c2622f9146319362128149b0666b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_111 : CheckedBlock 0x2024000040401000000000000000000000 0x200000000000000000000000bfff510000000000000000000000000 :=
  ⟨chk 8 9 13 0x812a66328497ac22862a09d49c5e1f6512f16e4ccc5250ff4c5333587c64466ba32ea210260a335d988a3c94544c792cac9890f92d4eca48ccb2e20833a88346df55d98bf49ba666b09262287352bc4b863d7458ceb459aa57314549293d95b061e2d215f5d4ce6275455fa32c53865ccd0f499cc98a5648c57cc6a68110f5b89765aac65b1e13110c10af60da67a2645ba97079893d16e4452ba2c642bb2f5b89d2dd3216263d7463d16233187853e235d18e31cc631c60c9ed658465c44f33d849110e25449d419458c8ff0a77fa5c538e6933cb0434dfe2233387b2e2af9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_112 : CheckedBlock 0x40024000040401000000000000000000000 0x200000000000000000000200bfff510000000000000000000000000 :=
  ⟨chk 8 7 12 0x3ca4c2d4fdb289324a4958f5958c84ac92513b4ce4aa7b296111eb55892524a4ed96b127646e4650c2c6777f4864b598cbfc23c972854e08a8f18e2bd5631d968d15e60899d1c53c3d967d05f47831c8d98c8a8f5a9c5631128e4e891071479b423d3738a0d265c42a26f478795888308b3a9bcb74495131321a19c4919622674727f2338d85964ccff12e0e28f99c8c23d4e23d967f8a3a2d6f5710611f55107193888f20cf20e6710228fa7947b2d62075a2c653b43608266cbaccf44788f919450ab65ccd1b611162a2cb2d76949849a47453c9c622f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_113 : CheckedBlock 0x24000040401000000000000000000000 0x200000000000000000004200bfff510000000000000000000000000 :=
  ⟨chk 9 10 14 0x524a112e285821a7079a9a4b0898a647f891cc521379c60e24c3887149a6d82f921e48c60d4c9ac964248c2a73f928a4c6ec2697f849d453123723073ab8870c1a9a46631064ba46458d8731421ce135b87cbc48d962dd2341a1e2d6128d8890f0aaa4e1e99087a66622076190b2c49d064265e4242be0721b0b043289fd4c39a433731e124849798f3187c45f20e6930de57d5f2308b6588f27f1b91a341539f93fa29cc525830d49949039cfd26af4f6472f12e578afaf89ec355397847c450e2bc4267e43e22cb0a9abd1e4651127a3ad861b2f49be427e4c8c145c6e4212e1428b60d4422d826188bfe66a716a63860be64e3050913648d2f118d919262f98181e5270f24692846c9a999ac848da4a4c90f112c765bfc63a1e918ff0a4c6e46ab4b8af1570943e0e0f2af106974c8adc3d07658879e5831124e1950607984cc622223212630f0de45d1f03658511968d0a215e933c9347fa42489f53203e8a64223c9b8b9bc4e8f29360be67a10f65aac2c33f25eab47c8c1e4a3cc4a3c8d5624d329715e4384bc242342f85346cbd1eaf55c1c4d8afa9840c3d26c11823061e2ac959569731e42ff2baaa8a8c343051197c267a42486a644d857a4f2341c1c55a46cb98855b2c44cf425d8265038a3d8288a0f6912360c64608ab31ce248e0f5590be666b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_114 : CheckedBlock 0x24000040081000000000000000000000 0x200000000000000000000000bfff510400000000000000000000000 :=
  ⟨chk 9 10 13 0x5186960809a518d96b2f11e8d98c4449a0625f0d698d31a70f3fcc604c6fb2f93c36d645c60c36aa22c24cb70f091d8597032229688d43830a3532d347be41074347845d964b6468f0c632c31a0c96a2e65479fe0614628e2f1b0af8dc8c2be1f07242c1091a3e42ff07f4451a1270f10212d3298d1f036588f15f47c0c196a63187d0c13298d1e7f2bd061fe8d137aa90f3199546f99eac420e42524328ff53c843f66e48e2e5245ac2657651262ae127e9238ba3411aaf0af908afb491b5a9c51eb18892d15f34e5657e4f4707f7f8ab15757578a198c9ed9e4e0afd566f5781c8c3f8cb818ab9384dd467f07fd44da93a58ff58c5c9589a3fed24dd231264dd06713291b117cc54848af20e1e13949c3c9bb4d0d88855c3c58d5643dfb1129e222d39b8934e8879b556083ababe47099a849a2e24d56af05b1576315e4e54396d4d0622f530ff4c92f8bd2c8b96d270f12f988938882465b3910311c0881aa852e5aff1192689326a499361e9d4cb4df30b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_115 : CheckedBlock 0x34000040011000000000000000000000 0x200000000000000000000000bfff510480000000000000000000000 :=
  ⟨chk 9 8 15 0x1f407e5f9baac9b1261e499a3d569710b2af335587929d26af0ca21271a8896c350912d4cc3e7a1266513c9f956830ee24cbe2128117e1b5b21a499fea799a8c27f210ab84cc67a0ca718a83fd0629d273b13663a1c918e20aa7d57aae6607f98c242acb4c2e6a5867b0f4c96516538d4421ce2550819b8e208f40aac3ada49f89fd966671219943193d26e559fc3c1c52ba883ea3495d44ab1513146c25471115e1342ae7b6d4184bb14438c555d6c1f6661ac3bccd568351855b142c27d55d6c3e94628d56834c855df42672384d549f95b24648ceb33aac8498933559fe2db7d123acdd42670d4d84bccd561fd327537cb4134ff4396d37848e5b0d15e9d21628d0e4f13fb0bfd061335b2a287aaa257093191f330afabc2d573538c1c29c53a6c43d370b3187323caf09bc5ce62644ce42450c70bbe9334849b8e317b2a6cde204135337d0418aa236549b044198e10f51c344fe2254d0f538328e31147b1c43d8f0b3193322f032ea43e22c72a64ce1e11e71121b1a67116391781a9c6384907363c5d1a1f43e9cd32af37886ac23f2648ba66086b2cec4b6eb179f89fa3d1aa322e0f33b234fe212c5235470f4984552d7f9ac3eaaa3b87747ccc26447c56662668f90abc41838932513b857eb73322e2649e42d07432f88d1dc4989e97d332d09ecbcef095188accd5f0f1fe3e9118791148b1d56cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_116 : CheckedBlock 0x24000040011000000000000000000000 0x200000000000000000000001bfff510480000000000000000000000 :=
  ⟨chk 8 8 13 0x4dc6592d32c44b1e1f1909bb0657092625859615f234949190f9ba6613351820c14c4ff2b0e24ae66af31e124d463935a1b2c55a5c49b061f1127e27e892931565891aac99ad63610eb523c2d51f1592851ccc92da582236b511b9f93f60d444b5465598228c23d56608519568f5ad96373318220e60d867f15ac8ab12e8388965cf4b089fd860e1570721ecb28da4063aac55d84e30799cb66a126cb27f471830b13f3881d65a4feea716593b0a39dc85824864b15217358c8ab0939f88f55a648784cea3214fecaa31462930f49b04998b543957070519268724b3b9f832d564988f4fd47258b88f27eb590c5622ff (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_117 : CheckedBlock 0x24000040001000000000000000000000 0x200000000000000000000000bfff510490000000000000000000000 :=
  ⟨chk 8 11 12 0x42c2658b2110b62a0e2350b8ac444b4c60f28144487afd3220c4c8f30926691a2315222043319c5224bb1d9621623e6711499311e43cc2c909311027985a653a26755024d33393cc9c12f2365c5426645a6b07938cb8ad449383cc9d32658cba8a044e6ca32c465324d9990919684e04c6126408af9cb2c54e664cd2e26691a5d9648d46710cbb1a1299aac841d6d20caa321e1276b4b932cbb08909d443c9a4855126443d2663b49448798e51445da4c665388af267458cc458af9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_118 : CheckedBlock 0x24000214001000000000000000000000 0x200000000000000000000000bfff540000000000000000000000000 :=
  ⟨chk 8 8 13 0x2367520e99122579fe29e23b3787c2d26cb0812321ff3f5b6a2222f9a29d452a661e2569305157a9388be6132f0c34c86f49853a6494a12939789cc1c8ebe50215a813fc3899693a89e443e5e43d021b51b0b28dabec3013587078ea04889f246d3eff4284750f61c1d328721e23a4f623154f88ebe5118689c83ac3df24765219c8ea525f2451186a4c3888b09e8332a7e5e2370745486be49f84f97d1b4290f1161831c5448911619ac489114fc4461af943929277154fccdfea3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_119 : CheckedBlock 0x24000014001000000000000000000000 0x200000000000000000000000bfff740000000000000000000000000 :=
  ⟨chk 9 9 14 0x2ca8711d9c93d47623152230715a1e5f2094c34e30707139ab5260833692348cbc1c652b14f86d2225f8fa850da42b2d561473d30c2b6ce4bc36cf6227306d388a79eadb2b4356b090de4993940894c5c46d8649c76a223a2524a61a9338c1c8b82163b513e47ca053ecb5888ba2c4589f61c6c206b64dc1d7e0fec309f4a43fa86467304e4e2938394a13f29296371d0939c94a075a2c249113eb191c354703017f0394c1ec227c7517538892186813ad844993ea10a330d264f8bf0a306b65cf6c29f48a942fca3102c3b8c54143bad8465cf6365c46194613e9165857a7c28edac338d867f07050a8a2eb6152ca67f198b865c1c52a442be5283cbc252af839e445a1a22c45a8556bf85819c8a9327c1cd3e1cd272f18630c30e372f39a1c438c3b0845252c31229f32894c6c516132f39a8c8d89f4589304941926715791b1568b4389fd6c9794f8d8659fca4b690f55d25464fcb6aca711299fce4b6957495f84ccd7371964f89357c345184fa45971b048b2ec2049578ab8d8af15f61369ac8da8e1b5b094d861a5c430d37948cb4de2f6132cfe7aa511b236cb528852950e236c32921873f218a78dcac8da8a9489f55c5d4611ba4ccc4886f42ce3295fc5622fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_120 : CheckedBlock 0x24000010011000000000000000000000 0x200000000000000000000000bfff544000000000000000000000000 :=
  ⟨chk 9 10 14 0x1119e9d452a3a23d46214fe2921fcafaecf6231722e5188ba0c41841ad62f5b4288d2d65228d4a4742a61362e859ed4416a92c76a3298387f9d420c2150665ad94e083436bb3d88c5d82c70fe545f245c46cc67f4a93b2624c4f916a961a182950d20bf1b11e9598a148d98228c254e30712ac116c34418a3c5d1e22e86c6d468d63c5423c43842b2c8dc467aa352832d0b1d0ab9ea3b07a891111a83a4a23622798a91115e8519626d867d133319512a68f9d8659268f4542163610b617ccf62f1d2930d6083e92a850a7c6e2e53a8c518c18aa1622aa353b0d8f0f0f9af87563895208c721e63be6f246c18c146873cd956b1107588b06622467f31c558c71d582222ab14b5798f257cc2c31df2304833d3e87cdd4930b5948af40adc7ca8c638b70e45187223cf33d98c441468f5a8ca85468b5262f92627cb061b09087252057d664b29528cb24b157cdb51a4a4988b7bac249db061a31c63da431e9f51065a0ef9a89fc3e6a231d829f1965444fbe492ced833329e2a21fe87758b84ab044298c8d3e58f1524a32ca1871a3c6e2a0fe950cb612a325065a887db49462ea9f2d2bac6d6a7183ca63b03 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_121 : CheckedBlock 0x2024000010001800000000000000000000 0x200000000000000000000000bfff544010000000000000000000000 :=
  ⟨chk 9 10 13 0x2bc0c68fafb4c60b1c1a6c11a68faf84457b2b02f51f6192be423ebf159bc2431e22444b0c9582fd19634cda32c9c9b62a4e431c45f208f31c556a31c8bbe4fb0f0a2af5f215a95a4d5e4aca2b043abe5a6086d2667117e86192b699b4c11454cd2628a7569be61f2f24a49492cc62a2f486ce5822f539047c562243c3184cc3c47c444a7d60d2417a87c4484b2df213243df27d60d84848f91a65118e654790f608bd4e4868d354e224d65cc67a34c24e1e12984cada66d48c45d39879fac108d698c1abe12f9979e47fabe1275f93860b0d8e24ac126f3d0e657d1e94c9c61b1e12016e723f60b1c638cf2722a45499a5831c9ca9c941f28d92863b0431e0e4e31e2b39afa3c7c9314d5163e47c89947cdd2984cbda62644ada64458e6d06f9ba2e23d8f1522e11f3930d8ec11659c88f9e823c47dc447c26733d69be61e95 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_122 : CheckedBlock 0x40024000010001800000000000000000000 0x200000000000000000000200bfff544010000000000000000000000 :=
  ⟨chk 9 8 14 0x60be440a344e6a260de48e8c72b75f08d47cee234910211b115a88eb057b3116a2229f1a6b72228d98994919f26088ece4c1989048b9179d8c145d261028d6185e88f17a43ccc44889833119430662419e9e41a6b5479233f55a43d0306d8ea1ed35b85bb0cff17f2d5398d87fc6e631da58b521e43da6b79ea1c23b171fe63c455a1170334d6e3fc9cc3418e721cc933cc758223b1b4944682b5873f8d89fab48db0dfe1ff1b4e63b3113925269a356ea11f23e4ea3fd178eb06b230c18f316188d11b63b0e72ff0e29c95f6092b4a44e6073b98c7696234c71a6cb0f969adc888186633f9bdf2524f93aa3ac19ea54424fe1b4c311f1d4995f18e31c3c90ccb3b18f17348c14346d3a88bcc47f9d43064626cc77fd94408492060612a7524d82f92a245eb23f50e117a5a3d271d0fe4990e4c47fc6c1029b609feb223b310a47f90c8b8818eb0696c356923237173fc2b6467fd9445cd222e43086b7318d31ff1b43c756a2847f123063cc62e18f17a4cfcff8d84e6628727298b0c48ebf093f97c3f56e4e4fd61911849171ff31222951fe618c731a86363f44e6962d081a591184b0c9c986c7329b51aa3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_123 : CheckedBlock 0x24000010001800000000000000000000 0x200000000000000000004200bfff544010000000000000000000000 :=
  ⟨chk 9 9 15 0xff0a3638adcbec223d2b848a9b2cb5a8c518a184cd46189f146c3b8b4e36236c3061a8e2e50a35fb110ff51821d1b116988d8a2a3586a328a4ab4c8e98eb5878a1142bd12f9589faf9324d8484be729ac3c32ec213f51b1e37170c730e1eff18e54c63cae1225e56e37099a8b569c44db3148c0fd61a644c8e74988831cc70f8e861c743188f12c44f209fa8c44498639b53f09041a7e2e27e2206f26a4e1e795e843cdf110de3e83ea66ca424ea3309918e758b81469351888c718f1187a12c3047a5e98a66362bf0d21b310bdcc61a30d8e6d87c752ac10955b92f4ed82272a316e4ed964bccb0fa37ade722dc8728a9ca3622d30d337a5622f618685b8f27d08f37a563ac1878aea851115e2349fd16bf610b714617d6f5f69834d6e951467515ebd60cac2568f2710d698f21a64b08f43d4ebe0939fb057b2f84be44ec9dd9c31dff3d13e43486abd2621c7ea4d7a3f6772f8890314781ce51b13b21f5f9ec4431a22146c78dbfe6211e4faf428d6a6d13e564acc267f0391886ce486898c3676ad25e3caf44bc795ea7c436762f49fa3c56c365e1cc31cdb3d2b46395a794fc442f50d97a0608f5e9cc7f206794fc8c2df5d988bda8a5e4e48ea8e1eff6084dcbc51bfc51b1c17a939784fd7c4368a1272f9eaf58263c2421a954993b21d3ed30ad4a88751c0df333051cf6362446184fa4c51b0cbf61186489d4a17e8c327b7527ad318697897d867b091862851a30cb2c265e28461ab546fd888a37f8235462351d69c6c27e6598e8d11d23b25a8d662f0316a2451a4bd7b0921227f3d13d9fcbe2245c4ab0c7f986a315127ea38bc0d09095cbe7a8eb4e366d9882054646d3eb50a346cda46c2451aa311acb2f95e4fc0e4729 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_124 : CheckedBlock 0x2024000010001000000000000000000000 0x200000000000000000000000bfff544010800000000000000000000 :=
  ⟨chk 9 9 15 0x31c45b4c63911a78959a6446aa94cdd5f0929e22a810c15ba0c456233357bf455852c9452bf5363e4c13ec3c22da60af408af2ae1375dc69366f6b4a6122bd070b745b05fb2f15e22d5a2b456b1c45622fd4d9e445833bfcab638c122da69510721a9b63863156c78789b2bc8b25e45455d2667117eafc4d84e52aad7c89ca6c4a88b27d4b3b8690724af9939170799ecdd0d5784fccc268c14ab0d8e2545bc545b8a592c5c4ae725b8cb31895a729b61b061e0da3044558359c68639d6ba95091a3df263afc30488cd447cae62047cde575f8a8af1961e6666392723d835f7ccf612444958c788c542669157c1c43e562932b52b044d986608c11828ac467a7921a435824353661afdfa7f07cc24191afcad1e3f60f3357818d1f4f2bc47a9e24a8f2672b57c25a622257e722bf3952a3c698d31a6a547b2e1e05ebe666af2565158211ebd7cb4c22e66fd12b6988d2b5f2156f91823e66f2b9c87cb4d970f9788bb0c45e2a698f984abc2f51e0bd478ff374362a3e43e66e87c46122568ac44c17e90f19657a0c3e442cad5e1117cc244fa0d7a8f69cf42f5f2305fa3e4305379ccacbd8789f1f23053e8f21a3e460cccb68369cbcf249d0f24e45cb74793949e1b150ee434de24a8f2770d6089497c879320d62dcac6e8f5b897c2417ce70f61b4d2a93 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_125 : CheckedBlock 0x40024000010001002000000000000000000 0x200000000000000000000200bfff544010800000000000000000000 :=
  ⟨chk 8 8 13 0x22e48e7e11f2399abc9d88f5280e74995c45fb0f08f5b98626f477c8a4c463ad31f294a620a89c57af94758223c8123a2f5f2c123b3111e32847b4c57873338d34cd1e599b95f43d57119e9e48e90f4356e21a7c986ad21eb7a591d267117e88f30c43c8f3e57ab769a1c30cfea28ad08b1d478f98688e91da8adc608c141d86734360620e81ca40da4690e8fa3886b0676f969a54476622120e65f61a354245c9ca0423b518b91d9c9b427e530756827ccbb8c5c9f93fbac45fa4a494a548889f94b0c27d0f4fe22435f33b69848ecaad07f13922a3e3a1c54a030e1323afa2e7f14bc8a0450a3d5b370f99d8f98bc3582a3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_126 : CheckedBlock 0x40024000010001000000000000000000000 0x200000000000000000000200bfff544010802000000000000000000 :=
  ⟨chk 9 10 17 0x9b43c8c136c131d5a3061aff05fa152918f118b8c77f894d4450a14848c794c9463c46da4252516e28cc7119e85164b0918e46d0a18f5992c5c31e62ff10e31e92164c78b8832fd2311c4825286ade132318effb2850a1451c4428cb788cf42dca388bf4a89fa212a388d94da22c88a8d4a8d15a214a54d89b0cab732c26d827921e7a2d4850b791c24a515ac151a7c2b606086cfe76a360860df456c9415a63dd53dbd89b18f5b18e2927e432060da56a1d8f7bacc6c16f252b6067eca62e4fc56a4b1715ac70acd7e7e2b2a38ba1ac17f82933f94bf452652bf025583719f89b4ee1e1fb7112a529fb178d81354a9b21c9563cf622c3030d5a8dc0c2855a28d392549d895a382ca8cdaad81ca6a25440950a798d2b7dbdc6e2ec110e21d37999174189515b2b50f1b12ac161b1c9d895568bfdd5470b7a8c1e522b3438dc0e6213143a545f96d61d2499a3621cc363cae231d2462864dd86ad1365097f11638cb204519174ee96284a8a055b3717ec78189512a410c352b1c18631bfd2a2949b1d27216d9dce54b0d0a3af86192a254c64d18f1d14656c919c6724e63a2d9d8a8c762e544c7146ff3aab582f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_127 : CheckedBlock 0x24000010001000000000000000000000 0x200000000000000000004200bfff544010800000000000000000000 :=
  ⟨chk 7 9 10 0xa551c340bd99cfe5e11e6d3c9331464ae5f0769c2415aa39f93383850a8c51656ad9c850c56d1ce70704ada4a383ce63a27cb71472513e28cad39c1c4f8acc8e4b458bc0c4895a1c427d1e5f15a75b08c35084bcd6af15aa3888a4c9c97a062dac351c5e0e0c3a589f30e7f171462bd2f41a444588b979461653885e9c6932f99c454afd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_128 : CheckedBlock 0x34000204001000000000000000000000 0x200000000000000000000000bfff550000000000000000000000000 :=
  ⟨chk 9 7 13 0xa2995333526e3998c4ce5eff0c7bf81f623214ca1c1c50b12f85a2d82bf2424ce22223370cb0d4984ce221043a97d2665978751432233732ccdfea31265f813a9993ce465c54f209d87a6445b2d022329d155584f31d18e4a48cbfe5ea313a23b294982675d389e5ff0726e4765e4dcc74f836a4c499e40bf4b49a8dfecb908c718e3d11d2a69ed54cb2114627a639fea332c56221167f9955f27a3ff1aaf8833684de5e4dc8eccdff21ae9d44b9fe1bd2621a63a7cff5190b18e9f5fcec7faea2326f2fd3a9960a94879614468a1272913f49bfe42252515fe4a424eb621c97a7bfe0f2104fcf6427f838cbd21a2c45322671114588cbc22b29389e4104792a673979114f89f12fa594b9f8b0cf4a593f5d9c4f2937fc8596bd10f8e9352961a10f40a1c474bf879554f6429909f9e90f8ea1a243377fa8e224854313f9089fa8cbf5b153959398e91da390911e52147290ff9fc86b6bf9c60ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_129 : CheckedBlock 0x234000004001000000000000000000000 0x200000000000000000000000bfff750000000000000000000000000 :=
  ⟨chk 9 8 13 0x27a27b239b86923a9939b0c23a65938424cb239ba7c5f8bf4f8bf28c1e53a4ae52242795381027990d966ec39cab4aba6e2b3158b92609b3786f49d0d62474bf18ea318e22d7e31d47394fb0425d7a58857c84b14092114eb110f4c88ba19be2e45c4f6422f46095f9fcf6c3231394f5179090926441d8563290da06d578af8bd8642465628111d4548eb05624f44a6b73728e48583438bb1d3e0b1b0c8c519632914651ca34b9cc4f8ad3c9628161b2c196c2368a3a7d82051d463ac304fa537d2a3558e9944ce42bd24222e9d8e8b1a38a8a8c27391aac849089ac855b0994db4e226a9d13eab97a411dc459824d5212f44cc74d617a1fc4fa2d7e6b0858e9948379057a04c7c784f98f55908bb30cf2116652044fb057e31c31cca9f049a8652c35197c09f49c84aad463a30eae27c94c744993e1e5869db68458a2a7527215e9c6b65144fb1c31d3eb124651a5c1031727b2390856db4bd949e428e2e1179fa8d8648448e421f5462467f58ca4c74f9959707 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_130 : CheckedBlock 0x34000004001000000000000000000000 0x200000000000000000000020bfff750000000000000000000000000 :=
  ⟨chk 9 9 14 0x53e67112864cc99b06229f11d14acb0895eaa22f55f378889f50c13a4dabe675383aac6593d8882acce418a39ec4666146a998c15735ae89a84ecd50aabadcce0eff042a32ff5182949f9fa8e0e2ac4f97627cb6a3a81add641135b388a36589f60a96862f441cf6231721a474bd56824dff21126126ff90af59605ecfe66ff0af9ff338e8ff51aae2221b1913a2fc5b7d2660aa7150c7428e467f841a6ebe464ab939869fe3f1fe4e61a639d89b10d32a8c3e9e62ea51fe28c6f146ff3e8650caa55461ab160827e6e27f3d16288cedfe09f32cfcc152a8c568b14e451851ac6af3b6089f4fd0b13f476588ea0c55b2ca2cdc2f5433d88ccc8e821d76bd5680fa554fac59645d3f266ff08ba727d9fa954628c51ac499a1628d279d8ad147272f650c762e9f60d0d8f1513a4fd117f8a12233d0cb7fc857a24c7f9e424ea21ff5151d2c88932222a751cf47f94341d3b216193d2644393dafc1c2731db091d4447f9e6a2a3558810409e6c2586425a616275273d0b09949d85ce4378834094324c99bfe3a1073fe768bd461ab160865c2c6583ca6d8263111449437f8909e50ea30cb4191121d46b10873fd5a83858a24a8a1e22bd121528af15f1d22e8ea8e220a393a6671242429475b838909213ca5c243634dcd6444224cb5f99a8d96ab63c3c42a1a5e8bd4984ecbc286472122286ac53e0ea6b12313391d5499ca47938c1c999554fb2d5617e711470d2224a55a42d96bd256a18a70a3b3c8e7e29c2ae23218789097c9aa570f83b0d764f4142753692110656a8e6e73099cf4a2195394cc344ca749ea1ab160888af427b27608c132e169f12144850ce511519632533311199a164851151a249765aad8f09 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_131 : CheckedBlock 0xa4000004001000000000000000000000 0x200000000000000000000001bfff550000000000000000000000000 :=
  ⟨chk 9 8 14 0x2662ad467114628ee2cb08aa7d964f48725b4351c6c253494c897a8d966089fcbd86304bd1622f55b298a8cb12d8eb05151962c52b608993065f0b87860cac608c196899142ad5ed642150614a99524cb69cd42c458a8cad6394909f23cfca492f9f8cba5d1da7298dc6456820d3e32e8abd9f94a12e2fd3f450995fb0ca56988eac5820b15e85e8b1afcce7b3f0c317ac794c5e2a474b1266a4c544d63a475865e8bd454519358b97b3f9e91d112225962671d51b1cc158d4460869af61617f354bd874587c445457a4fc142678bc458630c99222ad92e8aac44b54a888bd08891144cf5873f111264cb9ea9636bb8793312640915a49e52d23b1109b1cd324753e171a8a4e1e475198aac5821968898c6594a83af44490751899b048893360a8d4a044c6e66ad5ec7405538c1e5221502122cb276184c63a91b99a8d4a0e30723658d06cb5ea7c03ca5eda7183855c6d062ac27d128365888cecc19d49d8654b4eb3326a88a1c0bf2d9983cc1ebeab51ac58e4b51126a26511998518dc4594cbc6587522216c5f8dccd469f1823a8710878da747504fa0e6e1327d8da22651324cd8279b48a7a972996c745d92624c0c73f97cec4665e43ef654c25eb72fa7a9425e9f074c8319270712f4b89383e441131b4f9c4474ce0d69797cdd5a0bf5327e8e93f97838cbcf29327d96bd09928e6e25c2f6b35b838a3297291464fe529311d2d53224d5b5b979290f299106bb8db0da721 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_132 : CheckedBlock 0x24000006001000000000000000000000 0x200000000000000000000009bfff550000000000000000000000000 :=
  ⟨chk 9 9 15 0xcb17f0720e5469e4544eaa6bb87843546a50a1a055b15129388a9a5b2f29e4d4439ae5e61adc1da627451ce49e89fa9c6c456730f1293888d92d4f4eb23ad84fc8d96204cb0a327e475b30c1e0613a7f46d1556452d4b2f1762eeb62ed2f9cc1dfb21196297297e94a91c6428cfe41c14b1b5dc3c4e89f8ff1b153a4cb54a096a96371dc78ab1324b54a4b496a0f1d94c6eb2fd09f658a7d1467838cb17e4fc1d3a0febf0ce29c26aadb6c8cfe810fe5fa7637039089fc0c94a42fd8cc5c22ad315a65c3e321fa2b57aa12c6130b17e838811028aa7a7f9f841d941c50e4cab61248490cac45e367f13d2f4e73f0a1242bd4f67f0913241d5641c9e94b1b90c3d7612b51e531b12113d86909a4cbe375b2ae43c87a8ec61947f0ca45cfebf8da948b8a343c51c5ec613e53d461f57f1727b2b8dc5486821ce30d15b27a04862fce621e561963e8bec5cfe52484cbce7290654c89e9954b0d518c8d152b4561e2ab3d0855aa428ca049ea424654a990a3538a190c5c4b97e4644849e8143af4b28a11c41fefa8c942590e22855a814384fa5c38a1ca99fd7e1fc53a5e7351ca6373f7e90f1322654f3f053a05079fd4c4c8a1099aaa9eb72f107908991332187887c1c83cac4cd9440a6e9b29e5e6b10a43cbd4c849c3c436fe8510f83a65028704ba66362650a17a714384392f1b22b0b0ce21b3f4d9ad02bf07d4c8a58687d0639b83898d12a50e29932a8da711 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_133 : CheckedBlock 0x24000004001000000000000000000000 0x200000000000000000000009bfff552000000000000000000000000 :=
  ⟨chk 9 10 18 0x4348892918c4a666af65b1c12da4b063a30460c76230f15725255c8d964449ea5ac19580fa9f44b2d8f0903cb2d8e056abe860ad44a2b4387c743791541b1c5d91511658dd59607157d4c9b8382f81e6527157c1d262644c9426515a22b5165b1d3f0327e2ab158ea5223a795291b2da24ecb2918e22c3cabcde15e7949c771e41c9b8a5a7c74237818ea7e09357a265e8ad56b2fd9087ea8640d3e40c51652fd49cfc90c8e32424578c78b84fcc78bd54d72122ebf0a395b3f63a1c1126565923069da47e88b56a866653d4c5284ca0e7e918c78b8c783832a2c30a660aa7141b1d966b908459c48da672134c20e8e56b1d0e34cad1166394718f33699c57e9f22a2571523699bf53d439153f57e4dc9bd247ea0e34cbbaca84639331fb3b236838fb5355a4631c4cebe3f5071f6a6ab48c660cb99b1c49b4d3f6990c7422c2ac9335abc556422ac8dd569297232a4a94aa91ba48aad4e8e23359126266334999959143751434594cfdfa2a7550cb09065ad8ad2957e9f1194ca1da72f05588321248a253ecb63ac62215a196ad8ac646997e2c458cae2a266af25e52666bf7ec4488897c459631d5a1622b5432717d9a94594c452e2ee4644529162cb8ac2616bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_134 : CheckedBlock 0x34000201001000000000000000000000 0x200000000000000000000000bfff554000000000000000000000000 :=
  ⟨chk 9 9 13 0x23cb2af44793d5ea4c951033c8256be510852096522213a4d878a4fa995b85ba7c86a233f16e8e87d2862214681276af0f6192f99a9c27a790eaa5099cb676436f2952688e9c44788f3382aa3d06795e841d84618ea952fc4b57e2c35f90a731d12a11e23d169f5fced3a4ed2123a28e8f3e8951460ca8f4a98ebeb70fa3a89bc76be09f9e90d5199676c353c542f51e32327a7853a4f6522a96a961e0ea4f49ccb532a524a19612bd9790d45486a1f2f093b0a72214c74f95f14b91868a187849af4a7ccc5e8c30f8acf4f24b447831a3cde930ca96adc4de1e14796bfe4a53cabc3e56c34a836a7c31d1e1bc8f5b88f1328b4fa757f0b02161e9d4c8999087f98c419fe994a854e428311d3ca142f8499d53a8684fe0e937fa55860de832dcbf4343789ca552625a9545bfd4a11f2730c49e6620d0d04d1965549a3e7a7915347854d069d6188b23c23e9f337fc857abb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_135 : CheckedBlock 0x234000001001000000000000000000000 0x200000000000000000000000bfff754000000000000000000000000 :=
  ⟨chk 9 9 14 0x8308a713caf4968579d55a14724721b09e57b372464dd3e10f61a8c8b8cb218a9214e40de6b5ea3c9d8b2a667249c4fd86a192cdc6182048bd664a794fb1c22e8f284f20811031d87b0cfa14491a12650c723cda8a9e57b619ea9c63816d1e27d2763d463a31e5a55cc7246abc852524a4958e0de510a7479c463af446527479f6c31d24631e772d99961254a892d8e9f424b234783eb1e3251c228fa8f3caf62a0d65ba3c2ae6f10a5ede51e73121619690fa4192cdc1bca211e655e837994810650b66f8b96e8f3ed84104fa41857e8e833794614f1720c1951ea5106bd4f89761b1e7ab10b2c8cde29e8f4f89cced238a840de43acb4b8925968bdb09967a22c41ceac34a8b726d7e13f91a3c2465b9fc546193e4557a454ca1374320e335113e3988342841c852517b6132cf49d9178390726445cca27725b7de67b2d58a7450c5886b9ec8d7a0b648cf2bd4996e45cababe4867a2433d8baf4246795ea4c37841a652ab7a993d30c4b5624267b4712611e6558c5c9e9865f91d1332da4b190909be4623c83496326558d8461850a4d2a1268f2ae50e1e6f589175fd4d3abb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_136 : CheckedBlock 0x1034000001001000000000000000000000 0x200000000000000000000020bfff754000000000000000000000000 :=
  ⟨chk 7 9 12 0xda2d063a0c638c738cb5627d186ad08f4a8958685bcf40feb750d9430e7a2673d928b75f832de5637d4e8a329c5183ea8e2a5dadc2567a28c51a9cbb9289590b0c4a89586851adc653eac4c75f21a2143eac65a27a2749eb0efa65b0a641c4ad35946274908c72765a715889e95b550939ea424f84ea56bea10b141ee32d619d443c5dadea60826911e28b0bb8994d609f4f6f26564562bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_137 : CheckedBlock 0x8034000001001000000000000000000000 0x200000000000000000000120bfff754000000000000000000000000 :=
  ⟨chk 9 9 14 0x23a550939fbfc20c1e51e93a188f4adfebd09d90886a54c650cde45d5322f0d41adc3a92d5894310749a0e4244495ce5fe45e1ac31264bc2d27441a146f5b84464210a995b840a7e67abd4cab9973b12618f2188c5d8629c3f863d0cb6444a55198c8b963318969fea60aa6551adc4d82de6e7d5192d204a1a74fe4851111d40d5d4ec3102545074e8bdbc9794a92d2c30d20a4d6220c9d1399084aa768618ca795d4c8e853963534eb0c8891d30e87175dcf44756253883ac57a2c42650aa721abd9789d4b4868bb8eaf4b492f96ac5ff331465d90d306bd91d518a7419f5620fe2c5455dd0cde267392f425a2daba8dfe15190c744ece44766f1123a23e222044e9219bc7687172b2566861974f2722f6b3438ebfd262ec9312a3fd5f3e91d8ba8c5e90d24e63af88f2042f66f118ba0d6e25c4a93b869fc8684aa96435f052ced599687d14ec72322862e9d90a0c21479508a70a1aed42751fe50c818b8816388f1e0b11e4fb6152c75871526632e8a28b3d050ce45c673379ecaca2c66222c44aab4a897d32d62bd2be57ece2af3795a4f3d8a83a95952cf44dd86a187fac65ecb13d4bd322b2a59dce65b0b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_138 : CheckedBlock 0x40034000021001000000000000000000000 0x200000000000000000000920bfff754000000000000000000000000 :=
  ⟨chk 7 8 9 0x11d0ea790ea3c842b1e42ad0c74f92a2561a146632e245d1e6f3eac4868ea1d52a0ea970ea9551b0c31e7a1ff2d4aa3a18e9704132816c828f41ac4fa2673945e1aa5143908c718e24717106b138946aa107332767f92341c84758c849a9c91923908859cc8f99a5c7f8ff498ff0de5b47aecf2bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_139 : CheckedBlock 0x40034000001001000000000000000000000 0x200000000000000000000920bfff774000000000000000000000000 :=
  ⟨chk 9 8 16 0x13b20c5dc8c5dbfc2c2a37fa1625aff5d98c5797618c86aee1623ca37fac4579452568f5d847ac61611ebb7faf44ad1e17b21a29370a2c84bb31c8d060fe950fe589f546b713f4e84fd069d27eff5d8c714ebd12a5edd41624dcff239fa0c4aef64dd8f1d4b8ff474750ff8ea5d46c30a3c9d3e3fd3d1feb128e9ba7e6631c791863feb2a18e8c31fe8e91d53eaec716f49828e33512a3214fc9e763fcc70931fec3569045642deff213f8c75896b5f44fb1e7a242a14ea0c3fd46938a113e5f9fcb163c762e1075b28a1bc8f91aec4188f20d262468f5d9e44d8821e4bb31ce2b15e84188ca75629f099a7d065fb1c2dc4ab0cfa102c356818d367d58a8c20d3a48cb711ebda2aeebf43061841529f49b9c65a4fcb7186ad5092115a9b023d3b235dadc7f98ec31025b8284fac363886a7cc716e27ec2a30ff3c98ec33f8ff5d98ebe133a79214cdff950869e463ab2b8cb4e21ff2d09aaac3486a4c9dc8a94a594663b0e77392fa2944918f1718e5f8650a57f9fd2b719689fc655913f2ff5f22dc49192161c5c4866e242a761831cdca32e29b58d949fa323fcf2146b70ca8358a948c962146a1619d418f3f5084148c7952cf430c9dbfeb218651ec73d3fc9db1ee32d3e80b161b1ebf6d0a2968b129507171425d858aec63b0c48ca1c5d873f0c758921a1a7d0658458d9666754e8268bf40c643f9e4566865f855519d41f54220451bfcf228d5b3ab0d5a041a862e29e761659dc64d721063d1ce21367d09e58506718cac423dfe11f3db09591268f1619f95999bfe42795ec94588a51f4ad408ad2158e494b6ce5fe30c5f986ad0b8a0cea574399ff593caf54311 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_140 : CheckedBlock 0x34000001001000000000000000000000 0x200000000000000000004920bfff754000000000000000000000000 :=
  ⟨chk 5 8 7 0xbd186a9c9419420cf3175ec4408132a962e54c4088337c5ec2b124a5462241c58a8dff33 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_141 : CheckedBlock 0x24000001411000000000000000000000 0x200000000000000000000001bfff554000000000000000000000000 :=
  ⟨chk 9 11 15 0x454a380f5066faab1ca386f6381bc5b4ea4e1e2ed238dda431ea213a9387c649b883c1883618bb46e46115254bd272124a8d881a3c9f30c23c544de9f81a2a836393d4561e4c52543e3246c9b90fa9a3c3ca6e930f31590d64418ea063d1e4b0932c2c2ec5d8bb1ed6666177338a879049d96a28ab0e1e30cc72630f063d264a98c54496baa8a1e1d523123a490f3c9c62b598c849c3c1cc9f8debb8dccc47847aecf227725277498cc5642ff22e0eac78183ff2b518d93354492855a8c0c7fa2e24cab0f3c8a8c6c49c3ca8a2a1c51587b0eaa09338bfc2ee373313a13a8f2668338944499591762ed3a44a4cde43c8ad255961d5426e8f37839d4c554990f151266349f51ebb7f8236a72acf47fc558679909314cc262bbb2931c68933fcee1437fe372b510abd1d8e4c498aec63a1ec3a8c0e331d092909518e820d8e893a844b1c8dcf43ec54137494088d9bc2926f4dd1d123daa95d075aeccc6388999d441d6161f41e8fa8107a89a8c3e3230d3306f26a668912e27d961334fa0c0f6ba893a81667a11e59b69542264263d76a31b11e2266608a7fa2643150409850618e891187715481ad8448ab1d1ec3cf207a7fccc9e89eb1e63091550b33d2a827d973309f26633a889f31cea83aec6c9e90b4190b61c3ccb11 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_142 : CheckedBlock 0x24000001401000001000000000000000 0x200000000000000000000001bfff554010000000000000000000000 :=
  ⟨chk 9 10 15 0x1032471b12646eab210a71377e9069390c5443c1bed31b34a32151479bd2546e42bb11b90824d8611e650dec69340ce930d28f1f9b6a62c31b99c85760459471a13ba4c5e4a1a6af218abfc878a2c3e5e4cc92a5f0f8cc2c4986d0c736d6d9612640853a7d1f218a83988f49c84134a8c851e6910f418e6c35d921061c6e324dc9bc9423cdb1b047d84d33390aec57487b0e6234c4f196a58a113e62c3025a3d766990c55ff592a618f0f0c787a5d8646c95a85fe29f0342c2ee371721e54d0f8da9e7a43e5e1434ce1ebb1130b4be3246c8dccc49823d26a7d266e41dff1512626f4324d1e4558608f576373111e98c544dc1a66f47a2eaf337faee431d2de10ea230d76312a1217458789f16c6f20485a2c556565dea226775a4cdc1bca72dc6e2a21a37d150f04598cfdbb90d27c87d4cdf33196a29450e74910da4e35fb0b9788da7c87b0c186c726b234913e112ff2184fa5ecb37ccc34d8611e44a4c9d9be6e4ec23ca149ddc6993dff152a21426f26eff8e844a4c448ff8aaa67361aee4311 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_143 : CheckedBlock 0x24000001401000000000000000000000 0x200000000000000000000001bfff554010000001000000000000000 :=
  ⟨chk 9 10 14 0x1431d22e3fc9763917142ff1fe43ada7446c61c3c5bc762e30d2310c11eda298889fc5c27f17619272c33f9192e2aa7031d4dfe5dc1be2e7fcc5371173fe7e9b92430e222dca99be2e23dfe6d8d88b0c38ba7434d16ff1163fd3620cea4449b31dec0df538b9de1e0a15b87d61c444196e474de1118d96f5330e1f179e89fa46a10a191c5c8b9431d1fe1bc50e467541b0e2abb1022062a18e2669d13a6592c26160c7418ca9f081858752d895c2ccb0915e1644fc6ca4a04a3158881369fa2865848399498d8ca3f6331199a9c14999c45fa22c4da044091148d074f045a3e6719111515a72b84c2e5e29ebb13748e2a53d77552364fcaf14826a0431d863a9462a0eb1d012324cdcde898eadc448e6c35dc44131459bc73a989fa3c4dcdda60e20de5251e9d8dd9422d766391d48d2e23b5706f24aa4a3d3b1b20f4b28da422d4e0a7b09a5761258dd94116a78da7ed265999595848b1c475277198abfe426b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_144 : CheckedBlock 0x10024000001001000000000000000000000 0x200000000000000000000001bfff554400000000000000000000000 :=
  ⟨chk 9 9 15 0x3ea3a2fc8e9d4f33342c34a3b150afcce7a63899cdc9331d1d878638eb3d848a345c4ccf315146242730bb399bebe485331d435feb1069c3e16588bb1a747478fd0fa81162144d642c3a8fd2c9acca42c85995037b0d38ad1e6e7f91512a7faec2c51523aa131a8c53946d38d8d3554479f4b2bf48ec3c5191eaaac43febe46e869b83aa254f48c4ca3e7abb1497e89b829afd5434a84fb15908a8aec46d631509f8abf414f211473728b2f1154191e16ca332ac61e2ec8317641a1428c449f6aab18dcf62e2ec5dbf4588aabf67a28c1967a19546b12ee2f1b86adc136a13e8378ca89112ad409551febb5290f22a43c27b498acde5690a0469c344090f5890f85858c749523aad2aaa58ab1e762143c8a3b2a04ae8a70c70ca1e6ba7f41c6c0ca8541c3e7ab10d212a511e4fe575fe7e8ff87aec176a11fea33e95a28c195475b409555891b0ca194fa18f59a1cf48dbf54b158b821636b10813c8951fa659890f1027d236136436d065b2bf4521e487995620a21f4f2735dcf4879fe86c2d32c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_145 : CheckedBlock 0x24000001001000000000000000000000 0x200000000000000000001001bfff554400000000000000000000000 :=
  ⟨chk 9 9 16 0x194c704d9fd1932aec698d34a887a5a838b845e5b0f09ca54fd3fb1d870b04e943314a8d35f84995f3788f4b49369c844f936bf236236afcc44596d8dc8666bb09b87c2c9687990896cc62f1510a8b812a2daccc4d33a90f8584c642a18aaddfe12a43cf2992a61476f2050d9791781840cbc9dc0d0d87cc407940c6e2e13a9923627532135033187c848d87fa2f1b20747ac86f9e887bfe3241c7f96f292ff8bcb460c5f636ffaccc4288a14ecf64246c1fe7998a541364225491c84a23ccf53225420d3b3d52aec13aa5818790ff2852b711433d29e1e4a38b8797f8952858f5913a0ea95968f2a50a5ab4f2819884e8ff4a96456d54919fe7918ea1044a74ad118a4d541355a79ada04ac881aa8813ca96431521e0973a8818c8819cb1c4e58f3d3c8c710f8b821e3f5c6b297638639fc3fd654a1fe794ccc52b0b61c7416e658d86552a1a2d30f45434906654e88da7413b1b9ed5448cfa7990886c3d478c88ac843e98e4550646c1d6a24d464cb2d0a58d841b1c538f20c741d6ccb1b26cf6b245c8b8a7c5ed33d40c3c92a4b53b1521a50e2e1e463da67a25496a762b0f22e8683a9bd3a2471b117a78cb55e1e9d14ac713b878abc3ebe0294194a9db4846e2e853cd267a0fa0ff433cd262b2121a2af4743e07198e8c70cb0934c62e32d8f1996c3c3a8abcb4aba5a194fb7d9b92d25a7d63c2422f59968a732c4f525b4a5a50c37e0ca78cc5e1f1d85851c5c177518e91d4b5333321a474f212628ceb5996c544ced2455178683d132c309961a56b230d0d12d8ac5e3b0f1324ed1d0a33a89fc962e47617518793b0a39dc343ad662b1914647454e3b2d8b92528c8d87d3cb0e1e28c96a3a9931e66564ac94445cfa791259dab3198ac85feb1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_146 : CheckedBlock 0x34000200001000000000000000000000 0x200000000000000000000000bfff555000000000000000000000000 :=
  ⟨chk 9 9 13 0x910ff32856d337f9960f2128a4cc47a36121554c95530996432f0479099623c51d1f0992836cc4849961fecb83c853279232398a12dd1e87097c863246492c853213643d4c54e421c61a9383945050c968b031035b889284a7a8a7183c86529d28e10f475093b90893126a10a1aec853a48490cdc4490e2bcf293889210ff90c44478ff888284e28f43a4c38937b0a420a136d1e4a9d5b92107fcee43112960e34b7fa661ff210e31109f1ba0cf29365c542dc9347a0e49451d2b4ce231529e928af88c2465a4a057d864b091fe24d1f15889e4546568388f3fe4a879e8b74944956e8d132093b0c95427927a16f3110f1144c3c24d96126cb399450c6cb1322f745929251e4a2509512c37588a4d1f0997887a0e27c508b0d1d6f1592a757f0b1fe49492c9d6e26483847c962a6d19692892b2ca98448cb2add5268f88cf4f23fc7fadc46844c448a8f08f9289184d2c226224452546894a4a8324a8493532106445128d5bcf50e23c47a1c2b74387d4c20d294cb0c0cbb9c4456d7319632ec26194c1e7e444a7a530799bfe42bb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_147 : CheckedBlock 0x234000000001000000000000000000000 0x200000000000000000000000bfff755000000000000000000000000 :=
  ⟨chk 8 8 11 0x2ec47a4c508bb478949c57eb71310a8c5cdebbb091748c22e2ebb08f91d5e4214f3d06f8b8c75289f2660e2bbb0a3e47213c898a3c37b0c31d7631d3f430834c80e2c7a8c5d1e23c41b1d3f6158b2c2c3378484fa3ca5032aee2f7d2de424ec26eb184c8e660d65085bd6e63172a6516462c33d2c66f0994923274a282bcd75f91a3ca5a7623c23ebf3d91cdc5a562ac93f19650cf6c20d65657fb4a3c47ac2ac9e456a8643178ac9448d53988b0a633d5d898c8c4c85da864a98cf6522a6930654ec8c5ba2e26447d8646bb0ada764733049c5d3e224c49c44e8f299a28892462ec835b8cb24d842c723b089f32c65904ca999eca64228ebb31c48d459985ba652551e7a9d28a065b0a667a27f3d2634592ca61307 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_148 : CheckedBlock 0x34000000001000000000000000000000 0x200000000000000000000020bfff755000000000000000000000000 :=
  ⟨chk 9 9 15 0x4a48b95b43adc08a715883cac4b5d1da9b085093f38c8ee224cff9089fbfc4fdff5d56848a1c8bc856f252662b33f9089ed3cff5b9232473f2c22473d5383ca864b330f2226428b16248cae9ff331273f909c51f1122e45e7e45e1a48c4693f3ca4c8b92345e9e6f479170b19f93d85c8dfecb0ab09da8c8424e42cb13a4844eade8a992b68683907257155446591e1fecb23cde3fca2cc43ca250f3d0792be7a3fc50a6e7f2109fb2dfe1126f0453c8aa7147ac6230f13223d1244488847c4513330de3ac84448414452609a1354e934c90b56e44f21264c95b3111e0e70b97c44928f255932b12fd1a24b2b24488ccc15711879864fd434ce4641c44c4441e466535c84888732468f99a1e2b5228712192832a3c47c2d9649465865b2cc532b1085c9cb6123a2ccc9ec3c26c862229c446630f22228b0791c85325450f11f215684fd1f2121f0b659e577090d64f68e2b33309dcce2b47588a3a7d4e4d884d1c8a9bd762429f05f4387932827e4333454e2b110e38a6c879532670b43aee222a63fc11375a1d554594c84859762669f41a3e0e29c29d122850b43b0c49492ccc4962b4b438a19bc43b0c11267998439e67eff90aed5a27f3342441a322c311849e445ea23393d3fc9f53823ea353106ff5dc8423e6223c479e48c8e35188917276ff4fc888889bd1e550aebfc3193f11448bb11199a7d1e799084191e1c51d2ad0c3193341cfe2a09f9b9bc644f31184ac596c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_149 : CheckedBlock 0x10024000200001000000000000000000000 0x200000000000000000000001bfff555000000000000000000000000 :=
  ⟨chk 8 9 11 0x32ec26507350a1c3793f0aa61218369c42852e52986c27919625f214b92f98848cbc97cccafa672183c245b9063889f06b95adc31dfe3c93ecb9e8c730e4214499865bfc968d10f7f89dccd1e790e661a1c4782856f37266ff8e9872149c547f8a4bfd9632d4924d1e18e9f5f88f126cb11e2569aa256e87149448832c85284f44add0f2f266bf8785166e94cd42b65e8921e2935d9790f044decaeade8b2f49cc457e5623e8e5fc56130b02ca0c9e4c9373fca9a3d6e0ff8dadcc23fca8c3c8a9157f9511ff1522c7487b0ce223c8acdc2351f1b047a249fc551aff30c3e90b27e87a36ff65953057c26ea93479e48490f22a16b538dbfd6e16441a353147a1e7a56c4f6360f33d52a7eff2be55c8acdc9ea0e617fc743995b0add4ccf377f90d1cc8dc3c9e856ea6679ba7eff30b0e42bb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_150 : CheckedBlock 0x10064000000001000000000000000000000 0x200000000000000000000001bfff755000000000000000000000000 :=
  ⟨chk 8 10 14 0x13111e2957646c43ea6bb44ccc30d3f18f0f9890f08f4fcfe671514331e2e08f4fcfc47d1e662a66b061cfd4e9f8dca42928329246eb6874495356caddd5490f22869741d145d6920713cd254a2b7595267f332922b7498d822d0f3312ec39f91b149b9cfe8ea7948a4ccc50e629b808baed16630944c3e172f0939785dd7da4cbe7e5d832ec265142870c321937b09e423c3ccfd3e56c38adb4997cccbb9425241122696b75a4cfe5e06d61cfec2a7186bb9485babc4ccab45cec4991e50d5e63c5c2aaaf9b8c79dc745267e2ee2ec38ac842ae1e11555d2666bf (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_151 : CheckedBlock 0x10024000000001000000000000000000000 0x200000000000000000000005bfff755000000000000000000000000 :=
  ⟨chk 9 10 15 0x3fc27ca9d44f33f09f6592e09fa9b2c50d56618b59e9634ac65cfcd72915e658af559ff3383ac4112c30c630ec67983858bfc56b0e7ebb0cb13e18d966b9f87fa5e4213e4ce62cb25d621973d1fe2c65232e7a89294106cb7fcfd771b1fe998ff11f77449868e898d24e22a349267894749992b3cc2c37a2c236461f4891068d11a9143adc37a3a11f3f42cf2cb9e9375449995f9babc9f93f7fb0e42126ff1060452d9664a2249ba4b334682a96c17c8ab538a3c7f8ff4986f234499c51ecb588526b256413ecb58c6e8e1633f1069f17eadaf95f2fc55abe1733242c315e5d838ad4bb08d5d8bb90ab50e5f81d512cb11b5a9c5634363c549093626e165388f4540c67965a2420cc642c732a93297589533fd51063151fe4c86f47883a641f5162d4a9a0e36b743cf49f81068937adc52d267a4dc5a94223753a4cf63a544a50de7961c840792167147d7424d1f1511f072f83c89338a3c47a3624dfecb44ac5761961c55632c36b119632c658a72aa727a46d5a18ca59088f48447cf4f21fecb23d62bb19608f226ba8ab2d622ad7f0b63c3c3a8479ad12262b111214e8958a4c49858a4c4a99328ab264bf4684fe672f24b7512b19666195622be5344aac49a6485ab4f21968f13197c3c4c67b1512e2629f4599627c91cbd0f5ba9c3c90f3e91211349989494c92f1130f65ac56a0b12fc8c468c390ab424d153cb2c2251a1532d51ab710e21e630b9e894c8e421e50711a5d4f3312167d0be2630b5449a21e791ea25628f0b222483ad67a4cd31858919f56221e8742d6eab5d931262b126c1cd770b21648586ad08903ccfc4ccf28958d4d3e43c9ba2ab185b2d8f09 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_152 : CheckedBlock 0x1024000000001000000000000000000000 0x200000000000000000001001bfff555000000000000000000000000 :=
  ⟨chk 8 9 13 0x26b2913594ab465863ab44befafd9a8ad05acbdfa586cb490abcbcb1beaa335928a5c94a5bf65297019727a4c95620bed1e4b495f8bea8b2528b2b978879965165e992fa2fb495fc96ca4f4a5cdd2b948bb28b1928b2f17e4de5ead1964b98e52ca1ae8bf52c50d74db250adc9c87a1e5e494c35fbf66b3124a23cbf16e93933b295716e9913ead9a847aae572f57899a3c47b2d772305fd952b18ecb23229765a493d95a3e4a2fd5b15 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_153 : CheckedBlock 0x100024000000001000000000000000000000 0x200000000000000000001101bfff555000000000000000000000000 :=
  ⟨chk 8 10 12 0x65c0c2c25853b3194bf409358b2c90ab561988b1163433f68e17e2c597430bf9194b9fc94a59024882feda52c9d52d867efd94c5c65925063c957f65a3856935588ad5fd0ca89518e90e4556254c5ad0c5de6b335fc942b456d46632f87c2c9282ec5dcc506cb24a30e8a4a52115938cc424a6d4794ba39873f5db4e362a71b23731494528ad32c4d4adaecbe630b878908b1a1b2c1635194c6c2c57646d6e09fa3cc758a427165d8424d0b246a709dd9642cb36ab42ca71a489faecac863d26cacb5885bd257e1a73b90c962aff (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_154 : CheckedBlock 0x10000a4000000001000000000000000000000 0x200000000000000000011101bfff555000000000000000000000000 :=
  ⟨chk 8 9 11 0x24d6324624d633f2475702c66f638bc94b1a6624c50b0e7f0709958925538618ad23ca5a9c9430e4a2ad1230c43a949a88330d4b259ec6d770f09f9f9352932b083af841aee2f3f61a2a27d2913e27c4dc6eff3599861c6c61c54838a744aed5a224bb112730bbad92983844aeea68365b1c2627141cb2c951e27d1d4c93f056a5eb61e61b2f065d6e7e4cc1e6da1e5873f30c1c9f8c713261cfe362da7127f5b2921873f4c9860e112710974c92d073ba76524744d871218c724d3e4ceb32512699c1e2a26a116454a222d6b1db0cdc11e2dd4b5387c9499c1c99a6a27e8394847cfc41a96ca132836189aa1e3a4f43ca3c1c6a22c351a58bbd46d3312629995a8916a61a922d666a5a9c6d76d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_155 : CheckedBlock 0x1000024000000001000000000000000000000 0x200000000000000000011109bfff555000000000000000000000000 :=
  ⟨chk 9 10 14 0x21f310cb0bf078191b237311270713b3587cf434e0e41cfd528fd9d89b8d397d6c7e92f18ea1a1c1eb32913b7e93b14ec71a73756c549a92526b1b1f861c6ca1adc29f1d4796f0398824d9630d5b59137ac8c323a65d64a98b1989bc8e95398adce25655b1b44898aec4d4a55dc6c9a88da654b2510620e0e54e4a4951d09f2ee873565b1c918a9dbe369289932c891329ac1d621331b4948d98658cd45bac241c9d2d31b4cc7577039e8812b456861cd67f1b196a5054ca13785dd0d56714189b27cad61c1c658cbad9232b6bf8d8ba975adcf4af95e4e8b7246999ed4c18f5fadd0e0e15a52d6c2bd771b28a4f6a62d4afd6e8707488adcf4cb0bad7cafd4e7a24c499c45ad6e8707b0c0c284c39a94e49893594a1acb1d14993a972f2a64d53e194459e445dfd273f448411966511679041359613ca7453cd657aed4a194586a68b09fa1c0c4fa6a1273f358f24d5429d0932be86bb83bf6524dd4918ead0a5c0d1e1270f65865d2efa40c9f5bc940c34ea4ec231c61d869231c63d26762c3032c6556069f9bbf4568bb929024fca1c0c9193fb2962bb5151e43c61858d0d2598aed5649461cfc5589fbf5866728650d56af63d6440d6240c81d0e0e5855a27f5930c24e8622e7f752e622e9e9bd95fa2b4a2863a7e870728627efa1273fb2bf54241c1a577610bbb09034fecafd5aca49b8bb508932d4286eabb3882eeab290b75dcdd5a31ca7c0cac8bb5ad0d9640c40ef7312b694d0e0e0a1baca431e933b17652687377ec762b17 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_156 : CheckedBlock 0x24000000001000000000000000000000 0x200000000000000000111101bfff555000000000000000000000000 :=
  ⟨chk 7 9 10 0x65bfc1f47fad5975120e20e1bd9632cb538a262f0308dbfd6a18e2d5035127eff04f388935d50b4ee93070711666642c85b1d1a13f2191b2c9c56b2547847c0d3311e4cd7611ebb63a348589fd8646106c77fad59715 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_157 : CheckedBlock 0xc4000400001000000000000000000000 0x200000000000000000000002bfff000000000000000000000000000 :=
  ⟨chk 9 8 14 0x13995ccc2744eb14c190c0c999660615989f9d587594a83a9a4c503aa9e9b1f5188d83aa9e3ea307295508a7132146a73a8acc0d3b3331c27733ac88fa8c518aca8eef3381b145384f6369523e513a91f20f2baf829ebf2b08f93d064758a53c6d32c318a13d30ca3714e8b8a772a11b98b14618f23aa7418625a763e9525628f718da9ef230c4e8c3b8cf6d2a190cb4599762ce6625e4bd4eb38584cacc59c2e3a10d51a5b3311295c2c999332cc9585a8446c9ecbe1646c9ecbd4e22c235170b4394b1359ec6c4f53a29c4d6b2958da357627446d4e2971d9986d306169561b466227e2bb3fafcac5195d9893f276c730cb341c6c13531c6d662f5873327a4f6362c259cf42467b1b46aec9782daa38da867ac50a59e84c4eab3143cccd5164d58222d3125e29ec166cd4b195bb2879aecf65607968d663a4cc4eeb23366b4325e4eeb3312ba2bb312e299acda24c66b3d8dc2e230f2364c503468714c6424bc819e49896552c8446c7961a5c25d86a16291711a53c934b8b35da9c95890a0e9e14d97acc9788d61d4b0c697a6a8c276b329e59a5eb32153c6c41a9e2974d18a908a3a5cb62f0304ba9e9629b2f28c14e9751cacacc86362427181b0e3f191493342670f59cf62223f39237110d19c8d1237119e9e4cd3f80eb115188127f332231b61a5c4ad861d54588b0451622a488ca5b2b14d8cc6e3e43c9cb361612d3090f32ce45861f119eacd4e099619e49f9431918623643a967a4cc5254b1b29211b8b96148a967b3f51c458ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_158 : CheckedBlock 0x294000400001000000000000000000000 0x200000000000000000000006bfff000000000000000000000000000 :=
  ⟨chk 8 8 13 0xaccb49692d55eb24951ea125b1725a27b2da8c3ca8828e9661a57518c95118e4dc5c51942c396892a7b210c3a6a562963ad35432d24a2f673230a5a8d871949899132b30f2c304ba55869596c466ae6b133609869b4ec7c25b512768f917a3c848ba363229e95cb443851cad87592af214cc9692d235224b4b0d44aba2e8390cf61ebb0cb14f9c8b1d36a2958793d24c46e0e46334c11594f61f331371433d3c8a69379cb044f49bd361f514ab0e5a31c9bb0c9ba1c4cb363228b191432d2462f53b0b796a1d433d27a16191cf6725665a9592c2c2a299c3d4613732e2e2a33761d3456a8e322b426f518c861a5c4cd1432e473d3caf44193d659239993d2849761d5e42c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_159 : CheckedBlock 0x284000400001000000000000000000000 0x200000000000000000000007bfff000000000000000000000000000 :=
  ⟨chk 9 8 14 0x49a8c112c363c2c2764b2317a2f51212b2d12d4ad2e1624b3708b4388728a553aa106f4a88f186a31122ef2da8d65764749bcb48e937153cac965a950c34ad2e170f11da88a14ab2408dc4cf68a8e81c562a5c759248c1770faca742ccbb166338b350a7e9d878619444e8bb4689d42f129991cf4a58c313a64a553d918a1123618b3438c3a59239ec2cbb87c744f6b28e9930d9cb4451d86af91b59853e7630e36c5b491f09528d620ea9962ccc276b28fc9418b4fa3a3f1b6093b46c688d146d8b3d2929685189947b0447af49ad5d620839689b24cf2a31493cd5d8b339193d18a61d6c15968a764ac118613a28cd2795989d22ec560cb49eaae4dc4bb0c61a8d8b23508a524a65acc34567510d1528cb1a20d6d1abced668324a68a5c32ce243447cdd824b53b59896c9407f4f9dacd0611791cb44ed675122e5a4d612d1fced664b646839eaec4eea2ad828d061e5973d918bb4dd5b608b4cf4d10979bb0eaec587c8448492a3ab1359862771724b59125968a7ced6721418b312559d651a106b112d475629b1124b4834d92d308fea311d4d91d58a0452d46a69ac24cce25ca15189790b0d8a1669716632e7e475931708dace5a43496a2eb39091abb22e9b99645c9718230eca799089727f1758b168e13951a0c9099b4f1769084db0452d074d96848d46242a333a6c48d4690aee6f171429095913612e12ec126d36973751b0e3e2645365a534a6d5e6ec30c14c8a8acc3693ac192859a2eca266968704bcb61e5169e30423d8359060d0ea31d1823065a0b3bed148eae35130a74bd92ac44c893304439920f2874ecc2b392b361719 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_160 : CheckedBlock 0x8084000400201000400000000000000000 0x200000000000000000000026bfff000000000000000000000000000 :=
  ⟨chk 8 8 12 0x14ef91f2952331b1f30b051dae5a2db396888dce62226731266f90f90f667931118dacc6887cd16229585899984539043c9b4638d1a988dd6e6689096985118dacc9892b8880fe5a617ca547c98e0c622222896191b10e9fc4499be4c2a3a8d649a8a2df66226b510a8d366691cc5f229a4c479079b6cfcc3518cd2c439325661a11b8ba0c59a9c59a1cafa566222456ea657c2cd0b3395ce463899c5d67458884e65a8b8a748d44b095b586a2546571109daf856657339c856e9b330add866717a893996cc5f33d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_161 : CheckedBlock 0x8084000400201000000000000000000000 0x200000000000000000000026bfff000000000400000000000000000 :=
  ⟨chk 9 9 15 0x60e268b211160389bd26cb23c61a1aa3029b2d4a97d4668dcc24d1e23c18ca6a55865f51d4e564949f88b95b0d7310e4a911465128e91962d4e37512369190dac923b492b7c811f238bb2c4e8f947e24167259591747461ce6475f12a276cb23b1b599617cd46423e42724d95d7c46d66545f37d88cf4598b34c92b1465ed1f4b608add6443a7a51acc2f6b2c10bd9291d4dc9585ed4e3b6d16725acda62213d8895196a54a59c5f33312d9581336facc95a2162c131c6092558cae32125b4acc2f58246d67530c1ac95d9ecae224649e9591875196a54cb7cc2c23d3a27e8bd46324644ceba5e9e6220aecee628893f8cc6c46ed215d598aedb49fe56d27988828e5b317cccc9692d5881b6bb3126a92a36b3688a712d98a55f30bac91d0a246d0d31ed33122e29b3f8d95385c649fa2e29b518cbe69613b45d967908ec8e631b0574f3118b93130c5994f68dcc56e4b538dd464217b1b2a248516f91327c85ec6e222378909d91d7c3e67751909e456df213f3e4525ea26222662f413513178dc4446cf9112bd889e68a48c59a6a2475b247131b90df48684eac446e2e4367251989172c24ec8c4891d0919e53a5162c6e4224721585f3691665ce6216629f7398ceca7d4e362a64ecbfd7637899193b247397ccb67a83 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_162 : CheckedBlock 0x8084000400001000000000000000000000 0x200000000000000000000026bfff000200000000000000000000000 :=
  ⟨chk 9 9 14 0x10ea71923163a9692b21ac94444e82265b2b518959bca98da96a1e37592372f59824c8b50a542d90a4965e12b8dcd498d2d46a761ccc4b65e2568f11e95508a75b9671638f1f35b12f9993a26b598ea2c8e91b4749dac9432765e97598f91f224c50cbe5ba2efe1d49cc747c8f913339accb4c288a5418c4ea866a29b5106da8dee572f61c2c4b5463e6222be32cae951319682bd7e7ea3958b318695083112572684495cc6a38d81d52ea7044a9c9a5750c50ebe1071721e36b308bacd064fc449e622cb588830d64e4960d65731a9c0444ea5f5392d4610e6b4ec97946638dacc8d8933585aceaa306f2586351c6c28e566b53b0e66089988d6830a588ccc41a9c4194f1073b3594ecb62816c3b4a897a34a686f16e369553b0c9c8b10e658a1e4a25a734a92510f431622332543d645fe66476224cc5fcc7539ccf6362344aa9d964f44f6b32d1a24b49aa5a8dbcd44a692543931398c9466366d14e9292552cce5eb3125ad892d6c183253ccaf260f93cce44b8956196c14339928ae861f230c7e3514e143a8c46668918699ce65e25450e5e1e6232565a4e16c713f6385bc84afa6b2b135445071b599116596114eb30a759a5c5856711588c10c153c440c626a9d8246c2cac62258453cadf2b3998c11f292b1c888ada56976092b5b8f90c1928838c92fc098ccea70a2c448d8c12224d1f9bd2a0c131e1460c448889cc6ea63046098e6a6f928b3cb499b048891130488912c731c6c20ce6b753acc5991b88879222a77cb2e16cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_163 : CheckedBlock 0x84000400001000000000000000000000 0x200000000000000000000826bfff000000000000000000000000000 :=
  ⟨chk 9 9 15 0x1070afc1e56c314e20f2b61a84167478b8a730c43a8c92a86571908b8393f8c814ea39dcce4665b344c44e8f321131ac8c51493c93a7f90da6662d3310b1b4d261621c7523f6d1161e586bd8c93346442e9b2f2928f853de6333523e625499994d3ca972b13a8f96247d86314a751c865a26213b7d2fb1d90ccc5e94d98c2c0893cb0d7b1912a8b890ccd0b10e858a3628f4c618a3d3ccb542246a326d5112da4cbc21d471f11d538791348bc7566b123a254db0b64885ce4618a342e733114b8581e9d44398c42d874b98861c2c29d4731508a713ac318a30cc53ca864230c9e89aa718613337acd620fe9747c2b846e258620d475112e61c2c598975198d4f3164cb454cc60bb4ea0e425888110263518b312f21166b128e9e27e83176484b159d1c5956658c2e4a2ec4190b97897176895e9e418d4e5da8d87196381d5923256e2432399919256c18fa9c2652e4667e4ce46b11824ec6328642182a714e2c667219184393585c94448b7a9a638f844b1e16a78cacc2cc6390629e6b0b8cb2d9b1b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_164 : CheckedBlock 0x284000300001000000000000000000000 0x200000000000000000000002bfff400000000000000000000000000 :=
  ⟨chk 7 7 10 0x252bf10e10b35a757e64825c7f5717e1acbf9199d86991665f8956489ea9ac51579498abf47862da423b2162877176794db0c62b25331b2620f2998e865273694754ac112a2d242cf64a8e8b4a9441c548db36521874d0739ca3419d0622d2aa54489cc8c66c7ca5a431d03bd6c8d4852a2359b29498b5041cc433ce45a8d08d9884ccf48da3e8d94846cc446ce49cc84469333d8ea5576b7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_165 : CheckedBlock 0x8084000300001000000000000000000000 0x200000000000000000000022bfff400000000000000000000000000 :=
  ⟨chk 8 7 13 0x44445622c512559d768d08f3164611d3cc2c46827c6c798588d80a427759a649e8b34c6161ad238089e8eb0b11b014c827b211539ed863660aee3a4bc27a8d8dc049085267e235133d8daec9c8576935b9791d2a62cd173d2ba2cd132f4382bb2fb29d57e1d49966c2e22b716e4c88d304236620a29b9190b60a663a22cab20260a6622c313db493b4be722429913621d3ac1628a493d9dc6c2149c9444f6d2994ec961622a9095646a749ea92c58e85a9f4b48ae91b3d44c2cb4b1622a51519ea2a52445a2b3d889250951668d928b348e36046c95671108d9ad669908d48cd6b73acf6025242162b1101da3d564543e91ea54dcbd8ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_166 : CheckedBlock 0x84000300001000000000000000000000 0x200000000000000000000822bfff400000000000000000000000000 :=
  ⟨chk 9 10 16 0x41d7691adc608b70abb29f5771123a8891d6185dd658241d0123f1123a4051166ca56e7523a6691d4e9334d462c46d24bc4760e7711d62c448e860c04fab7328c120e8b444f29916e41cc720e4ac7d2615397c74a9a524a69248d29474cb074e9111298390d88886c46d26562a9426494a9592157354042ed324a5934529a202c4d9e53394686288580b24f21f42dcfa182a54ea7c26506c30b709d52a66a66b0ea7990842a7c4288526c11e514f96e7642d320834fa3e529d11e144c14fb149492920c8d30859a3602b70854fa022152913e994e88509d24a658ac35f8419375331c4b8c737b248593f5d8909f49d2d220c9e7514d8fb052e30452a242754a4cce536c3066a35124c507a9846cf49885f2421f9fa55761292551a4f532bb47adc9492930e8a30e421d49aa34628c583c745ac2c2dd1a30d2f8f11a234d62dcb51cc94aae6b85d9cee63aae962723049990cd44f4a1908999cc744788d4cca423446ca4d60f2991bd860c34c82551b3994d9d56bb14d1820f24d4cd6e62066a7d33459492930494982a52524a6920ef35bfa3a9990b1424b31262c1b493d474292326d26d2fe5fe9f33278992accf31ae862e664f1765599e730b1339c8077ada7eb55b9333919a4cc865252c304ea13da49e533218e88e8859ed75930191c6c52e0e20f4b242a12d56e16e08f55a775d3ec846291e24d6ecd8884aa745a48d9948dad34d66adc52ca15b8a4b0d831d06b28421d43372421ad9b695bc44ea13a92ca490cf42157e2dc86a145b90b36d267a08986ade5288da44488f4345b8e31d3092108f5fda6226522218442d6e4d1f50eb55282de7a951074a9b4458714a93d809d455898aae0e1b48510b119e8854a51197b159315 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_167 : CheckedBlock 0x80c4000100001000000000000000000000 0x200000000000000000000002bfff600000000000000000000000000 :=
  ⟨chk 9 9 14 0x11b236c3166bb1594ea7f33039c6d6e159b4a74a493bac943b4855a26971b98c2c176b308db0d4f31468b34e66611aa5b0cc117e262276724d45ace169903ad0c4ca74598273594ed0c33d2e628d8589996712aa5dbcaca3617430599122251b4385d26361358d8c1a5c2d6e454297718593308b2dd2a566970bbf8671422856e9530cc498a169905393f4cd66620a73384cd2e9217e6714b2cf1a99accc6168d61c742672f62898c6d7611226e673118a0e6673ac5445ace162344c636bb454b191b116bb4185ce7a7330410685474ea53c9ccf51a8b59c2d6e4bc50cad1b1828a88dcfe7b1713162aac4fc9fcce2e8d042cc57e29c8d8abaca367a9961c442dd66264b8a16163163a42c8eb162a4742ccf30b099618b7598875aa9e7211533b0c1e4a7598c59fcac59a762ce5629cf31b0aea2e92538629566b61cbc22d6662afe22c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_168 : CheckedBlock 0x8084000100001000000000000000000000 0x200000000000000000000006bfff600000000000000000000000000 :=
  ⟨chk 9 10 15 0x11b3111a09fcf4bf3142d06bb216216835d899a0d86b3059828a36c28358885acc59ac44191ac363cd459859c058ec907f325662945890b4693d9f92f15d9ec2c9e852cf44a6f8dacc25627ea78dcf62ec36391b2342c298cf62ec35dc44588bf266b18197619ab1246bb5593b08e94646bb062ad666234b529506112b51768391aae360b198ccc29636163331171555c2c45a2a27f331335ac7446a2562bb88a3c474f2162474f23f4e89d0d67936846c8d664746d2668b2cc5993361cfe2223a5f11741837d6e3b231060da650da8d4a93d4c48d1319ec44f2c316610a514ce4610655c8cb385ac636565392b30b2b62363b3d818c518a4cd2158c8d9a99073859151624f4b140456c738dc451ab36694b07746986b116261853c7517150870e6c3a89254f4438b3272a8cc6871d45c2e061359ec6c88c545451a133394467a1239ed2c54c4cce67a5504acc67b118d9b427f218e90a56455c76721873f1620c658a0c5a55c6e22895dadc12abb8e822d670b5f9111154a895508973c8794cc7586051484fec30c681afd4ac1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_169 : CheckedBlock 0x84000100001000000000000000000000 0x200000000000000000000802bfff600000000000000000000000000 :=
  ⟨chk 9 9 16 0x599868504c9e5662573f2561330b9c9e4bf61bf4545155b89cafdfb0316254c8d0454de838dac5762c4fd08b21a0c8e96e4a4838d8897ec2c20eb18a88d7eaed562524694ab7094c75629b8184563afd08d4588ac75fa1c58e83156418468837eaae66bb055bf48a88e846c753aab7ea2c41dfabb41c2c8a88588b2acc539cc6360ce11b1d4ca2c11d32c54bb0cb4a3a608b518ac116ab14d89b13685a646284cce4468954ccc63afd2dd87035f861c6c256c3629338a8994542ae2b0b9cbf4a6a2a3152923b394c91d14e4e446994fe5f962c35b899c5421e2a23446a1d4f397ec0d934b1821118a84eafe62ab7e911618999335096a0cec390c4488830d2aa15b9d41334796a7d88ac4266660d3334791114d18c1a4be8b99cc4ce4445a88b116934ac2d6efd5d84e52ab70cd588952c452a2d6eb50b4a2d6e4e49cca53213a60a6d4a2162deb62ed1a2437d27619653152653b2558afc538bf0d2438755f92e9b7e8fd1161159c916953fb0d6ec981cdc41d562424854ac114229ab78e962bb8a85bc745b652b122a4cca161848602974c9214cd4ac104fe528d5b88310631c2c10135a356e1e458a3532730b147890b15329755b36362fc5d9495153a66ac447c2746747c9194d7e8a266acc7446a3a47433a36173d9ca649c8bf8a90b28b3d5891564837afc3ea4ac488d23a27a9d42cde435dac51e14d18729a289ea5e42c52730b4cc6c075909e4a18e91d30c21d2ebf52b0420d2624c538a761c6c2d56246d9b0b3981dcaa1dca2ca636b114e4ab0c9f91d23542932d929252b503d928909d63a4fc875a9291060db29b0ce51f46a548d847c6d6ab15dade0723 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_170 : CheckedBlock 0x94000040001000000000000000000000 0x200000000000000000000002bfff500000000000000000000000000 :=
  ⟨chk 9 9 13 0x2670722e41e5aa3055cce46b313245c8bb1d56cb12d45d4623e28c4e592c1afccd661828b31c6491103a87e6f4ab25833385883050d26ab8ba8c8ba32c765c54998935b8315273d273334c853adc51ccc4e56e4cd5a4ed1725f3360c8d660ce990c15e89927a60af65e4ad6ea70932466d2234f25c62a964a9cd32ab12a0e6a75b8c909cd0e664ce229760ace1623c2c4febd0fe1fe7e42cbd46adc19e464ac4a9e616ab27e584f21ce9e1e495aac3ccf58a5acb0a32790ab5c5632d2465b9fe16991321a8446175d5e81a8b733a4ca309fc8d6e6b46a9c405564f6564852b8884f6462c58293a1c5d970f083aae42183192b70f05bd6e1e25b2383c860208f2466b559474fb2c2475b35ade2a4d49ac8c4f871658bd60c561642c9dc84297018c8cb06b65d162a2ac839155b9ac93051cdebd13e9365cee434f4592126e2dd222ac418c14eade1f0b2322b6146177f87b153211701111b4a16c50446028f22248546389f43b8f29962aac222976088f41c8a91543b0448d46095a6c5437a972d609d602c9099445160f23eb062a07960c553e1268f55af666d312d648499292a31f45c5c4559242cc92b522a717e8589ba4c56e525463e8b8bd0d6e277191159da67211a73521e0f31f0e27596879053af4eb0b126c58c933266629dc22d92a38ad343266643e6a28c99b2515266a7c3e5a53c316a3378cd0d822644c915a7d844dd7a14758ca50b2174f4c84ca44514914cac51b1906a13d1aa651a146994184ca2e8d5b91507f8aa3ca75ec3c6286f031c8e1606390a658a9fa7b4d9703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_171 : CheckedBlock 0x184000050001000000000000000000000 0x200000000000000000000003bfff500000000000000000000000000 :=
  ⟨chk 8 9 13 0x4961f17097608bf5188b93f92adc45e76c187acc20c8d9294b459234644a6668f5a891923a788db9c64a68589ae477b53848d1aa708d538b11196c9daa2bd9ad438b87529d8e41c9988b3a8a363d245191e4f843e868f58c5d561d44fedf1908ba6dec3a8a722e3222cb1a1a1c4386110ea74698c0b7a8ed761538538a791a8c53c3e7e07358c3e2eb704a9cd0e4b65e0f237a54975391614749267251254bc3c4be9b199f843c8e2ec159c6c63c2c11a21d833308f9986251f338aaf69211ab308d11b618dc9425d8243d6e7d11199a2e7e25c5bcfc28d0b608c18aa2c4b88b51848ea621e7eb32169760cccead3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_172 : CheckedBlock 0x84000050001000000000000000000000 0x200000000000000000000013bfff500000000000000000000000000 :=
  ⟨chk 9 8 13 0xc11828fcec2b56e2dd662845bd2d462d45b89f9da2e33030fd86a663f5450fa914c8a2c8c8aa2c81982998c89941c87d3c8a9074cccc43e9e22cc199acc86b4e220ad94adc8892a4592543d8212394c0d6eb33fc2c13eb72188dadc8d8c98248c958864b1fa48c87610912b91125c8346b1c8aa4631c9d92f1f8cdec6088d4b93311a2352ec78793f11935d86466310e8b92324648e536109da46528ad2e7eb71250dafd489232466d46821d831f246a68a146c56330351897a3291116878578dc4422e564448b13f4a636832b8951fcc68d02fc6cd21a4aa2471f26a1c8d894a364a16c9d8454cb198d90c2472981c7d2243c9fa1f1b88adc9686f8787910e87946698a8752168b07d97a1e321473304bd46371943e22c159a9c9184fe2b199291908d94c948ca4a3b5a88111a6b10624725948578b91a610e24951199ad51e0ea2a33f8ac642473f8adec9493f8a982b753a0628c9984948b178da3d562573f02aca64b0314e87848e9253ca4b71b27e06194c960621c3e90e48c2d97d4e738da44a487553b045861a8da22446920fe8d11a8704695606235238dca64a46c46ccb250ae91035c6cbe0d60a4ca8d929862e0d7032221ae072b055359195ed224a42a9ac3a85741a456e1d50f1b53a8d66b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_173 : CheckedBlock 0x84000240401000000000000000000000 0x200000000000000000000003bfff510000000000000000000000000 :=
  ⟨chk 8 8 12 0x99a1e9d434448553b94315206304a7c0e3e4bc92a8492949acb062a20cb52725462a11f9bc0e9a182999adfc40ee20a28348982275334b85c643066623c46a7f251258ac3d271107d1167116b295b88b608268cb1f53f390c32f8a84451f3316e60c7c978a123e661424511e32cc26d92c552608f38847a7d826f20e4cc699790732c4be673f09f99a3d8211f8c92fa5d3c3884fa3d83339ca2c8f832a3c23d7e713790730c9422c54e0e8399a32994ec845a85acf4a6ce499cfc99d2646304a693f929f4b58c837d342d269a6c6488ccc11b6192a66273655acfe2a2d45b89ca24fa5a964559be1e5748c9264ec449856e41d7f5311e0cb2560a7c0b55bce53f292c2586764fe360655bad6722849f9499da2d8223f3b92d964301 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_174 : CheckedBlock 0x84000040401000000000000000000000 0x200000000000000000000003bfff710000000000000000000000000 :=
  ⟨chk 9 9 14 0x119182fd125809322dc91901bd99c12e67889e4466562732b338794bb054f0f0891faa72fc0b5b2bf62a60cde4211e122835bd3453b04468d629c6b2b89f1428f125b0add07158c827dfa87c84163258a9430a747bf68f1949c0c47901252b98b192c662a11f01838b520e7121eb785899ac44049d5bc3c1bc12f3d21ac51e4042d51780cf56f1b91aac454449075894f40e2b210479b63648423d631b41c045388ac8607375a841aac80c2c23d6aa711246e4303918fd106a1c545a9fa29ca1a7eb58ab1c538a75a95622c23d122241bd126d53ad4ab398b509f11ab544cfc2c64a08d44ad67f1541831a9e471b09f8a90b4c84fc5516112b14692908d48a43152c246d12b15ac0e32112b144481911246234c61e526a70b53f921498fee62431723219d03bda9cab1508d112b50c1a68a79adfe32126c188c2c9189cc8d4e29c929cc92a4e7e50c53527238b88ba4d155593f27a1b686730a71fe73235a89193fa189336c94226ba31e3618e7eb541c061ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_175 : CheckedBlock 0x84000040081000000000000000000000 0x200000000000000000000003bfff510400000000000000000000000 :=
  ⟨chk 9 8 13 0xd360860c0e171925a0d32372d4cc7e4218299069b053226c2e333511b9aa2a4fc8ab2d6a051c956b1b18227e8d59890ad4b365c3e022cc819670b13b92892c0c818a79fa8e371522a45596b512d818b38588dcfd258aa3485cd632b11562ac56b4d165385fbf62e065d9512b540869a7c83df432d3e83cb4b54c85de3725196197034682d69a4cc0e160d385c8d5a2243a9464d4674ad1aa78da463248c5a8b590b4c598a6853acd1b3f8c853d845aa041ac5a95e7e8ba36471b8084cc0c928495666148925265471b08345c40c960655d0329c81b2c5988b9d4d629c53accb6a30fb018d859c0c4ae4a4956629c1ce4ab348925265471b8ca342473f4193f22b4b42ce607db0c54898194b14f23053d2e7e4b22a5b40d46b558ca49f816b2b9fca46093f10b3aa2c42ca7a8d3d671b8c839b2c4688d53acc14f1b59c049088b8ff439fc54608c195c2e1e10f8591b80d744843291b1549c95a711 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_176 : CheckedBlock 0x84000040011000000000000000000000 0x200000000000000000000003bfff510480000000000000000000000 :=
  ⟨chk 9 10 16 0xbcc3c46d5628d83331822070f92da49b891b2c28e471b04515147a259737c482768f65c564ab50ab9990f08d9c557333289930455c1c87c96d214e3056697266107379c43aa649a51c8392f3347aae5a46c929238da8c4c92327e33c551ecb5ad642ae6645cc10ab99c1c1573383a062ad9651b4823ea38da5c99883ccc38a649a51c83ccd1eab96cd42371511b8aad54622a27e12f49b5c55471b16a918b58ab2ce246c46e17234c82ae2a8f22a7916614715ca9f420659b2e16164518a3038aa364a494a4b2c49865cb6070b0995196697608b31662ce7f1b1322651b0311b4bc7c25d330b9ac644961e2424961ec1599211258ac8c9193b16b3f9091713f8bc8e4a5252560c3d964842d64260847ad64b2316a6094392c3e37010256b54bc6d5640c46846d264648c80ad6871b20627eb502da9d662d4c323267438d812f238da9c46ad4936115611b19818b506b2ca353550c818a7292578a82bc8c48d1b1530c66372551823e3646c40c8d1b171018d92328e0eb5096c6c3291b155ad8481846cfc29ca25856b030a38b89fa0d755a855a8c289566746c6e462ea81c6c9f88d8dacc5850330859c0c4fca26146c56332565841c6c23606cb08322e469cccb0b59f8b523517baa8e365f11916a46c8c47aae36971462424306721c5ccb11aa38d8cb08345d5628caf1b96c1d33290cb8a8c110621d4eb38c89e90ea314ec125660c2c4968660b2c46a362760c51b3f1561fd26796589994e9760ace1f11 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_177 : CheckedBlock 0x84000040001000000000000000000000 0x200000000000000000000003bfff510490000000000000000000000 :=
  ⟨chk 7 9 10 0x3144e838c1d8a20e0eb2d4fb153242c0c70b91a6633350677e89313b3916afd408833140ea9f62cb4b54c8cb166931464ea863214628e671b099a341aeca4fdd6471712d25b1b9996d4f5659cc860329097166953490f3e8fd2642661f4f256b49333318e32e2f013a8cb0d2b34981a69f519f48596a81121698fd16b5b85a648b91b25e8f40c5490c1d8b11 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_178 : CheckedBlock 0x84000210001000000000000000000000 0x200000000000000000000002bfff540000000000000000000000000 :=
  ⟨chk 9 8 14 0x991327ca444961e32e2b111662644c8fa919e9150fa4c8b745c3e232f0ad409f211b87acc116b387cbe22791228697924b51818869c459b05f29521e456b64944dce691cb61608d2ae5a7d08d59a663606d8ea64618d2475329524a8a84b51a998dd9d462644dd1f4ad34cb1562ae664cc1c619465e99683c549f85ed9d331ba5863c2c18e7d92d945ba4abd13f468c785d144fe3aa5d449f8b2c96461566d24a48e66b38dc3c2dd5612e9fd25321324d0b34c9f52a46c9918f0b0fab893355be50a2369910b92be455d3f4cca51b2d08ea145bb0d2a30cda16e872669f86fa4d351a1b4c7117335ec567a2ac2ae5b071571b10b9682172d2dd268ab7186236b32366b46853d2b6f96a8c9fa52304a323e47e0e8da565a28c305864d29a794fe2b4b29a9289f9f54ba2842ed325057b4d9511ae8b31460d68d9fc944c89fdc64b23878a312445a148d8c243e7e992fa2cc63a547c9863116e659f6e325969114fcc3051923b4c95964ce22f98acf4eb011364dc83478a4af5320ca8f65823e92558ab4fd2f3327e9913f4db0e5e32c2d663071370318611f3f5ac6c2c2f94082f67e8321a4d932cb98cf4949154a6a221aab09b0c92c6184d92c9f67099658999fcf44dd4e632f3c888888c6d3e8f10d47953839bc215018d90111e2965f11999f41071b479011a480a3d3620e8f86ad427e768789790f2ba6c25e369f9fa650e025e336f969344d850e3b018d90119617e375d10f87034a1d3623b018d95edeb504ccc41371ba4dbc889ad0ac30269848e9112d4d22d1113bb0d3627a4c89761d25018dccc10e21ce3314456a61c34889118a827e6e8561be546c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_179 : CheckedBlock 0xc4000010001000000000000000000000 0x200000000000000000000002bfff740000000000000000000000000 :=
  ⟨chk 9 9 14 0x8d08d51ca422c9f1865290f14b4b45a8e0653cc310329ea4c946195d92cfd47198ddc430c30ceaad51b049b90f46ece4cd1b9ec44838b3488598b3b8a465e2b4f2584454e2b0c0c48d3c19cb7a4c357e4cd1b26e8b1330cb95d76924cec279045a67492c6a4a2a7387cbc999494366e266b387afe2212959a348da44618cb5991bad899d262b1121a436b62cb83186b2a0672608868b31667da488f2cc467a793fc2c43d8622d6632d2230c9711b87ace2230c1facc65a4461865d8567114688785d6531b43e222651ab30674c83f30494c2d8ec39788eaf53d13f4dc4bd2d032930412e67166613e832d667da48c321f4997c44f22dc87cbc3f9064ecb0cce1f1b16e454e26093b304b726e9703439330d69da372909ec6ec246d43110cb88c548891161a5c3191b3284ae7b1f4888b08b32cac5353b8cc6d424ac22a3e87c6e22b30b0a1e524452e23646e5f118a89704d3ac543a88dc56931160ab41c52912922c642533f8d86559d850206559cac29b3f948b0cf61f1b88ad546a70ab4b9170754bb0d7e45d0e2369f12ea71034bad43fb0d4640c40e973f20e1d48f21d2f614090326681afc53b2c0ca9f4c91b4bd4ea3488818a3619039b99c8198602bc6ceaa353de54221c4fd4e13e8d89920a8e0629d969118618627f618da8d4ea18c93d196a30ab2fcc399dd413d99a6e1e2144bcad462529ea7629656a365cfc958526574d528b096141861dd43ad2656a39f8c30bbd867aa310e266a30fec32784cd473f33a5c2fe9a32e7aa587c6e22c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_180 : CheckedBlock 0x284000014001000000000000000000000 0x200000000000000000000006bfff740000000000000000000000000 :=
  ⟨chk 7 8 11 0x16a4b22e4fa8c5a9625f95112e16a4d4dcc4b112e10a674dafd86474a8d352323e4569220c790973cb0c9193b4b98d4f2d0a78ea869194950e5b2914e2d461d24369864ca9e5a2855b1951c6c15b316187d102529bd3621a4a4f9b0a6c1a92d8ba7d621873107198c74618a78b8c352cb42469a46c9bbe62f151064884c9226b52ca546cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_181 : CheckedBlock 0x284000010011000000000000000000000 0x200000000000000000000006bfff744000000000000000000000000 :=
  ⟨chk 8 8 14 0x494455473b0a751a1ca3853eeb2516a42eeb1b9d90b0833cc6c6193f4a93b4691f91c5c47c9a14e29ea2798da1eb22971f09f42c2ee32d10a2554e2dd6a146b518228d4f51c1832b51b5c6c5662b0f8bc7430d970d16d4ad1a14f1d0e32d25b438d811a259fd2ac3039c6d1a12b2db092b2772392acd6e0ee9514315761a2f6f59a345a8a35291d25b1b8b9c496850e5a8d59d84117a28b0cfe46b34685267f518ec95972910a29452906a4a165a2cc2ce5b1b5b82d54a710a3618b38ba159613fbaa952d0b7599f41dc7d598a3166cb055eeacb9fc76a219729166758589fadca30aa55ccb2921c4de5296d462a8d9289b10e2ccc38ea144950f4d9f583191154b4d622b3f32885c956e0b30eec34a8ad89ba1ccc99c950e565258bc742be879987d92cb58215196a5492885c965a751224b4b62a28d8ac5d96f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_182 : CheckedBlock 0x284000010001000000000000000000000 0x200000000000000000000006bfff744010000000000000000000000 :=
  ⟨chk 9 9 14 0x61a6c15b3161b2c5988b5b83e55a9ba5a1c30d96186cb186755b91b2b4cb16e2dd86492851a9511b2cd5a4948f9848d9298badc9ba7240b0ea224656c948d9371715a8b5088dadca592552ccb2b29d9c65a29f4b1590fcb636b52364a59626d02c314232c4695a389e7120b54a2770f59a2e62a311641846e62ad4d94356499a972312565d4496be425ac325a56a4725a4932544496772dac9292fa4a68a30e5b1ba5cc52a4a42628b56d3c182b34b88b5b89b16e4ca2ece0975994591cb6b32525a30e462f54a48e5224492d16331b5f816a4b4dd0c0e29b61861c8c584962cec3a4cc55b1b0f2968994a4a250809928a6e6279a9824725a9a6cb7032e5b314c96f590ea30d6f4b3b845ca430e523f264a146a54ff0b02b53661c2e3665861a2b31544cb948bdb2c2b4b58d951659bc3062a5465243d32c39c894c6c1b636c10ea304fa1168d59adc609155b8a9c65374b43865d650b2661bc43d2e3a32cdb5125a32eb2f90b7266173912d2364dd2e621f19632e2a32c59cee1611b599fc8b5b85996d428d4a89754d512a28ebe4bd9f3252964de1a4749dd844755ac1b68a5a342c331a5c76a339091ce656026cc65b4f8d92d3045156d969d4a792e9bd452a4b48c9856a54496c64a6953546631b04bdae3a265862de4739a5c7c9fa6e4deca1428d6189fc65377c8b518e8d29e526cead9293b23b51060dacb5dee3a5ae969dcb4a68c3568c746c66362b4a589bd2e1e8718246835d2c234af234090e1963726eb8967919acc74d15a7c85f20c2fa1cc746cee731509dce54d50891923276a196d66c212548cc44fccbb099440a76a10da29b2d3a86d46a56a230c8ead448e964358e8d8cca546a7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_183 : CheckedBlock 0x8084000018001000000000000000000000 0x200000000000000000000026bfff740000000000000000000000000 :=
  ⟨chk 8 8 12 0x95035a547ca6e660fa4b8358ea6f4accd82c312d0d73f4689c95c46cce361ac3aa548d88697e568d61a8c4b84454ea309ea4a4b51ccc524de5186f2ac29d7b3588537c46671b59839acc1d52ec11253aa8d86b10734a89b1367d6086d14e2554b4f12d4a84a84ad365ac33e8b343b041b4379633324a5ee666b59946858dc045a8b52cd360e733236b32d4c38887324ab330c318236627561a9d5a1d495a5e8ea5c2b43a9f52eb3056b0d4e2bec39ca6d830b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_184 : CheckedBlock 0x8084000010001000000000000000000000 0x200000000000000000000026bfff748000000000000000000000000 :=
  ⟨chk 9 10 13 0x88ccd36c311128e3a21469262446b68d36a1acb09b23e560b2a7b39988b3889e52b0b1661318bc6d4632e96196171a8c6c8d42cfc0db5146846c6ca35988da476161c5e7b010950c618c31cc52a0a33d3fc8d961bd664c501246cb26c2673b038cc41b4e223a8c5e3611a6308d9fc05976151a9c268ab478ad25b234d86d8088ba23334383f8699db2c8e8996593d8bc6c21597150f280c8c888e2478a6880d2eca97c6d0e6d0979c50e2367f4ca5d46c51962ac23b178ab2ce61fcb713717196ab619432a31b0e2870cb4790e7f11a43a9c5388d80c8c5588523597151319593b9fa5c6581c4fe570ae874da9546b1037c6c438df2f5984ccbc97831a0546ad2a60ea5b978a59d5469561845e368691b4be5ab30ea26c2d94b4d9fe2ec3588a722e53be4146ad4bd3628d17a58a7075519ac50e7e7ca6e46c310a18c59559a4c9415a8b23af9c1b0cfe464434df39163499d8c329c5387fa1be646cb8a832e2e32e328892f065c965eb31454aa5ec33ed3429e4616323658c3133599574ce372311e30d1615d46cb97cb4bd808a992b0cf539c97e6308f11ea71f26391b2c4583fd0c9cd665a26c9ba735925aad7cb0c9192f24697b0ef29995f246aca5f711d94324b5995825759afb0ca1ccdf22663a149516229728a7f56ace16c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_185 : CheckedBlock 0x84000018001000000000000000000000 0x200000000000000000000826bfff740000000000000000000000000 :=
  ⟨chk 9 9 14 0x9ec1c4f60eb114ea314623b3d4a56228e0228c2ad2a41ac6864c494a734985b0c1d54628e3e037d4d8695035d3cea4e441acd1aa3a895947c99d0c51a3a20c47efe8549442b049b51051c1ce3295882d567530795a810a9537ad5673b0ea166b142aac61ca44f5664a5860c6c153ce61630451859a15571d18699ad229d474d0a3318a3438bf28c4a946c3a6d4c1469b14695618a694f2f23851986a52153e12ac3186ab01c4fa6b55d469f4980cb40bd5fc947f808b30631072946a8d4e294c11468d2522d4a598cb56319182304a3a58c115a471115687f60a5421a754ba8d3609596a8d562d4a30b1428429ff06c30b1558adcfc58aad87432ce55c53d3c9dd9c28cc759988c3216021fc58ad451a9ea227a28e9b0115651d8749a1cb4618ad308c329d462c4234ff43162c308d11b4f51a9e922b456a34c31862354ea39fc66362d42b54e29d2a5fccc5a90d2d431a1666ab0c62c4e65a82fe632d568972143aa5582b3111358955887507596a22955683aa544352ab160b0e1715 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_186 : CheckedBlock 0x84000010001000000000000000000000 0x200000000000000000000826bfff748000000000000000000000000 :=
  ⟨chk 8 8 12 0x5de463acc55112da4cbc54d2f0fe1fcf2c30619d65a0ea4b56a8e571f0b38c84accc9dc665a2cd178eac41b4589fc0c32397af6930b028ebb3191845a142644cc7546959691d0a33a84ca8e9b2d979231474b2462c5967d0b38c94e4bc97b2cfb4d1465a6471d9f892892d769b238b8cb5ec041867f4ed960754a89586b0c5389529d873f4b86188b3aa2e0fe53cde76cb0ea0d68f0754a8a5a6cfec35287545c3e4f2c322e1d49b4ee7ea756c8d46146952b42f5164b41d4564eb2556be44ac35670b10a0fe7722ea34a858a54989318b8aca55f24d8e84d045cc4ca95868459114a9fc26e4622f4b1981fd029b53a8d5ac39984acb41bc22d47593fab465af44a853c8e9a30c51987191874b14653632a7569235ecfc918a7a8c1d4ad51a675996c5e3715 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_187 : CheckedBlock 0x94000004001000000000000000000000 0x200000000000000000000002bfff550000000000000000000000000 :=
  ⟨chk 9 9 16 0x1175eb2c388479c59625c35d4d8225e7928e2a737979574de471917a0debd4d53d5a6462b6a28bd9ec8cf30724619737b0865c06324d52f03b93580d749a0bdae934f2b4c8e0f4f4c8a54bc1569f8e95b146892ae55d1ea8ab7379ec444c8bd0bda99bc448992a6bdc89e44c8995e8b0871c497bc8d2cf3230b0989a79c57b69aea7b0799847547370a9a648e4043ba029926256e8a7191c1d86d319619719638b0dfc5ec9f4393726f3d4789f1f54613799a8d87112422acf2cb698a134ca290d329432346434cfa8c843b4ea2a5196b160c544cd1e285219f828c9ec8d333f099869232a34b5e9e59626288c2c498935e89ec5d564bc17a9353c8450e7a2b643173cb2d8e18409e8123a27b5b474f28ccc6ba54e42990bf1565fd0d864545e9612a35b9ecbe67111215593d2f42330b979319ed74379464f4529e44791db0d3e47214cb2da611ed317733197172428c90199cd422f5186ac5830f13625c51a6f3313a9913b8aa6a22f518ed0c2657f4d60890af44868e1626fa8c5c9e8ad1874d29b2b8c89ea9b5198858c5c09926d87619ed7e4245c99296bd2a215ca2a657a45e7ab141c3c1215ea3d32090a3d7a993cb4d9703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_188 : CheckedBlock 0x84000006001000000000000000000000 0x200000000000000000000003bfff550000000000000000000000000 :=
  ⟨chk 9 9 14 0x7990ab452a8c27a659331b217198e87109fb2e331d5892b264bf23ab11178ae2485851d36a31988895d3501202a304ccf66a2144d5333d8ec84256b55189929643115dc3c1d52e12eb5518994a44da621329badafc1335998829cea994bcb459d362ce96d265217a9497ead09ed9e3a99adc8e42484b125aa314f85afc5884c9f54628d42a78c96115aa6c641244c9fd622c51922458848647294c9fd46b565c0c4b88e97d322744b94703103949034c8b2ca425e38d6eca795291d98c6d7e1c451e364367e2b333839d446cbe4f55640ece2c2b69c4eaa526683841e3729263334b96941ca4cc53214f949c438a534932d4b1d9692f4fc9589e99e7e16a2d4fe17d0b3d8da8c8bafe224a423e4ca8e968da9c28e52cb14e14e909e48fafd322574b4a488a3e9951a5c4bd21088a650329a488190251ca596a5013f8197eb3314bd7a09728e7f1b14628ea5dfe370394c5632fd052cb4ea878ad81e6b723a9a6d5a4cc4ca6c4c8eb4b518388ab1d08ea95072d12e4d89f29506bf0ea879e40f323a4881246bf4fab4a7a3e295124a4948ae79a4a8e362b49492999933309c4948ad097389d43ca66360ab389dc4dd4e46133691329b30d6e0e43c1d6972124222b0d133219ba8c24249295320bd5fa429928e931b115b09155964209f858674dcbe6ead8c84b6524a49951c8425d7e26224d7a949c48e96a0ee9396a66430780885cbc4be7f150ab8790f21aab998a4cd636a304cd4a9b878409458cd2413297a2cd636bf13f9e91fb493f13255a8c146a2225436999c8622d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_189 : CheckedBlock 0x84000004401000000000000000000000 0x200000000000000000000003bfff552000000000000000000000000 :=
  ⟨chk 8 10 12 0x284cb197234642644ca0c98c06369e911099318832b499a985a5331d91c6e430f0a711b87aed5a4fca722e24c56c64f21119089358c5d070f65b1c1422853abb9b828642bb4fc0e69b5fc3e2224229e36bb14e988a790b2e32fd1962c42842667b4f91c6c4cc33cdd7efd908a714541a645fa7e2ec9fa3e6e48425e624b22f374c8b2c854efd0fd8b88dc854ead1622a2b18b8fd24299262a6c3cf2cb8cc0c23d9623c479c4f223e022034d2b6321acbb24c43a423eaac0ca9f10fa991622404b4c44793ea3c4f84ecc6973c9654d418d2f595085089735afc4f89f3089f50c8622ad99898c3c85812e970b4b885a5c4fcce23452363c91d1e53d8789f4f44751ea511f4f90f8ec6c8ec1c4ed972fa792f05fc6ed29f99c8532d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_190 : CheckedBlock 0x84000004011000000000000000000000 0x200000000000000000000003bfff552400000000000000000000000 :=
  ⟨chk 8 9 13 0x13d1968d842a7ecb8cc7432d218ec444761e0fb1b2668ec3d36121a8c749a93248c38a1ca725a998ea5d4645d96c104f42853e524a480c1cfaab12929c55d74fb1925a2acfa13155cce870f5187125a42ccc1831187887b054e938588922a2524551c5c8bc6453ad4559062ac0f3434550615c9fc6cd71729d464b4889bca749c3d96c70de2653b27d7e04b99a5d4613296c748ba6f19a188bb048e9829909ea0c9653823e94a0c96999681c53e972764f52f215a8a709941e2e32a38d91d26490a2e25b2141c3c4ca2a23d611991d87a3206a8f014517479c467670714790d8a9124994ad59703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_191 : CheckedBlock 0x84000004003000000000000000000000 0x200000000000000000000003bfff552410000000000000000000000 :=
  ⟨chk 8 9 13 0x1f496a647ea6e41cea34d074cca47e91f0fd94a6546a511e4c87d16ad31471f4eafd20e69a66529f2663f50a0a28550883b4c99851d2d338dbf4e23f48ba8443d0a46dfab5408969f41f546699c4a5851e5b1b8bbf54a4bc2b7235dc6c4ce5a52428d6b4b8dbf43e8ee096a5e66713a81deb652c8e1ed34cc744190a5192111d52bf62e0fd438fd8ea056a3f487d849193f2126a48487a42cb6992b7ecc5331921621733177637e895a36fd8c92f1fb0b16a5dd44529177e91d22efd4c88ba0c8e86998a8d6b1b8789e8c74388eda6425a48ec84fa0fa8ec85333311d137479333390ad5a711051a963a222bb8784b4d24b532a32364c8972d50720e40d849687783a663b21699350fa1273352cb490b4c8885f9b60e850d39989727c45e9aa51438394b1d8da8c28e0e52887d0e2e5ab2d8f01 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_192 : CheckedBlock 0x84000004001000000000000000000000 0x200000000000000000000003bfff552412000000000000000000000 :=
  ⟨chk 9 9 15 0xc11fb210c68f863a7cd71b11212360afc51a0d0ebb090a3d06cb0c1658c19692d30496982870e221d82758e88da8c25c9ac18cb4c4b50769a02608c13f4304a28710160d7e3a04fb4e1b69888608c1638c181a5c25d822fc2057e4ee42c181a6c96883338bf60aec38835886c86d28f88843b1c40afc8ec8421ed31160b4cde23c80b04949830318e9482fa1c90ca53e5f90191901878a4c8606a311151833831b04de9b1213198e875faec6093d4dd5f8e81b6d26588b4cfb3320613b31a5aea1a665c65012027d09a34c51b2e3280c7465a072996881888c3506bb10386a8dfa13187a757513a8884eb4e5e10f8da744e9e63b21196091cd6030f5d851a3ac114b8ecc5218188d90625f352392f65c648fa525a4a5ca63b2169cb40af1b51848607190c643885d4c90c0d06bf5dbf69e2431d2932340c8e8a3808fd88c3c30606136c1518870877e888bf50651d4c23b217ec0d76bf08ec45821069bc7496911a9cee42d39987eafc51b4c8388fc6ed221ed39791b10f69cbe5a34c69ae234e8e571fa6989d4342ee3657b49e46989bb4e672d8ec8446d7625f21698d312169cde3e1971b0cb9ac3e1719aea6451851d34a6bf60640480828ea665d46971913646d761131b1c5471d22248606237014f48da228cc857683878c725a48c80a523ce0cae0ae9b242484d6fd0c72bc6e06a304d4884ca324d4d888bf448d331b0ca4d90d48d32a34189918e46e3b331832343aed7f17 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_193 : CheckedBlock 0x84000203001000000000000000000000 0x200000000000000000000002bfff554000000000000000000000000 :=
  ⟨chk 8 9 13 0x14920249893989b44d85f089a6cc449849af6630b81b1c2f62a4cc99d4d3a1bc8905f31c46162f443e160a26745ab5261331f1195ec55362f41f444a7c49c3e930b17a2f527153ccbc4589b20447e5e8b4e86722d760eb694b5030995b807ad2bb27f2f24d2c4749faf50756a4c409014c83889d24ed2511014ca5f195ea6cd64748eaec23b014c9f488ab44f82b4590752d2609a774444449a49542938a9070ce50a4d76bd3cc842ecc61bc4b56e93289211165baec319854a11b5d8ee4b45d946931d25a90c04133379c6b24ce421dc96a5c7ef93a832a0e9b0794b60e93085a024d968144d72d49add3295099295214988c879998459d696938a8a5d343ca647c8998d8f9459d496a420798ed2df20f9969dc1ae46794ca5602a3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_194 : CheckedBlock 0x84000201401000000000000000000000 0x200000000000000000000002bfff556000000000000000000000000 :=
  ⟨chk 9 9 14 0x2ecc729223d173308b5083091b4762244844c451e7908b38a4a46e8f195d8a48ea50ccc31e9e2866671079a18c78c84ec3cd24f8a131c4788f50ccdf3258a88caec359330118e11ea199c544de1703a5a1c466ba266169992512663863d6d0f0b87899ce519092a858e24b5910d3cce666610accce1f118acbc2af539b83ca4e5e52c88da44462a799d88faec32a3e9d08b4788b237535d88b3e42628f1cdf4d6247358cc05324541ad2e47c0406f80d4d1ebb0770e26f23a83a5e47498964545d95765e2c97915acd26764d40cebb9bdd51d81a2c47a3e22c47aec7c88f229ac7cc660299a78466b3151f33909d8a8b0a3c9780a7c55df208f3cd7cbda93198a94711e6d176574ae8780d940de798acc4169369f4278990df51478388fb5143d4d764c53b28e5a4db6580c6cb48f207949cee2a5a53b2d2693e41ae6e4dc459ae3f535dc0e4a1dd0d11e3b87745d941c51e13a8f458838ce8b012a2d768fa5da492a1a4dc45853cde7747c069613b251258dd966265027d2e2b45845a7e2a22ca10ee41d17154986f4fc38a7e9311e2228faba2d767905b24c2f8672b9124fd1ebb3c826eb68913a8b50a1e6721 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_195 : CheckedBlock 0x84000201001000000000000000000000 0x200000000000000000000002bfff556400000000000000000000000 :=
  ⟨chk 9 9 14 0x932da2e2b2f08b9d90e23d0b09d9bce22651e8b5fa748e88b968639e5360f2a30618688e9869f33147258a8991f226ea7210c225f2d3e818f2d7c9f4be8710e4f82b753439acbe2726b8eafca984597e422d3255f95309ba9afe3b1f07d4391910f757cc553a0d64ba36bf03e9ad7f3511d5fc4449465c665af910f21d1e43d4b096be596614aa4c1acfa028a1cd6465f26197809f3b30a3c40cfa871324b8308c71333520c94638f99297d0e6b5fa76161b48c8714da1c4743a86b19cc643a2cfa1f4930b2264fa1a46513499459bc494e2874dc848d92da58438873e89da3e6745c843e42c21e5af910f4b30a5446cd611d2d31b9293b2dd6c54d218da2a6b8184ceaf070e2673184c9f44ca066f0ce45606874dafd76a52161768f035a372180a1c81146176954050e758e84863abb42c8f28d4a052a750e6b7c88eafc42e3b5711d80a8c7ca321272d47d47150bb439112ce772129a8f8bb121216955d93b3552897c554322b0b7c91917647e872d8ed3d162332d096d4d2a4ec8426b2d90d3c16bb4c3cd65341ad3b2d1354ed3ca223c13a8b9bafc22e5a9532c2c46c3ec848e0ae7cc8447847cd57e9d3291b0fa518f94a994474ea08b3bacc3e6d6479ad3abf96c053225af911ea5142254ea085cd4d687529394d5f29d12a405f20ea52c663a12a8714a754ea2c24cda12145afd3a1d4438ea10ea5bc9b40d72d9793123c4288b149ad7e9d8587ccb47c81346135c6443e6a655fa76029910e28cd211d321ac80c7442d0ea50872584735a653a2644cc8454cd2ada1d7610f0b2430115d909031170f8592180cd480845a96431f3a9f64ab7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_196 : CheckedBlock 0x84000001801000000000000000000000 0x200000000000000000000002bfff754000000000000000000000000 :=
  ⟨chk 9 9 14 0x11f214ec0c18e1e18f33067438de21699e444e64af930c0d3a1854613c612642190337891c1cc67d09299e06099878fc4c99cc6850674d84c8991f29b319e52aa309945e4621f2320e2552133cccc62aef9132544f91a90b3e4c369092c7d33ab89b0de275333107a99932429acce0fd85d9c9aa5b218dd4e06875da947c88ebf63e096c94ef03103155990f1164b445a5a4d59c6e022331d264479fa9d035c3c7e899292751439ac961e4f45ace16b713e25e4650c3e83c892274de67a9c851712d52890c6cf92331d3e87d09a0ce3f3e85b43a943391b3e90f42d3330a3d3b2581835c3c13a9787c2c8c9019688ec850f29280cb49a0874d9f4f31b2768e84da489912d7c9852a10b2d23221c993c9f44b496936d69d92c0d661f481a641178a90e461ad1b8195c45e2a1f46713391d5e066f0e255cde4a8b3246878df170378cf039085787a64fa9b092d5e4625ab3999252ce1e26490cb49984cd5c9b90d4c87c5c0c32d4a8573eace361849b84ac8666992d24de327d06b8c86b0d7194ec941f4a7d5e431b81a1d76b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_197 : CheckedBlock 0x84000001001100000000000000000000 0x200000000000000000000002bfff754800000000000000000000000 :=
  ⟨chk 9 10 14 0xa311b519fc16d0e9d146176690698da9e428c90b22f1b0bb87a0612a618b8bb1144a9462d53cc6b2751015185d8e451908ad22a44a8c0b6930a8a8efa6196a2a95091c6d4e4be2a254932369a893b0a8d7721ac91f10b879e632c316643c2ce1f0b0bb4851787c6cea2b4534f30f61c4422e6612721818bb0938592b29d770f14e2ec5dc5cab035b8931271712e750ea176754e8938190b0859d52e3f2de1e9507949849ab4d223f2b22a1dc1c9ce5a9503d3682faed5a933aa8c53826e47159f8a7107959d4f215b232570f087ce62a28d573ac0d772161be492a1e20f179187d43d23618538e6bb03a92d2e1c516c32864748ec3e6243c4e54f0314e11672a1b0eb222a717ca4c4cd2e46c8da9c8d888c3e172b11b8fd4d872f26e23d4e12c95a3d2622c22cbf1f2564962a9325618c398b6898da9d860fc319263d2664cd3938881be50f9292c29e320cf5b6260646c8987d4c151229be1f115dc84f222c22e1ea720e2870f99cbc919019789392a6c5385b0f945d25a1b1c3e62e24b1d98add26184ac88f90cdc1273f23e6f170c21a53b254dc0d0ebd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_198 : CheckedBlock 0x8084000001001008000000000000000000 0x200000000000000000000002bfff754800100000000000000000000 :=
  ⟨chk 8 7 12 0x81888d265e18d2192a6c1f602a31030e2a324c40d366f4954a20621e6603f92c0cde9b2364c93325e999facd3ab12665881e65ea74988b1334da1c5388ca0450e66234dac606bd0a79f8a329d362cc0f34b4d89b51a9e0614e9b2ca4843ca9e931b808f914e9911b539694d8f2bd028c1e54dbfd2cce9b81897c6d67239988b26c4dc8c4c94a4457a48e572f09d1f94a25af923a3e53a613aa541f3233084da963a2cc9b4e829ed6670f229ea23d5eac616c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_199 : CheckedBlock 0x84000001001008000000000000000000 0x200000000000000000000802bfff754800100000000000000000000 :=
  ⟨chk 9 9 14 0x147030f99992626c4d927218184ce430140d46a50878181944d378fc1f249439856608781821e670337a6c3a875276928fcde4cacd3a043c0df26107581c954ab129652e1628c8fa6d0b81890a948192ba592b909d44ad0b8183e63f2ba5851e0f2b9087f1626c7c9fb0bab83a8a34abe43f88db1e02a50d24a90128d4a449152031b0f94ac2ceb57a68a514a631153f95f405624dc3ec0df2650388717ca75622c5393e52a51b8839acc40636404f20758fcad01519f532c31620df21599314bc588793a877096795ec858628a50ed3310b34be6349858b12f48e9673f1498e9660eb49618b303cc74ea5eb0edb2180853936f907d52a8c1bd3ab30ada5ebd90949929213a8950ee4ce16750a73caf5f2c38a93317a136bd998a751c94a5a6a14b5eac61613bacc954d26ea7c2e67312761476d4ae962173326629f339dd664a2731f13392cec59c2eaef910d9d84daf4aa23c58966654e9653e6725247cce62b2181c8c4567e2f453bf4a18a79f89f9453723618c71f24942968749639861630c61a9444af4919015192f5e8b30b34e984a7589352c452d3429c53c2cf248d62bd61d243e9662cc1d69a406427d61a663629453af453a6451851b0eda30ca353c74187595e8a77ca931511b618126a5a5da50f0b03f4790b31cc223d324fd8610b4da74c35284db0d25132a75eac60719 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_200 : CheckedBlock 0x84000001001000000000000000000000 0x200000000000000000000002bfff754800108000000000000000000 :=
  ⟨chk 9 10 14 0x1ac2d1fa45c5acb07da6a5a07d519ac7c92f5a47ccb4da9365c0431d9609e6310e7f11d1788792a4d370b1391f91d1f32d3089c93996be43f9941fd2a575193912622ea9d85474d12b1da589923a7d4944b6371790aec538932248a1324b268931322f935f2868a718f0b13347926bb0de1bd2644ace3a10d8ba4c4345a37a4a1270d4762e9b5291b08715d131916620323a9be48588daee2e177531764851248647732231b43c74a78b2c0e3210e97acdf30d3eac411ea70670cf4b4bd4f0b4986322c81a3c91a4c4989397c2d9646c8dc8447885da50e25890a1cc7230988a7ce62a6f9082652525a3d630322e449112643786f38be51e935daf40c67f0754497d4655c224bea38193f4ac4962e29b2d95d4e362641d46b6387f4da8ca991d0d48ea8e634b2932f0998d85f1f26504c9ad2a57518f925731a5aec9b94f98925546a629c3392f53a4d7a3e65ab19994924c571361fd1650cb0cdc3f9373f098d966f171c844a2ea35dccc4d9162c4ac893a592efe23b4b1624a93922c53cc57b59308658a54d99c224ea5297d470323a292bdc889c997610adb0d65f253e43238a88b12f9cb1c0fa99b394b4592f49af445ab2b487f17ab28cba6dee232b0bd29b4b338b11329b6591d52e3229a535374b9cc0c969334444de724ad972dac8931332d589334dd19a5be6162da50d21afcb43e65a26ca592f4d9a43587f0d74b2ba64fa26c97d245d8da4de971752d3602c3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_201 : CheckedBlock 0x94000000001000000000000000000000 0x200000000000000000000002bfff555000000000000000000000000 :=
  ⟨chk 9 10 15 0x52cb70b14795a508b10389ac8a56d84f32532c4fe464855a48d6e22c58a35971910e285213c885d5c90ab49e88b2c6161e45390f3d0712a8713cac6668f8888ba72875b8126999fac43184c6734b29b7349898ce6467965c3c21ebb09b87b0d5a24a8314f151761069305da0d438bc456229c8594e8d12f8585dc45438ba4cf30f65b1c22e7297a66030eb73d30c8e0e1539e83cd74e248c48ce35dbe81e69e929c6d248d2523d370725e29e13938936b72383ca53a13223e4a496233b1969489361c8c24a8f8892927a2d1360e35d26d173948c4d94745d2e0f335d89d849a5e4b1915d51cae91e14745d748f9cda6660a59ac49df54f4c8a9ded3d9999430e72a191c1e0222c1a46b27d169b27a27e422ee4614fb4c8501999bc50e4a14287176799985a013e769bbdc94b48bb2850e2ec7d0de8b3ccceff11080a34d625f5d4583e9ac369770b92adc495235d9012428b12f85c94d61c49087145d3c23e4242ec3253cb2e2a0debb1761126f43ccc45adc808bf9bd761c490aec988bb90d3cf2cb13620c5fa2c6f4e89b47426d9626e464e603215da661ed306f5d8bbaf86f09b4ea1c4d845a6e16bf0934db4e6e454911158bac44ea7e69a5c8590b9ccc64642c0359bda6cb1509b25a5e324f42763e69a332109d8590b698b0cf64642e33454c93718607125a6d0f39286bf0a25f89917e713c8bb29e9b893bfc54b6a25424551992c855a2845d8a14988ba1c5c2eda6176d3218a18fc944c84d12938cc516bf5b96111e23d235db4c929762eda7210c3a882cb0f9ccc67a15a9cc3c5694f9ca24aca9c6992331d1787aee42790994795f378a2d849fc944fe8a99106494994794e8d8c88bd0c48e8a9987ac59703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_202 : CheckedBlock 0x184000000001000000000000000000000 0x200000000000000000000003bfff555000000000000000000000000 :=
  ⟨chk 9 10 17 0x284b70b7af943231118e96e41e964ed23246879093b4fc9fa0f5f58ad422c9cc8e4227f2513f92b2d63190a1aae36498a1c552124a24b1558892cfe431965b1c9092146d6211baec871242cb7162cb92854e373d0c3908cb25d635d4c90b216b72469c8fe2464ec4c4af1b44c84a1c9562cbb284d97f512165f89fa3c9ea7f250e33158d7622273230c355855a3cb7b2c6c222554195611a90e5446d06914c8732d5215ba1c4856a23ccb4e8378e31b44ac57610646cb7c4512b163c3c63a4615cc7b486d24a99ce499a7f15468bb0bb9fad44ba649c95d4e56a16b1d8ac1c224fa2a69b137110219b42193e7ebb5a89708f36ad532494b0ad42d61e2d62a8d5bcf50e116b720e574098ab73b6595d6b6513f299ca24618834653213628587290c350c760e32c8957430d4230c618a1a7db6d3299c9315a4970479b66223d194fcec9fa673592a7441c99225360c6cb265061c4891870745854cca570da6947aec23c4c84791426696348d6a707224091d4e6b074c845c1c999990792df40fb1db088f92883a4cc3693293924b1b1974b22a30d3991d96326b2324b826ecb154cd1e24b190aeb51659ca249f88e9c56a998d8b54d42869e0e33f5ac760e17c46c5f34d4c5a8bf1d5ba1e422dc2a73348ccb0716e23cde23c6d052e0e8fa9c848d247194cc6c5b88d47c54243239989120f1b22d6e7508a9be4a2b72102350f23358576325913e8cc852f1b4c892c556e57445a4a9c969265861bcc318654e666b91c851583a757ed3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_203 : CheckedBlock 0x10084000000001000000000000000000000 0x200000000000000000000013bfff555000000000000000000000000 :=
  ⟨chk 9 11 14 0x45c9fad499a2e9fcf423b61093bda3e67211166588b11599ac62251d45c8576fd186162b56585d897c6d131f11b9797f297ec6408f2b9e4909fd96538bf0999e97e9b858ab14344b2c8593113f4da2596830834b8339568965b0d6226c61c2c12614e93224ce4c65f0b3c8831060799ec5d268958b2d8e0a49d4f2133a4c6d125fc2c5f996116bf85c55fa54d1b0898d8448c51f330831f5324783e8e60f28352c6c4ad6a8a91524e768f11b4196ab743cf430d3f958a4d4cc305090e91a987961cf637210832668f3c8999e62a1e493126cb44ac5770f16e20c8ac957e455161170f0cb16ebfa4c54c21072f1862dd5b1871bae856d3e56d160d6972d28b434c2ad99c8423c99a1e1e2635d28a31eba56d0f0f97c2c4f822e66794c45aadc5ab2e7a11e4cd0f3f9788f96b5d0a4a3d3e0a1c6ab4c33390c551227f3308f99a3447a5e7911e4cd42871256588f24acb18f2f859332b6aecbc47889508aecd65f0b43c3c8a823d3f1592899117151168723a97826b3fadb0e0e6199c85260a4cfe371d112266898dd4c46d330ce7911d99cfe2a2648f1362d54a4fd1e2d56e8787cf408f44ad67a928addfcbfcde66494389964f56a5443c8793e986d2a52b852cce3a224449e455ccf071128fa1f1b61c8576d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_204 : CheckedBlock 0x100084000200001000000000000000000000 0x200000000000000000001013bfff555000000000000000000000000 :=
  ⟨chk 8 9 12 0x6d1130316aa9b2c3893230d8e0ae8f11e9faed6b1b13246c5bd44e2494496cb1b9485a9c41b4a1b2c9492ade2a2ec859535dad41069d85a6454d7616791d261616b0b818b51070b8aade968716a4c813331aed361e2de2a1362dd075da9cbc4b91545841a948b5b837c94b706b91835cdc87a0e62994eafcb08c318731586364fe4a276cb15715d97312a73fa389d8838da7446d3e186bb1868998ab48d939b495346cbf98ade3e53d2524a5b9964b196929dca79234bec22968332ca4b0e722933b92d9432ec22f651efb3b92d662b21 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_205 : CheckedBlock 0x1000c4000000001000000000000000000000 0x200000000000000000001013bfff755000000000000000000000000 :=
  ⟨chk 8 8 12 0x40c52c6c1bc5a93a71b2a632129a4089750979256c30c3bcd14c6c766223a46c0c8d898c7453a36074b4384b8979f8a78db0e5e207315fca412f2fa5861a63215d8b0d34bca8b312d2a5a1c20e62bf27298c860616a890b2a256aa510317ec352db4908b2ad6522269a224a2dfe628324261898dacc30a5cc50e8d81a9e371f26218e5cc1e64a93b2c867624a831ac586b230d65186a1d8653491314bd873f8d88f0b79dc84ac88990a7c65b0c4ec9d997659086195d7f7f1428d89f4397e4ecab96e8b26e49677639082885fa0d3e24a8734a2c2fceac31a8cb1425a87961c6c908ea27d0e5fa2c976915a98959438c35fa360715 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_206 : CheckedBlock 0x100084000000001000000000000000000000 0x200000000000000000001017bfff755000000000000000000000000 :=
  ⟨chk 9 10 16 0xbb12b5a93154c106b09c662b1a3b2c2257661921058aed6a8365c6c0b1a3ad6c6494b1498c332c48a1c30e73211634fe4ab1918b724ab1859691170b24492ac4588a6d2c92ac51b3f8d88db0c53824a8d41ac56acb63c54107538d8a989fd4e374b5b8b11632b0b15adcd9615992ac4538a69654e662835acee2a04dd36a258cac535318d845adca9c6d0e45562bb14e618a724ab165b1e170f196484988cb36d45764c42cb37a5ce616040cdc9dc8490ce6cb2517ead1125d92192adc4e4f21e47558b2e2a0998da472116a2d64a65c54454ae455621438dc944db0c2de2a8b85afc6188b5688aa7c9193b8a95a13937aed976590841ad4a2a645a8b5c1b2c26c4bd7c838ac95620e33116f1522ab1186596729185ba2cc38ac2d7e4bbf858ca416a719889758c6c50814516c33c97e2ecc31258ad5c30e3f1b90ab485871485761c5215a9425fadc5388b24b5111648d593cc56422648321e8958b2c9d8bb8d8bb6589f4b8b516a24b2129ab55d9a42b62a9f2370b4382ecae41ad40af1b5ac945ab2c20d2e995888a89930e36b15f8d4618c3568224e29f2dc456a32523a106b785d2d0e5f9511478db0c30d122cb4f8dc7c4e5593c925a8c56422da41ad4a2a645a932cb05fa652e20ccb8ac95624bb49252dc49642cb0796589c815a69b29e66258b2c9fc6d77472624855a11b41cc5212fd6f1f23608b2fa9c22636b5438b528b2358852c948b5fc2ea622aad1324755a4a5973115a4b91526576870979285662b256586192f454cac44e86b116ad61afd1b03 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_207 : CheckedBlock 0x1000084000200001000000000000000000000 0x200000000000000000011013bfff555000000000000000000000000 :=
  ⟨chk 9 9 14 0x8b08b3cb0c5596961ce445adc2b71b4f9334bca9a970745ab422d6a53d962855a11656586ad838830acc1e972f09f0d6285176556ccc1e516c30e215c1c48b315b92f2cb4765ad6731505b99697c769625f1d4c8839e58618f2f03cb0eb707998b714fa9953a5c1c9493b4c9e63e30c1c4eb25091b2d4b6916e45a844951e49596798aa4c92925082999a822d3222d6ea58f84fa64838b6a64c3339488f1967106130ce229533293c852a644c92383ccc8384fa963f2511e41c47c94c33888394b294c9e422c834c838c1c83a66664dc9b85bcee071513f3392946fa49427d2e27d069b9338ea641968f4c907113714590726c4fa6483a2d7e7108b5b91b13333a99338e8b732c5bafd3e61026c6c8ea94494d7074c8474ca4748ea5c9a993092511e6f09ac319624d4a1969336a64e27901e5071b4c88b5b8cb41c22d7b9881acc53f258a854cdf2511d8da6422d3223d370799946d226c8b23a1064f4db0c8f126b750a74284a52646f225360658da0e9923a27f3d1378ed86a6cb41851071659a487d4c5681c45130b0e0f3322a0ed6e574aeaa73b65a0f4b4582886516b532ba645b9a51e0419860f332064c837a2e3a23d1510647a7f1b0c3079984da470761da42dd162641961f52d4d061b51e54d6927a54d069911620d33332888913303474c265358ad05745b2c32c4a54a994189940d26670895694b43c87a4d966f12617c458de699891b9189988b8e945251078ea667a8f3c84ed0338ad53d16a9ec6c1c56ab716a55d4a4c51e296b55b8224fa4c9e44194b5b85747ad637530e21c5322d54a129388529f672b55b89ed2c22e9f69091986b6b583c750ebb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_208 : CheckedBlock 0x1000084000000001000000000000000000000 0x200000000000000000011013bfff755000000000000000000000000 :=
  ⟨chk 8 10 12 0x1394cc4e45d9368365b1c5da6622aa9b2cc33c898aed0efd0c322ecb3c8659e6c62dc6593143a9c38ac637031fa07150a2c25eb622e3f1b61830e631b131a98ada368b61bf60640d62bf24a22c11e69b2879b4ab666262a111e4c4ceb522abbaa635d8c3386752cac58d76cb7e9511762258619dfb2911626d12116ad23d3e870bb2dd161769922a5da3c52915928712a6fd45b2cf2b5045d4dfa30ef611e9b58afe07370b55b99611e4c9e49997e266675082eeaec33c8bb5b8c32ca29f0f6765ce447430d4f39253612fa4ca97359ec6e072313965a3a4391b495624bd3924d230b59895a1967916e9d9c8595965466f1792c0e2a48c5b9231e59648e7e9d0cb9194f48d6e4d45ba964a0f26d048a0e62a54cc6c4e6462dc3cb2c5b923bdcfd3b15206156890c398953ade263646c5bd4ca994226258b2cf30392d45770f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_209 : CheckedBlock 0x84000000001000000000000000000000 0x200000000000000000111013bfff555000000000000000000000000 :=
  ⟨chk 6 8 8 0x8d9188348e3683845d0685ad59646d4363c545a93242c5fc978aa3e462642652ebf0835d933238d88da248ac8d9703 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_210 : CheckedBlock 0x214000440001000000000000000000000 0x20000000000000000000000abfff000000000000000000000000000 :=
  ⟨chk 7 8 10 0x10924442c42e9ebd4c90b1833512321747bf89fd868abd9981670b32c5c858cb95865d54cb3346c6424c2465b17858465262f506c1586670f2468484da8b1928648cb4464815994f25a73a19092328b196c27f2129da4e16c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_211 : CheckedBlock 0x214000400001200000000000000000000 0x20000000000000000000000abfff040000000000000000000000000 :=
  ⟨chk 7 7 11 0x424c7186971861872d8ca8414b1763840a5c17d42ad61860c8cc916e4a6460c918267918fcd74b24612e6d6190f48eb6304b7246534b787b0d2b2b49c7c10e6d22e8d8c830c2663e9596b049e961246cb8bc848b92d5ba0c45c9130a361ebb079186459219ba855ac5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_212 : CheckedBlock 0x214000400001004000000000000000000 0x20000000000000000000000abfff040000200000000000000000000 :=
  ⟨chk 8 7 13 0x5b8871166f10eb761a7413395b061641c60c2c2432b83c7d8624c9d0fe49adc4ae3e4ad3ac350cb432c6090b968259e437c1d3ac34b83f926b712625d3ac350c8c23616275869992b42e96093ac30b9989d61d467a42c619171874db5d4454d86246bb2bf3960939273534eea33d038aeca6cae6641c8f9071fa5c12f2b16b378f4f27123e24c41d3a9795b043a9074ea85875996895b0c50e2e1fd8648d1741aee430f1829c9514ac546734ba68a8ab424471a8cb616c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_213 : CheckedBlock 0x214000400001000000000000000000000 0x20000000000000000000000abfff040000204000000000000000000 :=
  ⟨chk 9 8 15 0x11f12299832b064b0b01964b3360c8c4ccc3a894f1261328391c1e5b0f13711f9bc5cbd996aaccc0df6599d5d255e89ec8d178785eb2c9d98a04257a9941c8d969f12383a4d2f2118a599392f59631465af62e25d0f2ae7f0ff290e25361e5089b09294c96974ec7c0e2a6a5c4669a752324baf4de252710e246597513fb158624b4d5b4a38c5b69d43f8a16392d204da65182544ea21f4d4ccac608c1919194958e0c52d94c43ca76b61af52613b2511b4d21e0fec30fe2858f99969940cf2559860d35875709761830a0c60a3c0ff7f29b0c8c8a192b1d26bd8584b89d31e6ec31394e8a1195b0ccc50da4216bd50d164725117b68650a532c3c1d58e2769c9061e4d6091713ac3126c150cb67a2cc56e0e21eb3096a1abb0c14a37c5cc387aec43d86097a3b0c4ec8c25c4bd1d879d5e9231579bb0c25c6314232d2e0aacb47a4e6f91af67ac50a113b30e1e4d9e85090f26cf4a3a772d9593b11e9f30c52e8e20d459d947a195392c6461c3ca793b9b88cd1d0915599d3d0626f339c90f2b72783c8d7a93909e4b6885a9e42e672b96896a7496c2e4a1934d494648c387ce46090928e236b70795cb63e42c55e3e2af0b9bb0c9595785ccc4b53a51460cae17258c850af48c9194db1c92b0c49461cfe3246449632a14eca45996e424b76185bb0d3a31c5bd4d271f24a2858215ab304e9bd42c31190f31d2223f190c747a4c43ca149add7b0ba5892c7ca29259cc2c489824e49316e8d0b795a75432d0c34aea222ebb26e9dcac508bb46a465b0f9e93716e07150a6d7a95c7c6397a25d5a136c70bec317a4ac2dd5d871f09b63a3c4e66f2950a740df4f06f60d4d7a45c2f62e8387aee4287 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_214 : CheckedBlock 0x3204000400001000000000000000000000 0x20000000000000000000000bbfff000000000000000000000000000 :=
  ⟨chk 8 9 12 0x2c2950c7a6ac447d639912a23c8fb1d632b19649a96910ad5e8b36882896c619b49491faccb52a2f4b366820d7a8112d619829518a4e8935eac52f2329a48d9a16f4b10ea5a74918a69bd825b93559b36ae534a6b043f8b1919254d42c51f4d60d2d7a4945e96681468a6a055111a8732231e5631d3a5eac52f1912559a5a54424729b083ad66572d4a8afcad624ac58a6c2be66968af9ab04968a1c7e5231c958bacd9ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_215 : CheckedBlock 0x102204000400001000000000000000000000 0x20000000000000000000010bbfff000000000000000000000000000 :=
  ⟨chk 8 10 13 0x9b4cb046389cc7492d3582231823063ac3083598a124ac74987f11292c75866509931d26112931429761af4618bb528a1c75822ec4764ab323ac11185da94c113343441acea26088eca0bb2ccc7a892d60c94496a3659592521e47489b4b041d56624aa16388fa6c284de1b513696088c618a10ea45da52e1e49960af696870c187825d7b45a7865d450d1769d2568725b2917a2ce5a4d53721a95d2582990abb05064ac41aee6e29459a6596619989732c6589732e1f2b01278d4b956a31d18212f8d308b3a28a88b34b986569d097a2af64a14a52ee68314d52d061e6a31d106bd8bac422c5be645b916bd8b846abc419625ba4c3f95e28aa9abe4a9b91820cc21bd1746b2c4995a13a794a5421943ca7563255989307545b244493349a84928999bcb322eae2bc99237255ea0d82cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_216 : CheckedBlock 0x2204000400001000000000000000000000 0x20000000000000000001010bbfff000000000000000000000000000 :=
  ⟨chk 9 8 14 0x254ac986c727a8fa67230c323c5e84e9bd2b3391861d7c4e986c796a848e92d95850c7492cb52a2f44492a4940a26f4ea55422245e88742a84f31da5824caba14f2ad861a555b50c744195f2f4f2284a2564b8a74d7259ec3ca88a7d450f9d91d3053228460a4d2ac9091af8a589b1c5621e5667ec7457e572d64831ebf2d14a4951d1182ceb656d771866330cb6570f13a4b5921ac4584ea2d82c38789923f4d91a5413b254c859bf42ce4a7ec3c4c94d6092553459a64735737859b25262249123a13b1d609230f4389d23a61c3c8eb248f93643c6f61c8d2b4b11fa69822d35f23f7196837a3f250c34aa86461667926f2b0ada1d66284969e5826f089adadc55cd630c59a1d1aa5256318b30f2bb4cc8e1f3d9cb446457a4ce5a2cc8da5a9512d6196630d2aa1689230651c63b5116619d2b499512cc96a2e19e4f5f3f95109723586a125a91b44434619a249ce6b64b4d1186969fe474b8fa5424d4249449a8566cd07f658b312acb8ea1a126b366ac59329 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_217 : CheckedBlock 0x80204000400001000000000000000000000 0x20000000000000000000020bbfff000000000000000000000000000 :=
  ⟨chk 9 10 13 0x9d18a274a344cb422e7a3f57a41d8b210bbb08a316f091669d11e1bc3792b299eaeda213b3d0be4acb45ba0e4d8c35e820e7a94a6ca362c854323123c486b182c7b4891da4f250ca5182294d68314a5e8c12a6adc8c489ad073d5d93525a32c9d9ec8cadd0d8b0f0b5d46961128d2dd765a4528639be971d588cd09b6688351d2c5b9823f642bb052bf6425352312165906a551b14528a8a940d773528a5b69345b84094a4da88c7196b7a5c7506b1328cb30c20d8220c50ca5128716e13b478f25162935998a108741aed83211963068626e528fb345d86f0df5306fb292516932cd5832141ac57b1916651a4a31e0e254a51c84da5522028d0aa58c89512b0719628d66839365b6d0d14a89f3c89b106a58c9963a27c268918fe7184c1c32b0443acd9a136cb0fec30913465a27d4b12d48c8cda13efd122d11a24b5235152a8c28d0a28c83a6d220654da5aa58eac58ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_218 : CheckedBlock 0x400204000400001000000000000000000000 0x20000000000000000000820bbfff000000000000000000000000000 :=
  ⟨chk 9 9 14 0x132b1162d1948346bf2195a4c6889f1622c526d19492b90cec10f29146c512a28e52654ada213ec590b0c24d463463e256c5908950956899652a128e4cd3b13b250a23153247e5ad19c883a4d3d2bed10835189f6587912b57a4da21374729f5b28d86c518a658a7879628cbaad857a276275974fabcce4214611e934accc4ec945b91f11f32a8d26d10c34a84d947331a217d8617d475b62c85432305dccd8647c186893caeeb21e41e52623c144de9531543331431fa58bb0bd5dc8c2f64645a867a2b647eb32d23e5b861a750ea1688a794b3b14f9da0c61868c8eb6c51699185bd5da261cf6430f24a3158212e9d2a3492c2a8c958618b6118a0ff294958751147a8cac9486ba9844b0c832532525af5264a443d33a8c946184e947a8b0eae30d6e4cc275432b14741aecc247d290c141ccdfb6d0836085bc96521123bb0e3f4b4386398428586c518649543290baa84bb61c7c225861e51f529254990222492a5c5653e8360892a4c24d252fb0d4333518bb32c1969fab9231969f32a0c4d8bb3094b1235d9850648d966f0aa2dea32526624b33b48cb4ae5a9958c644fda24e479af8afcfd461473fa593f0c39f9071a339afa546894aa332818769838773693f51958545473926c29b19a8cac4385b69b39a88b094d32dad0d94d2e3e14a714b41c54a0e3511829f37c641375f0aab7a8c9494a560fe870ca5bca6a2d1588344714bb0c292c368a64618c35089697c1e65b2304d3c819672a4a64be52b0da2a32320e252a7ea20ca25c91a965a9368ac58ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_219 : CheckedBlock 0x2000204000402001000000000000000000000 0x20000000000000000004820bbfff000000000000000000000000000 :=
  ⟨chk 8 8 14 0x672ccc9053edb19af838c64fe878509c53f94812ecbb092d689bc8490f659fd8a252879c494ad60e268c253b258f90f2ec2be8d9ca56d19e84f53a49cacbd25227cbe13a9724c18abd4b9866ea143e4279212286ae12ed155e7629b0f133251124c89d25ac108da6b44ea514abc94b7a5c263e1fc8d5d890c1c16d2e9d13355cab99612909fc46d2e176b7498c93fcfc3468a29ad12844ed2eaf1f94a548485651ad121275a680a74d1ae966523234496a66732b498d148433a357625c12b8f8fd2e43487cec86a64bed1126484eaa16289f12611a3bceda33f04692f094b42b709afa7a5f68c7e52a3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_220 : CheckedBlock 0x2000204000400081000000000000000000000 0x20000000000000000004820bbfff002000000000000000000000000 :=
  ⟨chk 6 8 9 0x5dc7d1919a2b5616489d106cd58ca45991b418b15d89587119b9158b2652162c9162910a31624aa4d932b16246aee3f09046c7cb60da16c949b4d28d5d8425271f11218e1ebb5188f92a86b2562d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_221 : CheckedBlock 0x2000204000400001080000000000000000000 0x20000000000000000004820bbfff002080000000000000000000000 :=
  ⟨chk 8 9 13 0xc10c14188fb049ac518a5891915f0735b2c1accb628b147e334f1298392951841a5c29858dff065b12e6b10620e323164246582a39d84bc848c88390b1464ac596484112cd50a6c9087558b2cde315570f209ac1629acab9929b00be6b5ea5e4228d216284ed8562cb4cccc47e7a19aa2ac6323342859ac92743295e2ab023344baf581a2ac653251820ea62b06b213b1f04da0e3ec16685857b330ea019d6cd707498bd4a4c565a5e4233428b2cab94766d348d91b23747a9af416ca65348fcac3ac3546970530ca9b66b256309 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_222 : CheckedBlock 0x2000204000400001000000000000000000000 0x20000000000000000004820bbfff002080080000000000000000000 :=
  ⟨chk 9 9 13 0x4cd2523e4cd1f25b34909194944666f2123251e4f09588b109599899c2563256081d49b5f1e451ca647ac58a9700febfccd7a9d66a84335826886b08d3ab344a8929e5a24259b1f23668ca53a46c3c833d7cea4c8750ea8968a5c83c3d62b328e2bc4798666878849e42be32b117a878264ee912127f272794bc858acb059a35a20bebd1574cc3e421a24f4d190c3cf24844c9213ac34a2a42bd43d62bb10f60891122af15eb19484bac451c7e3241cad9773d17a62a5c47a3f19a7850c84668bb9dc646487f59883d6d5e235772912183890b044b907579ae9607f26e8f66a8536484a3ac5766f09112224536af25ab1948418bb9baf6321837f14f2b6af35a5e42999984f4bd60ccc27a795e856a65931f0ad2c42b6736164ca4668cd15960942715e8b11634594c664a3342c59b6d0bb0da6b48499a430da9af45e9228d0bd49e0e518a311f41d5e6ba5851b0451b165697094a4a9b3f8713346684dc1e52b15788698292d643052a255462ccad4b64b4b099abed62b546cd8fb26121394acf228e12bb0a6c263ec905f8f819d671f23e41d62af649ac254a1478bb25aaf83d1c2f8535782be0e6b2c566083579ad2220e6b23e58a0eb30bea395a5da293 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_223 : CheckedBlock 0x204000400001000000000000000000000 0x20000000000000000024820bbfff000000000000000000000000000 :=
  ⟨chk 9 10 15 0x9b2664f8d1628d117ac3adc846585886b57b1420e63dacd6914989f01fc90a7efec586ccc9f859cfd26d19d89fb444a88f93baca8da26561845a0e9f30c5b89b488c38d84993b511ce42d150cb4146975881630db6cfc2977f4fd2e0e27923c2db2b59ed73f4496d19b610a5a8ac61a0b1b6cfc2ce5ecfe1b619da4c20d6232d3baf9592c54a19aa116299256458b1659867e9f99866a4c66a7c3f99a5452b2968b8dadc196a52dea3379281fea2cb1973f1431f047c9a8d448e227c46c7c4e92b9b985424fd1fa5a1c44846a252e25609356a267e5f50a8d8719107508b728da20dad128c50b36da21a7114b688104dad14686d86a54435a221ad152a8c47d1959942cd3289989f51ab40da95569c45689f8c8558fa842a2a2c7e9a1b4a386b465647cb70da50a8ccd4884aadc9f12a9113e25522689071d4344eab784c342453e0ca930379350e7559b356210986ac4458b128cff3b10958a7c8f80fe8fa4cdad151b0d8ac9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_224 : CheckedBlock 0xa14000040001000000000000000000000 0x20000000000000000000000abfff400000000000000000000000000 :=
  ⟨chk 7 8 10 0xcba7a668309965a34659094daf46585fcec919629b648b3038c0536bf136c937c5c9193664894acc919929b58a1c658c11321951622cbec5183015f9172b5929f11643d621534ea2ccb8b865ac445a7612b7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_225 : CheckedBlock 0x214000040001000000000000000000000 0x20000000000000000000008abfff400000000000000000000000000 :=
  ⟨chk 9 10 14 0x75908a322f3740a2c8a88aa6d8e4c449c5502c90715889532526326122c46991527e69ca6d6a79590f1318b869c3c34e1e81b5d1434e6f5514e1ce2e2624cc7d065f8988a7c6c9da7298581070b94d2cc91929f1a68914b2973726f09649a6930ad9b9a632447b4eea1314fb4c479c506a74582463e8b1270b1295990f49887a241ce6ec90bf94ace162459310194849995464c68b7509d5fa65171708b40a162ae8b4e890a4da642c8588aa2e6e8164c2686b711e26e9f26eb75e89f205922dc9d96d7e23c40b249188fa67239ba7c8494eb7518b75985ea13271092f951314821930bb0cd411e45a9e8e556025ae17192769ba0211f3b24737256b753c85a60c98fcd487a2a51d358c82de1ed322e73a9a3c378c953d1622c8e4ec5bc2c51a2d3e133b0c5447caac56c30940869c2c4988b9fadca989b8ba8ce64ec5bb4c5ba328b9cc4251749947455179da7d1f37a6864cd4aac848790162890b4d19498b113693a9a3c1bc20e329f858a8c5451865b4c662e22ad309b58b261337045add7e455a62f4b71a69f32869c845ba9f0f96890d452d26f358ca7686c114e132af57c4cc3e660ea8d2669e29c1acc68fab86f08f3786fa6a362e2bc31d5f191174098f0f14e4c81374d3c88d63e1e1e2649bc3c8110f4d995066f8594d01cd1f33b5c3c69c2c0df614686f4d8538d634ca7ab9bd1f235e885a6424647b0666162bd4c9170a794a651b1902ab1440b06c210255e13378594d0756288f60a2c11e35a6831a3d82a714e030d869f2162a668ed34f90910b43ce648c8f53839ac4589324c485cde1f4d8ba34a688f11b290e64a51e9901bc93759483e9cd33571299aa1211516a3d0938848ca5334d53b4d6ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_226 : CheckedBlock 0x214000010001000000000000000000000 0x20000000000000000000000abfff440000000000000000000000000 :=
  ⟨chk 9 9 15 0xb12b45894d8fa624cca72776d06d47e6247e7f4d8c841d371721ec3061c1cd61870715aa34d91c10ea7608a756d942c62e315a613719539cc58b2e3b5121e2fe1615abf62ce49185364b4b8fa16244536628d58c2422a45e032546836cad4b404495514051aa32fc59885a03174fd1ab15b895162928a5c962e21695117a690192ac65a7d1460fa632cd6245d6e15e1e566b185a34bd658a331427d6249492d8d967d27e42e2e22d7e24aa694d8bac5960a73fac4929431524a9d8a5d362f0151a3503450cb1614956f172722de2a32c8ac95636d46861996c5196196a75b8b749a542c58624a3cac596196b15b9f413f3f928a36582033f45c5d6e8da68bf5e865adc4aa3426cfe3052580851d6d8a22cb711a4da8f06bf2864fd8221e3fc2ca9a9d961f43eadc4a92529b2d3e91acb5889b5f8cb22ec342442cb414325918cb8ba348b838926c362860ce453613178aab5476722e28e3232c65d144b582146c365ccd624658a2c4b70b4d6d2b92cb6175913324b016185ba7315a38abab42be4abd8584d896b2cf280832ca3aaaa32d8ad3453633431464567f258bd2ce622aa33148097e47d0916e495973f588b72fcbe7d13f0825f98e4a22e28c8b95e35a2ac59632c5f997175ba343f8849fe2a013f14e45874d9c9391863cd36a315a584598b39233515fab5033708bafe0258880a4c18735ada5ab142896d4496a1ca1a7685afd5a136c30af92a730b09a6997a930ea52e3e0bd49d0e0287202bf14a12d80a163a3eac5824cca711a297252965fbd9438797f1710a4d8ad4e6964e4a52b61ec326e618b19da7d46c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_227 : CheckedBlock 0x214000004001000000000000000000000 0x20000000000000000000000abfff450000000000000000000000000 :=
  ⟨chk 9 8 14 0x11d109329095fa7c878a13493718449a867a40448d32733ea3ac304093b90a2d7e2ec8bafd7a2845550251afc286425faf44e853d4d022f4a35085e9c428e47375fb0e72ad2321164cc654628c4e88385c2411f3740850d0681638c751c5c5693a45c9dc84a39ba2d7e2ec34e7b0b063a8e669f18e27c975188ac2c9e89b98c9b96d03175fd0c3e88ed4e7627a9dc3e662751d13b374cce54a04de2b17a69467d2464662e45c45e32c751863c648cd0d271d58b046182532b4991f16d876d3883ca749dca60223c4d8bec328d424f44cac42f60227abd0bda98bda292e9949c8c518b10959e6436d388b109d9a8b6a76472180b0e1e26426e129f14a2029b14540a2d3e4f69627ca293180a6cbb91c5c09ad6d171f4ee522435309f8bd150228c4ba6e4626c4588b809ac4dc7e1ec35f8a7c84485322134706f23d32935ec8c91837d3c4a63a2757a792664215b9cc7456d37235fb0da7070fa94884d7d7a242994f8bd20240b0cf226737202c35184cc8bd45631d03ca66420df170f29958af42c3215ea16132bd28d3e28d86978c91728c57891c56164f45ec662eb12164dd869714e515021315ad1ebd0ad28b4d61a0463a962e0de2f6d74d28a8acf61611f45919e61e23c27b4f47af46097b0b25214f90aed7a18e97212bd859e5a6cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_228 : CheckedBlock 0x214000009001000000000000000000000 0x20000000000000000000000abfff454000000000000000000000000 :=
  ⟨chk 8 9 12 0x49492b4c26d7f1723222abf928790875fc967223c23ebe976987565c2c1e536930fa5991914e13a8710a29e1e1ba7ced262cc41a4c5f8a3a0c633b08314e6f87b2e2e1cccb85ac42750e08387ac44bc2d9612547c2da607147b4c0929ae327141ac434ca19c89b0c6a1a19190de7147a1c29cd61562e2c6764649bce6167949af44248756d362c4a7658a717acb8b8bd232b11a69d058a3c479ad266f09b8c9a6a79d8cb1269690ea109ccde4a13d30c950ed3047c952769afe169f10e5287514715146a73e88fd2c8590b8f8874dca7570faa38c89711f28eaccb616a713e932162744ec2eae871264da8d42043d3e766f10e9f69851dfc9aa5a2ff7b25b35318a3b58c428d2e1e451d2d364704d93b37a9c428da5ea4cf242c5e89b3ca4d0e29c49d2d3b51ce49e8486a7014dc1e1ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_229 : CheckedBlock 0x800000214000001001000000000000000000000 0x20000000000000000000000abfff45c000000000000000000000000 :=
  ⟨chk 9 9 15 0x4f452c54658cb528bf4fcb409f2772d92a9546146c31864853230cbf52cf44b89f41af6ae0a361828d867d8acf4495864fcb4eb0103f9e845a556e48c06b4cb4c4c9e67a850f22dd467d618790f3215ea9c5290a062bf3e89f2471510b378614fb2c4fa8d06b124a21cc62fc5f9344a8956997e6336893196c306f618b15b9f43aab65a17aa12421d5471510e146c33e8a5a1d7b011a655d0e51a9eaa4b4919433d0a1cb632b1093a19964f4a1cb465c546f2110b17a93b499642c56d8723ab96c56a8cf223ec302b3695ed0e2e9315795c8c24d2b2d845a9eae29d46b79f9cc07d87cf54e2c69a15aa314f578a8a78ad3ca9e422b49e83ecf69aa79c88485ba8cb19f84d996c3aa9f48a97eadb08519f4ad388618c38a9f461ab63281092cec6d1463d16992cb54a12590c6449646d35e852cf4ad0f2bd095508ad43e2a2dda61c479142264f33d5ec2c3c9a64ec92b4e5a34cda34c8704d9be42715ec052645d4d21cad1a627a5b3e816e16a3b4d2ab70a10fb159e92b0c6cb42642bd538850ca10b25b4c0432e1e4aa8610fa6a0c65a541073b25e4aa526cb44557e11585b2d067d22a4b8879c487b2cf2bd58a3c43e32909218490b1158b858a3e169b9985ecf414b5387cb45b8b74393d1857aa19c8bf13d5ea6a8f05c67a6b96a9417b612be14b5f4bd6616594a7a7eacdf423e1623d433d91ccc2dcca0daac946320a9c65266b5e8a1277019a89716daccb4b2ab31952c864a14b0b22a8ca7a5b2849d86b8093d24a5f85b4c17f3b4f959187539993d2fa2dd7e654ca2eae9d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_230 : CheckedBlock 0x214000001001040000000000000000000 0x20000000000000008000000abfff45c000000000000000000000000 :=
  ⟨chk 9 9 14 0x1368f1762b3070935dc3d8695052aee9e4653e22d6e135a7c3e16bf23249507969254f42fe3351ab91d23b3d2fb3529e9ec1c9dd0e1ed30a3c66764d4a109b58c666648c8b935c893b8cd4427ac391ce61e0e29b216d324612585d5da65b20f0f16248448eff259e8b121e1a69f90cf66a0979e963235e90f092c8d629b242216bf5b90b4fb4efa6510f438a76997aa117e24685d3da62c686163330b199c745ec548b838ced3f2192c651e21c43adc43b0c92a4227b21186484de4c921be995a62fd43230c38e9434f64227b1d8a93d0bf351219adf4ca126c350c3c2cb3b9089d9bcb7a88c31874f9a8b1a185890b37ccc47562566433b17f3f92c65776116226c5892643aee4208752a6c35a2c3597a2649358aee1e024c84de43aec928919955742c875dac44c90b40add7e465235448c9439689ec95510bb5fc66ae6d11961a72186b38c359cc33996c3c478bf0b6c657a8f8084996f2729e1175761c3d77216989c8bf0f02aa6d7a8f17621c38a2c5d9d586952fd4353 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_231 : CheckedBlock 0x214000001001000000000000000000000 0x20000000000000008000000abfff45c000040000000000000000000 :=
  ⟨chk 8 10 13 0x4f44855b610b13283eac54a8307d58afc9191d879212426d0f4653e93d85b4c2c67e53616998136b153c9c03eac6c2a78eccea22b6431909da2d4e438a75694743c7110648c2672330da47a9517e216cb419f5622ecb10bb50a542ec106bb10650a4e7b234a9b4a39167d5b81ad966f176438a70389bd76798aa842ec96176358bb28e53e766b2092f2180890a2a8358c644f432a664626492899809b5260da790da4ca1c928b732c8576d35e8132cb146bf35c0425434d2a9385869a1e20e46955dadca7a762466d1272169887aa20826d1367abb42c2ed4b26919a88559ea4cf20415d9e55117650cf4908539b6324943d69899955430143af496842c76ea07a5717a45e5a4d0cb9697a379087d5192d2ec83c8c539461bc379ad76838787d246bb5fac6a68f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_232 : CheckedBlock 0x214000000001000000000000000000000 0x20000000000000000000000abfff455000000000000000000000000 :=
  ⟨chk 9 10 16 0x379c485b4c538b185a5c4067285893564b2ab245c85c26fa9d0b185d166e2037b266028dd51ab1a294528abf9bc2e47310379c40de9d1b66e654d96101aa76032113f4f858a4e17158c8936994b1624fa34379172be329452294585cdd7e9b29e0da8d43aec4982350f01298bb37b4e466b027602bf8b8d323317b58912c41b6032115e2622634536c2d1ed34990107f61ce430d7e4f6429d529010714ec7498933b0c249bac21766b232b12528bcc6fb4591a641bd860dea128ec71268f4392328e48d3649a5c4e51223d760ea9318e24d2394d4d0ea1908919fd7ead1a62251a154d3508265a60aa7150a4c486325d5014690969aed1e202202bb44a3434926a14e821cb72501c5330b47832d2d099c842e32710e2909254dc4cc3e6243c8ec5caa654ea2d7eb71399089dc0490adc4ecde9ba58a2afca285156280d8e7a5164e992dc27b4525e4a0fea1808b11372749901424498d6b1285768f0834c89e87f30cca9b5f8588de8f0834caed1a30c26ebe8711ebf50a764617f01186c713d13b0161c842474f4ca674587892a855548d21087225860bf50d152191a7490891c9491d167a15f2126248c91d86433d4e90916e831432515f2194aec23e4648c9492392cf50e021eb72535c8d7e1764ec8d25246c390c05a70724a11b3f478a7a3c2651f0b6995f27c9b8a9ccc54e8f61a8c642c34f47b4e4248cc322a48c478829998cf491965247392464e5874b44837c8c91c3d4e153a7b4d175dc84f21329f2348b951469bc047d0ca2cc6d71737c3c1fc9fa291a0fe8d9490927c46a32236da6f47c8d62cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_233 : CheckedBlock 0x2204000050001000000000000000000000 0x20000000000000000000000bbfff400000000000000000000000000 :=
  ⟨chk 8 9 14 0x24c4886d53c6c2a8989350255cb096526b61c8c7e5229cbe06b5393ed38dc8c2552b598b2ca4b2cc62a544a2eb455d31a9a8acaca4a8a2a2635347e536510259894cc4b384cd64a17c2cd36459bc4c88b8a88f9bc4fa2e62a78dab445c734984aca4424e6938a88b9cd662622c5015668b6b15148a46544204fe48cc62a2cc58c8e3e0af399519bc54b38bca64a29c9b90620d4ed31225face36b7117339450b7ad96b17a5892a862a29cb728a5bc9602fd24a17b3398884cd48c8ca4b49b4310fb2899a7e8624b65809e44fbf66e4c61a106a734c8c89d96e4a163099ad5c2f48b9bbf636c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_234 : CheckedBlock 0x2204000010801000000000000000000000 0x20000000000000000000000bbfff440000000000000000000000000 :=
  ⟨chk 8 9 13 0x1fc2057a205433fab449c914fc6c4093e970653ab04408b787937a78fd8686f10237ab4434ea2f4a2b73f88150c94a1afd1fb1b62c548b93e45e3a21b1b0c534672a54c8a593ea503aca5421d5a3157e88511b8ea1ab160a6c488913a8488fd13691579d5321d58215a6394c3f65223468bf4fe30562652362bcea0ff1b8bc54de2c41f522831fa4092786a2c435a2236d19d89cb449c848adf4b92846a46131f94a2e7f5bacc5b8b73f61a0fe6d07d3fa963623ab705f458b73fc6c21b4b94bf43f89cbf41fd6e951fa1395ba3446a04ff25598fd52e641fe3611a7f5b8b7368fd0ff1b52822d6e7f59e0cca0fe22cce8125325252fd252878d14966eb715a1631d2b67608b56d944b50a22d5b3b9b82b69e7f8bc6e2ac3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_235 : CheckedBlock 0x2204000010011000000000000000000000 0x20000000000000000000000bbfff440800000000000000000000000 :=
  ⟨chk 7 8 12 0x4a845ce68d37acc94a1a235250219952a87b0e2a0a61d9cc950689262a8ca0c8bd2c86886ca4fe4a63b1f43d66b728647e3612ec309542a4d8e1f4a7aaf1b12a1cd861cd66c78e8952774986b04494c61bc3c9fd664a42354eaf01fd1a6f43d662bd82739689f46ca48b34562f298e8af57cb0ca61acb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_236 : CheckedBlock 0x2204000010001000000000000000000000 0x20000000000000000000000bbfff440810000000000000000000000 :=
  ⟨chk 9 9 14 0x2641ce36af21e3051b57a2c60892a868dabd32b30ad46e2a1a33747c23b313055a8115a2b52e609cd36132a71fc6392f6b12e8a8a73998f571361347fab94e672524a5fa2b4fe4a62b43276948689d62a3043e91f7ea644c9ad4f1b5989491b98ab429d6a4ed8f1d1299ca6260c35a66f23a25c51653315e8638c733cc414ec74563b3918e43486a64868a7cc54e594e2bd9cdac5ed0d8243420d022734722a8129ccca793987859a9c9cda63f6b22a2f52f437ea4c494c12524a63731568c718239c565a27256c7c29e6223f3960b1c4ecd13fc6e3a18a71252b33044b53963b44a2a5ab28b4cecc78e829f0b1f94c05fac30499cc26c933999c2b536305274312ecb097436bf4f3784991733965a18b59b597311830187826652cb26e29c65ad64652d4c0a54dcb636d11869488b2a32925249c566eb73f859adc304e68d8c143d972d2630d09c9178eb1d822632943d6e930993792d2fa4621e751331d608b32721b6523ea1eb70decb46a9c5294232d0d2a2868cb96da65632cb72a243e63698a91d252b72524a662cb3b853cc4246b3508329b5a2b7252cb469feb21164997c127259cc3c5291f43d826f11b237538e891c7d0d09b379820b66f45ab4ea2dc5bb4d0f21e5f49852a6c86adc50a035715a4a56e21ab7b4c54fe4b23a24c949d48ad4430d8e0eb1538cc55a07591c7d0d5b9dc399615980925f3fb0cb38d9295688fca41673994a843f8dad15ba369695 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_237 : CheckedBlock 0x2304000000401000000000000000000000 0x20000000000000000000000bbfff410000000000000000000000000 :=
  ⟨chk 9 10 13 0x4f9259c99492a3412f1b579251823061224e4b5f045369274f0da8d47b4c8d9234f92324652cd3a7c6d1e2464269e8f65ad4878a114ab5388879398c8a55ad4c4b8c32fa353243d190fd2fa858214ea124ad30d2448435aa6d1e2d491a3c6391ec12465a85ac263648c5dc6d1e46c8f60d3c4c93924b375b88f60c3e7a8704fa4b238d923658127254ca5e124c53d14db4c648e861c8cca29b698ca5d82b108126f099a93708735b4e4622c22e9f3529f234b83890d4a58c5a91e7f4d48fca436a320ca6d9aa47094c85a92f310a5c25372326e5a4b58ba944b8c35292791836ad49bc8e12998d8834248b5b8c314b619b4b725c33a1e45e9a23e7f1d4c523687a583399586a57eafc12587a4cb89c662107230b4cc64ad316a4247ea3526425a6895b89f18f0f09f698b787a241fc8da354e5b91b24a9d4fc8d96274258e71913e22519848b713f7192b4c988639e848d3f1ba6a8582cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_238 : CheckedBlock 0x3204000000401000000000000000000000 0x20000000000000000000001bbfff410000000000000000000000000 :=
  ⟨chk 9 8 14 0x32c6099a890c71823051f259ea4c18f3d60d1c584b0b2e5218248d845b9228d2d49296113f1743a869a4956226b2509aa7e365a934659e45b8b7928b78aca59a4540adb0c56732929a29e41c564a56df423ef68dab735116b75fcdcab832c23d1a4bdd6e325a28c11314788f13f3192ad4928c0c95328da682b4d346d142368161823e633711f2558d357e4c52913313ecb46e62a3d9426725a7cd418d824a51b2c4b7142c1398c132c2d652b740d359b231826584dc24e6e3da6a3ece46c8a9a72524611e204f315246b1a6a6b375f93111b98cd49a865ad662638cb9bd359b1926a2c33116b4d127359b892afc5fabc4306d4da1e36585352c34d0b0ca63f23161949232d4b1a6cc45aa6a4c45f88343a052e51e471b4c8a71fcbf17ea98c346a1d5a2bc8fc946994d8c9341a687368b2c6434a86668f6088b06d49a3c45c7c19d16bf23e49489698d3ab8398ff315ab356f4b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_239 : CheckedBlock 0x2204000000401000000000000000000000 0x20000000000000000000011bbfff410000000000000000000000000 :=
  ⟨chk 9 8 15 0x12521b4d11fb08c78788f69c742252e34c9dc3cf214e8f23a9dc3d428726e12547995a61843e8848a93a6943886d3429d4231e1e43ca123cbb69c74f33d13e23c40936af998b1162c70839a8a5cd6d2669942c6fa25c9ca4c4bb2d8e798784788b669946394f43c4f586c7a68c7be91b334132839ec76d2796989308f49c74479866914e48cd33d049b1e1e29d1e14f2343e7a872e2cd50cc46584ca5d7e17e49a644fc6c27a4913f4d44b2e4729182578af698812cb2312e9911592a1a13953933692a211e40d464a4b8e863a1e4b0da4cda69ac14984e9fc3fcc42f88153ab431d378f91b25b058626453894c6d3228469a0d6e609290554ca4c529825356f372522a377a6c946a16a712364c51f5bca446e529925da48790f4de4a1fc49c3d4e4dcb9c3c4dc7d075316e2b5868d438535829726e8a94da791f11e65a368b230c360951305968124645c48d771b47824a93a8953a6c3d836711549891d153223c48cfec38d887861a4a4b8ed449b9372a841a4c49b1e3a1068f9ada5834b588629174f13b41a3e14f988b14e69a799ba643f945187154d41fd87239bab45a916b710213a5bd454a5149ca8b379189b29469c8c91ab4081a5cdd06b78ac957e08d589714e89d26a36d1637231699189292e3627486da66ac10fe43d4e5351710645c1fd06992584ccc4d3c1cd4609251627f4ec8d3ecb13a4962a51d4da884a69a8921b471131b2363aa2a8d4883aa9c9914d4cb4d821458fd4c8d29ab525251529a6c5c2353a1b6529998add9b19 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_240 : CheckedBlock 0x2204000002001000000000000000000000 0x20000000000000000000000bbfff410400000000000000000000000 :=
  ⟨chk 9 10 13 0x4344a9633710e9f0b1436d229ca653453a66371f2ae55c9ca966ea78874f9578fc8c2958e1d49d4389d29a3ac7d63191fa1fa6f4a96927a9f8d91f4058ea123a049ce63f1d638abd3c4f957a7c74639336943863a62a526418f39528734c9852a12aa514a46e3b570874f901b49370b4c6e3b01ab9b41e5022554ac79eb4c5b8951161e6033d52852a5d6229a790f33d4091d4dc7e92aa10a75d92a26452cde7ad34e814f398ed2ca58975888e829e3b393cd2ca76b0b5a1da62c426d4b393c99d8f0f040a7d7e12e426b69ec7c4bac48aa1225c09a809dd2eb54c8811029f56afe3606729e1eb16584cc7cb543c52afdfac50abc7d32213575b89510f5716e46e471d508b10f22365a6082de8798839cc6fb4b2622cd1b597ea7452821d834b7eb1e1e3f4b3294879fa5884c95cfeb70850624dcce25aa54aadcfe2646f11b7e89946cb792acd166503fcdd4a7e84dd2b2911b25a2dcdeb6a510eb15bc557e2346d117570dabf10f8a852e4a6d46850d45831d12a5b926a5252ab97e08791ce53787a65a6d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_241 : CheckedBlock 0x2204000000081000000000000000000000 0x20000000000000000000000bbfff412400000000000000000000000 :=
  ⟨chk 9 9 16 0xa541c644c5099bb4c69d2c2eeae50c7c34e320a629cb6d30fa4caed1e2a65664ad34ec3c0bb98a853a2726514d32a1e47b4d324c42650f5db4d4a9508309b96e37256988127d1610f0f2cc47819533317ea2d3abf0bbb4891a3c8ca061e5fac42376b8c89b8409043798d561224a46d179891f1a62c7458b90d073698832fde4a2a76d731037b5b0533190a24c64a0c1699cc2353a7f4c8bf0aacde3655523abb4d03099a91b47c578a6a463f6b166808af24a4d98c3c8482268b190b38ccd44490f408ded68d0535127387ad56234cbf29691820d1ab18ac94918bf3f96f55cbf102455967f5ac245a9232d6022d455e6f2316a2d42d66ead40d361327091a69371974398844a2d6a286a5acd7f171a6235172d420612d3a68b50a741a4c4c8205134d849011b49992b4e6226234ea7092fe48898a35a72591909296276af2511a52e2f190ea42491c94febf1228494b92b4d671f94b345d86d0e6cd0cd36abc1b52a8f6988321a8b1fd7e2244c447b4d2a8b0fe2fe1ab3021a7f8dafd660579252a8969d354a069d2d1f3116b1708b5a8b32d4e71f06d4251f5d829aaf0da8d91aed4211ebb5a8bb0ea49cdaaf1312574d29a22493add2ccb1f69a544996a1d44c53d8d969122b314e59c6c4893331a6c7da6cd08b9888b8a820e6f4d46c9389133acc86a2ed243486a36b33fafe5216b1f0b58fc344b501a38aba7abb87a3c4b57625a999c8931770f918265a650b04266725451796cc411a995d9a723a9845ad42256b2d948d3117264ff2d1a6af8da547e82528d21a7532accfebf8e84357e87acc4269a11f4d9692d8a896a261e08347ad50f91aed62d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_242 : CheckedBlock 0x2204000000001000000000000000000000 0x20000000000000000000000bbfff412480000000000000000000000 :=
  ⟨chk 9 10 13 0xa522a08ac3d7e8791a744193611acd2cda2990a69f4a4a5b1d5a8970895a9245aa7d8a31457b353218ebf2656648c31d7e26e919578aa3d6a6f5dc6c379222129f3a901878a70fa10925a147d8a91d91a3c23d09288631cc24a6d126f5a823646af18e48e030f106489190af99ca536041c65294d9462a2bc9a9c4236b62bc94a047a0fe650caa738d351203f8ca528d599bc3f9298a94d48c496463532a7d9acb13e27c3353e6503ec96ae1f6468fb489d2d34b2ea11e7d157b0a9f5353c749b89d8a86f29eaf986af599991f126a726e56501afccc47e62a184ac7d66c726e23e6f5388ec06ae2035f27caf8a75799c20263afa3e67230a7476d24344db149d998892cd8f194b842c2448e3b6922e494c74e84de4f338684953daccdcc784848e9b33123a6aee026529a2334fa198f155f91d23ac719a3344d9769d13a97379942d28531e3a5359a7929a29a93638b3d36461378ba0d972d0835d859aec4753a93a791d23a96d0c8b86f127535386f1375306fb4c5ce34d44847a0ca68cd23d066f65c64126b0cf454d4f2d47892cf453cb58e9ac061ec1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_243 : CheckedBlock 0x80204000110001000000000000000000000 0x20000000000000000000020bbfff400000000000000000000000000 :=
  ⟨chk 8 9 12 0x146c725a92839a344996a24c92b0c59ac4e6b79489325afd126949254a65aa36385fd46765b25222ac714b1d246a58b128b0139898c7d8e8d5191524b01276c77e89fa66c30fe0be8d24ce64fc9fafcaea30af2fe660af49cb69617f159db1e0e6b063c55462963a16ac70756388ab1e02b37ea6c294de22a7f11a454feb75191522abf2c41fd7e2fc4fd1ab12dadd6628c39afc4565a147299f8b8c5501a782354e28e2b4d1518acb66e2022d99442947155f9fd871b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_244 : CheckedBlock 0x80304000050001000000000000000000000 0x20000000000000000000020bbfff500000000000000000000000000 :=
  ⟨chk 7 7 10 0x1312dc8391b41ea6711792362afd153399497e898c5636c1060d466e3f632a288388a41d627103ad5636c19888a88b5bd1463e5422c8dacd6e51a364b710bfa99370939b8e3157e89f2cc59a2c7ec6d6e2a6fd14e9b1fb1b609334944958e390c145945496da652363056226f19ca8319fef6a724a45933638bdc8e362fcb1236b49fb7b9bc55474d14d9f9253b84fa471b5b907146838a759a3483a7dfb29 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_245 : CheckedBlock 0x80304000010001000000000000000000000 0x20000000000000000000020bbfff540000000000000000000000000 :=
  ⟨chk 9 9 16 0x2868da642dd1653e362362a236c316e8d32d351d14a19694d4e9a46e3a061cde2b1b1159b9378dbf46189fc6d071d3f8c731432e4c18b1b9bd441b47f1971941c742c33f4548ab163623629516c565bf53e0b74691b919fc3f446a2eb630d970fb3a8c4d8bab054e2dd0714557b2ca2a53672be3131b8491b4de2b4d46929182a6dd5154663ab10fe454d61873109f51c56361465ba2c14dad95bbdade2b1b2c43fa0e4c92923646c9b1508acee0e2964a65519ad1a15342a6c948e428c9aa160e4954a4d4a514b6d3f8a36299499a6f157e89f22cb75e89b1318d836a147f8e89bb15fa651fa23a9b63856e6f4d476371522a2950726536bdba8a2a048390721e61a8eb66b0b739a2c06539c9ca6947234deb622c83adc56d6f152f4ff1bb38b322c41ca2a64a2c95466b146252a383db45189f9ac9f8265466baaa7e0e4fcc58dc745b843c1d36bd0b7398734d89b9ce3626c8b6289facc4dc1c27e61d6cf245a8c9bc6cd6fdc1afc5f9534d8afdad663069e2364ca6c2563a4cacd6a54d254a4a98b346ac5963044687f8ea8c94a372307f087d24aea54d91d2656605f2ba3417cff1d51ad43f8bf23a2651a6b59846acc7eb0516734387ecdc4d63a20f3535b1c20f356386c23afd8a89b15ec76084ab1e0e73253234990f0c73063b250c752982fd17e23a7f518a7cdea253c5fca5fb1b13587b2d874b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_246 : CheckedBlock 0x81204000010001000000000000000000000 0x20000000000000000000021bbfff500000000000000000000000000 :=
  ⟨chk 8 9 13 0x19c1c496a667e546aaa307d388990fa71ada6c51a6228d8a1f43ed3562cb0a7a698a31466a46a7948bd14660b34a8a4655438a7f519bd362b1b14619ab14d96d534b1246c545596264388991c6b69b1625eb2e5211b4d3145197e388c53034d4cca451851a7c8da68a32c59b158d9942bf53a189fa8c9b83861b2c48e9a19b1b27c0da7156b0e6329538a6c6c91acc4de629309bc6d46335235389b8c1a6b35269f1828382b66f3114d56a9e36c38a85360f29145599073c8b730507969f446d0a8d182948a38db3562732521469f3885bc6c38ca6a215b1b0ad8dcde620e28b22ac12524a413f1556cdd161829f4dd0c2b53614729adc1d26153b0b2c54e36872960db1b3fa8d4e1829b1665b8b342a34032cdd37316081953560a6ce2cd58a04244a8d566630449c1d3654c50e5315019aa7546e3558acde36c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_247 : CheckedBlock 0x180204000010001000000000000000000000 0x20000000000000000000031bbfff500000000000000000000000000 :=
  ⟨chk 7 9 11 0x15acd0714f89f37daca18a2c96474b1462869b66923a5c7c2351614e9623a39a2d6e1667f08d598658b7a5cfcbf2916b7e92911dc6d36971f5187513f29151a5c949b9378f835ace52fd66a9c4d84969a810bad3647295b94d4b51f0999f4a59ba6d825352d514a292d9fa87331222063a2ccaf46ca596b10536a26523ab165832a8ca6a95fac5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_248 : CheckedBlock 0x10080204000010001000000000000000000000 0x20000000000000000001031bbfff500000000000000000000000000 :=
  ⟨chk 9 8 15 0x1468315a48c8dcb547770ad6688b51841a8e369f2862de9628e360e2a34fa631d1fa3f6da1faa8d2d6ec30ad3f59a13ecda18bd2560e28c569c439cb6d6514a2ab42c2732fa8c334ce28ce6fd09f518c728c11d467327ebe24647072861ce5a2dc579cc5b9469f9ba2c6689fa18bd2469583a6eb650c6b1435b850add871516192c8e96930b3458968a32fc8c28d1a57acc4a9474d658c348c5993f91c9c52d758aa7f5115313ecd93a47318d89f93f65d445d6a203372b75ad977a5d462b370a1a28cb9f89f9ac8e4a4dd1b1874b29211b46dc6de9bc54b092292865b0c65adc619fede8f88fd2ca196acdfaa722a8d88a93f5ac748acb536234b3137070835292d4fc6d4624a29ce6b32863364b150fe2fd8623a4697ec307fb7a46b32dc6d6e1224d99ca6a4a3ea7c488a20928329a9152abd96b11262649332951408631867f1faa5879459238d853d6d4b8f852c54fe2a271041d44e3594f95c27e3614a7113138c563a13e6d13e91285fa65518a3554838fd4cb0c26d872315a46c9151828eb65f45a7d7e24c24a3aa313329a915792d1227d4fb2d62c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_249 : CheckedBlock 0x80204000010001000000000000000000000 0x20000000000000000101031bbfff500000000000000000000000000 :=
  ⟨chk 8 8 12 0x9b2eb2721f510de51b2c5e84dd3f51137a8c959a5444dea3592a24dd9b2553c7c63865d164630496b2e6e065a6a6c96c1c234de47502cb998b328a0a366b066e9b8fac45c64a2c4ac94fbe95b87c945f93b4dc1d8e13e8b19a27e76932862f745b8c966e16e10a8d22afc186bf9da8c546b217f7b31e772d16e418a7dec1877b46afee33708d6684d9fd4631cacd44a798f3b9687f2f6c333427d9a53c51d44f33b9ba9c25420d3ea301fc934f0a7a0f2b2552a365ab18dc5420ebf408bf2f424f7591d3458851e5d4f2d0919688b0fec35f84f94b1d0a736cdc17d4f2d51d4425b595f8626b32d0694294b1d51c5636c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_250 : CheckedBlock 0x80204000002001000000000000000000000 0x20000000000000000000020bbfff410000000000000000000000000 :=
  ⟨chk 8 8 14 0x1291314699c90ab4808cefd17b4c858a656a2b44c89b2b50f234f858cfc808274e32924652c0532569fd7f1b08b26a99808498dc6791c1c8c94e26c539e61e4fb2c5da9a29c538bf374084994e8096c9b6385f29c87a1c43c47cbf4b2db1c8ac6c4f91b458534985f22d070579ea471b43af542c108ca069a079485025197d6a28c4c89b27e4640ad4429365189fd6c9d101ada0516bf8388c90790919a29e42030f3c8a55fa744f9075a880a957f297e89f081264fe246995188158ad4ad832a651615b9a917099f91515a81116a32120bd91c849a03295d4aa380a6cfebf8db1456c4b56f4b32894db412594ade971f2f91b12a21d4e5dc7c92a36a30fd2fc754222ab727e6b07f3c9469b13f8eaecfd878993144288a9331b3f92941c26cff1b51a948d80d72d4cb15472323621c73588529d473025a34e71b3fadd7ed1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_251 : CheckedBlock 0x80204000000001002000000000000000000 0x20000000000000000000020bbfff412000000000000000000000000 :=
  ⟨chk 8 9 12 0x2dc18f2144d0c48663250cd485fa0bb90d0c84a634d6095c1125b47a342425b478809368f66a7c16369809094956e163098384959a8f11ebb2341bd1e24a8f4da7d43230a5b495131e3a23e9b262bba981c53ac1588608c74392c2c6d25b84b0b6877ed1c4788f7e9ae9630458cd460c94a389f6093709fa3b06cafd9088f2c498a4a405facd4684b11f5312560c8460ab24048b1129ba9a1c60880a6d1e54e62cd50c641e5620f2b1ca93d18e792d21c5423cc7450cbb3cac6f62c4c5060d966e2b2c12b5fb338c833cdc92a7b530814d8fd1fb4b46b341c582b18089aac45eeb71d17b9b9824789eab2c1a98388f2c158c96430f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_252 : CheckedBlock 0x80204000000001000000000000000000000 0x20000000000000000000020bbfff412000002000000000000000000 :=
  ⟨chk 9 10 16 0x33462c3c5685691e80c762a54c469fc4ed4b8e8993fad60ebf1823061e8d89d15b150b54093a204b53fc1d7e870e27e883cd58a2645f13f83cd6022b4568ad2be435318256cfc5f87fa18bf5bd1f3b22a9a852c854711214d213fe0c9651c5adbc296427f9dc6e6e274bf11230460a3cdecd090bf498d0d3a3048090137b34bf47cee329f0a75a84794e44ad59a55484944a991f23f6109fc6ea64380921a5c1d7eb7044c051e23c4c8296036f4788e4224660c044051223c39d4d6a57668a524680c1c4048b3587349e668f14a1170762a657e46c998fe5ac1c39a3c46ce289305624cca98df192362467f8388c9fd322951922ac747afc60a461fc14594d7cff230d2c10c1ac8c122a26a60d2c1202898ea844063615e0e1fc404473fc6d321b42a70135b1d1eb543847a252306f9b86d47b34638c15888f11ecd50c6443a0e23683c8441e46b14c852cdc4967f2307191892c8ce6b147ad454d4a31e0e588929ccc50d648cda0b66b52c051e4cafd3e9b24a48d3221ec13c8fd14a91c6c4dd824f44e91547d664a59447c8e367990806749d06a7a3e471b09d9088387b05625b88f11f0108f83c245298218258a3c6a18e6f2468fa988f24a48eb35390858a251b1911b9082da3cb7448575280d68957e7e8f918c727e3f5128f8cad441943609015b8ad6393726c3c88c0aec148e62831069147c3d0ebb2020aa29516acd4c31d82182c7a9ac458858a3ca766a3632091ac57651ebe8f16251ea626e8fafdbc2ec58898c66a76f1629b478dc5393126f1b4251ec75a94d454c13346089623d8e4658a798788db342d8b118a314964ce873148e4229c1be530146c653e5a50f13a4054f190479cc8b53ad56ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_253 : CheckedBlock 0x400204000018001000000000000000000000 0x20000000000000000000820bbfff400000000000000000000000000 :=
  ⟨chk 8 8 11 0x3443391ba3acc2558251ac45f9a62c5469f1fa214ad2f868c6d2a087a7b044084aa1d831f1fe022b456a343c91a0fc1f9e5829504b8fd1aa353883acc3194aa320212a9712a3ea1e9e0a335d3454696406be3f8f93122b3b87b0562c320261880b0c852021874b33a1dfa30d012944c54ebd0bd308858a94f43c61c7d43a5a1c4194ab1021e964e6be3f61821cd683b0e1e0fc83b0c8a86743c2a9de633b37a558221ca58971dc8e0799c98295af8fc538d629c14ac19ccce770f27d4693 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_254 : CheckedBlock 0x404204000010001000000000000000000000 0x20000000000000000000820bbfff408000000000000000000000000 :=
  ⟨chk 6 7 9 0x4c498ac48380cac351b14c198da45185eb04a3a59331464ce968114628e96d1948a321e18287a598428e971f11fa5ca54e12e52c4fcce6205f0f4e2c368a8c4cd0215a8161afd8b39 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_255 : CheckedBlock 0x600204000010001000000000000000000000 0x20000000000000000000860bbfff408000000000000000000000000 :=
  ⟨chk 8 9 13 0x29252ca5d3e72c329625d4b5a94b12b4f61cc44a851a5586d10af59a4e4c45b8a1438fd3f85a4e6c3a3d2e7e344acd24aa8a34d8b548c4a96b438feb71497eb0e973f24622d3e18759379230b4d450e34c7eb0cdf3ba5d3e2aa70b74569a30c0c3b4d3e5b3b98824ab35b947511431a3078acb652b1038a8d7e08b38ca523252b109951a46bfac8388574c9fc25c48caea53f88b4fa8c32d234d92eb1051c1e5215c454af3fa49071396892d98a6454e0f29adafd86c50a72d5154f93b13b61b1451c8d7e2474f16f434fca79239fafca694f2d31596ac6ea29c7f16e4ed86bf28e5781633b4bb0e9e10f472d253d473b8acb42fd3f5b92d2fd8723b38839fa968a74fd6a4fc9fad54f40a46870becb42d8ff3ba7b0e9701 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_256 : CheckedBlock 0x400204000010001000000000000000000000 0x20000000000000000002860bbfff408000000000000000000000000 :=
  ⟨chk 9 10 16 0x65a9d0111f928cb368cb29c32d4e6d8ccc452e0243d87070a5c1e02fd0ad3c89328ccb368c341c55d86bf62ce45e951a590f21ca32971f5387d58b04838d14c90723e24a45a8e7e6b125a8cc4838a541d63474f88b14b8fa9c45ad432ebea59fc47d5f9587f02fdad4f1fa5a8cbf12a49566b15b8a8d7c6296228c8b2fe964e4b1092ce546256955bd4492a72d1af851a0e9b34c988a8dfe4b4ba9cfc7ea724e45f8fda9cfeb2544405fa5bad41519fa9ed739a5c7c34c9983852e3e3f88b5aa556e1627f65d1d863f441c68a668f390d618b31ac8a30fe529c5621475f5fa7c4c88b53868d1c4c52692d2cfe1fc52e3e4667f310ee24d4e555197e196952cd62b712b2c56e2c48b658bf0b1bad7c4fcae0e0a329725a9d442dcfd1fb4b5ad1ca5ce63e126b70ee58c645889cd6d19162c6c96a24953968d7c7ea4a2c56a14628da3259c8a32c5974b9fb0cca1254dc1c45856c95373f0cb3f8d1498a327ea711ab1b58cba9adc2c6be13ec51465b97f4b16eb125641c83add622b692da449846add62770b14ba2ac5a8892ac462915a35f16269931a5d4e7ec31017e90707f5bcac06d53adcff4b439072873312b83898aa27f65b0d2a1876b0b33fb2c59add63473989316ab0a8c454fe62afc31b25a6a2ab110729d461465ac1e2b5524a4954623e32d4f6b16325ab82ceeaad162cb9988b11f599499fa8dfb191464e52613b59c94498933bdad6e4c42c56e1b547516195327e45dac7e93f9cb0e3e2b44696a65ac4584b0d5dfa116c306145a9d6e87a3d2d0329 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_257 : CheckedBlock 0x400204000100001000000000000000000000 0x20000000000000000000820bbfff410000000000000000000000000 :=
  ⟨chk 8 9 13 0xfd1268fc1c22e0f2909c8bf5f8f982c728e1833b37c6c2556e1298f97d46a111b9c90d2dc4ae430711b55d834f37811b39abd7d0d8fc8c10f31a58fd9d80d731b5d2cce838c111f4bdac9d931235fa285826f0951424ca1d8283c8ec227a8d1234c9e483c843067b49a9898d4428d4f3986852a8c4ec98a76a73794ac163c3c24a655b8c551a5a13952a8ca588babade3e16e7383822a7f5bd2d2318a9695791c1c28cae18a99ad92d1bcff4f8da1a10e1bceafd04b4b96141ebe1171f7ea653abf2b24a64224d4a11532a5453839c94da8d2956e0a349063cf603510289be7a83829cdf5763a37211164992aa56086b4a42370790afc8fc3d32d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_258 : CheckedBlock 0x400204000004001000000000000000000000 0x20000000000000000000820bbfff510000000000000000000000000 :=
  ⟨chk 8 8 12 0x10714e6710f2fd328b20f5115b83b4c5f90f838aa94465a5a9919641d42bdb09071fa26e0e791fa56e0ebfa9a745f869c1ca234d6b0d13e022d7b53adafe0e34c69d1c2af793fc8c91923a3e545f96d91af42945254b69187a3c8ca73ba7c6c2fd02204a3538a77e8992c5971913590996232797e840bf4262fd5faf42c279908fd5fa653a2c43f53b5fc1c2d699a594b1634d9684f87f528814b94e774f8dc0456d7e958b51a641cf35fa38bf32c4fd962d4a383cb5624b44fc6c4bb2c2945ae1e971f276485a64844ccee5b07808b126247e02284a52031f519015fbf63329 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_259 : CheckedBlock 0x400204000000001000000000000000000000 0x20000000000000000000820bbfff514000000000000000000000000 :=
  ⟨chk 9 9 14 0xcb13d838fd41ce22471b1fa34d7671123a7d1c53ca7985a654d4f4f64707ad91b43d4e162b565c844ea525684e92953cc44e8a14ba1c98afdfa54597190a99c56a22c5fc6c9485fd5523a9c8446d6a9983838ad48dc845ae96296664cd4b9aafdfa2d45aac5970114e26d5a2c490cec5193649563332d629c3aa8cd629d371f6381452afd121a38529be9f1b0fa2549d47d6247c2365ba5c54a7a632b3ab1c2429f8d841ebe4fc861b232aa27465af42c4dea7868b347c3edac838a78acec296be9b63c3c5885394aa32c61a29452e3e17d2ba394c2c54aa363c652e4844854b25cdf4f13d9084396d3f2307612187cf4b658490d652a9d29629c8aaa3592294b8088dc06420a353ced2187b1c4f8878b6a7638ac98421f3d2d9d44fc6c4e92587b1d0ebd508490993ea74878ef1514a26662951010a78d8955c4bd80d3cde1391fb1c31eae958fd2c2561a5091b14ec73c94f27ebb0f24ca544286d0da794ca9e6255ca12d21e53f1b03ad3cdec780cf441ebe55c8ac8e1e41c83c044ba7c8aa770fc3863d5d07061e8e873a976079c39d54f1b14e10ea78da7c55e770fa7c85a6c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_260 : CheckedBlock 0x204000002001000000000000000000000 0x20000000000000000004820bbfff400000000000000000000000000 :=
  ⟨chk 9 11 15 0x15f2624d2523062a27f2935d2c182a7a987f183155181473f3584b92c557e810ea2730913984d845184928e56b7162cb949292024bc95070b195adce6455071462dd7e143390a12fe72b7162cb16ca50222b4b22b71182456724565737257290feb388fc24425463cd169618a6b5fa055b6d07f65a361a3152d50e2dc5b9fc60c042de5253a2b592528dd2d2a4548aa144fc24426022575f94d9c8d91f848a129f1b8a868d7d2b46e53591298f94587d2d461fd290a3abce5010d65b8406f7371fe37155f887c045b9398391f4e66b292025f8c158c64fa252a714e4062a7f1018a8cb5292b2f8a727e52ec2a327e47eb61b4a395adc58b2e5206d808a5589fe366514628e2a52c45636bf8088d82d9fd6eb3589cc5b9462dd7e2fc58a8a5b17e2c5962fc9f14f6151ca45a81468a7129989fc4fe5652c9fca54e126a129e1e6733162851a4cc18a9cc424feb391f0879ad4e16d0e5f28e5191f28d0e7fa5846c3fcfee3155fa055b4d0b19286d23eb732c1c9a707069d7e0e4e6967394907147c4d3e372d058cfd8a10f51a9d320a3539633f948a3464d316223f09538d18a82933f58c56765b0a3539198a962c11313f93f31487cc4c1518288a7389fd62cba68b70b1538b140b14183199d94f2eb372d73fa6c56360d196c7c5fac48496240b160f0d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_261 : CheckedBlock 0x204000000081000000000000000000000 0x20000000000000000004820bbfff402000000000000000000000000 :=
  ⟨chk 8 10 15 0x10f10d47c92d16127f10f13f2fa3492b3526d327e1830f21e818a90913984ca49f94b83c363ea3017339a36127f9f9a608d33566a73162d2a759915869fc4fc7f808456127f59afc771b21243c2c67f2b8a92512511fa5c26e31512559ac5024249f0c19596a2c52d20f2b84c7c2c4b5424d1a6c561a028d1a3fd9e33150a3a6c063616695272206971f21207ea70d1498208929528d4e5f9f9398f80caa71a251a4cbf3f27212293a5c7eca8d08d929090a32559ac449453b4d9a51a7e525b1153f810d2228e9141abc3ea7c0a3294a8869456a13f94a364a4b4a6a2b0d849fd62cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_262 : CheckedBlock 0x204000000001000000000000000000000 0x20000000000000000004820bbfff402080000000000000000000000 :=
  ⟨chk 9 10 13 0x2370959a34469090569370940c95460a3a6c663771146608a33363612983a6cd3a989b28c60cdc519a71b3489684ccfe36b311b59a8d1b0123643d8223e8791baab35461470fa988146c1fb049fa1a2033f8d856c34b647d36a3348d324a368404ff3f8d88d97cb6a346a9c9688db352d928219fe1229c4bafd8211a1f4ff1b04acce1a87b05664d4165661c5367f51ac4849098f858abe6e47c878d36514ab18684a4e2950af99aa6c123e1e4d14b58a27f0929c2861247d828156a8e724cca323e51d2c9b16209fc251aa38a90f2c49891a58c7c519631540d140fecd4d91526c1cd377f338426567f07f1f51cdc26c5766840b348d5682fab5472992858abc5ea6c578952bd3625a4ae12a346892c24af58ca42644ee52d1968af2622b51a7525a9591fa597e130d83a4c3e835a8d9a10135a8c83945659312fd1b4d06b51b364a314a72027d17ea1202454bf46c9453e2a6994f14347accb46088351b36364c46093283b361a202831092133186b144983fc350962d64425963045aa8e1ab12122344cb14d6bf11b4950614e7960b34ca04cb15471b17ea1080a348aab54628d7e1f56325094c04b12fd461263cca449a855a1326b0ca2da6c51a1c9360b34e6424bf083518bf56db45390149546588a35fd345f860c548aa0e29d83759dc343593222a93568a6c2515212b160b35029f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_263 : CheckedBlock 0x804000410001000000000000000000000 0x20000000000000000000002abfff000000000000000000000000000 :=
  ⟨chk 8 9 12 0x12f1a286cad86c704ad86879fa4e2465afd14ba9909095296af84c8d66256fd0c12da570f12f43cd63f6764449f4ce56c761c7c4f4599fd2a1fc98c358e095869bc4da6491925599fc868914c8af8b896c5e531b668931d49389114948cbe5b297ec2c4366655c2569792c3d664942153e0de834a845e9e6f2169759c6d8e49c31e564cd964d0be4b4ea4d6361d493a5566204989d4244eb2965c361245c8b933869bc8b86523c4191e3743e120df3385863a442bc579d4579266624b3148a6e36ab14929902424ea1021fceb331094087f32c9536b366ac458a3603526b5b359b48781aab66b36dac4bc6ce252c27e2e25d573309755886ac53f236592716161961869338bcb49796194c25fac5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_264 : CheckedBlock 0x8804000400001000000000000000000000 0x20000000000000000000002abfff010000000000000000000000000 :=
  ⟨chk 9 9 14 0xc1968d1558934d5961a35316668cd6470917a2ac55a556625b3d61be40cb66c8e4219a51647119292f11b37c8c06f5ec253b49b2c544bd15ecd888c72a60af23ea76b66c8cac99b1184aae66b10e212e484889bd2671ad921267238d90961849a470912f2472184be4109639d47c9fa7949986971fa52c652472124254521979e44bd26b184aad96c524a6193b2b258adda255a7a30e420236135fa888d30e7b2b031cf24f65725acccc8eab22bb2b9ecee220a1aae124453d22244488cf52aab61cac9accc438611354acad8626a21e9f5199a9631c4ceb2a549c3c888aad2b2b9ecedf221213293909e453cf916607357c855617b213ca4d3224c90a0c41add873d13d4244f506af31855b444c69612ac125b319ebe40f27fa5c26ce535673391aec314ee18d2a50cbdddd624c498be4426a698ac59a8d909212f946c21b094ad3b608559bd25262958b155c259b23598ae8acd44999abe44feb2235a3110877c93293256444d1a1adc8492a8d88799aac1dc7e5895d9e95fa5886c244ad2a8d5b895c2488a7a5f15d4aaae426967755c8d7646c5b3f44689fa3622bb24646896b0612276bb54df24ecbb13ba89f25748ed450955a26229513b9a91d4a92b1562a2899db1c4fe8a256a7ceea2bb8884aea25448729a244cc22486996c791a8831ea33b5da0cac933086cef22c1a8a55f33d13d88c85871f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_265 : CheckedBlock 0x804000400001000000000000000000000 0x20000000000000000000082abfff010000000000000000000000000 :=
  ⟨chk 9 10 14 0x32c4244846584cbc90ca6660a3d5d3b298db0c25656336527cc2c618cb10ec384899b2d0b196345213292142e56792564ac95ccd86877ea4c61895b0c859871b6390b1262529d4ad87217ea9424d2a23eb78d83a9272b12ad14a4f98592b13a954842752a23695a7642c704f6570b4aa5228f293152b90bf586a126630e561338b9bc4a53310b8fb0d2a27d292166f58b448bc8636166267294ae429d02466a2462f1b3791b4cd2f45e42b16684fabe47c99a7e8e237478eb0c5da442ee8f2b23615e2bd77179988d2569d095638bb47a5e898588faed1d11f4751295988629de42d17e8578cd9a82bd1f8bd2c2765ec346ccc52c4c6665ba362f2b84aac09da49bd6653d8642c62c854212b16f4b11e24d5f331f23a88bc7e5a3454ba296c2537599a96889fd2abb1214a494b15961bc24cd69923ec360a5c3469603c9057b21948d14cc5e92d94c844cd967913365a553a5148893e96ccc42997211f22665f6884e996f912e5f909e58a1212fc34ab8629aeb60d641d4c8da6c1ad3f2799b2c244ea17ca2b14f2bd58899b4499899a769695048906270c72557893a4457cccbeb1041af43bd3d1e1dc95a744786541af55f215daae1215f332531b04ec941ac9a0f232a6e4ab1379215081033384a365ba741fc6f4aa4b0b46acc1fe160d69942d2ecb07c9be664c446820d1b3199c244f85113e6f57c853a0f33315e15f5325e6627d231b15f111064791b8b847a5c47abe6721065398419046e55418ce2af23e430958aad9b23 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_266 : CheckedBlock 0x814000040001000000000000000000000 0x20000000000000000000002abfff400000000000000000000000000 :=
  ⟨chk 9 9 14 0x12d45c8785eabe4f3312d389d45e8a9cc63e0f35d4b6020f27112757afd320813eabc404e70f5ba74424d606357c066645d095184c6130f22f0112e23caf15f53ab88f06fa2c9d7b333891f4ac8f883519334ad5f770a34f92b87ced32b11579988f1ce1e102970f21e52e994e899a5c99a3d5e47c4cd6cab843cc63e21eb67184b142ad3a16e489ac4cd633b2ac0feb74ea5460a2f0191acc5e89f07f41902995f84be1b4b6492d54c2465a992a62aeaf15e9991d3c9a97d27d2f03f1bcc64cabe473355848a2c4588bbfb04648378fec999a5455a670159c2c85826b334cac420e67095584ce529f26645cc5129ab9ac26d8b3357aac999291464cd2eab62c264609955c8c2655709097c44554738492b57cd557331360993c8a3adc8c2470932a573355b149185792dbdaae670187b2c2b608f38a6ea66f918908ea5e9c5562dc999481d6230924224288c26da48d111233790c888861bc639194e667122221e6f99897ccc44657094b8909bc91a670f4cb2c1bd161bc95c25961f4710e28b518810a243cf26f4cd6d8a11f3308f4a443d3753999bc23e66c92424b56191927458a7c9c9cc3ca791e25d963196643c87a3ccba993d5acaaa5a243619edf487955908626730f9ed4cfb2399aac90835a24de29e6f45ade02574404919c55e255933315e6488b1231ae660ea4898cfa54c8b1e58a6f558c96085e837d3d176b5b8712543cb141e66220ec29d4cc9e16d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_267 : CheckedBlock 0x814000210001000000000000000000000 0x20000000000000000000002abfff440000000000000000000000000 :=
  ⟨chk 7 8 10 0x92aad5f063cf64b2f13d928c386a542ad2621b3325a609d52b2713d256164f451d75564f4a79bc5590b2a69e9bed32549899aac9a823cfb5d03eaae23539ec8e1e16cc324a619a443e667d0a6a550b99899c3c87d7d0b3adbc51b1e5b01156071869bc07186d2cdeab28e6627a1573d9186f21b5b0decb97ccc86a7ac3878710e244488b2e7a1c4fa0f24f622cb5eaac126792467198c3612c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_268 : CheckedBlock 0x814000204001000000000000000000000 0x20000000000000000000002abfff450000000000000000000000000 :=
  ⟨chk 9 9 15 0x5fc2cae93337c8c8ea537d25213a99389e44468a26c26d322034b479aed223c1e4de994984ca4e1610b88d1445a865ebd0a5ccc38b1e5e18e4ce472f25e99880a1499a2838c34a9c8c0e2c798a3b7daed2cf21268b2028f51aac9f8afa9857d4eaa4a4790993c8994cea629f1daaa4e5e0794ca749984f2744e9e5335327b29918af2968f11ea788f998c744499857d4e8f4b49cbc4a4a9961aea3e662ba21ed29d0bb80a3d33235e829671adcbc1233cc051e24e6f97a6497849c068656c12e933791e23ca588e935266f3ca66474f01bd9755a780e29d3bd3d2906581e4df5d38abe9f5391849e462ff23a9d740999adfcbda9d565f3355826a6b91afc4dc045fa8c9f94f94855da4bf186b629e6f4cca98c25d95723809c5872109bada662233313a994989b0de43a4d7a13b39099aecf49eaaa32c7127b31aeccc2ec49a753232c9ccbe66bd9189aa7a6b24297a2c24339bf9218083c86b37c8e7a9921a48c3b93937b2e7a1c435b2c5161a88dfe5f3355890a56999c42aece1433526aa9c8e430161c3c90a6a486a244488aaacb9e893921919c42aacb88cf4fa48c9cca42966f95a53510a39187965cc61a44499037a4cf248c931e55609324711329ac4c9e65ecb5e87111656e46bf10d38c3d8709 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_269 : CheckedBlock 0x814000200001000000000000000000000 0x20000000000000000000002abfff454000000000000000000000000 :=
  ⟨chk 9 9 14 0x8d4c41168fb4891d7d1b0124a11251a294b0b7adce51b2f13d92841cc5322632324a15cc7516630b26224d432f389e408d35c8e0231c7508b4eade16bf099919364c423e46bb2622b7235da1e664cc9caacbf80c3c11147841a3d1a8715651d261ad6f3d5dc249795ba78cb1973f0cb99cbcc2264999c55e2477d27a1233cd74e22642b72338d76fa24a71b4d4c48cde3591e9b2562deb620d4216d9c984add3d3338ca53a1b44992347857d6e3a9d24a4252547847c8e66ab08f30e462bc8fa3d14a78a3cfcc2424ab57ca57651c878ada2d6e1570f09387b0c558a123cab49d3d0f4309f88f4fd0e93a98a593f4d88f43a4e8f331533788faa823eaa9b53ce22ad86252c39c81f4478f453e968755d5453e6665b081acb747926654cc8e032117a24648ed2bd4990f485864a861cb40fea69524a61a850e4f475126c70a3ce54a9d0759ec8cafc34378631be661d58e13b695b88f24b2f08f499e57b278587d12d85a3c5088b10ba2cb5329d2464388f2dc54cde49817d329acde8f4ec8e42bd24659d2a2764248c4ea543cc869e54c918bd9992390a6e1ec38084ab0c0774acb5866d10e2651d08796d152a246849234968b3d065929238089186592cf68b4b5ea3c087619d64a1d461c74da17f0b9393d12a95a3ac3878952fc49a460759fda587211324f443c85336189910ec391c3ec210ec3030c9f4790af4358c332a668a9d11d61923529230ca48cf33d5ec3576c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_270 : CheckedBlock 0x814000000001000000000000000000000 0x20000000000000000000002abfff640000000000000000000000000 :=
  ⟨chk 9 9 15 0x65cb44f4879d811f3d3ca4ca1adc4ea1b234c89ec9c21ef7239987924c58a1a8313a5589d3ca1d861333ca9427a993ca4c08f4988fc39e5332308799847c8d2b17e8b0f25fa7532ab15627438aae024753309ed9d3b232fb0d8a0bd65862b2d5733242568b112d55c0458ced92c3638479e4b721a40646cb0a5c363e434835d92365d3c5e852e8abd499962f65e1973d434588cb4c99493af64733145146cb475624ac48d3b99aec0fa52976c1cec2c2959da5ea2b1868519633b6398354c27977231618fa5a48d1f194b4a5b339e814cf448e6a4f63b6910d9ecb5633b01d63e6f4a899a6d62043ccd372314b3b9ea5c4cd0e4f4459771d13f2ecb6754aa853ac360c3c26ac311761a845e98a32c4f596c5558546a6316ff1f61c3c43562639170d6ab09155a1486b0445d56c565b26661334eb0c2ec1d67ac34ea845d855a22bb628cb13a88b0c186954ea85830f04f662ab037c5e66b16590d0859e93586ac582c995892cccb70436667d58b241631f2ae4e63f6d09d378fb5b38b14b307d5584dd6c3cccd8acb21a2630d3c892932b128a4e858a0d1e87468b724a8f50841ccc43add56484a116787b0c264c64c49d38aad8abb17e2bc908bda29455faee8e13b6145c62d5c10ab186e0c2857693af66649499d4d0d8fb064709 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_271 : CheckedBlock 0x2844000010001000000000000000000000 0x20000000000000000000002bbfff400000000000000000000000000 :=
  ⟨chk 8 8 11 0xaf2442931b96ca49991b52e9e31ebf0121a40480cb4c199880848d265b33099c365b3d579290d19ca4a2f69293163a5c058f2f24a24b5724e96c065218e0eac7acb44a4896d2653019791b24c49aac929258e849b1da3392920e761167579284b4e7610b3abd263b01a59e44f80eb2da4c36524f499a3c63a7e0214a6f31c11a636894b4a64ab30c3adb1672bf26a1e6962bd661066399e5245c63c9493ca602cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_272 : CheckedBlock 0x2804000210001000000000000000000000 0x20000000000000000000002fbfff400000000000000000000000000 :=
  ⟨chk 8 8 13 0x21b2b20231e4a8f086cceeea3929404a3c971eaf47c999474365a2035d20325c794b434318853e8a5d2532af21a6fa7a3f1b092e1c92a3e562630da79112232557c543a8b1d75299e90d21a436633d1259e8c758eab118acbc31d2e25c4b92f65acec2558479333d17a23da2c727a23cc797ccd2616b312731d0b586ca58a11d558b562cc4aea3aa78632bc94accea23c4bcc58b3d8d88891136a5c25e62c511e344da345292530d99a4e2a79069478aba584ca3d1a48e7a2354f47e364548d9498a838b0c9996ca431eba47e3647e5b013a8939bc3798c4b5a32b27a4a64e43586454a3cb5a26d1272962972d478a9ca45f3968896cbc4798286d9cdec7094c344e58f2f3790d2de53cd18a90d0fe4eab47ccd2695048a229915a8084aacc97978959c49957ccceacd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_273 : CheckedBlock 0x2804000010001000000000000000000000 0x20000000000000000000002fbfff600000000000000000000000000 :=
  ⟨chk 9 10 14 0x21a59afca5d444c8cb5ecf4255862bcbd369239992d5884ca14bd2ff332cc5eb2cff3109dc743fd5caeaf692167258bc049689ecce2e14b9ecce1b1520204294d3eab2cc435571f5889c93f33014d7a7199aac2695a80acd7e17eab0a4c357e2ae3eb3a584fafc37accc31562c4388c358ad65204f9c6932980d5c13ebf998b10435f96333558ab59a465a136af15152caccce4b2f16630d2e166674b4c197a5486afc4a852afc9f998af9342be6326c94379a24e4d1268634e64abf14a104a537a55667f10a2344ab05662343052b2f61ac492a6630c4fc965e11e690dad10e30d266305864b5a3394a861a548d27c344e24692b0d58a4e2ac713115f6915f2399898c3499b056218f3118f0118e2d499ceefa79083869552b667293f8bf17e434df33122992668b93391ca45a91760ac45f92e4cd83018d894c34a5c5c831298bd0c4b93d2b21feaa714a62e1834b4a61b338a85bd4c4891725b01444021abe1a6f998914562e63388888e2af122949298bc6d327504b8919255f332d536b1558794a44a4de9b0ea54622952528dadc12737a561a136af266978db0566cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_274 : CheckedBlock 0x10804000010001000000000000000000000 0x20000000000000000000022bbfff400000000000000000000000000 :=
  ⟨chk 8 9 14 0x2d55615eab9982f692ab80c8c9980aed147b1465862a3d5693518ab66b4c25e4f52f62cac4bd1d689333449e8b53465ec595dbda60b792cfc618d14ce5e10f2f62b4e524bc46ac4126ab51b4c8ba4a9f91760aaa16349618c324b2f11ea369cad8f1525223463cbca99473907163863934cb51cac27b53558a306fad8addbd0e2b5472f95b15a62524a62a09f94ab4e258861b4c9e8faabad8d318a3eaad972baa8628aaa9ab117ac5a9aac47d465b4998ab68d35620bf3897b6d62ca6470912691a564f5513344d4669a6661f586d31511239ed75a6979d417f2476d0de52a3a6ba9cf52f69a4c1acb58492b13d56ea64f6572f07197a1c61a3a32e7aa369b142a34d3456a0e65acad9ab1558c112b3934c1ac84a4da6ab0a35589ecaca7a5f3b49855a142ad0ab358b0d8f0f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_275 : CheckedBlock 0x80804000010001000000000000000000000 0x20000000000000000000122bbfff400000000000000000000000000 :=
  ⟨chk 9 8 16 0x162cd0cd3f8c152428f132d4a52a92b1c127310ab57edf2b06b3050655868db65b3363b0ccb0c0c369623e156c54f9822c4c196ccc419365589b0714aac65a27c1c52ab195b1d864549793f331621ac9f13e0d68555b144d8834f8489d45155ac666af6584363f2d135869534d8cb25262afca6c7d47330acac65a404cb2a6ab99abe470908ec569218aa4843aae020e2c596ccc1294fcad26c761899b144f929252916282ad3f331574b80a8d96fd13e3193616f311fa10b5584a639b0c63052a51ca798ca5cee931d59883454968a38a9fc4ae5b3321a61883146b33587d254536668528d56c72665992508aa8d1e7155816a8f55d352594b34468b530426b9126b314189aa62831f596859e94d4d61a26c1c5575b6693d14735a59292673526b0d0cd998914d6534d91c256227c4f89eb2e66ab13d52efab50a34892984bf58a1467f0fefd0b3d8612a8861e04cd0a3b08f2fd2f69a19a4ed464ee92b4d362b330646f753b785acf423d56cd16f84d36662cc9d8a7d9d6aa358c16f60cf6f7338a8334e33332d7a14c43a6c15c999f8992dd7e6b17ec327a28cb160b2f07311692d34fa1ca453dfa5dc2a6c79ec744fd618ebf64b4b29a536524c4aecf58223c58abc23ccebd2cc11e673289f1539e9849ea366c8e031b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_276 : CheckedBlock 0x400804000010001000000000000000000000 0x20000000000000000000922bbfff400000000000000000000000000 :=
  ⟨chk 8 9 12 0x46e929ecec63cc42dd66d124631d232a297d6d4b6994b13b63c3e6212f9fcec256773114b4ada628c28da69563b462a30c49ec2fd153558ad34656d394a4c27f514566246c878854ee36c360842cfc24d0a456930f08520442a35872b1a22d4a3558a31575b61c6d8eb11568d9612093f6582368761d44d12f8ab27ecb988a34fccb07150ca5fa16a5f14b43e1a7125e38a6b5101c50f1b9fa8411f1b5195b978870872faa6aba5b4454d56186a310f4b8d90f28c28d56b565cc41c496953434bec3518c3102cb9e92b256b597ca5a6c518e156a5b2dfa48c91a2b3d0a9c8d26254a3292525a31506f6398b2755d2da616e6197b490854ca973f27e3073b4b6ce28f2d5f8c1cfd4f166aba5bf44f4b308fb7d4d564fc9f93f5193f5acf56e4fd8ad30a79ad5661b1e3701 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_277 : CheckedBlock 0x804000010001000000000000000000000 0x20000000000000000004922bbfff400000000000000000000000000 :=
  ⟨chk 9 9 12 0x344689872d02ac8d51a3caf69c248692943498c3da624b532a621b4b15e75a6cbc2a74b3c98243486a4a752572969d66131f13d9884361ec360855ad42d556047d270292cd637296684d59b25127234cd9ad3451a6a55d3366c6c3464a0a35ab469a2aeab15792ca48f925ab9672b66d4c33466d566a3358223458e6624f6794ad69b0d84ac44359646d2d9c90d2a617d6acb18628c8796ca416b53658adcd49ac6e5a2bcc394ce5a64a413e6b2c5962c443ea72b25a9584b667899adace2ab21a4b48ab501c50e775591b51821e7155a1c9a88f5693526a6986a8ea617d0f6189ac34988575a35b9ad4e5ed384b14969361a70f1a72d0d396b44ae92d61cd5565753511e23d3619a0c39ad767ad355c3c21e9619ad3a68d30cd69d34d192865a96d39ac26a6055ad6eacd16732cb3b0da72d29a13347b4cd1a9853666b1196d39ac265232c1ad1ed30bf21eae2670f6984faac23ea6d35ed2459e52ae842846d9d2ad396b463701 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_278 : CheckedBlock 0x804000102001000000000000000000000 0x20000000000000000000002bbfff410000000000000000000000000 :=
  ⟨chk 9 11 14 0x404de5b9d49fa8e9f0ab6392958824d46c7978a3ce5fa24255bf42ad46c7958a3d9d212c47e9469f18abf8dcb428d2180c8c234b70b741ac53b5d851b1e2a4e45dd663f0f0bf235324845fa5eb5cb65226490ca576146a514f43ea66f558a30c728eb32d12f4cc865612b55cb44b8992ae8e2644caae032191887aec4ca8c1d53a2667e87c8462880a0ea6bf8db4c26a738d88d8a35da346297611b334aca563aac31636bf9684cd770991c5c2364621a7d29b1517615715529293091f09990cbe575517e1122ad2932a36132369891aec3e88b1388b438a52029918a31662a369aac5283062b3b8e82ae8ab11471f46b1e1f11058aad8e12963cbcbf8a8a1a1b1b1565f91b25e5fcd53218e2fe368d8ecb5fa55c2575731eb22b76f2521dd5757126c78fa54252615284ccccc746cbc4e90d43886ccd16bf2ae8f8a55fc6c94a22252755fc55a70b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_279 : CheckedBlock 0x804000002001000000000000000000000 0x20000000000000000000002bbfff510000000000000000000000000 :=
  ⟨chk 9 11 15 0x8bc6c45d3a51e37010bf8d8808bf0de61a3c6c808bf53e8e97d545a9762ee62436575f90841afe1618707144947adcae3e24c9fccc38c344d91f49b1cc3210898f9764a4bb308226da2255b3cc7c5d894db444ab6798f986562572917f498ad5622d322a8d88b202d308969d142c5264d95ac70909e63e58a02266b165aae230f08daed322c45daae22266bb08fc3d625dc461221c80843a2557112024a6232117643d1b103114d8870d69d5fa649485dc8536ad69c8c1bd8e0eac75291b9a81d4920953aa9546c710b4f890d1d3b27cdf1b8e849a42bb216c71214fc6d420b385a5c2f42f67b0b4ba7c2ed1150c26464ec8dcf49dc7c9dc5413f41e0d3b8d93b31e3e4ec5565ec78a91b03d58a1b3b169436768da548d90d48d26cb9ecc48a91b1675dc8e7b211124eca35892313397cee8a1372b1425886b12eb1bdced8f118784ea4618e9dadce495895cbc50a1e26d2b90cf53b1527a2433d48ec2242bd868a8da487cf4a3c8636bb0999098e31cb4a5aa3c86370110e1168118f155e83ccf4aa8c73caf463c552631e021f50d5dc448f89e89797b1e2a31c63c742649ea952b1f4be5b0b69b048da46247211973f8890126723091ca55b118489ac2451c8c91890aae230f5d9212371d1bca384ceb2a590a1628f2b0bf32e8f1b237018ecb50f7e8458b2ad286949c491a9e4344dd4e5e1e51b1168dab425d4a434de712a64be468d97cc35b0a1931c49c4a3a66430142c408c21466599844a95562430f5d885cbc42d16bf12f95a1228a30d56436d3891f21a6109fd4ed3332424ad0b5aeab1512956929132bd91c26b608aa057abf80c45a6c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_280 : CheckedBlock 0x2804000000001000000000000000000000 0x20000000000000000000002bbfff412000000000000000000000000 :=
  ⟨chk 9 10 14 0x202ab0b35f84a9bd56d126aab8b39188ea8b234b463c057ec11336087d04ea4d8ed155886a22c116644576d15f8cb0fa222875db456b150689bd01086ad4de22e2466b1b4cca65a28a1333d94c34266cb94cd486817d569925d3e24b3540492d144a5561575324ccd5f1b91b348aa2226a9d0997ea2c7e87ec75171b5f94526b0109596e4a1698ed3d1523b2d27a1c23e5a4b511b484053a969014b6e335a2a65a62ac968ab86854d0d45afd664a453e5257c36472720225b1794c6c88911868b5b066ad3669630b1a5aec2ad630ab4ad2d76fd252588bf6088690d45afc2655eab669394352d086acd16256ab29280a665b352962cd7f1d7ec9c5797e246756688fb347e8a5bf4469fd16bf5987f0913f95f2d48cb15dc6c3364e0cd59e4f353a896a5459cab93b351a26223b31aac5407755a55772d25a3365245623693693119b1b2032d112a5055dbcd2405322ac55a9466a664e334bf8dcd45f931668bf33636234a596ca5221399490d09547aac9c9394a8aad36632993854d9a5fca6368d04f43a956ad368adc3f66210223e36fd8e8a9dfd15334fd09d7e84ebf5074b1faa9a362871b8b863849e6afd45c066626afd09aa2dfa83a5aad7e15f331829f09d4f96a13a994bb2c2dd5e5aaac57a0219acb13e5da85831b91899a4b4516abad244368a0c744d7499a49e4869455bafc32e66cd0b59797e2fe922bc2d6ab2f336571511b9ea2a33466c6e6a13aa7cf63a494a12d266cd44c98e9e8838fc6c18f7150c56624cccd45622c1063d7c63cc51e29e1335daae3d5e23c63ce42d4d641916b75f84a672b723eab668bf16e2968747863ad48716ebea0d7f5315e2474b43939247332ce63ad57f498dc05a6bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_281 : CheckedBlock 0x804000000001000000000000000000000 0x20000000000000000000022bbfff412000000000000000000000000 :=
  ⟨chk 9 11 15 0x17627b4587c8c2fd01a997643486aee464250d95b4c8a93b659a62342355ecb21f0191b34425534555616a23d1b090bb848ab80c9c21289558ab80c3e4640451e535b16d8a92633602ab25222b1d90aec518b6aae2a12951a352643c8ec85772b11d908ab1130f8f893242bb94854d1b392730f80c8da6d102dd776113d8d88f2ec6386755b2e031d4180b129ccd1eaf2a613f33bfb1c41d2d7e32c1335896f4d578ab080d2d0e8d08d47926304eab15dc2447811ecd9994d5e6584a69e20d1a23cab58c25771b91847a1c5588f9f982b103c96f3d15eb155cac9ea664241bd633313558ced8e18e524c797ccd56cb08d579330719983188f21cce4eaf5884a45ad4e032765899ac48f1760bebb588b101bcc73358b355eab87829e8745e664ad2594ac449858ad652cb17b588c51539885d95692b1998af17683267259492f5b89f13f331630f65aae132309b6283cc24b7ce52640420353aed6c2350ebb5b92f1124395c439215dad42251aad915a4c25562ac19b1f55d4c668c5478c72b249d74a9a7254e8ac597c3e664cc9091b291128484951f15a395f8e884a3e932121c50ec5a9aac4556a08b44a131f476424553f2a70f4399ab71562ae121c45aca4cb8a925252638891e6c7090cb84cc4456bb5543d261970962cbe561ac8f8af3ca4c43d2621cc510e934da3c5f99a0919ca9309bb81ad9a1ae730124ea68d1561539cccc515570962cbc31642404c5a9a1b1d91b4e22bd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_282 : CheckedBlock 0x2044000410001000000000000000000000 0x2000000000000000000000aabfff000000000000000000000000000 :=
  ⟨chk 8 8 12 0x23462c44958cb19445a4ca7ac35b948cb30c659339b88b4698c879875b88a948f95f53c42ce5a247c2155f5f43c116aecae1f5b88acca488b256933ab042452608b57c349aa933918655c454a21eaf42495845a354e43c8ba36121d53d45e92d114e2bc9729eee2931b27b0fadc45660da22c4cd27493ac45832f0755989da94e260841ce43a8753fd25a24cc1328d9cb442c887b2d6634432ebb0f2531badc44aea92c19e822e92b30618690f25e569313346e925952b49b4422ceac1979e457932126af538832ac31c87cae5ea1a4eb626d0960860c248b8c18497c2528dab894a5e8b86a0c22d2932982235610caa11265851b0f88a9d66cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_283 : CheckedBlock 0xa044000400001000000000000000000000 0x2000000000000000000000aabfff010000000000000000000000000 :=
  ⟨chk 9 8 13 0xb725e20c9ecb56e5a48ed6c234c609a8d43a9eb2b313d12a9da869e29d123348927a6692aa1958b716e5657d97acc4c85b93445cbd1a2cc19c7a8d61a9c61846a9d6614535083a1aec4ad2f53b0d3a27a7560899d665a87089a196e4d53305f9aa0d764bd3b0accb53a6d0a1a7b05869568cc432ca1a9eb3448a1b0c3c8449e63a4752ad1ac95d29e61cd40b350a9e62186a160b4427731ae8abd4c2acf22cd7146d65a232c43e24aecc66b1b142304989435db88aab45330afadd771213359a2456c99d4d0e98a2cb2849ddc53a06be256e2af9ccae7a28b652664c4a1aecf45395d266aecf5a3590d19e853acd3357ce65e1826f12e53e5615e976588d2567506550b049ac6d66a766c44689531559ac6c638adcb6a71f1316889b9431668998cd6362c3330c0a269b358bd2d0e28aa6b0c438a6cc453e637146cd444c44a98d19c9451919bcd6364d460d4ca2c7e5b5926e68971099aecc41137998a366b4b4a93526b110c0a266b2d0a6ab33549cdc50cd1ae858e8a9d17a20c8da28419448da6a266b3105c722b39c8c10b8a551b31a2cae5e256b32245998335046d94c19ac4444956aa8ab5565623417a8328893d351a899acc59b09 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_284 : CheckedBlock 0x2044000400001000000000000000000000 0x2000000000000000000008aabfff010000000000000000000000000 :=
  ⟨chk 8 9 12 0x22c9d0895393d5a622c112f267112222371168a0d120c743b46729b15f869112222452b22343498c7a6a5c66888cbe925f55d3358e2744465e899acc61210949b1c97846a1d76237430de84a4d8f4d18e999224e43a91b5a491328c746a252b3168aac12aa7868adcf656024ce6394acad4209197a4c22583354ac2ed2f48a62ab84828acc29e963048fb0d2b311598f91b458792b2379cc97a4d8e31c63d244d6722672fa4a565113347c8ed26af59a686b12fa491b41a24a4a560be6f3ca75662bc958c78fa1c8f8699e93a2729d3685bc7d129598aada32d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_285 : CheckedBlock 0x3004000460001000000000000000000000 0x2000000000000000000000aebfff000000000000000000000000000 :=
  ⟨chk 8 8 11 0x2bec749cc45983788897b4fb3ccd272307cabd0644488be4f225c4d55f3312a9a92f49b1e5a2c44469e29e4fa9cce46ab0fe46c2257ab19a863cad2e48c4cceb310afa9926b155c644e8951f2995785ebe44e6232b49827cc458853e32bd989dc2c69ab325a2872f3b888a4d66f9418750ea770ee990714e911269111689595593a0511b291917b6b27253d5662934b8f913a254713acc43ac44388650e65f49ac5570f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_286 : CheckedBlock 0x3004000440001000000000000000000000 0x2000000000000000000000aebfff020000000000000000000000000 :=
  ⟨chk 9 9 14 0x12f87943a9af41e61e4a49296c21e713aa5d5b2b1923261e044a335387a0d7ab71234bd5e48c48d2f673e6664e52b2cea5cbc4690632656b787a9c4a59253820a9e7223f312631926e50d622544099c29ab6053a6c9ce29798c3d12c7266112b10afa9b066a20c734cc99a1caf9624ad3331c8c20cef194b8af15f2b24e306ae7f2464ad176086f18d172ca969d5f33309311fb2a5a757cb1d929b0af9984e89336abc9cc3e461630f21e1c563239a8930e24bd5f330e24ec3df21d4919e448cc93a89332454c7364b1e533112394895b247949c452a4ac889072322e978f945c8dd4d5f3313a888399c5f224c8fa1e62c74daac466361268357a5646464a32a715f2bab81dc7e5112328e325f26fababc29f4b9194b2466755c9893194add93273f84a69ea72527ca2f4b1173fcb4a798226294d3df32329e4d65e2ac58cd64b19998468f413b4f246a7dfc7b57064b04aecc44c5139731a54468bde0c932c446e04c72529e20d0e304b1a6a9c9692f2ae19eb69529cc6272a7aa8162ab92c44f32b13a96895cc52a11ac953c5c5944acd44e8eb2d60935888a7296324ceaf143286651f85599430a9cce8398be61e0ce6f11a4ba9c8b95647ca72883b9cc53a25632d11a9792f4b8af1632f92c6455a2256c92a23539c8894d492a04b1a687915e95c955ba1c3d8eb3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_287 : CheckedBlock 0x3004000408001000000000000000000000 0x2000000000000000000000aebfff040000000000000000000000000 :=
  ⟨chk 9 9 15 0xb31673392c3c2ae6e4de1f8311214d68aae5a26c30acc46aca6b8cd5cb58adc3d6660cac4794d51c61d7cde093988c356d7c24ec14a4e72d64943098d165a1935db2898d0e22750888989137196cad1a8718649a6a46d361e304a68c164cdc30656928d155a9a29b3347ca296660caede2baa6c9430e6f1f1266091159cacd70f10f688752d6c960cb6b295093878d1a68bd5448cd352e24c24e6e8121e50e6f5121e24e6f117c896aac68d3495a5c4b5961131155be44e8a6b2cadcae1e96acca21270f23268d34a489315ac9a8919a6a5c8790f25a7392824c6f87a0596b31921970f4090f129a1cdea243c49cde22f9b78b313626e72972ac11a896188d1129d8c8516228d1869d8789196944388714489109138aae5a11a972ae32444734cc92acc598e2c324a0bd3ccac9a4ace29387dbd0e24cb3cc461ab4306de25c6f325873719612b1e4db5d14d98811f3136d76576f4985694d9c8f43c875649c5862226759c3c30cb360949112912ae93b04224bd8fd86d1ad88d22460a8e750713aaac47c3e9b2d4a85ec4444512c309348859a1d2a24ad12e646a45572d01d6bb3115b250c346a9e8a57672093bdb0e6e3e468c9468a365ac908725859b2c2ad67253b8a724b511674d186167b2d454f3146c644989308d36b0e62127317c92b0f35b4cd6611a8911a8126e7cd645cd1a59d3744cd426844cd48cce4da29c9146a4e9a167250da59cac254da3e44aa73311e81fa4cae8d07564844be51a30cb356c468b0f35cbc5984aacd9624cb303f3291249c21d33259cd669712a49b249a126ab4e8930a624cf297a240ca89558cb11144aacc6224449e5270f12f4b89355c657ab1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_288 : CheckedBlock 0x3004000400001000000000000000000000 0x2000000000000000000000aebfff048000000000000000000000000 :=
  ⟨chk 9 10 15 0x9d7caac2b5f2c912e57592811f23e57b511561d4936489359b442adf209d559e52d659a20932472d55ade96951338b89387a224ac9998ccb0919191949af52e23cd12669695b06328d264624cada93231a32dcac9c5ec455610c55b14b30d13a849a567556c459213af91f22b49d6597a812564cdf213b0f24a45e1ec959d44958ad6597a24647af5271125a4b5924b50f59b44f20932472d55adc222ab3c855a465acb4acbc13b0f55899c5c55a75962f4c92564eb2c4ad3a0f2830f28f5eaac4cea62159243d2b275964d5272744887947af5565f9182ae46c527449a464ecac32a3214f2b498772464555af52eb110f7c8f91f271a8891c3ca6a3465688f91671912b46d6647c8fa9c88cadf30f1061c6a26884e90f689466214e7f1358dc3d662442dd1741c3df34b4392d126569611a359969e468891b449987548d2e5aab0b30398fe6159d161e48c7c8339233aa9ca345246d1a687c9fc4494d91c3c47ca2de5f34b21e1fcacc3d12d196a352a4c448cde9d145918a9c8c7abd17a2f4566572d9188bb2d660f4598598be6fc1a74226968b8a9c8c7abd41c3cba893418a1c3c32af432a26621064ad832fa740be8347841a3c6ebd91aad62bb05eccd7621e5e2241c5762ceae9d28a5347abd5891754c5885da1cb0c5e329d1269781eaed62bd2f64de6a55c9bae26ba993729a5c4c33545e5f2d878b114958c8d1912649493588b187a32bd099c95f24dd2308f4abe447cac92a6f95308b31270f93cb52e075598b38da5445cb0897c5ef2754a92321e4d58cb592c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_289 : CheckedBlock 0xa004000440001000000000000000000000 0x2000000000000000000001aebfff000000000000000000000000000 :=
  ⟨chk 9 9 14 0x4bc4c51237b1c609115e8de2f4af256c15b84ea5d8f250359e65699112112c72d84b9ac2258f2d087958894bb06d6445812332d095cc44acdb391588900d2ec12721833915abe5e0c1368e72b5b92f12f98c8c2b86fb3be48f8df5312e4683ab3f6b8f8889cd632b11225ef957896be6b6c733a9c1632548e6a265f208d98ceb311222bc419441272b5798e62f90eb114a92527542ab0ca50d2b0f243934183111f9bd2a15626cd4204b1328c9307399a8464da46d1b35c098c88849996a6222c710e24c878898656799283a87f4ab2427446abc37a5662f90e7198b837837be506444339265bcc4ea24c7ca24888a2be66275c0934308b71b84499d62274675093911aaf7cd545891997898ccca64bc3fe4c733391f0754cd1b2f0834999d5e45c43cbc1f29797ccd82234439394ec7b3545e366353acc29c4ad2624d3ab35884baf40a28946a9c2753213244cd45398d1a12e9306d46a9c49cceab2b0772f46346c5e6207949cac25cf25a66a6f0c7256ab4993551491cf4ce25c58cacf24ad5f251669583a8ce934ba9e2229a932d24d1262352e9926224d2e670931bc63a7b63889e49588d8b9314c8993f812a6398a354eaf26e163639bee212f2b0b7488b3a5d4e6f08d8b83aa354ec798cb5f2cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_290 : CheckedBlock 0xa004000408001000000000000000000000 0x2000000000000000000001aebfff040000000000000000000000000 :=
  ⟨chk 9 9 14 0x508f24f65725142a70635387921e4ab310e24a8750897dee56c31824956606792acc92cacf23052a1824698c28a554ec90c3978a709543b0c21d6646d5753ac89510e9d1764ecb54b0c9468876088752cf64a1dca1a1c9b9439ad2c64cf63ad123a25e931273304b4ab0e5630cbd24a8f255420674684d3aa9c0eaa8df51a09aa79ecbc598ab3981bc62c35387530526950b30b32ac744f54f2d26ac59211a67044a94a62544aa24e7431933308737a66bb046a9e362741553da8a365e2256229497d6d0eb308d4a84e65e8d0c135a3695538449bd0ec368cc424d59929258b8c30a8d964b2b061b04496ff999a8ab2aac35ed2d0e14ac313aa6c9465a6e2ab7d98846a24a5a6c5c556662bec395ce40a5a8c5cca29cbd8c3b9ac717a6cb65e32c65c7432cc26f0874e871274df2514a649571712664a9d63190bda885ecacf2065ccecf358d889257391254d6664f6731d064984db5d10e54d3b23661e0cae962658eda54a24b4515195ab51d0956484a9d44aa24f210e50e4b2b5691b8ed749592b3791b6183792b33a4d9627aaf51457e675192ddc9a8a191295ac8a2d651a2a3332cf198eda5662b29e99c498bd58853925b3cbccf4515a9e8689d468aad2a32d62af0c3a282258695122a714ecbaec6e62254a717a2554f390792a2c999925236a78eaccac9515e9455467ac360c4453a3e29d1e0ccccd1a96c5d9627a6113355837b2d671715e234b39bd662bc659d526a797844cf44ec64222cb559bc4de5e29a2965b2f8cc5c49899cf66ec33c8bb156890bd49cdc489022ac96a454b171115eb0d0ef9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_291 : CheckedBlock 0xa004000401001000000000000000000000 0x2000000000000000000001aebfff048000000000000000000000000 :=
  ⟨chk 9 8 15 0x8510a9527212b399d8f443895649b448e5a4e44292a4d9ebe41d5422856e20ca992f195892f23cf2bd11e23d2a11f2d648979d42f65eb14b8b995f91cb42f6732f042b24d617b253c888c96473d5782be5ac95bcac8c88cc5d0645c3c8c9267110ce68c96577b3e67a344959f3231254a821d4f5f9ece48b94395899c8df20a742a644c9e4929f2954be724d07927295ac919979b65a222870799cd4c0db250fe19d1b53cccc668cd4588b15448953a33178e92d3e4969f2973453ab31660deb14489e912bd27b2b88811e5349d2c3790ed125a08f4ca4c92af67b2b9c92d13396a55f23e49308b889a28b92d22f917ccf42364f9a8d11a357236a79d87cdf4529e6961d48b9f21a3113ca5b3b09d9c9467a8709e3e48e9539eb447e18d354463619432c5e62952222f51113b252666a4c62eb141aec1699d8f67a4b4b77c83f89e9d526a76487caf48bc7424e4a4ae2223e4e65a837ccf417b114493d9ccbcf21f27504e4c335968893c9b45d8a168a744e97d26abd26a9cc74c20b2a11662de2e832624985dcd57a352fa4d57a137b5ded178e986d34b25a344bd1358ccb4c222444d46232f22e6897a2ed3a4b8bd06f4eb454209395ce45ec44f33d438892654d09d92da496cac3262e534c94e450ecf2dbf8a1ab32d22f1db4cc4a6895d665af910e9886f257593e47ca5697ce65a5854b1595095996cc63a611519ac445665a29f1709997cac12d8bcec7e1bc3249a6542dfc9c9323256e18e36a79893951622031d665b3913925b5742d0c9ca9ab77ccf52ac3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_292 : CheckedBlock 0xa004000400001000000000000000000000 0x2000000000000000000001aebfff049000000000000000000000000 :=
  ⟨chk 9 9 13 0x52c5c99be48eb44be837a6492c8da2256b317aae93995c8c9992b65be6233d262166614c656184116c3bf9c44e85bcc51aa77c824a8d59d4461916f98888d11a8b0be235162243797e5b3168845cc429b17a885198c648c8b716f911e44d4c29d41be6960b753cc4418799588b46d6646e63111518fa5a545172732dbf89d1062de628d53be67a8725a2348f13d3ca0d321b41b4af5923a51558854d4aed2c9693b2fcf4aead22bb6927b2d919235baac1b6a21128fd6444df65a8d9881e4db5d1514686895a92d74f32b12b3c91b3d8884ed1a5686161d4426b2b0ab9a895b0e3f5926657d873da8cb4568790f3459ec445449dbe8610a5afcf65a1162dd3b7d2866193d4ccb5562724c98441adc4b4c257e7a22e96af46cc5f29509d2f83b95e651232fa76ba4f65a4d44e823ebf4396c8d5647459c9498c5c26a83598895ed14be917a688ba255626698caeb32d8c8d10ea5297aaf0d18d8d191aac2f656689e622b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_293 : CheckedBlock 0x202004000400001000000000000000000000 0x2000000000000000000009aebfff000000000000000000000000000 :=
  ⟨chk 9 9 15 0x14e7f14f31133978299fc3785b27cbd860ca4913d97d3567231114384e9bc31a5d862f461a564610e7f1a33196a842be3a8b8812541be66b10588b54a2965a7f8684f5065386314b3121b1121a8fcf4fe956193b21a3687f4aa9c4a8af998fe53cc73144566c915e5369e97897a9c97a748f84ca75625365f2d9a9530f28fa1c5385d9fed2b12229acbd7a0fe9929e2a683aba1c99a5b2f0beccea2b186c644652e4d919535562af490754ba9c9c9492361b4b0a1378a711b1794832aac55d2464a9da32d0b99bd9620446a666f53c656622488889a4a5c3ba542f53788a1c16689ab889438a70d1096a7988c91dcdc68894a9e732d4a9bc2552e96859c653a12f2d5393d862ac9cc940b144cb5a24dc2b69baad12d1a198c08996a4aab6888ca5d4eb30ab9c82ada339968254ff39649192329ed0c448acce65a959a89bc443258288a561ac38f87932c345225894aab0d619829e5f1911ac937acd5ec7091648b3949330a8cce222466224562ab86853acd11232464c6466664649925a8c98c4653222c539cee26f2e6b3b589bd7533b79310b1998c73033353c66ab351823063253cc714f8c98e62263231631988c342cd920a759b26531797925434c706d1ccde2248c9cd0753131588b125a4b6a73192aac94919a2888a5c44a1b19368976392d92ace3e3252308b39a462661a4a49945e8a54d17999bc4b8971195ea0d4e46486a5c29e4f235898c588b12230d398952c4369cc36a0e6214fa9a0c58a6646ab25a29e3229c4cc352e4344ce1b5391b2c0184dea79ac651a45c830ea4582b8184dea124d551aa764acd5ecd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_294 : CheckedBlock 0x2004000400001000000000000000000000 0x2000000000000000000209aebfff000000000000000000000000000 :=
  ⟨chk 8 10 11 0x6f07c9965388aac4b96b60899ca49706f8889194be5569312b499422867214e9345e5215e59c2bea36b53a4c598b78baadf32d0cb59894a227912aaf49897a5cab15f532ccde4a44d89893d56f94c82dcaf59be449a841d65e2732f598892522732f99accde4bc3065e2bc9ccbf16631294ccde6587597acd269753c8caf8869bd311623fb0414c98c34ea1bc6353be6661fc3fa9e462472f1325f0c66f15e9b038ccd2eb155897c5c19cde4588b2ae6f116b73fa5457cc625d632516e4b831e522be666f16e7f4687f45a9d660b399c343f837ccd16f91f292e6425d429108b5bcac284c7948af4588b48c9496b4a6624a6230d3aa9d26c9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_295 : CheckedBlock 0x3014000040001000000000000000000000 0x2000000000000000000000aabfff400000000000000000000000000 :=
  ⟨chk 9 9 13 0x9492948ec3331312fd565c5319b879b0c3c2725867a4f6caabc8858aad1b110759997e454752229b09f4db1c8b89322a9b4bcea8164ab417ac9256ab578ab07144592aacdda634c25281192a7699b6ae2fc4185ecdd92af3f853b2444aa695b4c4184e656939ba0459a7420e7a4eaae1eb727a6988ba6c9cd6d9226ac926ac508149ac4969344b6662bf336489f13e6d6984f6c2c94089f43c3153ed332dae6e273272672d2fc9685ea6ed70f4eb0463827e6f33918919b49e895cde2254c811153cc44a9c8c0e27d58cb55f3316207988a5c19d5e4458a9b0de939bb1d56224329171aa4c2246549af49720c22f4d499115eb1c246b14d850e62316736f29a536df17093265632d3b85f4f331132b19e8a192e6513d27b913298cb2a7a4f453536b1be9e622ab8784be6f15089408ab1029f1b6475718248d0213281316520c19b9957a0f3111c4931232227d4b92f49b15573304488149cad6e314951119589ccacee9355c3da6cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_296 : CheckedBlock 0xa014000040001000000000000000000000 0x2000000000000000000001aabfff400000000000000000000000000 :=
  ⟨chk 9 10 13 0x254222a7638de455029b22e930b14d89b2c2889e49b93745e2ac940859a0c20d26bd4eb0424c713c89b279062bc37ccc1e66317409331131720c998738ba4e6e22e0fe66931661e5268b86324d4e8d63849ac44d81fe66b149cdc4ce2212ea7117c3a4cf2c75e9112c45167a5866b232ce404ae34c69934389a679888930a6710564ab4cee4b49cc8c58ac33515e268b13cc4426e02570589e622713ecccaaa86102c513398a5a931024cc8d589312632d49d669b1755b2ca29394deaa20d0e34d7a1a7532729d559371556993a872f54e24c49abc2bcb1499672f1822acc136d0e2eb713620d6e25c37a6cd35386f0dab71a625eb7aa8933c8bd2c6d64b658cb24c588d31a60baaadc1e4e234d6e071589e622bd9b869d842bca331408792f424c4984f1cd4f6b5bb4d3a11969d843ca5b5b27b370d3b092b330e649c5c5946992335268814eadc958933c89aac65a1024f4b92310258cad5e1dc409d440881464eec569b2c9c834eff5347e7a9889cc7ed234cabac6322326712e46495944ce630c6af083254ea79a78cb071279e420c9e13da6c502bb2da6af99c455699 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_297 : CheckedBlock 0x2014000040001000000000000000000000 0x2000000000000000000009aabfff400000000000000000000000000 :=
  ⟨chk 9 8 13 0xeaafa6dac3296b5ba742465212329a6aba4cc4fdad8226698abd973714d1bd4e2dd96253194c89926e2aebab7b895d1378cb2ea2434266af1960cbc4e93155824e7ab1968bf06762aac58a345f9022c46d559e62224c6383acc52b15e0de7929a9e661026318e31e2275598444eb0d49b255a3244889364a2c2968b5e898853d146e9d4cb4c5f94f14f8d699611a6a713d808a6a4e6f4f9c85169ed315b2d97ca56e14eb10c65e8a759853af5272316ebf2d64ed0229c7f13e106a797ccc3796225426cce793facc22d4e8b84d1c57a9386b2486899132970de1bd6ea706f2654e20d3e6dab8c91930d1324369e6f08119361b5cd425ea7436d613264dac649022da79248682f33b86a9d926da2853a7c26a834f89ba7d2f570436d64366a834f94c435065e84195f53c35932f99b4d83271361261029b63d44638c7a8c45922bcb088937b4c4de5225361515a61569357a2c6492f28a6f14d38d851169a9c2ad262ac94ace4f175b853a5c9c917087abc34f27f2322dda649c49da737465162cc93b262e09abd049b265eab9cc4359327038945195b87524e6f64b4d4f4528a20c4d94eb10f29ca32bd4b886dfcb5cdc41a8e07f6193a9c9789d4faf5a604bcf65ea7139b2cdc27b5f9cc3593336082ae474f091ac55653d5c5ce3224e2ec71290b0a7e1a979183a97ac126e3991ab18c80e26f57ac45869e12ba7abe6f1155ccc91846c8ec22acde24c6f28a94add4e15f37086a0d3ec10756089f252935e89bc45576199b4d9715 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_298 : CheckedBlock 0x2014000210001000000000000000000000 0x2000000000000000000000aabfff440000000000000000000000000 :=
  ⟨chk 9 8 13 0x182c70bd11b59a285398d8e08d80c9492c54b0c266e8f101929258a82f51f5f8483ac0453c549296188c266eaf0fa4962b4f11e11e59e6761658529376598c2129365aae720fa98cac4793342c8e230f22a3a8488424fb61609d460860c5612bd0931669165865a051eab9e899cf563099ddd7a71075ae8a711e2ad97339ec3c2c33d3a87d55836a3c6386d2451f775ec26232f17a8085857b25455822ac4de124047d8790f14f314051f1117a538a711e3ec96c20ea3ec9e02c129e4c4b0cde121459c8a2cc6132b2222cf33b0c8e1ecb9e8932622f49da9e228f0bd8888f24c4691e6f2c333878ab0ab98875b0cf4308654c622bd84b2c20d7a538eac1979e4928a714e6d2be498849b429c4936d144de5f2d3a9cc4bc134fb5f53c358222b4f21a468970b3969bc6093e7b2f0715593d028cf557094985bcdd4f0f65855c942632d5590f10f9ecec43e624b64aab37a4c16d3b2a69306da986d0b67d9e8734e5266360a9d1e95 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_299 : CheckedBlock 0x2014000204001000000000000000000000 0x2000000000000000000000aabfff450000000000000000000000000 :=
  ⟨chk 8 9 11 0x14e4266e8f26623cbd84abc84909478a5213553ec3c86884d54a12645092b84a3e7a8701f68b375e90914540884af51f0f4cafc368a74251e084cdd1f152d223d17275f8bf09921d3a52e1b39047cdc93afcca10f0d3ccf54ac103eaae462aca6c3cc18a8132bd87cc48ab04f2cb2124255614e5fd0f3315606d9ed849e8892868b375ec251e1b41b4c28f0419b612bf0ea5f886ce4f28ca95821d498828c2622ab0a2c4612bd0c2408976085ec26627965894a7b330bd3cc249eaaa2744793b61ae90913b3155955514aea8b095ec3d332f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_300 : CheckedBlock 0x2014000201001000000000000000000000 0x2000000000000000000000aabfff454000000000000000000000000 :=
  ⟨chk 9 9 15 0x12b4e4a593e23e9a5fc645293d5fcbc84ea96fe8f0c747e150e27448d6e8f4a96f1324fd1423d4ac75fc944c8874e85b55c4adbd6e2945298452cf53e145bd8b7a583aa958f255fcdc5393a31c615f84c841a1e671906b26f3b09d43e06b32552852a1c9ea8a1b5194ea656f2f11e5e84cadc1b4a217a24df4ca8fa7830af41d54a29c5edc6fa6514a496972d97853b1c86cbc868faa51262848f4f90d97839c9696494931f58ebd3c86f24c14e47a4ca20659e92396a3d32b74a89f13f251321d432a65162756f4511e4fb1d7f270a13a8586467952d7a05e9c4a3712864e2f62221d0d10e4bc9cd3e1a6f1268f035a765e1c4871267947af4a7b0c48e1a434a114a23d7b619e89743a7e6629c5ea3c3a87d5ecbc52828cdc1f53b2547a1c10e9d52afd8f1525a2fc9acf69e4bd2d196639511ac825a465c56c33d9989d0fb4d12a06d9587d40a3d0ea713a514a2de65e4b49aa474f9ea656e08f99aec49b1c24d8f2f5e8638793e93a0ea26b4f5da752b591399685de73379594591cf5870f08f9684f51f2d43887a472d21ec34a88f284fa23c32cbc47a1d7b09 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_301 : CheckedBlock 0x2014000200001000000000000000000000 0x2000000000000000000000aabfff455000000000000000000000000 :=
  ⟨chk 8 9 13 0x246284370da99498a11270943a3c286120da4fa7adc197092644c925a5865cc6134f4784256e266d25157845063a2495c266e4264b111372630f88a649590f21e9998909113330a8aff099ba7c23cc799a130f88b2cf209314e6f0914224e132508f8890987a64368ee2024fa78994450987add0f3d0a2a2d6e265254692728a65d449994511b6192c462a07388a2411e9bcf62208988b2efa65041a256e125209133147a361224c06bbdd466e49c445288349a6492838d866609363cce1e09f499844f931498a8a3d131184b2cf20890f2539bc24638c7a58a184c9449a642f74f29725a288b878889b4a184add0f2f050c553a25e87a753208710e5b06e43d2e4a21e9945a756ebf (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_302 : CheckedBlock 0x3014000000001000000000000000000000 0x2000000000000000000000aabfff640000000000000000000000000 :=
  ⟨chk 9 10 13 0x2dc1348f4c893445567908208325588b187891ac5112dd568d0ab041a36628792892d156211e6590f3d11e2227965ac61ebb044c45420db2f498bf56857e232f6584c52624d4e2fd5a11e39a727965c461ec71262c45ea3c1ae6e1443ecdd1e5eaae222460a3119eaac216ae48c88cf61eb1658cb10f332fc5f93d889970f5d8ad044a857a568b1222bd0aaa26233d65cdc5157a568b113d9994588cbd970f63b144f6b65b80e2b14d9f59644449a1f2f15a65897c44cb879e45b87d65ac66e10a8b9255893124a7d9eb2c45d1525e759bab50207d5898c45e7a3181239bd7eae6358b2c43ca753e2e14511222795ea4d1e28410f4467acb629b43696ebd0634885fc458a11f5706a85122208205224547c9438c45627d559171110e72f9baf42fd7a9b09f4ccd6234929e56650d7ead63b245e838ac53a1376195958cf418c9d5c5637d3293d196b11969e84acdcd68f2729d968a2a4a9d26e13aa2af45eac6fa6517a2c4a2c8d3a18e2f51f3d12358df4cb0f15a0713a87331a558628a7303adc4e29d58cb52e038a0e4a514a2c8e2a9d09d5887d63cb46390f13abb0c73e8c737acd62655f84f8935eb1c539361c49363a3c14e22a4d1e43c1d61ebb61a545bafd4209babf25b09d49999623e9624c8f9baf40fb613a8c727c24ec3375e87d88cbc0ea7d2663acdce64cc87a2e9347a543e86398d66bf10a3a88f07147a565a0a1c3cc62668f4ab2c4d4c69b3eac592c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_303 : CheckedBlock 0xa014000000001000000000000000000000 0x2000000000000000000001aabfff640000000000000000000000000 :=
  ⟨chk 9 8 15 0x106b711e6588f08b46add0f3d0794c84991e7965ac428acb9e8ab5fb14538b31519eb0d920f257a4c0bd3ca4d9217a9357ccd1e0a735966c910ec3568574978889714f1124ea32f2661c526b10584a1d14f3318b8989e44cd56af9784f6628c9e562c565b1c9e92d13d95cce722c48b93d5e8b118d3c4b52a1ac536f6959e67b396181fd2ac3058c5cde0df2b3f8529e4b69b03f06f96a558697659191622c4c6163450b1a28c6327d272157a8a966e516f216264915529f6c33d0bf49c9ad4d92ad40863117012871716221c5e93d8ace66e48c58af6033313253a562dca62f51716245d7b4f1337322e2657a5541aec99a5614f233193317a205631741b2c162795e84a98cad0f2bd13d9c8133739ece66e1e46f65cae662c437cac3c8a8dae5eaf10e326565696d4e081998b15db2e2e9347841c8c5665a4ac438c6ca51646c3087618955093548c9ed8c9b927a2a7b1541d3c4197e4d53d22ebf1893525445ca1618bec652f01a79612024069f3d91d0c5142ceb33391cbc5b8a5618bd1674f12ac34b85ecf49185ec052f6912aa199ce53a196b10bd2c5276b0bd438a73188725e9e98e7210f3717a53aa73d49880b256616614ebd499e59733049af6ca26c5ea4d9717097a688710e31b293723f4b0539e66e1433333a873d9cb0d8ec1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_304 : CheckedBlock 0x2014000000001000000000000000000000 0x2000000000000000000009aabfff640000000000000000000000000 :=
  ⟨chk 9 9 15 0xa130c5864a49492d3d0e32d631917e508bf88b142c4a1998a7888bf2bc5fc455a465962228baac50997192fd8a1629316217a58a4d1f111660aa8d5fab592c70c3a584fb2cb626ec32af273fa66267256394f49c5e93a163273292724e7f3cd146594f61d5c9b84bec33d3a95925f6109bcf6c32526f393c94521a5e9252b24bec33d3ce36fa96cce46266c32664992a8f13e106935e861ab4a5af672790c3b893a2b48f63cb429d7a2ec7f4e95727a9ccce6e30c5c6fa3aa7413e8fb090ebda2c8d424ed3321a2858f2f08ba5886aeeae1622c53f5d31b619984ed84266b186abc9617a8f08fb09591268f63a1d437f0635892f4589f5789d5083eccc528419d53ab125a86e552e618c8bb21ab12dc3196e14b0d5ddec27517588792dd6624a9d5dd149c93e59b1d7e2945290426cbf52b1cb8899a3cfe1365fa958f2d2a2544ea4e4928691d6227fb28bf63ab41d67a09338d142294b49a3cf2bd28a0f2bd9cc3592c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_305 : CheckedBlock 0x2004000250001000000000000000000000 0x2000000000000000000000abbfff400000000000000000000000000 :=
  ⟨chk 8 8 13 0x42526b706b5bc8c13e835bb0412ead8484bab4419222bc97a5e46998d8832b44256eb38888b2549712e63608951024a49f9185f25cce2665ead0951dc56a23093684ca049591adca2902c14984d116ad1278fadc98929919299c83ab043aa4494a34123233688360a64af1b2223050f8d91116f0912fadc6c8891156983713a8b753e520a32315e9704f9793ec14c9cd4f3512e45456983099790916eab212918546127356cde22494c10e64a55b0912557a6421e779c84c5330f11540a4b4556adc15f378482ba650987cbd2643c13e8b6090f13243ceb0939cdc55e12a79232953cac3a89340894a2c0df653ca9e620eb4507148d265746e2222c9313d88888cbd559d91129e9194a9d6e27c4fcbc4aa2c888b284937c9cc61bc8b26e0fcca799da9d830d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_306 : CheckedBlock 0x2004000050021000000000000000000000 0x2000000000000000000000abbfff600000000000000000000000000 :=
  ⟨chk 8 10 12 0x204538a732d948f8751f55e9b097d6cea2970914e7d9ccd49388da452511b48a9e964f4a784a03170a594f6194853d86230d0ea15c1fe6309408639bd2e297294987522c45e2a932f893045cacea510f222c45944ea43527114a89b22a2548492957cd6ae6f0949239acad029392ab449495218849032909153c3476157550ad9ca23291068088342696fd4587d29c1254e419229508d979cc8b9012534b7ea2e364044ac242447353895849b61eb70c643d261370f586124ae621d517202fd22a4544d9966281a290909753892d5e1e630c73b1161fb4b39c5e3625c4e64f331393f6664ce4e632362727d269112668dcc4f27ecec99a6a8cc5e1ac1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_307 : CheckedBlock 0x2004000050001000000000000000000000 0x2000000000000000000000abbfff600020000000000000000000000 :=
  ⟨chk 9 10 15 0xe311063a9ce229cce2652ba1bf44c97a29c7512b4354e992564461aad978579cc53c34cf5b020a5cf207395871369e55e21f5b12721b113aa9d5a2722655f27111132af93937879b56f31097cac8890f39af54e2230d14587cad5a14e424772725a29c538ce57daea70f5bc8c86863dc463c44e2102af2aa65653090989cceb172730d568af4dd2902be9f4b9490fa1c5d0d5bc548b835ccd4b7e88aabc57915a1cce6e109a9af449c8baa64be6eaf95ab5024c5393f45ce8a9c86d0791353258cc6232786b044a8f21345788838af54e07f4349abd498812370d14557cad5a2850d2e24de2271084abe5e2d61a24c15e814993386d940738b9be6250c3615e86a4c6a7528ab62a50c434ea4ccde710af538e21cc456670d37ab52e43c1fe4e24b398794c5ea668b9fa45414c8bac4cb3140d143787f266a14f80fcfe9f07f57d2c4f8114fe9f4ad7a06b438bccce607149af445ce30924f3140cdc43c9f1068795d4e08b43cc67113248c730b70f319f415e633eac66a1161f53358abc45a7e2f1b0991399392d9bcceae0e3172624aa2f2725f33499111f53745d620838d87997cc4ae8a29866b192331153c35829b109ad9261d44ccea9b38911125444e2938a839c3c9112a6d04ac3ce64c61236c8c9592b1ceb6971362472513987cbe56934c91b1265b2369112a41895499b426457a0cea2552723083458958b89549c556eab (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_308 : CheckedBlock 0x2004000010801000000000000000000000 0x2000000000000000000000abbfff440000000000000000000000000 :=
  ⟨chk 9 9 13 0x23c36aac918bd0c536a5a4957b23558569fd673508f50c15e36b3a7c5c09e9945c2691746d4a45c265178da95066f3f87d12e2562b0d2364fc5d624c49ec25151394ac3426c7f25c9a1fc4c84a9fd178a9bcf31b59b0427c19e66635285298d1e2144cd17529fd822671513e26f150d6a599c6c525258a98d5634431ce48788d25c4688d12e533189511aaf379fe2aad12a4b936c159b1c1d57a236bd2533910d8da6711043cc725a993f0152917236d111b68d8c1d5a343075688b2a1f4988cce2a26445e02a5608b08e29123699c448ba22c52cb0121a6888b596224449c9395251e272af23a8b41b458b155590d11794a224b4ab21e1fe371780a948888b0ea8568c558623446d944d6ca23455d961e4f0575a33d888134ceab31e9221e8b12587c6c3068655499c3e931524e2dd1649c45c3e37691a22bcab31e9231b2841a9311022d231ba5ca69e0b793c444cc9a4cc53e4f6988d261a75088ab66630cca5252913d88a521bc53252578bd3e360de5311b2bc7c31a4f396382368d93adc5b8a533dfc1f56e16f278898349869fd66fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_309 : CheckedBlock 0x2004000010011000000000000000000000 0x2000000000000000000000abbfff440800000000000000000000000 :=
  ⟨chk 8 11 13 0x12d22b31006a7131a3d36a525c1f4fe11f3b2461ce227d9a92d03f9f67a52c1ccde9bda63b018b818d1e7d186a511e30d4a9725a4b54b17868a49178da544f49da96630d8a8a511e8528a4791708bb2cc68f809f411713cc6cb14e65a4d1f2d0fa20454e668f0cb479f66a23c216373d09347c662f1d87b044a91a29418673a8ace1e2acb38d823623154784aa1b151261cc930e649dad2ab316b5390d4983aa552ec360b1c9a935125228c68f5596631ca2a6a8b80419a98d1f1b4ab2c4d55e8ba6d8230d1525cb3468cb43c23e1e8bb04878ea0eac163a54b509b11b8b857d7c8b92b7b31b2d827d10a11f5f45e2a4b9668d9e842abc478fa1456a0a2ab2628f22ab542b2c4aef22ceb2234a2a4e48eb2af11ed131ee32506f2cc31a6cfa32c8b93443ea63990f1447165a54658939166a8b9f51e1d47d63b065b09 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_310 : CheckedBlock 0x2004000210001004000000000000000000 0x2000000000000000000000abbfff440810000000000000000000000 :=
  ⟨chk 9 9 14 0x5b91e59a644788f6889927b099ac942ad8e0da8f68c6cae9258a82b5458d868c962b4f04ccd6371f1a21332d9e92d21b1593cbe5230412e50c970a514c7609f48a9324d55f0c759585833d24a25cc760ac32d182ad8483987337acc12566b711b938c7a590f18f4b9693531e7ac1809d427a87cc5328691d23e52ca486c541450a264d12488694596474619327960cf48694f23e6627a6f63d2e7223c48d2747ccc4c85ba651e2473d55c3c5685b23d421bc596a62e33d9ca3d832b1564692399b4411d28ce4de18229452c74a33947b1e4a1568f2630d2b610d60b0cde183492fa2c8a8ad4eef62861e424213379cc3e7b2b13b9c8c147b1e5e930c184a1a2a2202c19ba3c2e32580c3e5a4747521246e3f29ac896a4a930935bc7c8f9be9618e56c952f1320e699b58304de73319f44be6221e636083a93d6e8b25820847cbcb624adc638c73cab4345326d11e1bd5a80a5c1bd3221e6f2528b5bacd1a4244ae122b5268f0c131b2c2641b4b74f47adc31c4b89795a3e4a0ec94d3e366f20222cc716eb39291f0b3a79ce374b0e616c760512dd6d8e1323cb05661828b182c749886ca459c6c48cb645a3d6f2f938639bc4558f250fa23e4a1666f949253aadc3c8a2094ace4a7512e6f48b2c03f8db441871b68cc4da0733c9048dc05669905b24d1e0fa23d0daf9bcc64ad320b611bca8b4de790da2bf0d3c9394998c369453ca66621f43ea64b09d6120f2c724b3580b067aa7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_311 : CheckedBlock 0x2004000010001004000000000000000000 0x2000000000000000000000abbfff640810000000000000000000000 :=
  ⟨chk 9 8 15 0xab25c55932b3186918c33692e2366f599fc398999bd9644566a722a2de5a08fb8cb44793294cf45948d31a52a79588d0fe4c95ab311b158bc240de759389ec452745e6e4e61a1179795f22e7f3183accc6d9b9cc0da7f9388bd7c8ba6b2d1379e87f49c9d968f848cb14a45b0c1fcc64ac809178e8f2a722e4acfeb749a3e1e21e991011670f2668b9e4de0da13d209f506630f2c326d321c46f0da4f6764f436a661a454a7cf62ec3529fc43c47d24658796187f59cec6596639c5cde1b48791e30cf27f4ca9c3f87f3980499ea9d970f186a59a81fcde7312d29e7fa5a1e43d4f1ce7ac307353b2e2e758db044982ae7a7959834526678a8558feb38d88d2944f6125289ece62b114787301f9bcfe1bc7f88acc0ff1b10943e226d53846a9d118a88d44566c35681d44ec9a3ca9c7f37acc3f83ca9e762367f5281ce5a972d6a70fe5ac791fcf4eac325a159969d41bcea6d4e61211d9d9e40a26d47c254e21a44677398aa4d82c7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_312 : CheckedBlock 0x80002004000010001000001000000000000000 0x2000000000000000000000abbfff440810004000000000000000000 :=
  ⟨chk 9 9 15 0x156b3057acdfa3f42cdfb29ab855b1c2224cd9e7a96aaf0f14a688234827308ac1aad66fd27d2413dbaa95fa4948d14afdbec5c4b8af459152bc525017ea953631c63cb4808a4aae22fd125888c74284d4ca34428fd32a956622c4b9a431d362f863a6c5f9b8c792c7d5a750c19b869b058e3465a4ac34623157e8cb196b32028f46813960cce1ad321e0e3118a85767271404cafd10f7e88559b1d4a1a6712226585961f2b4ca3d1f0fd868c12123f65317578c1425a6835ea4c2ce124069251461ab4a5859b1e9231e8b274f662405271397ec7c95c245988f498ca12ec3182939b849a3c49b04b625cb311e2f5833d35b1eca27b31047a4d1b4b2631729234e1a182652cd8f5fac9174c4b2c340b6c161966c713d8b8ad4e58f0f21a23cde4c893a5c3ad749185b4f91627e9e12e3b27c758dc355a24626567492224a6730d46b4c2f45edf6ba32c2b61e94cc62f09b08d324c69a36c323e848977ec441330922a60bf526bda38d145c750b368a346385ddfb0159a2b2911594a0206acb305677d96a9c0a59cc35a680884b4d156889322f4515ab50ab47a7a1b4bd17a2f51727a2836d956ad317a5155a5157d4f4d1132bdb2c3e62c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_313 : CheckedBlock 0x4000002004000010001000001000000000000000 0x2000000000000000080000abbfff440810004000000000000000000 :=
  ⟨chk 9 8 14 0x2ac990ab918c5429014cc6c215390a78dc5e6249602cb2366894e1948f3fc441670f8b89bcae222ac4994f1107395a2f154784062eb322e88cc5324445161f310ea8a826a166317658cb196991964cacc92ab234623155ac2419d66988758d849cc51ec704354e6f9d818cdaa71fd3226431d66754289709f3fa0c20d5ecb04c9f4fe9b5288f0654fd857a2928d93486a9447a8a4e409b499bc466626e4d65af62a1362f526c709ca3c3eb2d7a14ebd63d244e6ee638c796cac30ef613447c0429e375965c5e1ec12925983aa6c86a65a22920ceb311b59a9f49b4c9ca9863aced3258083ec947514f93d258246c32accc108b878fe157255a47fab89953b46b2524b30b3a491b29f4b11b33da449ebeb38bc06521339ba6c99a56cb23e47ebe236c787acc9b937948cb879378dd6c418fa4dc52cae92c113326f1b688a52375da4c5622fd101918d18a846b453227c5584c53e5b4a54e2f4ab62a3c43c4794f2321f01a4836cc51d68a66362ac10f39a35667524c878ab09355849aacaf0f9189da9e2a8f0752d6462c3499b853d763e52447ecb3914a04d37aac2acdf1b59d761e14f3184a662225c0ae4d53a6447847a4e3a2ccea85106a509f23d26bd6089f4244684ca360221f11087a66361331b53c04fa4a5115ed24424da425271099be7d5e2623066f27af892a4c60a6345111a4cde1f2b2222624e54f6193c3596d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_314 : CheckedBlock 0x2004000010001000001000000000000000 0x2000000000000004080000abbfff440810004000000000000000000 :=
  ⟨chk 9 10 12 0x22b170c587d244266221e43d8f1da48d386ce4235a225d8e4248ad445588aaa65149cc57a40509101ae9018ea12d34c92310959a0418ed3599298ad4434e922f4d363cc55b252a25766255931628bd22b17098d4d56265675d1158b97ab5848ab0ad87b0c09e6b5595ab36388f0df4914f4b82f5576747c8c5595b0d14e29cde0e66f2ad1eb512e47b1da71b02f5270f8e849af64a45487af48d88aaf66e2a3530bd4992c638c75e9861f1da4a1a2b429d26bd17b0d0ea46cc7a4d6454e7224d7a8ac766231c594fb1b4b46389929f178dc7602c12524cca78684cd364bc344750dadce54a1dc5693915b29adacd026089b23643672990ea850c2cee3a43673156883a96b2d16a516d216673b0c942ac55b464b650a7c6c60cde2e187170c18b9cec24dc59cec4c94ac130a55cb6931d0b35a85aa94b3a48b514eb38bca602fd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_315 : CheckedBlock 0x80012004000010001000000000000000000000 0x2000000000000000000000abbfff440810004001000000000000000 :=
  ⟨chk 9 9 15 0x29c7eb44574c5698b37e8ad26efd49811e6169ab49ba02fdc1880bf5573528a7ec34868bd12357ccd9610ab363886ce42ab513ad74aaabb3109953955aea67456987531c1c4ae9d656ad093638752caf62a3448f29c3a83ad254ad3052a6a75699f44965623d8ead878750ea345667d0ae9d656ad1a6262d3958478af9bb4c6991eb705f699235798e93bbaf612424306930f21e3054f632933312e2d4d18aaac1834987b0c63949149a2ded5e20255e931baa9395142158e215574987acdfa2516616baace43ad75a62b5390758cd7582163aa965568699c469a36fb2b18e18e75568c75ed762a24c514ea7d09947898cd68a5ac185328fa4ab61e3447506d2ae75b893595ab4aba8a4d656bd068a36a2d94ea0e6349d55a4557b5d8489c909a2a92c726653d334987d17ca4a8a7559abc58c63acd5e115ae945c9ace375510949cdcaea6aa2857a9461b043a95663ace930f7ee44598a4ca42ae1ac5698c712563a3469849a9d8ebd8a92b0fb5d03eb4c4e5277795af61229f4510949cdcbb8b38da8b557edd426ed3958d11a660a9c11f252ccdd8e18f5d2c60fb7d4955b69cac54656638305a72babcde1243424ebf631634995d4044bd5d662cd0158eaa9bb1c29e1b337e85762a55ca740566fd0c7ba9450b34ca9cde3443aa9ebad322a425962f76b69cdc3a97a8695b1a255acc9989729ebb6769c8e36197351452aecf4915631c8fbb847d462aa2c94ad9519a957546570926a2f6ab5285753855acc638fd34a4445869c6d0ad13ad761f3d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_316 : CheckedBlock 0x80002004000010001000000000000000000000 0x2000000000000000000010abbfff440810004001000000000000000 :=
  ⟨chk 9 9 14 0x15b25117998262cba2c8c15b4b94acd5e2f4ad63c24579092bd66252b30af59d2425d677148849b1d25455a204b66729a4a945266652533abace02fd156918a495ac70fa345fa29256b1c9b2532d661497eaac8bb2d8a2d5571455984cd26b6fd80880845d2672fd49c3c2657d80826602b38488f166ad638c72944a5171522ac30de4061e12329ba92918ed112939c065a4a49731c63d6e123445ba9c8b8b7a4c0636b37e8c726617cad84af463a12488d196909454b31f84a5a32d4ca9c4c89984909689d5a68d236236fd12d4cb4c4c9577ed6d224956115bb0a443e97a4b9354cb061246c60b1c638b332e1f09989095248690946adc992362ae128abf5a22cca4a6f73068c5431d598ac251ed30a54a5fa3f430613256389598e8f69d8c86892c548bcb61248e933322e34d964c426b2e1213752a645ed3352aae730f498b325c988b31f8d13a8971222bacd32d309347b1c3f50232d25166fdb2859c94fd46ad427e4663863ac7318a84195c10641bba4c49cde12bd0fd59965489825e82cd22fd948b0acc4d53220d7ac1849f54e4545297a1bc4994afd94a12911152951e4c9fad11a65390a34d3208aa36bd93eced32b70f65cc58a5acbd18221566c71829a97154463957359297d2b6c7167458bc3c9490f2ce2e2cf514de6b0912d0c76193e922344b58e55e36b5598832aab30c3528854a468c6d664f196b65953560bf6033d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_317 : CheckedBlock 0x2004000210001000000000000000000000 0x2000000000000000080000abbfff440810004001000000000000000 :=
  ⟨chk 9 10 14 0x182c70c760d5ccb14588888c549231d2311b15928529832524a496231524a4462b0912b9290960d5c608c742852d4d07339ba3c44485918b7444cb24665909166614cc6eb62468f44656494cb24b1b19634636750a53e88f6891584aac4792584af480a724961212e25cde25c6f59d6e3699c794522a8f11e4ae131132ebe115848c780c948498f1b2128ac44247498d8cb539392031b223159292b18f1584e3c4292b4c84565709889975f9babc4750d9c92926e8ac9612122810469cc9eb70d18490a6308510a4caccc64243693285068ded1e344c6aba388f5babc156a5689330fa2d68ea7599be374f02354eb79c8c7928b70b788cc418f6526b06122d32526eb4a0c599822cd32a78dc7c40891cad1e0c12d50a444da17d1a8f26acb19623457c445de472b2cec747d7cc618eb3222425969116e8b23646c8dacc49b06021227d25725236d188dc4344e6609975f3a852a3c52cdc53c6c09a4f608b70c74514f1b599f4344e68d1239a847b06ae48c91d85375162229c53adc48d4e15f236895e366d4c859b2c42596930b710b1b598674043784980d6ca53e83ed851b1a23e95d59c44da9914a2163a29442cac9a58442c6c2d50b1136a3d570f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_318 : CheckedBlock 0x2004000010001000000000000000000000 0x2000000000000000080000abbfff640810004001000000000000000 :=
  ⟨chk 9 10 15 0xa52462f463ad94948e6eaf47c2f646267499ba9ecb0990492bd32a72692353cc623f3542acc99857a95560de851831f59b1c2bf339ba1a04cd5e9b4093422d5e755e834672af057c45268f0c3af83ab0ee629440af4498c31d54a5ec466ec163c549c859a364a494622ad1708f55b44ce22e4cc944c96e47c451618c559bc1fcc7231660a7acd9c4cace631714a23d5659b46361327d2360facba8cd423e222042bf2547a96732b6091502d47eb34dc6c498204c69b8db0457d4a2673949a3d8f0f1322364d21e1971b9a9b421423d271122ecb36b142a71ba5af66245c489d46898a24cea6d2225baf62a45d0f5657721e15b87a662ecb08bb2d0215b878df178da15662225961e2f487b2e3623d2f310998b91b8f92b2b24cc5e1eb32568bc556a4444dd271563846c833511658502750634dd7c1971b1f66a852661d41f64a9b6391f23735a5953036a4e57114d66ebd60c240cb49dceb619632d26132af22f61adca48790f65849abd1b0af95cce6e4dd1b43eb71112659442ad6a629f4b8b849abca5d6e6b0152899d7c8dabe22ca49fe974f0de2ba4d6e6a78dc7c3f8451967d5789999d566389aa22cb2af018d8b0a372545865c4463c054b0f2962bf2587887b1c9ac6c63acb3916587c05a3690656374ba793b202a5c941cd6f2b2eeac8bbd4e4b1b87d6d6610f4d98c2690132a648d90f4067646c80995333510239865acd2e2364d4c9d446c99899c0cdcb243c47cae9230d3580a95822367512bb8ce421f499994943c57e673795c462afd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_319 : CheckedBlock 0x2044000000401000000000000000000000 0x2000000000000000000000abbfff410000000000000000000000000 :=
  ⟨chk 9 11 15 0x10f2c22252998c244b8c1638c10ea30a253646ca9913092a622ea99c6031f5588125c46e8e2052e0714d9fc20e368f52c056a1e44b834c75433515d8da4a2631b306d64c4c19ac045a8c3b596e2d461dac45d4293182b70c3988409d492ccc2f95d4335b7c261e8711744884a2413c8b94a36a5061a932952c5e021118daac5a88894d564d4b51172133580aae9743212444f242461212abb786b14260b1e96939b840cc4c102e6939ccc52bae889a4c4430ef62d4305876b2dc3a8a6cd582113359889317caeaddbe1245c4e8c12744c6979150aab35808a1a732b2aeaacd4459824255da195d99d26228787cbc558fe117270a6a2612c72028a9c4c109327e660fe5718e9309360984da9b13225e2245444c2596b51265b88b5085be6a80c24da4ce2a1d52eab9b850cd4135a6a25421433560850d275d29eaecd4126654088d12758d0620d1a759ad366309153536123064a5c412665a6a0663012625a432ebb3125624d8e31e134d3a9315360231c4995f398ac461ecd13e29f154588aad45288d9173743ccc87b0cfe0750ca839bccc32aac46e1ec362887222c30b718b11a484fa766b31848274a68b222672dc11155cbe1ec32aaa989f9a9b45ce664449d4d5869709f292b59987108795ea6674188798f5310717558339948b85ac6cee2748bc6e1e8361a9602bf (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_320 : CheckedBlock 0x3004000240401000000000000000000000 0x2000000000000000000000afbfff410000000000000000000000000 :=
  ⟨chk 7 8 11 0x5a8369ae462d42d6534d44adc2473726f19247334fb2c17d2646d3e13741a7eae0838da7e6620e1ec123209f8db04113318cb2cc60aba7ef6305033709365aac6e262304a1ae90f22e9b7b2b64c6462af23143119ba046084653ec14188308141b05131bb5844adca194cd4658976090f26687d9ca149898b2c40b05132b (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_321 : CheckedBlock 0x3004000200401000000000000000000000 0x2000000000000000000000afbfff450000000000000000000000000 :=
  ⟨chk 9 9 17 0x12691c944966299040cc55ead1334902d5777b2725da3435925809dc41931b794d4966f5347a1c8daa69391b24b35a794d8f9351831f11e264caaf9b8af0c74bb04cb1124952b32888aad6a494608652369a9322a98c472a25737bba3ebe205252921678dcde2a98c448888398a6449c9cc3e6211f5f4c50259c8aafe9f2364ae630f88b2cf216a4f182222c78a845622890b5c462a834fcdc1d5822ae49672c71158892522b11bfcdd1f5f29a306a62b639183354fd3c9582d69a81263112dd1224c8f60c3d0f3d08f6593d9ba3212ecb2dc2ae4f4f0634b8889151f1b46424491a233147ad4568ad498b723d128da485264727464568ad49a34a6cf42bb3723624d8e63608891959b91a3d112c798e444685bdec48a2c48ef62337b6088baba041b53225d82659b8b712e638d8972bd8f6b08da288b9b996112c728a994983295a88cc58a8f9a96f48c63863cd6ae446de4c68b4918256851646b749c942dc2def6932f85ba248acf44795b32c455f3795840b2c40d3444c4440887b1d2518a999893d0994791331a691b02b58f5d44cc43a9451674793d132388d241859632d320cb9ca4e5257c5d66f3d11263a4d1f88cacf24448aa22c52222d88103610c4692958a4cc4be890c54ba6444816b31a4a26e64448891f4913744dd65645adc446569986327d0622632c143cbc137919b66a48c978d897495325b88ace4a4c444451e444914ba6425d8e0fb359b919a4ab58abf (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_322 : CheckedBlock 0xb004000000401000000000000000000000 0x2000000000000000000000afbfff610000000000000000000000000 :=
  ⟨chk 9 9 13 0xc317d3cb2c97a57112962ad2ba28aba9c8c2d64a1329d099989e6ca4be9a2644cb0e561dca2cae4697040a0e320ea66d3542c113223d4215a65c5d113c89331418d1e23d43354b84edec18d36cd126a1608659e511032e633db2a5c53542c10ee245592e20c44a4e2223461a5d3231c5a9192d46a2d622896584d8fc25f37bdcd497a2ec329254e9b19608ad13a9a96e6d1869718655c8d7e304831128d16a5ac99cdd829b26649899d358ecb093097cae0596ab6681035da484998b2fa2cc4132931374c95a8198849a6445d12cb58d34a695e3684997da4abd2e23c516bb2f29b3d44949292c74dcb3897e1425e896592f41df6934598c44f23729a2369924a31491c6d332f1324be2f4d988cb4c44ce934d065df499a4cbe222a2a2c944c9121137d65d341977d5164a183532372fa6c8c3057623d96132652469d182972352629acb55cd56218cab2462c586992dd7e54ca9a744ded62ae9e48eaf351833d1325c4990b7a9ce64629f1b9884ea0c54d071b60d9460ed61965798e36136c11121d662cbbe84d95733262731822d7819ba4e2e10644adc1629b41b06a74d669448895a26b1b2047916e15677408f32f09b406361dc9adfc5ac5d96b108122e9b65b369a09392a6430c44588cb9a8ad09365d958f4d4b8bf0ab88932b10cb2de9a0ce5251eb188a2420c8d9a84793acb19688a2562bb176498bb11258a4e2230cbf5688f12f8311e0635ac4512b165b1c4d8832256e04c9decb4f1128896b4d117a68aea763229a895adaca184b92549d3eca22517a69e596cd9897b4bca685da9a3d9a88daeea629a93cd62eb112626ea6cd0835890e19b39caa5c4e91e26365296a6dee5e2746366a85836f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_323 : CheckedBlock 0x103004000000401000000000000000000000 0x2000000000000000000008afbfff610000000000000000000000000 :=
  ⟨chk 9 9 12 0x19b390c73bcbc335962c5222dd575313955866c6e4a0b1a3c6d7f2328e08fa3afcc6cde924e41268d97abe57151614564a4c86b4542eca1a9b050e1565bdbc286c765831e4b2b8a8b08f646770c7498af5b9328d97848e5f391020c76191c9430e46992dd7f65153a49499791b12e66a5e6314265a3eee20ccb15d9bcbc97c6c97ab49785925d3220d62c1988c1297432664cea72518255c5feaf838dcdc9b81632547aad5e52c60d26372f91cd49a85ac6c98a6ec7b38b5a588f0b147aac1568f58aec28512156b12fd02c7058ad5766392efe47c58a02988c74d64b672f6bfa2f4b05baad5e0bdabe47498d88f286cb2c647a4d8f2f3b925186bf16f8d971abcbc2c6ae2dcad988a5d9ef231c6d13258b36e33518e36840add1317468c129f351765ad9c15b3118255ac55e48c9191fb7a1c4dd1eb15dd2c608c1ab95716eb58d89363b36a74d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_324 : CheckedBlock 0x3004000000401000000000000000000000 0x2000000000000000000108afbfff610000000000000000000000000 :=
  ⟨chk 9 11 17 0x12508b4184bac64a81097a3a6422444cc576b726a299320818aa0cb75584ba0586bf26224d762ed5a14588c6c23e2333093608931262096c49d6c49b165ec74389d0da93668989942a725499e441a4a54c7d88ac488888ccd624441e62315418671127949aec4399ab7044c44c650e5e126c71069f66b2d562dd014a49488b8d4cb127a9835a0c9884be631b8b86ba99cc6ab7a691f2c48d9633188a248893da6a56970838b8819ca4a163674ae222c52b658bb5bc556a23688ad40fab588a2f3316a9924a20e2a5baac4bb0d7f3711e55898c7d0e1112f846abe4a496974524a65892aec872651a10e8f263255ad35622ca1376592a9f1b0b74689999abc508c14d9314cd967f66849b04ab1451d58232d2555ac455afc1272555888ac576791470dd62163252dd561441451eb15da344d85fc6e4a4bd964bc55d6297c44888cb25e2ed0f1b19d9c88826ac662237712fe8e09ab197c951e11f1b2ec5f81ccd689136365ddd56eb5a484ca4c47aac4be4a23532b10b155afc494929328d58aec27e5e9385263699cbf2a50b044c5966084c64e4a556b74687f27d42cd9a88f19a511620fa439296eab2ee5723 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_325 : CheckedBlock 0xa104000000401000000000000000000000 0x2000000000000000000001afbfff410000000000000000000000000 :=
  ⟨chk 8 9 13 0x274418ab20d4a4e6471b13a2475312f5d8da6463b04296362231b9d8b524a5769897222b508dad45a9a723a9ce532139aec8d1716aa55b88f60cf44d8936396e609235353d0c163cd6732f2a64793a24cc34b89d196ab15e26c31aae3629a918114c6b531e231b65a245593297aeac45291e123aec6d863158e1239a9238d9b5a6bf10645d260c69b07f4da0c41b4d176089729b330b54455649d0c6091ba6c5d96cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_326 : CheckedBlock 0x1a004000000401000000000000000000000 0x2000000000000000000001bfbfff410000000000000000000000000 :=
  ⟨chk 9 10 14 0x49a3c4995d4c85d9273347b4c1f4a48cb99e36fac10fa11f23312a1609644c6ba545831f0931339cd344e6bb316589329ca4c9444926c360b1c2942d58f15bf82ed36b529e3623491c944c4c6b56991b4c414a791318dad6bb3b11e52b4d322ac45a3491a3650a4ad32aab55b9490c28907544df4a28c73c91ea160a1c95845e3419d87374994911e95b4cb25ad5104bb2d4998d74b584998755958930935391b186559979144cc6bb3963853a6c07139d0e2a30e36c72a2187493c93550b04478c52ab3746d8646c2ac9f671572b2c88c883bbb044f6bb319a88917729238cc56a8f63b4d0f2f1962ad1e1e67a14ecb638a715646cc62ac0c749aec6e62b522a2366318f15a8a6a09398d6ac72471bae8c3026d76364f4ceb598b2d122240aa8131aac994b81fccb3507d478618f66b7b27b530813188149818d063d61a5c5ed261268f196c7a48890c363dee567960ac423d3610667588ab6391548cad88fa988b0a9ccd1ea59c88f8ab15a6bf0da69879205264ad151569a8ab46d2b13253e6b81269b56e1539991b91a6cd36082d5360e279499b449a369709a46d8249460d3c58dae6335049893534f2c798cad96cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_327 : CheckedBlock 0xa004000000401000000000000000000000 0x2000000000000000000011bfbfff410000000000000000000000000 :=
  ⟨chk 9 9 15 0x18f3d45495d345a52692a925267b1d2a62252e23b693c9250b769cf49989397cac92a5f3550a1c4089d26ee22d29d9aa2acd10622e836191734d9a2c458996d221d421068112e9cb1c63cac2c506528c749c5cf226b1b2841966ab109363a2e7922e29436a74c74389d0f2cb588a72a2c458a751b1629702a3354ea0d86669946387134d1e66a8447527408a89862e2c461c5e3611ecb29452e724e6d293639e6f7312a22a739608ad12640b063a1328308160b0c2a68160a4ed61131b13252aec1075340b0456861b1e3654c971069960cd411743182835d88b102c149add0e12552b1d4d14d4c5028d23624cad6392529b4904ccc69a53673356981874969933656084995ac73b8b746a1e5e16a4185aa25974d2a68eb04658cb6383d32c4dd25b4c75829309998897638a726498b2e8a14b4eded4514b0ca89b4a5d8335588c32c462956c70ad9a9354e8b78a89908129a3c2c84ccc66a16f51a9a0d4ad35f92512e9911734c8bcbd964cd342744ec6e62224b114e17c4ea4d333165945157b4a75833522a14d8b9449998820d32d360add9b19 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_328 : CheckedBlock 0x42004000000401000000000000000000000 0x2000000000000000000009afbfff410000000000000000000000000 :=
  ⟨chk 8 8 14 0x123126c708791c6c27c5aaee46cb0a5d1d62246a3d84a1698b2d1c948bf57ccc49b4d8e10f23106438b525ac44be665db1c0bf3ba04fa18e712ed6ad38d92315e53ceed30c363a1c23492a1d8f63cbc0d4ae88ba4b15a6bf568a1d3c43445a757e53c4a4ea1254ed3ceebfa292f2ed6ad321acd5b82958f2f27286b359719097b2cb4c95a62d422d1e7908f3cc8c5456a234b511ecb91ac42fc2c45fce636b59bb1c8d847a376b05a8f36747cce6e2dc99b157ed3a49330c3a8b1c99abc2c577230c7266af9b8b516b3116a871514e58e31978499334fb2d9ad395c449585d441ac692798889ea22444b652d31095a3eef1110288df66679698a3b1d3744431eb62cb3744667395091b4352f2fe43458b1c31e4b7fa3d3632c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_329 : CheckedBlock 0x202004000000401000000000000000000000 0x2000000000000000000049afbfff410000000000000000000000000 :=
  ⟨chk 9 9 14 0x13731ad429697a256a87036c96320d633a94358a529a7e66bf2ec5f897b0c970f24bd87318cab4999334be32cb0b19183ec8d6e31c97031ebb318ca464f222133199a853c658e9f65b345368e2655e494b52051e5748924b3524b6f2e248cef4f4385aa0452a665e25cb718610731102204db5d4ca7420cad4098612f454c425cee9b906914cb157e16a890b55bcc40e2994e8b544c8d9a23f530bf24b144ba462652333632272c529b3d2a2658bb964fb0d9b95d544cb28aa4c8e5f330cb0b3d24369492d8e37f43b1d1e47d76b5009297a2afd8a2fd5ac38889919b1117e2975d2291110e21d7e3ad76932327223d5e2ba31c3394f91d2d6a8f4389f66a246588715d1232cccd32bfa4a5e02d30c621d861a418d8ec33360230ccd9a96e09f44b0e2214999cbc4d4ca4ce5e668833cb2c5380a37b2d93e5e53c890794d5072f4fb0c3353e5d8c325f399aa86465a52f2d34d28a97c4497969a68892c6230d0aec465e112636682bf2229d3e2ecff5d23ea5da563350538a7889b59a47e975318e2bb33b794ba78c721c6186330e6ab1b488fb0c65b34a8857ccc61b1ebb2f88a5c14f5d33622a18c8970bb54cc743a3c4c829b1d0e1e49910f4ba788911218e7550a1d3e20c4b9ae3f3d12e1194ea0c894fb344f8618881ad6e31863999f421c4396d3ec344861cc423d33194ecbda6c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_330 : CheckedBlock 0x2004000000401000000000000000000000 0x2000000000000000000249afbfff410000000000000000000000000 :=
  ⟨chk 8 10 11 0xb7222bf222446524a425eaf11182304cb88cce1a32c5b99731306a62ad273716e3053653d6709d4fccd961299bc454b578a14a66a26529099d1c53e6329b4969a2c461b23126458b3d26465142d5135d496624945595a4cd2499c34f231c4bc8c52adc459314e666c55f848d3f3313365a46459329366831ca2c44cb2f23a24b1fb2a63692664958e5754297863ce463cbca59334d98886cccc7889e421a9f5966606541933450994fcce621d622cd60848d6a2d492cd69e8f16eaf16a06d9acc51e13347a5e225bafc44894a4a3ea7d9627c9d60b3602d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_331 : CheckedBlock 0x2004000102001000000000000000000000 0x2000000000000000000000abbfff410400000000000000000000000 :=
  ⟨chk 9 9 13 0xea29f33051b49d53ea506f1fe1e63ac447e464f453c6e1e2fc43d0e734349e97f1b698448aecbe2ad30a5ae931454acce67b0f63c448891b2583cc44da2744dc6e461cc792230f2372d11d878979250f969110ef1b29a1de3694cb4db2311b2790f2fccea569a64455424b48b162459431508322d2a91c6e1e47ca523e1069f5fc6c4a57e27aa5a7c544be56868bf8d894c7c948a6ca69f1517f1bb49b417d2a2ce9510e7394923848838dd5c5f8e6456568dc3da6b718e1d4c78e92f2224447d032d654b2d25b1d4ac6c12f96cd53225f3d52a750626e21e1f59445421e5010fa4365f1125e438654765a20c9513b0f9b8a714e958da648689ecbc4465f0d4191524d2aa569b042563a2644cacd5619d0d12f8688acbd568b2961074f3688e9d4888753f875cc995664c62b1b5f89501cc9a2120821ce64d0834e966b25bacc598bf258b3558b30e7318da641e5828a9159c94f26b4b116ac8acb052a5fdfc4187f17e369911b1e6962dc609e6b26129ea595911b59d2e6a29c2fe3699b3a36631d149629668a885132950f2a73144c97eb313d4ab0636214539668d63c461efd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_332 : CheckedBlock 0x2004000006001000000000000000000000 0x2000000000000000000000abbfff510400000000000000000000000 :=
  ⟨chk 7 8 11 0x2c49e9964566f11203171114f89ec461e2c62f0915a12387a642656aad087cdcab9590f4cc450ebb04ea066a2fd0d23a9aa1a1b50d5aa062225e0de66bf12d9788888d93e1e835fa948489ec3c87a1e232b4c8990be4c933265261454f1114e7921e4548ac465e0dc6d2224466f0d4fafd5ad309ec461e17f018ba1afd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_333 : CheckedBlock 0x2004000202001000000000000000000000 0x2000000000000000000000abbfff514400000000000000000000000 :=
  ⟨chk 7 9 12 0x2048fd2c1e54e56c4424d2aa50934a88d9854b0819ccf63a1e489294ad88d244f66e12f2fcdc9709363a554a184954553d8e88704cadc5ba067b0f024ef70f9ecbc9d90ec788cac1452a1699ed3e3a1132f88c3414e26ea55b9961e1329d2228329c88df50929a84c6413a9930cb65e102c714227d0f53a1450a5a266029d13221e614090a6304ca761ebb438278ca991321f4c231d1b98a952b35 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_334 : CheckedBlock 0x2004000002001000000000000000000000 0x2000000000000000000000abbfff714400000000000000000000000 :=
  ⟨chk 9 10 16 0x2744b4ad64097574ac044ea648d91f18e18e3f1bce709b59354ac8f93384dad3ab126aab89ecac9ac05fa25499a7a476bf318aa9488806f2f9aa76125a4a4acc55c1d6f64f2d90114586c44932f10e9f8dc8c4a9fa26f173f71222e7953d15ac82de2f1b8082b50f3788a840a563cbe9209d9aa64568a797c450e16c86a3e7f0838685a676a54ea5d6218f2f2575903aa5d3a2147da6ac62a15b2f12f4ea64117419d5354eac613190533f89d13a7f4189d1329512a9704d569e5161119ca9c1e44ac554a97638539f41d54a7ea220ea952ba5a2c45d9627d8cc6c254a5276c1ac6622ae9bc24caa6e53cbe5a2ccb4dec14a4f58cee329d1329b89d2942653a0c66f9ba2e5e2221d636a52652a0a59dc6c529f459a75626507f7e9693f53a09e830659184b52a756229447636b1163110b59d53a0de7553cb43187f5280c5064eac4ea654aa5c3f4b5ab2953aa866a0ff110cb3fa04c718e2653a13b2f4589d32e66972842c62242413279458634bc467a2b44ce7a974082c47665da452cdca14e86725c25d623f12e1aec72f63dec4e8c718f3d528c71436389b2953a9758cb656204338755da748e880da4ae4e8b713daca02a532a544be5a16f019e92d01ed6480da67a969963646502564bb2320be650ea4fb4a953ab117643a848e91dbe8969948e8a519542deea21965b1b31eb231c56a063229aa5809e62f0f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_335 : CheckedBlock 0x2004000300081000000000000000000000 0x2000000000000000000000abbfff412400000000000000000000000 :=
  ⟨chk 9 8 16 0x272a52a624aab46f1e6d0a5b4c9c53828a94a71331b24889558a50539b452d5e362027793a351e0da992a6a557d3c2650a53449e9a5361257468a9c6c11b1ba69cc2467746aae4b1f123468598a22cd1a26b6912a663623456d1b012228955c3c4688d918999683ac3486d54545671b12952cb44588d5396c5392b479b6ae29423652a75a84b53d2b6b34cc6c23c47df656ab87cbc4dd6a0a729cdef6ab8928a55acb44b64b4b0e6369095d85395cdede4749ca3b3d15647c269e253150da0e24f5292611a36c24eaab053bd85a9b446c26568f9788acf42354e29f233b85b0ab2b9b86d06d46852a34c26b4f6a68f11a2ba36c45125255d3a8889168d0d61ad12a59e81ad674908d04f29936928997aae1e872960ea1d61e6711d8793d161326d4992f263530da8d4748ec549ba5e8fcb65210f29e3b9ea0c87899579dc1b436a14d652d0643c3aabcee658d8509b4474da253250b62526d4e47b4d91a341958224c236466b36a64a54786d11b49cdabb1321332d25a5ad351a2343ac74be4b43aa5b1d21247e5b2936c8c29e774f63b1506da6835ce51a8906db48a6c9d1594837a4437a2d12a555a544c8b34693757420ed30d1119ba5212b2936c5421a9f41886a0cda16d231b11629e838dc3ceabf0da454921b415f3535a2a49a6828c9492c25391252456629c84c966206d53cc448e1325b38b50a78d8b501137584c7ea66da586d14e91988d41b4b584c969b294688d30408d11b359ec6d4f3108d48d1b36ca5324548486553d5c36ad446899053c24da8dab853a356b2306d4691f23eabb188f9b5260759bd1e2b690ab95855cf436acea60ea8d4cc3e22cd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_336 : CheckedBlock 0x2004000100081000000000000000000000 0x2000000000000000000000abbfff612400000000000000000000000 :=
  ⟨chk 9 9 13 0xeafd9ba848f85f912fd126cd458294bf225168323e20d1f669ce363f42234d9185f24d2d7ea5420c49c5420d2a4ad27233ab355e09eb3466c562219a398af41c44da529d429441a555e1113f51a8739a261eab03e91111a7f86afdfa23420d7e8b6684699aab0cd39a5f230753f845a459a06b3b88313291459d48b911434ea7f7eafe362345651247498afd093abf41f51623a7508b3a9fd7e0e68d0e61cd1b111132f13da7afdfa2444883aaad1a7366c6e1eb316a55d2d7e8c11cca992b42557238792d4550f9e8b524620dfa8d1323048b8ec3e9610943e568f1094391e431823051708f46cb523a690f4a45aa1e2d50f32c6c8785f57aac2f85f4c91a8fa58ab132c12442d4d243c5aa2e23159ea0c48c1fccb3711a8f5089e85f44bf457c5556934a80399bd2426cc4e647c95a3e46b529219506424991064cc6e470f11e46c3e83e96d0e8f5ac5562bb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_337 : CheckedBlock 0x2004000040081000000000000000000000 0x2000000000000000000000abbfff512400000000000000000000000 :=
  ⟨chk 9 8 12 0x91a4c8893a49aac8896b270995884c612fd8884c9cd6a0734c8a7cc6121fb0949c45570f1822464c56b0994853d4c2cd5709049c3d5647c4f66f09c09342d6132988b4c1570f2c649d56620b387c648090f8cd34b55888aaac29645afd672712d558bf59c6e53170b58d825e569d62b1994891d3c53e7a53e8a4c6321574fc0c6c1d662fd88c340732226753c7c4c922cb8d8449dc245020a78da44e6b38792715e1fd67091fa5992329c4e88339ace130f1312cc59a761e4948b24acb8dc651a11a7f22c87e0c4590f3fa457e3f5271231b0e64190f084b2e1f2b499b49788d21e43e573184c8c9690920c9d8d83ac444193a7387acd56464a78b35591129ea70f049b2d570911910f2a71b8ccc532212511093aace224d25a9891b48c14e9d1bb063230446c6c46a06136b0918d84ccc4a8844d36628184d54a6a368882ad1a6d84ca5a735 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_338 : CheckedBlock 0x2004000000081000000000000000000000 0x2000000000000000000000abbfff552400000000000000000000000 :=
  ⟨chk 9 9 14 0x1630d0b15dc2447eae5889959c6c2654e4088d8ca29d1b9185713aec8b11622e36b39a84caeca50899685b4794a1774f3eac44551e137accb46d404ca958bc3c2ce1e1763f6029d4a91b1665da5622a11fa14943532fd1332d45888bf4888753f91d09e997ea2e360fa8b0750757ea2c9f1b04cbf5169d87afc1bc96a0e364644ec3e3a2fe2251447937a6c3c4ca232f24a14b2d9b97ba784954b2d8784ca3ca59e9092d64449dbdc3e5e87051262654c88f52a56562331d0bf93c461a424b4c7c2651e4954b0f09d116a5232215c429cdb4b3a8329067511629cca29cde1cd1e9d1266d4ccbc26f2dbd813a53b3a5737b788127a8fa789914e95a3c22e5aa59788113abb25e1f5028f0fa8b1190b68f92906a587a1c0464fa8387a044954b1b3a887d3c43e6e43e029909f04fcded25b8d854d331987c953abf0650ca0fb0196a3d321f53152a566ad3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_339 : CheckedBlock 0x2004000040001000000000000000000000 0x2000000000000000000000abbfff412480000000000000000000000 :=
  ⟨chk 9 9 13 0x20c9e24922ab10613e13cce835592b09155cd5360838791127c95c3ce64452b57aacbf2310d538959e5569713a276365745e49da2cd61a136811024ea0e1e21aa70e2449334354f2b09e43889318af91131a9e1a20499a1e569b13a52eae1d54e14f45958a786acd2ec11299ba1a22e9193388aac53a1b195784691796ca496ad45a925948b586c658e2d44e9231178a95391ccd56af0266b33bcbd262a74d5ab1e121118a84a6670d9189316649cb58eab0feb5938a7222ab22e9a86f808c718e6f5acb40aad5e12ab578266af55c461b23112a997f4dc5355daacbe6a167111119996a8386c66361e48a98249557c7895d551522ec138c64264b5166ab9592d1833d8bc2424e8680889848265271995839a666f2124c5152cc84cccdf590b3558ab629092125f1a4e640444c258e938bd342744488d98d668d28649566ab8c8b316757099aaa8624e639192559aae13351664992f127432ba84acc40b066a31c3e966ab95c461ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_340 : CheckedBlock 0x2004000100001000000000000000000000 0x2000000000000000000000abbfff452480000000000000000000000 :=
  ⟨chk 7 9 11 0x1bcbf055e470f418b346817e1e830828d454debb11b11b0f598576370f0c787cad155dc445d85dc8e12177231770f4553a14a2eca53ed743284395e5aaecfb1514d918b526694df62a17629e628946c262212d9191584ad422a672be12ab18e48eae0bf3112941c8cca1173ead62a1f4b51155ac2413d070f55aee368f13a3784ea3c4d4cb1b9191b598b31662b35791c6e5a99 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_341 : CheckedBlock 0x2004000004001000000000000000000000 0x2000000000000000000000abbfff552480000000000000000000000 :=
  ⟨chk 8 8 12 0x84c4425e5a21a978a83ca9c4ae460b71711753a0d5e8f0f238b1e1ec1222849094c9332771b2128dafc0af91c55028484394e8ac3426f5f8ccae66970fa499060b67d10947cae470f60a6c4352e0859ac2431b1e3618eb522b0988aac2663625f2d0c19ec6c9a9356093511248cbe7d55abe1222a6f22a07d2987d35ccc8da126344a7c223371bd1e0e64b47d31a3d12b563849a024665e2ac849366b2d08555865608a518255cd60214d32b0455cae227d22e8c93588c761ecb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_342 : CheckedBlock 0x2004000000001000000000000000000000 0x2000000000000000000000abbfff556480000000000000000000000 :=
  ⟨chk 9 10 15 0x9d4345647fa98750bba9d344787323ce3353e82866f5d9d460d77354ec243f8a7d4c4bebb1186896ccc438c69d8165335721c2bcca635d9667d1339d89b2ef069d9ac6c2762a424918874253a18ca392d3791997a2b3386d9c9291999843a76132b4d89798c638c7269bc3786f26c8c4091549a7566971259194d48c9f15e4f9968a13d8bcdc3f93e659987f21d66107331fc99a2e875d899d9c4ec951706310e9dc19338baec4397d4669e1fc92d1646b38490d137a7a1abb12a3e887024ccd069d435761f4f2b38aafc5d84ecad322372314a13cfa48d3abb02699512032d867a8f102042cf49a658dabc4786199aed97174185dc6c48d769d18e4ea5c638fa795991b54d2b256bb07d4783e81f9645f4e81ec6c4e8fc9ebba98a184f1bd1e1124f8daee2e830fa5dacd0e404510858d875849014269a4ae226514a14f1b9188ba0d9623c45e3623e12951968ca9447841994cb237234a8cb1971752d349b2d1324b41ea3d2a25c41aae269bd4b1d22e21d8e28a4b51e0624f16c7f07e4dabccb35196406360a532c6d1e29b1940c5d062ec63a2f152d2849957e7d3184cd8e4c463cb49b4d2944ea5c4b457d342dc5d1e5342da258e45d064aa9c16cf24a8294c3194ec55270f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_343 : CheckedBlock 0x2800004000400001000000000000000000000 0x2000000000000000000002aabfff000000000000000000000000000 :=
  ⟨chk 9 10 14 0x3144eb4449a548690d6497ab124a8490d2224cbe6f62c2f924a0e2af37c46a6266564ac98be53a06ba9c2562cd2960b72b21a4ad533b9f34b092d2c95162a73383796d2ba1a4c14e930932ab244fe72436124c4d19d8ecb621b09126a703f26b24d6b76087cd2c7ca76494ce25709a1a4c969120ea7f6482763b18cfe6ba795f9294d4ae12b70f93789d444b184aad9ab31399f853a8e561472b9e8089bfc253b9f96c868f9a98a7959ae96c3156af82fb44418fec31113c9093fabf431f860ce41d582345572d16d889a28d5b82568d8484498455b0cf311099619090bf2b55b443b98641b054623b5d2ba435465bc244b6bb315895d3e43ca56475a27cce40e26f0d13c8fe8631e7f12b46d7d4625486a0c1e9468d5bc269634460be446962345253cc449d9324ac88a35861dd2d55a8c9695e12ad15593f186f924a30d26c141ade7abb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_344 : CheckedBlock 0x800004000400001000000000000000000000 0x2000000000000000002002aabfff000000000000000000000000000 :=
  ⟨chk 9 11 13 0x3ca8c8ca4c98a32ab16e4e4b5cfefea9829d82c74fd469e89a93f8cd0c2ee7e263510d653b052d262ab63a8e66c318e16b62cfd4e29c53c6d662a76d0f25655146cf44f51a0da9123636a70b328cf2d15d8574f22ba799eaed260e7531835f2a284a7abb1664fcc93693f27a83a79212bda217b3f848336e73f53c9f8dad19dc6d6e49484cc42b7538d8adaec4e6b698c26566f0c52624cd314f5fa898d84f657315db45562ed2b041aeea6516773f2776110e98976ab2da2e31b9f8a7abb319d92b18afd0894698a2a33b0f2bd41aeeef3d0f21e54a11b41cfd8e2f5832161c4424d325594d53d6e20ca710611b5953d44255464394b4ca4c13d326394b27a9127a84c46a6ab1265389329d6e15e95096d0ea7091462652b3355cad762424d43cd76a3532b288a425ad073f0a7518bbcf67f330e2889114a82fa241f9115190e9555caca98832ee53cfd7628688d3ca99674b0a386cf42a295a589d59ce451c86762cc17d465da545acde5d8751428751a9e56c105dd4521088a7b6d43a423fa1836a24545133708160a9d462224393a20c875dd0c2ed4ea399b1d86f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_345 : CheckedBlock 0x200000004000404001000000000000000000000 0x2000000000000000000802aabfff000000000000000000000000000 :=
  ⟨chk 8 9 12 0x32464c4464c24538a9c467a3246091264c44326cf098b935302fd182528a8a86226397a1c9c962978adcbc4be1205f4ba2498a0da2c71096493d4c622fd8daac9784bcbd3d232689e50634497c2511b691113d88cc43fa5d4ec3014506b18b92f12e47cad5608f22562830f91e48ca9c9697b0997a4c449114183ca5c2c62293378a890d7ccbe12ab63832613171569ec45facb23a8b82fb464622f3708f91b455645c4d62e1f30955a3c1562e10e7ec2556a32122a3190f98cc5c8cc76d64364679a5888865be4df1730c9f86f8b8a1d45f29aa22870d2968759da8c919514192368a22ab05862f517c9e67abb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_346 : CheckedBlock 0x200000004000400203000000000000000000000 0x2000000000000000000802aabfff004000000000000000000000000 :=
  ⟨chk 8 9 13 0x13d444446b26d15b22f112c63651c8c45e624f622a514643632105112467a22f4305f42522a3adbe486a22297512bcda05f689ac4f442662b1bfa0e462a24c67a837ca3c27b2b889113683f22e35a3cb2a62889b447868cf6a64b43cce6ce5f9192b4f54a20c95a8c245475b28688b0c45a2e2768a4244264651469234f55996cc5f2951534d5a2286c7262adcac4ac1be373dadd4e221224f44aea335a690988d7c4f539a893d88d4df217c346729504467b7fa9a0c2ee4e6ced1518df5b9186314631d9cada625b49ed6e232b11127a533787147c5cb62b24d522f9123565f3312b22b72398b442336dac8adc5d512b68d9ec467644488d7437a2c4692398c252689 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_347 : CheckedBlock 0x200000004000400201000000000000000000000 0x2000000000000000000802aabfff004002000000000000000000000 :=
  ⟨chk 9 9 13 0x2327c8e2a5119ac95b9ec448c91929e2f633597c93d2a33f17b5d27a8b88a4c304929833f8c856a1c44af4225833d8889ea55f2c321a222bd7c86591e6f12a9927e47cec585f22c61355498a316d519ad872321232e7a30439d2ed64dc65d84c313db08cb256a2f952961426460f943875a8808b89a2a257b3d88c5c8c8c17c89893d4a1133d29e9f93d4894f1b0a7acc66220fecb0c15890e8f2964c42fc663a9949888c6c8891165acc46e6ab10f9608614467a44460a6460857659852a4c484b2d6293918a51318dc342cd8e6f1195288988a1c8c88ccd451a950f4b0de2375b919a221d23182a1a95f21f34510ebd88cf62e0bd60d4cf90f24487936c444d63646ea621e2295060c5c7ca2e61a1d2c4444450e3f5b62e12b310a9c8d32d128b118dcf5868309fa9e329e84454f197c93d04aa3c96cc4c2f94993f224a514b3d61896be45e9e421251be6625b4a309fd14c33d88a4c6893f88b0e464d491b4491cc4545f24266a91a8c2476124648cd6123e6334b2362a3311432fe91a88659234d989bd237c8ada24308890898db471250c2bebea8ac2617cd1446c59e26b6fd88cf62e8d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_348 : CheckedBlock 0x200000004000400001000000000000000000000 0x2000000000000000000802aabfff004200000000000000000000000 :=
  ⟨chk 9 9 14 0x41af44258e426622628368c6c2375b958f94c48b91b1aeaac1919314ec66a5ec14ad264ac95b3424cf266a849192597a5648cf2d155acc978994c5562a33f1662f52f2324645e62ab84b2c0498aebd2d8671bc379393497d16a127e26a46c899f96d7a83438378a36924696db428a569701f96cea46cdea14a89529443a84accc421d4212e62d1135a5c642ae7b1708321d561ae6ef9125848a5156bd8ccbd8e45cd117a872729890927a544662e46421ea71d608ab68db484a62cb7eb0c096c16486b63884b050e08788a8c56cc912aadc4498c24c63044c61296c5c8b91766d4c4f66b3b43c6c4ed46426362972f4991b12e27b0d8d9ac8d860c251b29b34df235995f2ceb30af668e76b088af4b31f28d66c8c1ae125e9111f26725e7627f117e818e754b83aa5e7f1111197c259a936582561a8b89310a5f9d96c20cb609b3d12c37a5c4386f5996d2b1b25e672562065e27ea59d5420ec2dcfc43cac8b9fd92a306f8d83ac6c4462f2b519172a24467660cbc8b88d64a8cd6c7068cc52a4c465cfd4610f3f27b3b8889facc848ce43546c18b85667f191558c93968c365efd61a9c538a720d0e27b1129c13463a0daf4ac44992a73185293c3254f1712b8bd4c07f648ed4f3b43c6c4988dcb4de28c37c6d9b2359857a0c23cbe3315e528cd88dac107174d6132302bc257a27f2f0bd3cc46762cc598bd63a0d9a9365897196262835ec8c435064b80af112fb446f4484ea0c24e1220c49af4de89658952224ed2e651178484f0ca9337b2c8bcad66c7047c462e4b85788f8bc44868bda9a2f099181e64a970f29359b3556b1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_349 : CheckedBlock 0x4000000004000400203000000000000000000000 0x2000000000000000200802aabfff000000000000000000000000000 :=
  ⟨chk 7 10 12 0xd61e64a8ec8c2368607e2fa0e462871708995c8eb73104aab62544aab7438d917479342369568a3a5f91848c5c195068ec8d4b2107934441c5e3645c4492646d172b5295d0834752b432bcae8a1ab7458bc6e6257d174e406f8bdb68b1b2431d91c44444a1cc52a4c490a23179188922252a9a91a0c9587951935a191143a5586f9 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_350 : CheckedBlock 0x4000000004000400201000000000000000000000 0x2000000000000000200802aabfff000002000000000000000000000 :=
  ⟨chk 9 9 15 0x1a3112231b1963e532930c19085b6a69fc76224ac96a56957cb0c599437c8951966528650d2165be54a3e495d7c44826d0d1ebd88c5c92823cde996889ca1a957c91717c8b986950bda784d2f62ecb9088916d4862e24ebe4d2431d88c8c2c4aa9f22949893642638b88bb0460c4455e42ae88894412a2dcab04fea509a96911528872ae8884ac449b7d60adc1fac198d3490896be5320a5a8d0c98a42b78bb2e76484909219db0c6080c629a7b050ab712118353048a24a2df6a7555b844a1c21eaa224bd3c98d871116ea18b72b78315132d0efa2866f15b53adda21bc10eb2df4de54c11d4e5edf56ec12865f662a590850e6229d66113811465edf45e9e5838988c5e3650d69262f90619e68a436372115322f3bc495b2d245f1321496be45c4b66214f96a6642c5131a5cd61a0df1b32d3a0cb3526ab1126619e57a3313f92851265a24e5f257c5bd6c4b4378a5337d2d30d0ea5665a4d54ed125a9cbe66222e60d5430d26794e62234450ef22fa645ea4c5794a14f1b4c8a18d77d37c5c29e36c39093486a725542beaf27f1baaa8779189b4d3e431d91a0c4186f29e36236a7598a1853e26b71b16712ba1936fb2d0b72888d9bd33399193f2560a2b462f1b41d6c61a2e12afd30a4aa50226a2778bacc5e83cb444482a8a36d6895e344f3898b8acd0e7e2f673238885bcad2311191d3c10e4da195f16130c8e229689dd0c4454650ca19bd672ba8c5df28d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_351 : CheckedBlock 0x4000000004000400001000000000000000000000 0x2000000000000000200802aabfff000200000000000000000000000 :=
  ⟨chk 9 11 16 0x27641c4458d6e102b79ab0444a3ac709aa8d0e0a8d35f35f5b8b70af50c444998e16ed12a2326bb3531e637b28a434cdaabe65e4bc57aa31110af98b824cb66705b3797b95cbc12b312d87f20cd6b7044904695ba8c8b8aed54469aebe2769311a234d6b74186f4bd5ecd9187eae73b48c5b9945b891c847622e91cc6b641123378469056ed10c99782d906c12e60cd41cee43355bdec28d6e63868d6553090d6ee2a9c5cb6c8cdf2d8dacc2de42518b7324d620c9726a6312ab323a64831a1d071721a2de6a649ae7625e9725a3261aa395841864def065b0852ccde4b845c56b33fa544e9354b54202b599fc854a84187a48ecea125e424f0b69aa8e364bc3aa8c608c66b22e57e5f2b2229a8854a8890ea9751c6d8e1a33f1828688d4c90d8dcc48d89db04af117eb0c48ec24b48887f0b7af9841bebe7598b35f21124d2cc66a4619c5f9da4cc34b859c4592cb0871569559849acd4e11232517adaac53844a9c41aae36b36882cceaa76689925e20d6e16e838ba9c1931b21a4b47b232474f5392b02da9d071b8bacd820a7da6771b26a2635ba18b30a759865cd58e832ae371704d53845eb69909a0691ede6c2a75988b96153cb465a2e196c36966c8e420caa71179588bcec53c6d064963ab31261071714eb31a2ab8d9254ecab28a4c6ab1765b1c45d02be8c4c8d173c893236910a7599d592cd88ac41e911222a74bc52a23174385288343c5c8880aaa32fa24445128368aac9d92d29444c4451a86f98bb2d8e4e51726295844cad961a2ab1868730210aa11173ad171229592a38dc45fac5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_352 : CheckedBlock 0x4000400001000000000000000000000 0x2000000000000004200802aabfff000000000000000000000000000 :=
  ⟨chk 9 11 13 0xf911a3e446cc54a242835b8909e45eac4df1726228d311f244546c78c829d6e3c93168c747c88328d4a107175bc66962c2a18889feae952ac5394f8894fa1850df2470be5b98453e3b11aba0e42090a0d2ab729c41a8647441ac7064856f1765cec529350b18ca96ce16e2de9b19a58892b62b6ab0da8cb0cf227f1946d6452c862214aa5c5c51888a24da2952ac314e424a7a7f595b8a1a954b8ba34848a314753ad886ad651c2450d1731135294bec34aaadf32b07904fd4f6b5b95961cc5062ac790b79d8a316796a5557316893f43486896a0e9f3b26229f57b494ec39093508d9aa54c1ac486983a593559c24598cb529532cc618c1c1cd456ef29895323a5edf582b725a9297d98a950629557218b8bd14a474475876916d36a35122d72b8cd643c91d52c86231b06b9784344ec84e2794b855e1a9758911098caca7c1bf448e42509923247ec450f17272484d1426c6294445faa3131b2d0e2e9192124709264919111fa5f448a548d06d135aae3634468aac28e2e4251b156a391d2c49a2253c88c5e3646ca313217a993190928d26790ca1e49a4e84c9e50a424a349aae47215d83b92da1c24264a74464297cec14f31c84f2242bb24251a4e132314584852a2e4228d924242957635c84b1419231628337c5c909467e93227457a1451a24969fa9312e48c998d9ae12ab6589aa9c5098e13550a9ea72f11620d2b222a7438b1106ada1d8f1712e444adc244494ad163aac28e2e28c345475b558830294c72141c5c90a2245d4aab8daec0f2bd0f343848a79d8f90bd15b95dac7c9e58f2f558af24264ae6a32620dec7ad8a5121529e577438bb2c438a53c91b28c8e9f279a58ab0a521c3fab911296368390b0ea2c5 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_353 : CheckedBlock 0x14000240001000000000000000000000 0x2000000000000000000002aabfff400000000000000000000000000 :=
  ⟨chk 8 8 13 0x97cce329b0add4d3643c8c60932047d4c774d8308ab0d65cccde84a4c9192360860a132b11f3b183235382f5829b25e479bd090479ad82a749b24123498935188f126cb2232b9ec249082692398a04a207749cc4f21e48f0a20a3313cb2e7a9962a022463ec04358bec0502c50a991e23c9f1162a64165499c4406467d4bc21d37b2c458aa30913786f2bcea139918ee6f4987d139445023b9bc222712787d3ba6448cde3ba4c3786f3ca1a1c49c9a47a8f62b2e66ab272b090d65888abf09958919ac53c6f91a9e2a2c26b29e02b7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_354 : CheckedBlock 0x14000040001000000000000000000000 0x2000000000000000000002aabfff600000000000000000000000000 :=
  ⟨chk 9 10 15 0x5f1261e6b73d1233304c6aac584898b149aa5b3318b0997a8c4ad324c53a45e2a45e02b704cd3e629e94547c9ec044cac4ce0de930586b73d1d562993c81c5627d126b707158a655e27365262b12fa9cb16131111153933126a760840a4cad849cbe1ac111514f338ba8d9229c538255830d64d7d6e27556065889116498c86ab4868a74b83e99c97ccc86c250625f0d64b048b9564ac102609fd926b11735aaebe58486a9c84d2c49aad06b791acc889159e8c70de8d538a34c80c3333c8d44ce128397859d144c8994cd064c42ce67619ec3451886a9e764353293918c71234d93c48c9b279bc3994d131a682ad3666c71aa4c598e6445260cf230f2931aa362e4649926631f06a71333c88acdc9ec352e2223c8619fccc99c258f2f1329f93127ac186c8c4cd620af3363ada31c63c451a07399884ccd4e1cd6d499e4df175e90121293126584b0c35633190959c8c91888d162e48c67538b148ca7223178a91748e028d5b9110d49195c15caf88c5c2567988c2449893a19555192357a6423451c44fa4ad3227a45e8b1122217b5fa2cc4234fa4ad33633c8a6cae5a4444ccad5e4c495a644b62f4d29a4c42b3179ee44f31184ccc8892d8b86b25a24ce220d433eccc24c50e6f891ace31758c549192335897865a6cb4af0d69688f4555e7d99899c44a1cc499abe2f01025e227d9992b13348d064f4c8ce09398cac8b89922e93b5ccd230919f6664ac98cbc9ea62974cd8cf22568bc8c222539586f08337a6e2b33579230f2992425f662263438ba469312f49897a4d1195cf491888ce4ca44488c5e573384b1556cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_355 : CheckedBlock 0x14000201001000000000000000000000 0x2000000000000000000002aabfff440000000000000000000000000 :=
  ⟨chk 9 9 15 0x4eaec46623331762aaf42054ec90a9a1e7a23d321e41051e4da64aa31c23c86a2c28d96c799886c5431d0f43a7cf44e69f21b9902931021ad1e3161229c52961a9a6c314c714a9d9e8c92ce1b5b1195298a2054f3b99831efe4644389b63d546593a2c33f8689d1bd8e3fb995956c65e0c4ea64d73304da1e66bd0879e93d478a694d25cce2ac949cbc2767227a99a784a9766399843aec38838a6d0e935e847902a711e8488f53a4d93231218089523a555d90129e9ea9c438aa10aa753cd6bb9192f21b4d4249084be1b5f53c541b49d3584a90a8712b099e84a94f4ed4e42bb95adc2768621cafcad015188e8ea951434a9760873ea8d4f33053ccc53ced8e12b30a8426d43432c21843aa8686954ec56b24ac2dd2b4314650c3ea8e72276c788c5421d232557663c0642028a169b0d0839db1c48c4a875b6d0e2a9d2a69d8bd639234ec04af87d2751191886d7c91adc276bf579586708186a8d110de2dd5e76a716eab88716e3aa568629ab786aee7ac3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_356 : CheckedBlock 0x14000021001000000000000000000000 0x2000000000000000000002aabfff640000000000000000000000000 :=
  ⟨chk 9 10 14 0x27a1e57a991922c4ae31c63d8cdea723a27e8fa28792f4214bd378799eac58e107612725181e43cdeed755586ff4b2c33d86ccc808c912e458c951dac4b915b5cad4e192326573d848368f28f12a5e87717a6f3c899325464d5094bc343c90a1e4379d54a106795eb1e672f0d60c67d5883acf42cd067d14e58af68a1069927ac5065456c2b125ebd868a71931d09a1e46d0e2bd47d14a28a7266c30d49c8c639516289b18e931f886a6d024344093c4789b279bc4346a935892304547a4d7a11d27b7b90b1423c47c8cb6b1162bb12a5e83393622a672bcccbb589bc2670d5d8a51362a23cc718e86a8ab15ea4d06102a71361459ec8cae26c9553ac42cd6210333539bc4092a45562454814588112a8f51a4d931725629c589f67a45d2b2328bccc8ba562f41fe7f4d29b6b45e66b115129a419e8a5163113ec541e67622ea3999172c33d58a066e1327f22ea31519592bbca722544ab26c33d0649fd4609549d349dd467b151333e91d1159ec8c0cb171c919a2a2b334183262b3da6ac61ac3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_357 : CheckedBlock 0x14000003001000000000000000000000 0x2000000000000000000002aabfff660000000000000000000000000 :=
  ⟨chk 9 9 15 0x12d2b3151715a63a106a596cf40fac78e9214540be835d9219ea76ae47c476a25650680ac463a8b3da188cd35011434e91d63cf48cd14ac88c985631518d942949ea43974e8438ce9d23ec7a18c72025b2ec1273741a962224224351b088710e67a1a74a1b1c3618f1552c276ae2ed0f3d14e29d92233150cec741ac4634f23e16990c048ec5490d0c484a71f4e9212434328629d471f63ce42c6a211564d2d4626b519e8192a3b5c7e730d04da4d8e4fc9b10d41aec974a88fc245366f115887d18e7921a88ac454e6e8709d2c4a7a790d4467b3b169137539b81066b63c56734b18e2bf154384ea02879d815e7b1127442a6a546233b588bdc543cce6977f22a425636b338c70813e995152a3651624d8ad64c3454e6a18ea723337b2c4429c9a9b58e4dc508614a8c91425f36a9e3a8ace5461f51518317717a2a74c715f9a88763c04498a32f94b1376737826d62508475735ee965f23d962f37a1ccc56851b25455393310e29ccf6f10e1c45d9d52aa14e840cf44f6d2c9095102a75194d095a6c559339869572af6321aa321a0d75720ac49cc548894d3393953488a1b1746547339bcac9ea3e23ea327b2b5385854f3da28672869b2aebb10e25576a104ad0c5ea862a2d24b6e2831769ca867b452669e92116da1cf49ea4251b48752c42c6873d3294323ea50878f91fa1840a6c773f4b8bb1368716b1fa5543614ea1b23 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_358 : CheckedBlock 0x14000001001000000000000000000000 0x2000000000000000000002aabfff662000000000000000000000000 :=
  ⟨chk 8 9 12 0x15a29e323cb241928ca9cfb452749987d8c884cbd2e5b91508725d4e7d07f1bcca9564c348e8a3146a73e95a1063254e7da2899df53a4d5150a5d7cc99994584cbe1b2304d3788b9bd0624c35c8d2a20c3cc8c2229195506870aa369230de553ca4c20e464e44f507231239edb4ab455e895029e7b4545c8b8a72b8bd29f3d80d4d07235b8871622c52656c5c24d6f2b17e20eae20c438872aaf51e5bc8d3a2945cd1e2c41f91f7341a4c9e96210638af527172d624e2f2b0a5c7ed253c8e1abb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_359 : CheckedBlock 0x14000010001000000000000000000000 0x2000000000000000000002aabfff441000000000000000000000000 :=
  ⟨chk 8 8 11 0x12f03ec44e229d672326691895aac4bd5723628444fa86c8d62cb0858896228d4e29cad12e4389b2c50b1199b1c43996576222dd7908f436bf09958874445b840b2ef211f11aed864610e8d10f2f2462468d47c4449b2e6618e4bcdf1117a8b12a4e450c467ac308225f3b638a14aa9e2a48ccb2860b0ccd573b48d964ec2f4a7186abaec8e233d8089fcdc53853cccd68f0939193122b3b09cccec3233cb2c425562ad1e14e8f0ab4ad1f094382ae22930a749c8c5585762a71a885f6133d989e5972f10a055d8667391e8ab10e26f5d558f65e14e93088b2e7a21d86ab0ab4464629cab65a3cda4e48482d99cbc6183ccbd164bc97c24e33186a8d8ad3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_360 : CheckedBlock 0x14000004001000000000000000000000 0x2000000000000000000002aabfff451000000000000000000000000 :=
  ⟨chk 9 10 14 0x2f48690d91858cac99c8d56cb03cd343caf6662a2c4cbc88cf42f4f2a79d85454351a94479bc9e97a52c36a8e762f484a636b99a4c1bc33ccd1e49838962935ea0e2e0a35283c9bd2717117aac2406f49d0e2f3b0af52911424af57e5e0a8c665e17b319e92fb5c5cf21066f5884f101529f486c25473355b1c619310f2a5868a1087619e4da0a623e4679247210873c83cd0e4286b0d5a132511515597a1459fc8eaa83212a10afa787115684c8eaa17b0928d432110955afe2209ec8ec245cca7901c6ba938bb1c9189c98f3118f2113286c8c9886f126c7a1c5cf2bd65aec99832a048c8879b936ba56d7e26e90a6d7a1c52104d27a67adcc556186a1049986ab508f430d265747952c34638c7ae98620217cd723021cf35d38a95567d11622eb631e66264714995b212a1212272939984ca4eba712764c93d436133155cbd461159eccc9e88748e121c45110943cdc3286528d1532bd07d51847cdc4f6b72f12f2663a2329ad94faa399890af423e5e2db2b4be6f3d84aac4cc1cca2a743828a1d2109b1ad02bf4c8999f44493b8e95c918879993d0e222e6f1d2baad46c38893106f5ec844ca8c27b11999325ecbc4f4c69f89fd861a127214357b2304e6ce819189d89ccce47313c9232649190988cf5460fa56d3b2c249c8e9e9912b8885ed1647099093d10d4085f519110dec757ccc48d33329230bd98df4f30997aad96d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_361 : CheckedBlock 0x14000000001000000000000000000000 0x2000000000000000000002aabfff455000000000000000000000000 :=
  ⟨chk 9 9 13 0x58c444d8849393cccc19cde444f21e54f3b1628484452225e6f49ac666ab01c4aa223519eac5261064d95c1c51d1228358a4e861cc9314e4188d084cc62283558351432bc441e6233d07988c2526b199c5d96c7061a1d8e1e48724d239c90909355846a6484ce646875b87108b55adc26889228731c4134de2248a7918a3c508ab45932106b70f28f2125ba250f3d2124250e2b4456468f3cc841c4f22a8389e6ba84845424553783c87938a3d32b1889231178487707749c5c1de2f3f46ac437898963338698e21237a4d0d91838c8c479114488fa19cc478da4c8909858e28b3126215c7741cce9a154730ae1133da1844cf666c788a4e2e7965aec1133308baeadc978ab24e222235d24e42cb8a855c8c91adc15b24e72aba992365c845bafe021c484adc20d1e23c1bd1f236584251a8f11248d0946add0f3d1328488086faed4e72133236588f1573b264c32864aca1d4e7b0988c8576d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_362 : CheckedBlock 0x10004000210001000000000000000000000 0x2000000000000000000002abbfff400000000000000000000000000 :=
  ⟨chk 9 10 13 0x12b25687202a6c6c6294d918b5a9aac438439b58a2368723602c30d617d4248c91c951d0c742942c38a88d92399a345b836c6e46570da2f4c343861a3546931868d91b05fadd4d15919ae022dc489d41862960a6426586791232b91e8711f918c759a2a2370932cb0c8cda8d0515b839adc586368f43ad54e47447d4c11ed1475572305f42b0c145862f8a54c853c8c1f4c31d47a1c30d0a528d14242d5092bd4c43b0cdaa362cf436837acc4c88f439b4fa15bb0c8e4a099b39831b84865a47611864ec59a450f1b1660ea6b9fb1e6649492a8b3f15192838b1eba02acd75f9ec9436d74cb2b18ea78a8425268f15a919d44794a9924623a8f2793d95aac1b4e61346d558a51cd320da6b14a9b0a64f656ab47a1c0871519f9c44b6b8e87556843c754a1267521c95c2449ab4daa362cbc9f9235586f0df258a88dc8cb52365a86b2671b918b55bcfc4989b608a324a932de7e28c998879f9ad6753808b508f5ad4c526362931b4acae4fc8f4688f2931ba988f49c8c4ac8d9a6462cd1a16b1b1498dc042373f14893b0cf6a6b712b84843c6c9592327e27f61b895e366d2ceba0b30b69143c6e668acbd4ecd (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_363 : CheckedBlock 0x10004000030001000000000000000000000 0x2000000000000000000002abbfff600000000000000000000000000 :=
  ⟨chk 8 9 12 0x11d14b042362f1504c916c561862b0c80a362e12717202c360880a5646c5c5588bcce02c37ea8c52a1242495c8e9a45ca54688db0d358e8a542480d34a6a3446d831db3ac4588ad629152dc23546b122e5ec0437a3ac55a8bd1518bcdc58a031b60cbc5889716317628ab2f491839a9cda46c58d847361cfc4798a16f5b22a30ee7499b8c514e546132f8dcac468a5328de5448f1bc8d96f2f5388b28d8a1f439a44a2a928d0329f53623d46a558c5d6a2f430ef6a4cdc3a81bd869536901bdc6d82049a2d1a2ad8626e57c5e2b3326a29453ace2f1b02ce2f6153847c5c167618bb0e0279023e2f1b80816717b0a9c234adcee2e2c3339ac04ca2ef2b11bb09871762a8dfb3d (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_364 : CheckedBlock 0x10004000010001000000000000000000000 0x2000000000000000000002abbfff620000000000000000000000000 :=
  ⟨chk 9 10 16 0xc527a4f562672ba09a8f589e42666ba989b45c994983ca3c7d58b344cea65b58a335630911a6089186b56cda8d9e82d69afd29a0be6d9ed4d8a4f468994ad89ee26475323602122428a546cf460b356247c3881d8fd5447361569b43ab045a871306662941c54ab54d826ad4c153ac42967a53853ac45214a9b29a7e823669c6c30129a2763b9f8714b93d0423892cda25ea725c8b86147a95fac54393f06b469232de2dadcf43699ac15b85767a3f41fb3d3c9954b532a222f3d7ecbc4f523a98d109ebf54a653487328b3148e5e750795186b91818d6a8f4bac4ad97a2c51d0fa344bf3d5a8a4cbc43acaa57eb15571b25e58855a5e6085f51ac49995e2552f60a4d8e16e4dd6c2129366aae46234a99bc978a339a1c9dc7c48e3a0d29522e7e8fd5bd6c5ba2ec223423546872929a93b7eadd233d0b7bda8a31ea28e84893437a54538a71650ea30de29d0ec199ac45b96225efd6889d956fd999232d4b727ad105769323ad9ceae25436a1c6096e8b53c0636b304acdcca051cf5360a8a95373d3fc5e021f426e373f0fa2573f35cdc5588726c8b35cbc2b6364b887534da4765e0da9fcde7aa362846d0aa30e29703fa6e36a55882f7179ea6c9e8a78bcec454fe1627fbdcac255459e83190e21d46575392310a214a29f4af3d262526a31d58c6d8225c978ce4390912e2fa2d8aab17e4fc4da5733a492f10ec50a6a1caf3d538bb8b35f86529aa79eccc53cbe031b7e851a54438954282158315958792f74f4be769313d0adb0d452a46d1aa71823044a95da4acd0a28c35a543286097b9fa36872ad2a858e89ed24a346ac58ec3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_365 : CheckedBlock 0x10004000102001000000000000000000000 0x2000000000000000000002abbfff410000000000000000000000000 :=
  ⟨chk 8 9 14 0x133115287179993d45e461f58abb045afc0a58eb1516a3698c547c8acac34e7a45d12147339889fc5e2abb39cdc5285f589174bc262997eafcb162945574fd8f8a2a551d08929d461f4b141826506c55fd5448d761fa852723e85f42aed32589e43ea8414f710835db1f234c827f61c7aee2e739e8aeccd2f2bb3912a3e8fd228b346d14529399189939cf6031b0794a8bda551b91846a24454f221d8a46cfa5f518c501243d35a94874488b0a54599c8762a8da62351522abb1064f62a107314cb15faab1fa1e67a22e895881e4daa314280a2afd2c52a156895285388dacd628513f225765393727e9e912bb29e661128ee3c878fa8d1ac7 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_366 : CheckedBlock 0x10004000006001000000000000000000000 0x2000000000000000000002abbfff510000000000000000000000000 :=
  ⟨chk 8 9 12 0x815f8518ca89589f428546215020d22043f98d973f0aa22d0234d34fb3d1339b844ac5398d91b60cc1d952313b9bc56431d1219588da1c43a64e6242671ac229128b40ab40a2b54382896a874c83e9321b4999bad44c4beab51852a7f4324709132918ab52c6e42bb099cbe7e17ebd099cfe5e81a2822f438a94a4ba2c95c25562924cd95310b5ccd342cb4999a632f27a284da06538a5d321493ec654aa31552d6854c823e19506519fa652e29b1952afe36fd17e454288db3d09a2bafc4be3a28a6d4fe7b314086b2fc9ea1ca54c822d7a35c8425f3340afd5a2676b13222677350a59ecac224ce0da9b43c6c21cda4c88b1166752aad46d3 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_367 : CheckedBlock 0x10004000002001000000000000000000000 0x2000000000000000000002abbfff514000000000000000000000000 :=
  ⟨chk 9 10 15 0x29220e6629e5e5fc545fc04809c44b91b8f85db4c40c867a46e0216b3b16a4050229041a1d2e29e5e14e2c56b3d404531bca8b4a36b1032a0e365dcf40a58d9fd7f01bda641768744890a263e126d310ec78a87954463c54918c78a8a72a2252117e24d022858f15bdab455a02031c6cae15cfe9b589facb14f9d8795889b0f2b1998c8cf43cc863e22ea312f8aa2c3c8bd58b2c9e96653487699972327a5259622f3d22ea4d551944cee8a4f4a7d4c28d6228d4f171365ae7e29acb8bccc2a33358cac90912485538f88b117aaa262a0ad3cc565622c9592b3fa8c58b2e66819b89512a610fe419b44c9f4112a2cf45467b33588b1528b14c994808fd10653a548faf41e576a59e8999087d07d4d68a835895c4f4a327a5195d4e2f45ed148558a06362044bd7a8917aa78a4a05122f5632b1021e41469b2ba054e17a8105f44a0d631b6387f2ec8aa2c8ab2c162cb8bccc3c88153828d634f9db1c1e6921e519a88429e432cc67a11929f21a883ca0d3b0fa48d074f9e95d760f2fd80852a15631b0fe0fecb5ac2c597179989e8a765c5e76484a8b2c45e77152d632ca4dae7e32e2f33409495452f10a2469b1e48bbf4af3d0ca1fd0a2d33f99ac4a89211653c86d17a7daacf4aebb07d8bc0636169a48b5d2673332a2194a58a8a535890c56733b04f5024a95d4f1b638a72a26c09b3ea967a26c0fc999ea546b8087f22e1fd36830835ea5d62525214ac8ca13330fa1fcca2883e92b90d550e0ad4d9fcf22f44ccb67d58c55033706521506194fe25c438fe85998529fc52a5425d7ab180c6c1ad022945ea1c954981e526854242550e20ca5256771d12622a5b44af5621e48bd0c5ecbc2f5131b80b1ef6c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_368 : CheckedBlock 0x10004000200401000000000000000000000 0x2000000000000000000002abbfff412000000000000000000000000 :=
  ⟨chk 8 9 13 0x9ea6e373306f20d1ebb11e23e66931011261bd8b3327a27a4ddfd0ebb4789b13d0b59ed0d0ebb8dc8c44849b363e06d10684a256b3d11e2ba890533d43c8576b717623d01ae91b236bb9988923c47ccd2623666d3556334478479f67abb19b015b95c55a660614256e895d8ab11e9315647a2455a662d4b78084256e895da1e7a5f81be0250a4d9a8d12399a42247334388f14b514548d9567d08f919562d53143cf48ac857615348d7f3362c745589b4385fd595a95eba189aecf6664e4559168706f92b35262464e465cf6b7091518c8a55fccd8b2f (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_369 : CheckedBlock 0x10004000000401000000000000000000000 0x2000000000000000000002abbfff612000000000000000000000000 :=
  ⟨chk 9 10 14 0x16b97ac42c55f5318a162af4186c84909589092026d3383c94d5e93089a9884b3526b70e62b72f628c50a4d6e5e89388b52876f0af0de975886d3f58b3347844c056f1b151106c7bd88f14a08f2c9e583512b891818e76ad999061ccc28946846ea6712dc8ac8e3a24c12b99d7e2aab06f55a2c478fa991172bb0423cf22dc8f0614256e895a820d4b1b23c164f2c12b88a9e42dd12b58e88f0e616a2aea35b4256e8946a1e7a0735aa1c23e7b2311e2dc9ec8d423c91706344ad4c543c6c5b89fad4529179fcf4624ae9c54a45d3960d6e365713ba88a19779eaa64f6471ba7c76422d44c50695aac379095a97b1bcf3230388718ba1ce64247949a240715aa3e46991061bc8909949a4b230fa8347b0562bb030507438b94e6282bb15a1cec9ec8e3a112c70515d9dcab2621492313f63a4e66156539bc49b062b2f3c82cc5429c91a5e37011268c9239e83c9c41e4e2a78a822f3d8dd6c46d4f4980cbd9a4cc13662730833c87919d6a2633384b34848479e5095a88b9e43cad62b6f1179e85599b179988d10649c5c8b87d5aaae2a24c24e2e8f126ab91d1406741cce6220c10998a0e66ab8bb1c1e58e538810635dc6e462135b46d33212c75584265ec7237230f28481e666c75aaae6211f0946c731768311b2b88493e6609141ccd8eab037a458e938ba2419d2618c9e1363bc5c3398e9341b0562cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_370 : CheckedBlock 0x10004000000001000000000000000000000 0x2000000000000000000002abbfff412400000000000000000000000 :=
  ⟨chk 9 10 14 0x12b2571f0fb45142bb101a98bb06b5d8bb9bded1e4ac2eea695cf612d312a47491cf41431db6a93214191f2473d2a6a4c841a4faa11fabf5192307d484cab113d5893d1fa45a9c7d6608332acc58966a71621f567011465886950aee2e0fa2908541ac434d392baec418a350c7e131b06526447a35a6194b511e8d658234d39f8d3609874fe46570b5ae8d311ab337d6e361260738dcfd1ab3588832761448156b4c599234caac4dda60d32cd099f8b337d4e36a7014f3f29f3b8da0d66b18f88345cd30cb928ab0ab918fd8dd262eb3808934ec9d88ba4d57230938b96334e7658446a2eab91b2c2c66f2b8ab34147372862133d46aa6ab5d846a7e27a8d3b8b14049f9064fc60a0caf3d47aec424af8f835cf4af8088ea55095daae4608d55a8c3e89ea8b5d97c5408d51a2c91a3e7695a9c183530c3d4c55d6d332311e2d63a2128928b2346a1e7a1b48a8ab359f642bb08d11a23557239e81ad568d11ec166c05a62d4991328d142284e6b3246584999f891d84266a673adb4c45c8ba256a59ac4a193b988c4c744795b55a342348bd6ceeb14494f30ed3153b68b6e1eb7172873f91853d542a6574cb4c34a8582bb2baa28bb132a34a94f1549fd854e2ac23512a3147370fe4fcb3b0a9e771f0b32165e334b6a36722c49789cb351ab30eac1a28aea723d117398559a745302fd4494a8d0b14694ab59ec0636d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_371 : CheckedBlock 0x80104000010001000000000000000000000 0x2000000000000000000012abbfff400000000000000000000000000 :=
  ⟨chk 9 10 15 0xa6c940f35392aac3349ea96a6468234af3d3f43f442d767aa4e549e9fb61b88c12642c6e69193d234da2c582a7a68b514ca127a6289b1367fb8857c193c608c17e8fd62a9d0e3356e0d72319a29b2f989b43f47e97da595e4a19c7e95c13ca311f9911e41329ae7aa55594d0c68d304bf973378c6fd0732667a25efdc5add671b166236628a845cbc92c8c294ff1bb8852c6d8e27659a9c4d879539f45389bb784ccfe9b1161b4ff1b3287d10f1b63cf5824bd152ac9e81fcc14ccf64b1b0c1a28ab9a88ad0c5b6a646c73b0cf69b337eb0c236b311b5991b48ee2b5468ab618b30c34684551b7d39ad65e1fa60d15270c324e87252862c28d236c19dcf41675b3e84ca2d1b2f0ab30e6692933055ccd266723426c8d8db0e7a2ac47b065f4d3c8586da53a3422d8623ca746dc447b044cd5614a8f3088dacd1a304ab29a92c6d86fd519352cca288d296361f442c6d824266b3d09b05398cfa8f60d3562cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_372 : CheckedBlock 0x80004000010001000000000000000000000 0x2000000000000000000012bbbfff400000000000000000000000000 :=
  ⟨chk 9 9 15 0x48c91b0c8d8a363acc43582020d85468f659511862bd232f95860d864608d6393514fc4b1cda2c38347582a30c122ee62de46264a8c74c6b312b53c18cf33b2dd82c38dcc451662609fa27f4d2bb2f27e632623045f97e0c51acc6092f29b5159d4c368439b61a10e6d0fe994ab0e37091964ec849ac5b04b84a1c8d9097eb0c30e1242662cb36897c2451a3acb12a10f1b08ea327a8dd4cfec36089dcbc264c622d0f1b0c34ab2c4f61a30dfa0c6fd0c384b06367f06b8d86749abc54e3611a810733c9a5966f59ccc11b25918a306b4692542acd8e1830d18259c6c1a2b3519825f16e1671b4291b032c34fec360a542d63623751a68750ea9560a9c96a3aa691b2550a1665b30c57caca760b2e622cc30cadd0e3659d3450ebe12b1b23646d960fa9520de6b20a366c6e9ac1848a69499a986021c3f4dd456aa35283f215671b0a352886d34b384b2c8d82565b1b25b959e8cb29e3a15b9ecac32e7a48e5a69a687f14e878c95f51432c65861dee37919ea5b593323342b7794dd4d4f4d84b0666b1096c6d468c822d96156cb08753c6d46058a8e371d0b15198687a8832d0a3d9e97c0a7438e2a3a69b66214b197e93515614f2f30d358d849cd4db312672384b146392b7ea3a18f5926f5121a1575151b2ca8afa31c86aa2c19e862a9ca8b2cb1dc68b2b4949e92612ac3638cb0cb49cbcc3a292f182cb9bd0e6315 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_373 : CheckedBlock 0x80004000002001000000000000000000000 0x2000000000000000000012abbfff410000000000000000000000000 :=
  ⟨chk 9 10 18 0x1972515a2b636bb0c756c542b415b519fcbcfd99c6406d98a667a3f42374d98a64204f250d76ad99c249797e48cfd0bf368bf5285fc6e477b4c8b165c0446d0e27b1d458475171b3fafa11b53546b19189a8a58082f513351654ca96431b5d91508cd3602a57eb144c446cd498a6aa78d8389cd25091a35460e73f3f93d23a4708d5a47eb141c6d6e294112b141cd411a899a8929ac44aad4aa363831d1a132bf29e6680cd5fad10951968b528879188b2ec11657239fc09b529fd7648d621faa580c6cca136a514e9589b162891fa4d8e48c51b2c8e8cb515219eac44ac8e48e43154090d243432424870660cc24b54a294c198c655bc6c486964bc4e92f5e96e7616c871fc2057a2053a4c93e3650c49b2c6592f2d92d868932873563cec6393b0b74f5392329452cfcbdd3c3cd0cff1b0898d9962757a18e246572dc6d4f2109a815ccb354ed563709589432dca1c8c1a6aa29ec214398dfe464b4969d4bd1519d9954a1624d5bc6d773d12621aa1ac45641e5272f98984a6aaa4b43cdbeb33d9d84f6c32191c54328539967a1969d9a88d9944ecd54a1331b18f352464d44ee5452875e94d48ca6c6c24d7a3516e5e93b532466388da9b69455453284866b554ecf5630117a2748daf45e81e9d53b3d2d93d10d8acec5890e26ab11262f50e9d97a6c0fa328529969ab19eb2cce10949ac427636c70394e9554089d598528ce4deca9d11997c344390197ced265b1024ea2cbe404529942949bd66362962a950ca14a4da76865542dc8ca58dac4ff3341849813d07354ce364cc53cd49996e8722a934e96c20d3abb11646cbb3a8c722c933c8999169d12f46d4e808e446cb72307533838a6d8e9343af542c1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_374 : CheckedBlock 0x80004000000001000000000000000000000 0x2000000000000000000012abbfff412000000000000000000000000 :=
  ⟨chk 9 10 13 0x10149462899bf6121faa516f5b2463f54a1633144d36031b0c1998992b61211e29cdec19e90928731022a4d1e1434ecc4a8a123cc6d06c109bd0d820c156d66a23061207efd18323060df6d31b80d2c49434adc84a660211b23d067960cf50e1011c4e68949499098a3d2628611e4ea4ed623e473109d3b8a29943b89d13a77aad24df1b41b056254c2de7e2b6c1182a52dd065fcbfcfc60860da66ab12a256f0260cacd6edb1da1858cd4145066295a60d96471b90aec4c9314693626c434b6a70794789b8daec2354e53918bb116336d733398c523abb04db04ce1829b2b827c8d0911b3291b30b0576b141881242890893795c1018da94ce1bce68348c98a0209e918d44259b01a69017eccd5648c16e46cd5b88f0aacc4c29d04ecc4c22751abb1433888486f48d35122246160b1c809232027ec2556cd06126498983255891522b4327e84cce5e0aab11771916309a68bb2633306d4c9fb0924b212327e8b111ebb31d06c1b29e526cb (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_375 : CheckedBlock 0x400004000010001000000000000000000000 0x2000000000000000000092abbfff400000000000000000000000000 :=
  ⟨chk 9 9 16 0x34c7ec5434d564b44bd463615d52cbd32455fac5052e1a2d69db058e96b0c48cc248e7ad329230d3b638a4b1ea315498598c1a493f6194d97c6cb39361829b8d85bad4132439f50216eb568d26c32327691c7c276c363c5486846d675309ed85820c6a7b5fadd85270d9789ac6c9ab4c34ea6939183cb0448ea73d0c18d8d30e2c14a951132d1278ff7b2a62b4c25995f52d3db4959346476161ccd4e13d69d841a6ab3f5a3152a2688cb7ea5c0fad1043c6c71a887104d93d327d68cbda6a562ce461838a8cb748d4e0c34eea31b24a49546d114d8dc35621971513ba88545471b619a248c30e37398697c51843a8c7a4350297628454c365cdc26a959e82550ac31873358c6c0618e4afce4da959e9630d6089c8a560c5410e9560ac451a5ec1a9c9d9156081ad2ac1588ad276a353ccc9e9339d85ad44558b361ccd631b63899cf49b84be76c363c548da2a4fe5e46c60cd44be730d9ea9c6591b9aa7e46c8b19632cbf3d0d19d893236879f8790878dcfd4aa397b15a731065a95a64e49f8b6cfe9f4b34e3e4352f26258aac3044350f3f3165ed325a6286293c53acc538c258b050e21c51a9cc550b0e6719 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_376 : CheckedBlock 0x400004000000001000000000000000000000 0x2000000000000000000092abbfff410000000000000000000000000 :=
  ⟨chk 9 10 16 0xa514e368a7bdc8d3109958b2c31e2aad15a32e7a32d3d98a2a22a7f918a309d56d0c5288502fd9e4652a667b1b5d8a507924d4aa31022062aad69b14ac8ad8f8a8c94568546d7252a32fbf9fb3f1fa3f50d46cc6662c48693140ab443502cb0bf9d93f27efda5c7c9c854443a2e9739988fd2a32f9fccd8b1913a5657a0a586a551f26686821e7f1b91cf4a22f49eaec8fb1cf24553d08da9d8e795082558e4ea965a079a5c542d733bda9653c8adee7653c358ea40a26fa4cc8ad0e6e5a4795653d159b5cce373f11bac8cb31d2327b1b5888dac52e47c20463da4db3d0b113a899e93b8f8f6aa29c29e7a4ed2a9d07a28d771b08d9d53abd50cd50d9894346c18b8dda6774f1962767655d532cea9c8e3646c8dd249d83a8f57b8d855d3a51a4a0d622a65b6471b0b8c6ea6236a116f699ddee9e1433b0f32327e46cf34914339053df636b12aa48cf21b61a46d5507528a853abbcacf44f67628457e46286773d4e8beced8f15908acd4cb11630d0b582d6619cc36c34b9dc7c1626f10669a1ea6272b4cd42f4ce5886b22c45a84d397d4d3a21c2f47e9b0a797ced8e13212f6b0ad40a8d0f391534ecbe1b338cb046091b9e93b4f62a4b48aa3ea5036adca58b75dcf51f9f851e3c5d93ad391a36720da9ca3469a940da758d86d468a569adc999332dcc20a3afccd1afd0a32f836a8cf25665a2343c86d468fe720c551d744ee731f4f5a6236afccdfa992a214f596384aa853a20caccb54a4f4794cb0662236c109551983310a5292bb0573c9353227612a578d9d44a93a2744d4caed833d14a5b923284a5276c760c5642d1 (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
private def l84_377 : CheckedBlock 0x4000000001000000000000000000000 0x2000000000000000000492abbfff400000000000000000000000000 :=
  ⟨chk 9 11 15 0x156b118b71454468ab58c941ad1e1322de4b3d8d92f62b4c0d1addc6368f897a7ad362859582a288768a6c5651a0fa870878db36cb612c2b6821d1ad1ac8b3c6cc5d4e6b331571f92848a34306976518612fb5b4ee230d8268cae2b390cbb392f25f2ba296530d4d099aecbe1a1325bb4c13687b394d1329bbdc34b4840a66bb358d91b2cb5d1658dd24149b3a6e365169b0d9990d0a586b0c8dabacd1565361a514436c32dafad48d843c6e9208753b048d8b5a2d361b335880a31b6f279163332674586d349e93968d948690d998659b41e546c39e94d21a95a4f5d28a2cb67aecf65ed362892cd455d4d1a63ca9e564d52b55d163f311621b4b79f8a70d6cd0cb46cf5a632c659e4d329b2d24a25f2d5ab4461a5b3555859c948f11e9b1a21872d9784c8d327ab759d7452cb64aaba9827f83aec94526d20ead11a6bdaecf43195629c42a861ae7ad368cb4ae89fd764a24b690ae3f89b6996992d767b6526296a7a5eca7cfc9fc952d608588ae166b7359f428cb35ba9d9b4d8dc049c9a24c4436632f14586a8c1634586b2eca17a19e7ecb12f69abc4d8fec31362cc86b4e3628c51ab4fe1675961ad347a1ca29358d854eb2cd929250cba7cd498865cc56b0da6ac49884fe5f611458dcc61a53e6ac59987914395cfc2b743ac859a6e4b530629b546125334c7535baac3069b0d8f93f25a4be7f2515634459a6c4c966ab928ab1a7799ad4c3442cd6f3f92c6e0309 (by decide +kernel)⟩

set_option maxHeartbeats 80000000 in
private theorem group84_0 : ClosedState 218 (0x2c000400001000000000000000000000, 0x2000000000000000000000003fff000000000000000000000000000) :=
  (br 104
    l84_0.valid
    (br 132
    (br 133
    l84_1.valid
    (br 136
    l84_2.valid
    l84_3.valid))
    (br 136
    (br 99
    l84_4.valid
    (br 134
    l84_5.valid
    l84_6.valid))
    l84_7.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_1 : ClosedState 218 (0xc000400001000000000000000000000, 0x2000000000000000000000023fff000000000000000000000000000) :=
  (br 100
    (br 104
    l84_8.valid
    (br 132
    l84_9.valid
    (br 136
    l84_10.valid
    (br 148
    l84_11.valid
    l84_12.valid))))
    (br 135
    (br 132
    l84_13.valid
    (br 136
    (br 156
    l84_14.valid
    l84_15.valid)
    l84_16.valid))
    (br 145
    l84_17.valid
    l84_18.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_2 : ClosedState 218 (0x8c000000001000000000000000000000, 0x2000000000000000000000003fff500000000000000000000000000) :=
  (br 102
    l84_20.valid
    (br 100
    (br 128
    l84_21.valid
    (br 136
    l84_22.valid
    (br 140
    l84_23.valid
    (br 148
    l84_24.valid
    (br 152
    l84_25.valid
    l84_26.valid)))))
    (br 98
    (br 128
    l84_27.valid
    (br 136
    l84_28.valid
    l84_29.valid))
    (br 96
    (br 97
    l84_30.valid
    (br 94
    l84_31.valid
    l84_32.valid))
    (br 128
    l84_33.valid
    (br 136
    l84_34.valid
    (br 140
    l84_35.valid
    l84_36.valid)))))))

set_option maxHeartbeats 80000000 in
private theorem group84_3 : ClosedState 218 (0x200c000010001000000000000000000000, 0x2000000000000000000000083fff400000000000000000000000000) :=
  (br 104
    l84_37.valid
    (br 132
    l84_38.valid
    (br 136
    (br 134
    l84_39.valid
    (br 154
    l84_40.valid
    l84_41.valid))
    (br 140
    l84_42.valid
    (br 148
    (br 126
    l84_43.valid
    l84_44.valid)
    (br 152
    (br 101
    l84_45.valid
    l84_46.valid)
    l84_47.valid))))))

set_option maxHeartbeats 80000000 in
private theorem group84_4 : ClosedState 218 (0xc000010001000000000000000000000, 0x2000000000000000000002083fff400000000000000000000000000) :=
  (br 136
    (br 105
    l84_48.valid
    (br 125
    (br 104
    l84_49.valid
    (br 99
    l84_50.valid
    (br 134
    l84_51.valid
    l84_52.valid)))
    (br 101
    l84_53.valid
    (br 97
    l84_54.valid
    l84_55.valid))))
    (br 142
    (br 128
    l84_56.valid
    (br 140
    l84_57.valid
    (br 148
    l84_58.valid
    (br 152
    (br 129
    l84_59.valid
    l84_60.valid)
    l84_61.valid))))
    (br 97
    l84_62.valid
    l84_63.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_5 : ClosedState 218 (0xc000002001000000000000000000000, 0x2000000000000000000000083fff410000000000000000000000000) :=
  (br 133
    (br 104
    l84_64.valid
    (br 98
    l84_65.valid
    (br 96
    l84_66.valid
    l84_67.valid)))
    (br 136
    (br 104
    l84_68.valid
    (br 98
    l84_69.valid
    (br 96
    l84_70.valid
    l84_71.valid)))
    (br 98
    l84_72.valid
    (br 96
    (br 128
    l84_73.valid
    (br 140
    l84_74.valid
    l84_75.valid))
    l84_76.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_6 : ClosedState 218 (0xc000000001000000000000000000000, 0x2000000000000000000000083fff412000000000000000000000000) :=
  (br 133
    (br 94
    (br 132
    l84_77.valid
    (br 136
    (br 134
    l84_78.valid
    (br 154
    l84_79.valid
    (br 164
    l84_80.valid
    l84_81.valid)))
    (br 140
    l84_82.valid
    l84_83.valid)))
    (br 104
    l84_84.valid
    l84_85.valid))
    (br 85
    l84_86.valid
    (br 79
    l84_87.valid
    (br 73
    l84_88.valid
    l84_89.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_7 : ClosedState 218 (0x24000400001000000000000000000000, 0x200000000000000000000000bfff000000000000000000000000000) :=
  (br 126
    (br 104
    l84_90.valid
    (br 100
    l84_91.valid
    (br 132
    l84_92.valid
    l84_93.valid)))
    (br 129
    (br 98
    l84_94.valid
    (br 93
    l84_95.valid
    l84_96.valid))
    (br 132
    (br 102
    l84_97.valid
    l84_98.valid)
    (br 102
    l84_99.valid
    (br 135
    (br 99
    l84_100.valid
    (br 96
    l84_101.valid
    l84_102.valid))
    l84_103.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_8 : ClosedState 218 (0x24000100001000000000000000000000, 0x200000000000000000000000bfff400000000000000000000000000) :=
  (br 127
    l84_104.valid
    (br 100
    l84_105.valid
    (br 97
    l84_106.valid
    l84_107.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_9 : ClosedState 218 (0x24000040001000000000000000000000, 0x200000000000000000000000bfff500000000000000000000000000) :=
  (br 100
    (br 133
    l84_108.valid
    (br 138
    l84_109.valid
    l84_110.valid))
    (br 94
    (br 133
    l84_111.valid
    (br 138
    l84_112.valid
    l84_113.valid))
    (br 91
    l84_114.valid
    (br 88
    (br 124
    l84_115.valid
    l84_116.valid)
    l84_117.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_10 : ClosedState 218 (0x24000010001000000000000000000000, 0x200000000000000000000000bfff540000000000000000000000000) :=
  (br 98
    (br 105
    l84_118.valid
    l84_119.valid)
    (br 88
    l84_120.valid
    (br 83
    (br 133
    l84_121.valid
    (br 138
    l84_122.valid
    l84_123.valid))
    (br 133
    l84_124.valid
    (br 138
    (br 73
    l84_125.valid
    l84_126.valid)
    l84_127.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_11 : ClosedState 218 (0x24000004001000000000000000000000, 0x200000000000000000000000bfff550000000000000000000000000) :=
  (br 124
    (br 105
    l84_128.valid
    (br 129
    l84_129.valid
    l84_130.valid))
    (br 127
    l84_131.valid
    (br 97
    l84_132.valid
    l84_133.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_12 : ClosedState 218 (0x24000001001000000000000000000000, 0x200000000000000000000000bfff554000000000000000000000000) :=
  (br 124
    (br 105
    l84_134.valid
    (br 129
    l84_135.valid
    (br 132
    l84_136.valid
    (br 135
    l84_137.valid
    (br 138
    (br 101
    l84_138.valid
    l84_139.valid)
    l84_140.valid)))))
    (br 94
    (br 88
    l84_141.valid
    (br 60
    l84_142.valid
    l84_143.valid))
    (br 136
    l84_144.valid
    l84_145.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_13 : ClosedState 218 (0x24000000001000000000000000000000, 0x200000000000000000000000bfff555000000000000000000000000) :=
  (br 124
    (br 105
    l84_146.valid
    (br 129
    l84_147.valid
    l84_148.valid))
    (br 136
    (br 105
    l84_149.valid
    (br 126
    l84_150.valid
    l84_151.valid))
    (br 132
    l84_152.valid
    (br 140
    l84_153.valid
    (br 144
    (br 127
    l84_154.valid
    l84_155.valid)
    l84_156.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_14 : ClosedState 218 (0x84000400001000000000000000000000, 0x200000000000000000000002bfff000000000000000000000000000) :=
  (br 126
    l84_157.valid
    (br 129
    (br 124
    l84_158.valid
    l84_159.valid)
    (br 135
    (br 93
    (br 70
    l84_160.valid
    l84_161.valid)
    l84_162.valid)
    l84_163.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_15 : ClosedState 218 (0x84000100001000000000000000000000, 0x200000000000000000000002bfff400000000000000000000000000) :=
  (br 105
    (br 129
    l84_164.valid
    (br 135
    l84_165.valid
    l84_166.valid))
    (br 135
    (br 126
    l84_167.valid
    l84_168.valid)
    l84_169.valid))

set_option maxHeartbeats 80000000 in
private theorem group84_16 : ClosedState 218 (0x84000040001000000000000000000000, 0x200000000000000000000002bfff500000000000000000000000000) :=
  (br 124
    l84_170.valid
    (br 100
    (br 128
    l84_171.valid
    l84_172.valid)
    (br 94
    (br 105
    l84_173.valid
    l84_174.valid)
    (br 91
    l84_175.valid
    (br 88
    l84_176.valid
    l84_177.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_17 : ClosedState 218 (0x84000010001000000000000000000000, 0x200000000000000000000002bfff540000000000000000000000000) :=
  (br 105
    l84_178.valid
    (br 126
    l84_179.valid
    (br 129
    (br 98
    l84_180.valid
    (br 88
    l84_181.valid
    l84_182.valid))
    (br 135
    (br 99
    l84_183.valid
    l84_184.valid)
    (br 99
    l84_185.valid
    l84_186.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_18 : ClosedState 218 (0x84000004001000000000000000000000, 0x200000000000000000000002bfff550000000000000000000000000) :=
  (br 124
    l84_187.valid
    (br 97
    l84_188.valid
    (br 94
    l84_189.valid
    (br 88
    l84_190.valid
    (br 85
    l84_191.valid
    l84_192.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_19 : ClosedState 218 (0x84000001001000000000000000000000, 0x200000000000000000000002bfff554000000000000000000000000) :=
  (br 105
    (br 97
    l84_193.valid
    (br 94
    l84_194.valid
    l84_195.valid))
    (br 95
    l84_196.valid
    (br 80
    l84_197.valid
    (br 75
    (br 135
    l84_198.valid
    l84_199.valid)
    l84_200.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_20 : ClosedState 218 (0x84000000001000000000000000000000, 0x200000000000000000000002bfff555000000000000000000000000) :=
  (br 124
    l84_201.valid
    (br 128
    l84_202.valid
    (br 136
    l84_203.valid
    (br 140
    (br 105
    l84_204.valid
    (br 126
    l84_205.valid
    l84_206.valid))
    (br 144
    (br 105
    l84_207.valid
    l84_208.valid)
    l84_209.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_21 : ClosedState 218 (0x204000400001000000000000000000000, 0x20000000000000000000000abfff000000000000000000000000000) :=
  (br 124
    (br 102
    l84_210.valid
    (br 81
    l84_211.valid
    (br 74
    l84_212.valid
    l84_213.valid)))
    (br 133
    (br 132
    l84_214.valid
    (br 140
    l84_215.valid
    l84_216.valid))
    (br 139
    l84_217.valid
    (br 142
    l84_218.valid
    (br 145
    (br 97
    l84_219.valid
    (br 91
    l84_220.valid
    (br 79
    l84_221.valid
    l84_222.valid)))
    l84_223.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_22 : ClosedState 218 (0x214000000001000000000000000000000, 0x20000000000000000000000abfff400000000000000000000000000) :=
  (br 102
    (br 131
    l84_224.valid
    l84_225.valid)
    (br 100
    l84_226.valid
    (br 98
    l84_227.valid
    (br 96
    (br 99
    l84_228.valid
    (br 155
    l84_229.valid
    (br 78
    l84_230.valid
    l84_231.valid)))
    l84_232.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_23 : ClosedState 218 (0x2204000000001000000000000000000000, 0x20000000000000000000000bbfff400000000000000000000000000) :=
  (br 100
    (br 102
    l84_233.valid
    (br 95
    l84_234.valid
    (br 88
    l84_235.valid
    l84_236.valid)))
    (br 94
    (br 128
    l84_237.valid
    (br 132
    l84_238.valid
    l84_239.valid))
    (br 97
    l84_240.valid
    (br 91
    l84_241.valid
    l84_242.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_24 : ClosedState 218 (0x204000000001000000000000000000000, 0x20000000000000000000020bbfff400000000000000000000000000) :=
  (br 139
    (br 100
    (br 104
    l84_243.valid
    (br 128
    (br 102
    l84_244.valid
    l84_245.valid)
    (br 132
    l84_246.valid
    (br 140
    l84_247.valid
    (br 148
    l84_248.valid
    l84_249.valid)))))
    (br 97
    l84_250.valid
    (br 73
    l84_251.valid
    l84_252.valid)))
    (br 142
    (br 100
    (br 99
    l84_253.valid
    (br 134
    l84_254.valid
    (br 141
    l84_255.valid
    l84_256.valid)))
    (br 104
    l84_257.valid
    (br 98
    l84_258.valid
    l84_259.valid)))
    (br 97
    l84_260.valid
    (br 91
    l84_261.valid
    l84_262.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_25 : ClosedState 218 (0x804000400001000000000000000000000, 0x20000000000000000000002abfff000000000000000000000000000) :=
  (br 100
    l84_263.valid
    (br 135
    l84_264.valid
    l84_265.valid))

set_option maxHeartbeats 80000000 in
private theorem group84_26 : ClosedState 218 (0x814000000001000000000000000000000, 0x20000000000000000000002abfff400000000000000000000000000) :=
  (br 102
    l84_266.valid
    (br 105
    (br 100
    l84_267.valid
    (br 98
    l84_268.valid
    l84_269.valid))
    l84_270.valid))

set_option maxHeartbeats 80000000 in
private theorem group84_27 : ClosedState 218 (0x804000000001000000000000000000000, 0x20000000000000000000002bbfff400000000000000000000000000) :=
  (br 100
    (br 133
    (br 126
    l84_271.valid
    (br 105
    l84_272.valid
    l84_273.valid))
    (br 136
    l84_274.valid
    (br 139
    l84_275.valid
    (br 142
    l84_276.valid
    l84_277.valid))))
    (br 97
    (br 104
    l84_278.valid
    l84_279.valid)
    (br 133
    l84_280.valid
    l84_281.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_28 : ClosedState 218 (0x2004000400001000000000000000000000, 0x2000000000000000000000aabfff000000000000000000000000000) :=
  (br 126
    (br 100
    l84_282.valid
    (br 135
    l84_283.valid
    l84_284.valid))
    (br 132
    (br 102
    (br 101
    l84_285.valid
    l84_286.valid)
    (br 99
    l84_287.valid
    l84_288.valid))
    (br 135
    (br 102
    l84_289.valid
    (br 99
    l84_290.valid
    (br 96
    l84_291.valid
    l84_292.valid)))
    (br 141
    l84_293.valid
    l84_294.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_29 : ClosedState 218 (0x2014000000001000000000000000000000, 0x2000000000000000000000aabfff400000000000000000000000000) :=
  (br 102
    (br 132
    l84_295.valid
    (br 135
    l84_296.valid
    l84_297.valid))
    (br 105
    (br 100
    l84_298.valid
    (br 98
    l84_299.valid
    (br 96
    l84_300.valid
    l84_301.valid)))
    (br 132
    l84_302.valid
    (br 135
    l84_303.valid
    l84_304.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_30 : ClosedState 218 (0x2004000010001000000000000000000000, 0x2000000000000000000000abbfff400000000000000000000000000) :=
  (br 102
    (br 105
    l84_305.valid
    (br 89
    l84_306.valid
    l84_307.valid))
    (br 95
    l84_308.valid
    (br 88
    l84_309.valid
    (br 74
    (br 105
    l84_310.valid
    l84_311.valid)
    (br 60
    (br 151
    l84_312.valid
    (br 158
    l84_313.valid
    l84_314.valid))
    (br 151
    (br 136
    l84_315.valid
    l84_316.valid)
    (br 105
    l84_317.valid
    l84_318.valid)))))))

set_option maxHeartbeats 80000000 in
private theorem group84_31 : ClosedState 218 (0x2004000000401000000000000000000000, 0x2000000000000000000000abbfff410000000000000000000000000) :=
  (br 126
    l84_319.valid
    (br 132
    (br 105
    (br 102
    l84_320.valid
    l84_321.valid)
    (br 135
    l84_322.valid
    (br 140
    l84_323.valid
    l84_324.valid)))
    (br 135
    (br 128
    l84_325.valid
    (br 136
    l84_326.valid
    l84_327.valid))
    (br 138
    l84_328.valid
    (br 141
    l84_329.valid
    l84_330.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_32 : ClosedState 218 (0x2004000000001000000000000000000000, 0x2000000000000000000000abbfff410400000000000000000000000) :=
  (br 97
    (br 104
    l84_331.valid
    (br 98
    l84_332.valid
    (br 105
    l84_333.valid
    l84_334.valid)))
    (br 91
    (br 104
    (br 105
    l84_335.valid
    l84_336.valid)
    (br 102
    l84_337.valid
    l84_338.valid))
    (br 102
    l84_339.valid
    (br 104
    l84_340.valid
    (br 98
    l84_341.valid
    l84_342.valid)))))

set_option maxHeartbeats 80000000 in
private theorem group84_33 : ClosedState 218 (0x4000400001000000000000000000000, 0x2000000000000000000002aabfff000000000000000000000000000) :=
  (br 143
    (br 145
    l84_343.valid
    l84_344.valid)
    (br 153
    (br 98
    l84_345.valid
    (br 93
    (br 85
    l84_346.valid
    l84_347.valid)
    l84_348.valid))
    (br 158
    (br 93
    (br 85
    l84_349.valid
    l84_350.valid)
    l84_351.valid)
    l84_352.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_34 : ClosedState 218 (0x14000000001000000000000000000000, 0x2000000000000000000002aabfff400000000000000000000000000) :=
  (br 102
    (br 105
    l84_353.valid
    l84_354.valid)
    (br 96
    (br 105
    l84_355.valid
    (br 101
    l84_356.valid
    (br 97
    l84_357.valid
    l84_358.valid)))
    (br 100
    l84_359.valid
    (br 98
    l84_360.valid
    l84_361.valid))))

set_option maxHeartbeats 80000000 in
private theorem group84_35 : ClosedState 218 (0x10004000000001000000000000000000000, 0x2000000000000000000002abbfff400000000000000000000000000) :=
  (br 100
    (br 105
    l84_362.valid
    (br 101
    l84_363.valid
    l84_364.valid))
    (br 97
    (br 104
    l84_365.valid
    (br 98
    l84_366.valid
    l84_367.valid))
    (br 94
    (br 105
    l84_368.valid
    l84_369.valid)
    l84_370.valid)))

set_option maxHeartbeats 80000000 in
private theorem group84_36 : ClosedState 218 (0x4000000001000000000000000000000, 0x2000000000000000000012abbfff400000000000000000000000000) :=
  (br 139
    (br 100
    (br 128
    l84_371.valid
    l84_372.valid)
    (br 97
    l84_373.valid
    l84_374.valid))
    (br 142
    (br 100
    l84_375.valid
    l84_376.valid)
    l84_377.valid))

set_option maxHeartbeats 80000000 in
private theorem closed84 : ClosedState 218 (0x4000000001000000000000000000000, 0x2000000000000000000000003fff000000000000000000000000000) :=
  (br 123
    (br 106
    (br 125
    group84_0
    group84_1)
    (br 127
    (br 104
    l84_19.valid
    group84_2)
    (br 100
    (br 133
    group84_3
    group84_4)
    (br 97
    group84_5
    group84_6))))
    (br 125
    (br 106
    group84_7
    (br 104
    group84_8
    (br 102
    group84_9
    (br 100
    group84_10
    (br 98
    group84_11
    (br 96
    group84_12
    group84_13))))))
    (br 127
    (br 106
    group84_14
    (br 104
    group84_15
    (br 102
    group84_16
    (br 100
    group84_17
    (br 98
    group84_18
    (br 96
    group84_19
    group84_20))))))
    (br 129
    (br 106
    group84_21
    (br 124
    group84_22
    (br 133
    group84_23
    group84_24)))
    (br 131
    (br 106
    group84_25
    (br 124
    group84_26
    group84_27))
    (br 133
    (br 106
    group84_28
    (br 124
    group84_29
    (br 100
    group84_30
    (br 94
    group84_31
    group84_32))))
    (br 106
    group84_33
    (br 124
    group84_34
    (br 136
    group84_35
    group84_36)))))))))

private theorem force84 (c : Nat → Bool) (h122 : c 122 = true) (hk : c 84 = true)
    (hb : ∀ x, 108 ≤ x → x < 122 → c x = false) (he : c 217 = false)
    : Goal 218 c := by
  by_contra hn
  apply closed84 c hn
  · have support : ∀ x : Fin 218, Bit 0x4000000001000000000000000000000 x.val → x.val = 84 ∨ x.val = 122 := by
      dsimp only [Bit]
      decide +kernel
    intro x hx h
    rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with h | h
    · exact (show x = 84 from h).symm ▸ hk
    · exact (show x = 122 from h).symm ▸ h122
  · have support : ∀ x : Fin 218, Bit 0x2000000000000000000000003fff000000000000000000000000000 x.val →
        (108 ≤ x.val ∧ x.val < 122) ∨ x.val = 217 := by
      dsimp only [Bit]
      decide +kernel
    intro x hx h
    rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with inside | rest
    · exact hb x inside.1 inside.2
    · exact (show x = 217 from rest).symm ▸ he

end OMA.EndGapSIMD1

open OMA.EndGapSIMD1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro r h108 h122 gap h84 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have he : c 217 = false := by simp [c]
  have hb (i : Nat) (hl : 108 ≤ i) (hu : i < 122) : c i = false := by
    rcases Nat.eq_or_lt_of_le hl with h | h
    · subst i
      exact (agree 108).trans h108
    · exact (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ h hu)
  apply endpoint_blocked_blue r c agree he noRed noBlue
  exact force84 c ((agree 122).trans h122) ((agree 84).trans h84) hb he
