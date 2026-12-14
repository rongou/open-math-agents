import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Bit-parallel propagation and its soundness proof are adapted from
   proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2.lean on main,
   including the checker originally contributed by Michael Siebert. Apache-2.0.
   The variable-stage checker comes from
   proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.lean on main (Apache-2.0).
   After giving 217 the red colour, any new red triple yields the required pair.
   The certificate checks that each remaining branch forces incompatible colours. -/

namespace OMA.Endpoint109H4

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

private lemma pow_dbl (n : Nat) : 2 ^ (448 * 2 ^ (n + 1)) = 2 ^ (448 * 2 ^ n) * 2 ^ (448 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 448 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 448 n = 448 * 2 ^ n := by
  change 448 <<< n = 448 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 448) : tiles n m < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (448 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 448 * (2 ^ n * 2) = 448 * 2 ^ n + 448 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 448) (hj : j < 2 ^ n) (hx : x < 448) :
    Bit (tiles n m) (448 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 448 * j + x < 448 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 448 * 2 ^ n ≤ 448 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (448 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 448 * j + x - 448 * 2 ^ n = 448 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (448 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 448 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 448 := by
  change (1 <<< N) - 1 < 2 ^ 448
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 448 := Nat.pow_lt_pow_right (by decide) (by decide)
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

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (448 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 448 * j + x - k = 448 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 448 * (j' + 1) + x - k = 448 * j' + (448 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (448 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 216)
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmb : Masked N g b)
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
  have hd8 : 8 * d ≤ 216 := by omega
  have hd6 : 6 * d ≤ 216 := by omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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

private def oldForce15 (M d b : Nat) : Nat :=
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

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (Nat.shiftRight b8 d7)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma bit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
private lemma bit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
private lemma bit_shr (a k i : Nat) : (Nat.shiftRight a k).testBit i = a.testBit (i+k) := by
  change (a >>> k).testBit i = _; simpa [Nat.add_comm] using Nat.testBit_shiftRight a k i

private lemma mask_land {x M : Nat} (h : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [bit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_lor {x y M : Nat} (hx : Nat.land x M = x) (hy : Nat.land y M = y) :
    Nat.land (Nat.lor x y) M = Nat.lor x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) hx
  have hj := congrArg (fun v : Nat => v.testBit i) hy
  simp only [bit_land, bit_lor] at hi hj ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_R (M k x : Nat) : Nat.land (shR1 M k x) M = shR1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shR1, Nat.testBit_land, bit_land]
  cases hx : (x >>> k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma mask_L (M k x : Nat) : Nat.land (shL1 M k x) M = shL1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shL1, Nat.testBit_land, bit_land]
  cases hx : (x <<< k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma trim {x M : Nat} (h : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [shR1, bit_land, Nat.testBit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all

set_option maxHeartbeats 2000000 in
private theorem force15_eq (M d b : Nat) : oldForce15 M d b = force15 M d b := by
  let d2 := 2*d
  let d4 := 4*d
  let d6 := 6*d
  let d7 := 7*d
  let d8 := 8*d
  let o_b2 := Nat.land b (shR1 M d b)
  let o_b3 := Nat.land o_b2 (shR1 M d2 b)
  let o_b4 := Nat.land o_b2 (shR1 M d2 o_b2)
  let o_b7 := Nat.land o_b4 (shR1 M d4 o_b3)
  let o_b8 := Nat.land o_b4 (shR1 M d4 o_b4)
  let o_st15 := shR1 M d8 (shR1 M d6 M)
  let o_st7 := Nat.land o_st15 (shR1 M d7 o_b8)
  let o_st8 := shL1 M d7 (Nat.land o_st15 o_b7)
  let o_st4 := Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
                     (Nat.land o_st7 (shR1 M d4 o_b3))
  let o_st3 := shL1 M d4 (Nat.land o_st7 o_b4)
  let o_st2 := Nat.lor (Nat.land o_st4 (shR1 M d2 o_b2)) (shL1 M d2 (Nat.land o_st4 o_b2))
  let o_f2 := Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b))
  let o_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b)))
  let f_b2 := Nat.land b (shR1 M d b)
  let f_b3 := Nat.land f_b2 (Nat.shiftRight b d2)
  let f_b4 := Nat.land f_b2 (Nat.shiftRight f_b2 d2)
  let f_b7 := Nat.land f_b4 (Nat.shiftRight f_b3 d4)
  let f_b8 := Nat.land f_b4 (Nat.shiftRight f_b4 d4)
  let f_st15 := shR1 M d8 (shR1 M d6 M)
  let f_st7 := Nat.land f_st15 (Nat.shiftRight f_b8 d7)
  let f_st8 := shL1 M d7 (Nat.land f_st15 f_b7)
  let f_st4 := Nat.lor (Nat.lor (Nat.land f_st8 (Nat.shiftRight f_b4 d4)) (shL1 M d4 (Nat.land f_st8 f_b4)))
                     (Nat.land f_st7 (Nat.shiftRight f_b3 d4))
  let f_st3 := shL1 M d4 (Nat.land f_st7 f_b4)
  let f_st2 := Nat.lor (Nat.land f_st4 (Nat.shiftRight f_b2 d2)) (shL1 M d2 (Nat.land f_st4 f_b2))
  let f_f2 := Nat.lor (Nat.land f_st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land f_st2 b))
  let f_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land f_st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land f_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land f_st3 b) (shR1 M d b)))
  have m_b2 : Nat.land f_b2 M = f_b2 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [f_b2, shR1, bit_land, Nat.testBit_land]
    cases hx : b.testBit i <;> cases hy : (b >>> d).testBit i <;> cases hm : M.testBit i <;> rfl
  have m_b4 := mask_land m_b2 (Nat.shiftRight f_b2 d2)
  have m_st15 := mask_R M d8 (shR1 M d6 M)
  have m_st7 := mask_land m_st15 (Nat.shiftRight f_b8 d7)
  have m_st8 := mask_L M d7 (Nat.land f_st15 f_b7)
  have m_st4 := mask_lor (mask_lor (mask_land m_st8 (Nat.shiftRight f_b4 d4))
    (mask_L M d4 (Nat.land f_st8 f_b4))) (mask_land m_st7 (Nat.shiftRight f_b3 d4))
  have m_st3 := mask_L M d4 (Nat.land f_st7 f_b4)
  have m_st2 := mask_lor (mask_land m_st4 (Nat.shiftRight f_b2 d2))
    (mask_L M d2 (Nat.land f_st4 f_b2))
  have e_b3 : o_b3 = f_b3 := trim m_b2 d2 b
  have e_b4 : o_b4 = f_b4 := trim m_b2 d2 f_b2
  have e_b7 : o_b7 = f_b7 := by
    change Nat.land o_b4 (shR1 M d4 o_b3) = _
    rw [e_b4, e_b3]; exact trim m_b4 d4 f_b3
  have e_b8 : o_b8 = f_b8 := by
    change Nat.land o_b4 (shR1 M d4 o_b4) = _
    rw [e_b4]; exact trim m_b4 d4 f_b4
  have e_st7 : o_st7 = f_st7 := by
    change Nat.land f_st15 (shR1 M d7 o_b8) = _
    rw [e_b8]; exact trim m_st15 d7 f_b8
  have e_st8 : o_st8 = f_st8 := by
    change shL1 M d7 (Nat.land f_st15 o_b7) = _
    rw [e_b7]
  have e_st4 : o_st4 = f_st4 := by
    change Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
      (Nat.land o_st7 (shR1 M d4 o_b3)) = _
    rw [e_st8, e_b4, e_st7, e_b3, trim m_st8, trim m_st7]
  have e_st3 : o_st3 = f_st3 := by
    change shL1 M d4 (Nat.land o_st7 o_b4) = _
    rw [e_st7, e_b4]
  have e_st2 : o_st2 = f_st2 := by
    change Nat.lor (Nat.land o_st4 (shR1 M d2 f_b2)) (shL1 M d2 (Nat.land o_st4 f_b2)) = _
    rw [e_st4, trim m_st4]
  have e_f2 : o_f2 = f_f2 := by
    change Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b)) = _
    rw [e_st2, trim m_st2]
  have e_f3 : o_f3 = f_f3 := by
    change Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
      (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
      (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b))) = _
    rw [e_st3, trim m_st3, trim (mask_land m_st3 (Nat.shiftRight b d))]
  change Nat.lor o_f2 o_f3 = Nat.lor f_f2 f_f3
  rw [e_f2, e_f3]

private lemma oldForce15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (oldForce15 (tiles g (low N)) d b) := by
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  rw [← force15_eq]
  exact oldForce15_sound hN hj hn hd hd' hmb fb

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

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let t := step M s
    if t = s then s else advance M n t

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (448 * 2 ^ g) ∧ s.2 < 2 ^ (448 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
  | k + 1, s, hs => by
    simp only [advance]
    split
    · exact hs
    · exact advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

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

private def spread448 (m : Nat) : Nat :=
  let v := diffuse 8 m
  Nat.lor v (Nat.shiftRight v 192)

private lemma spread448_bit (m i : Nat) :
    Bit (spread448 m) i ↔ ∃ y < 448, Bit m (i+y) := by
  rw [spread448, bit_or, bit_down, diffuse_bit, diffuse_bit]
  have hpow : (2:Nat)^8 = 256 := by decide
  rw [hpow]
  constructor
  · rintro (⟨y,hy,h⟩ | ⟨y,hy,h⟩)
    · exact ⟨y,by omega,h⟩
    · exact ⟨192+y,by omega,by simpa [Nat.add_assoc] using h⟩
  · rintro ⟨y,hy,h⟩
    by_cases hlo : y<256
    · exact Or.inl ⟨y,hlo,h⟩
    · exact Or.inr ⟨y-192,by omega,by simpa [Nat.add_assoc, Nat.add_sub_of_le (by omega : 192≤y)] using h⟩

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
    have h1 : tiles n 1 < 2 ^ (448 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (448 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (448 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (448 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (448 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (448 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (448 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (448 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (448 * 2 ^ n)) * 2 ^ (448 * 2 ^ n) := by
  set S := 448 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 448) (hx : x < 2 ^ (448 * 2 ^ g))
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
    set S := 448 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hle : S ≤ 448 * j + y := by omega
      have hle2 : S ≤ 448 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + y - S = 448 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + z - S = 448 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 448 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (448 * j + x) ↔ Bit h (448 * j))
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
    set S := 448 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (448 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (448 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 448 * 2 ^ n - 448 * 2 ^ n = i by omega] using hb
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
    · have hltS : 448 * j + x < S := by omega
      have h0ltS : 448 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (448 * j) ↔ Bit h1 (448 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hleS : S ≤ 448 * j + x := by omega
      have h0leS : S ≤ 448 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (448 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 448 * j + x - S = 448 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (448 * j) ↔ Bit h2 (448 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (448 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 448 * j - S = 448 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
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
    Masked N g mask ∧ mask < 2 ^ (448 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (448 * j)
  · have hf_y : Bit full2 (448 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (448 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (448 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + y) = true from hmy, show full2.testBit (448 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (448 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + z) = true from hmz, show full2.testBit (448 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (448 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (448 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 448 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (448 * 2 ^ g)) (h2lt : s.2 < 2 ^ (448 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 448 * 2 ^ g
  have hoff : Nat.shiftLeft 448 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 448 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 448 * k := Nat.mul_le_mul_left 448 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 448 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 448 * k + x - off = 448 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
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

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def readBranch (code : Nat) : Nat × Nat :=
  (Nat.land (Nat.shiftRight code 1) 255, Nat.shiftRight code 9)

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 448 l.size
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
      let p := (readBranch code).1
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
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h ((readBranch code).2) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (448 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (448 * off))) (448 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 448 * (k + off) - 448 * off = 448 * k by rw [Nat.mul_add]; omega]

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

private def runStages (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → ((Nat × Nat) × Nat)
  | [], _, s, active => (s, active)
  | rounds :: rest, g, s, active =>
    let M := tiles g (low N)
    let s' := advance (tiles (g + 1) (low N)) rounds (splitLanes g M s)
    let active' := Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 448 g))
    runStages N rest (g + 1) s' active'

private lemma runStages_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    (hn : ¬ Goal N c) (rs : List Nat) :
    ∀ {g j s active}, j < 2 ^ g → StateOk N g j c s → Bit active (448 * j) →
    ∃ j', j' < 2 ^ (g + rs.length) ∧
      StateOk N (g + rs.length) j' c (runStages N rs g s active).1 ∧
      Bit (runStages N rs g s active).2 (448 * j') := by
  induction rs with
  | nil =>
    intro g j s active hj hs ha
    exact ⟨j, by simpa using hj, by simpa [runStages] using hs, by simpa [runStages] using ha⟩
  | cons rounds rest ih =>
    intro g j s active hj hs ha
    obtain ⟨j1, hj1eq, hj1g, hs1⟩ :=
      splitLanes_sound hN hj hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    have hs2 := advance_sound hN hj1g hn rounds _ hs1
    have ha1 : Bit (Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 448 g))) (448 * j1) := by
      rw [tiles_shift_eq]
      exact active_step hj1eq ha
    obtain ⟨j2, hj2, hs2', ha2⟩ := ih hj1g hs2 ha1
    refine ⟨j2, ?_, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hj2
    · simpa only [runStages, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hs2'
    · simpa only [runStages] using ha2

private def rejectK (N g initialRounds : Nat) (rs : List Nat) (height code : Nat)
    (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let s0 := advance M initialRounds (Nat.land z.red M, Nat.land z.blue M)
    let active0 := Nat.land (tiles g 1) (low (448 * z.size))
    let result := runStages N rs g s0 active0
    let clashes := Nat.land (Nat.land result.1.1 result.1.2) (tiles (g + rs.length) (low N))
    Nat.beq (Nat.land (spread448 clashes) result.2) result.2
  else false

private lemma rejectK_sound {N : Nat} (hN : N ≤ 218) {g initialRounds height code : Nat}
    {rs : List Nat} {s : Nat × Nat} (hchk : rejectK N g initialRounds rs height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectK at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
  rw [hle_b] at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j, hj, hfr, hfb⟩
  have hjz : j < z.size := hj
  have hjg : j < 2 ^ g := lt_of_lt_of_le hjz hz_le
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let initial : Nat × Nat := (Nat.land z.red M, Nat.land z.blue M)
  have hs_init : StateOk N g j c initial :=
    ⟨fact_and_left hfr, fact_and_left hfb, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
  let s0 := advance M initialRounds initial
  have hs0 : StateOk N g j c s0 := advance_sound hN hjg hn initialRounds initial hs_init
  let active0 := Nat.land (tiles g 1) (low (448 * z.size))
  have ha0 : Bit active0 (448 * j) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  let result := runStages N rs g s0 active0
  obtain ⟨j', hj', hs', ha'⟩ := runStages_sound hN hn rs hjg hs0 ha0
  rcases hs' with ⟨fr', fb', _, _, _, _⟩
  let clashes := Nat.land (Nat.land result.1.1 result.1.2) (tiles (g + rs.length) (low N))
  have heq : Nat.land (spread448 clashes) result.2 = result.2 := Nat.beq_eq.mp hchk
  have hdiff : Bit (spread448 clashes) (448 * j') := by
    rw [← heq] at ha'
    exact (bit_and.mp ha').1
  rcases (spread448_bit clashes (448 * j')).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 448 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + rs.length) (low_lt_512 hN) hj' hxpow).mp hxm)
  have hct : c x = true := fr' x hxN hxr
  have hcf : c x = false := fb' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectK 218 g 5 [6] h c s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s := rejectK_sound (by decide) hk

set_option maxHeartbeats 75000000 in
private theorem block4_0 : ClosedState 218 (0x2000000000000000020000800003000000000000000000000000000, 0xa000008000000000000008880000000000000000) :=
(br 73
(br 99
(br 95
(br 118
(k 6 11 0x10aa70753857254422f63a8c248a83ec95fae1589cc2f68229caa8556a30d8e87ea5682b17089d167496820ea73968731bdac8883dd943ad16e250612790711ed3ebb5cc9c2f54e09f4b455729b)
(br 116
(k 6 8 0x49c398fa4d893a0c65127829f573411420a1699cd722831b0a13c95b7ed2dff171154045eae4a0926ce49c4caeea2202fd3954309)
(k 7 10 0x90d2c8d94193c140f2855382352b5114141c95620df2707d389cc3990993a3542fd24a386825061250450c26ca0b1285c31d142898a139c5ea210a9d20aa12264da9e022843856240482b05426f03f6bf515887e9cc969c5431707ba0c24284c20dc1c542a89bc7b939412835142a9dfee5)))
(br 105
(k 7 10 0x2c493b1420a30683274e81dca41c53a3741ae479843652f561a9c58886ae5367f0b109ea17484f0e637d8d8a0cec35389d474b90c219cca1949e3fbd443652a5884ae4fef74dcbc2a5d23a44eae46f14a435eaa79387ac950929d36cf)
(br 100
(k 6 9 0x7e9b43857aa904fb0d522c446d86a9028d4ce624f2d3f55227c8bb3d7671509272a23cb0c9c88d4f8f797aa54ef5)
(br 130
(br 127
(k 6 10 0x2bf1b52cb392146ebe57d2774b0c47636adc5c58efe9380e6e962acb2d49ece14f5f0d64048e2ca8091e9609923d8c13ebeb3d2d065515f908478da977311b1b4560e13cd2d275c86d549bd4341)
(br 103
(k 5 7 0x44c142f592886bd443572e176a6c13950ae5ea09f41ae5da46d4f27)
(k 7 13 0x14249cf33724e30dfa6f1fa3064e3f6c6831423d48e12590bd5361531965ca35db3924ab2d064e06b23c9c3f4bb769d41277aae501096a557223693ae6f2ed198cb2ec8e791254d8e630d2735a845064e17327a582e4feedb1a0d3e1dab915273172ac87aa9e36106b9b1b0c46c74a0d521e4a0ad63ca7450ad6835c95b1db2553c9cdf5f)))
(k 7 10 0x9f1bc1e6832707337c5c8ba3acf141af8396835f8d9170ee3948e2a42baed06e923aa6a2e35682f5b187aa94831627e9bc80a64b18bcd06bf17a5bfc0734abd6c624b4193839c2c1c31b58e4f1d14d93d7d3e1dc3787139bd422ef57ed2c79bde5e1d30d24a8bbd59f37)))))
(br 123
(br 103
(k 7 10 0x34c0b5599feef4b1393bcdc0ed8ed2eee2e42d5ea47494dad72439b91b13752d5b1d1424dc6556b848d967699251db1da5ae7165f097bee9615282d5d4b69813f5982a3b83125c18ed0a9929daa1b190c94a963ecbed39ba6c08192ad4912969bd4df2213534b45c8c0aef49a99258dd2c292a1b2969928eda9892e0ec7378e94b1a24dd665cd34344286cb255ac92ad7639bd64909397692168d4e0b27)
(br 79
(k 7 9 0x3cc79a9428305939e44dcfb26e7ddfe4e1cc5492738c1572214a93bceb02ba14fe4dccf275ab4439876c75e638419e4f3752d6a1c2737d85f19c2e486832a6fb1d63ec4dae4e65656310d5c94568d4e4f8f82b045a94e43417d4f1d1f8a9bf42cdea3d5fb1d70849d66b53ee0ac9)
(k 7 9 0xbd3eceb21225239d8cde136a8ad696cb06616b94ae4e6d30a19b831ae5a634c5a9a66f4d8648874b08ee2e962f6c7372fa9c9c839945a0d8c8ed5cfe107310995aa5a7f6593924f5308e9f327a9d054eef)))
(br 117
(br 79
(br 115
(k 6 8 0x3445cad54102e56b5125a436735f888a5d441de92346a3718e9d45c8a94d82a49b5a9da53ae6bf05)
(br 130
(k 6 8 0x2e420d4b3ca6c52921086ae583453cb84aaa82418b513da0ae697270ce24eb3a9841ae423c6d4a22b491275c94b1732750d04f22cc59ae5775f)
(k 7 11 0x1e7410e630daa8dc74618bb3ce82ff1e62ec3461b39af88daef498e95f26c8895f33bbc41911afc9e9a2a4ef1bd5f0b91669b49d8223a8d68bcc928509e63ae1a0841c441836097ce7270e9799533cebe3845e21a3464f512bf2da68979bd664fa5ad42751b07d929863fa683cc75c2c9)))
(k 7 11 0x28ab5253391095c894ce57a7f1924192920ceebb0732c667a889e16ac57f882aa454b145a862c5586314948c5b199d672f37892ae4a885faf98abb3fb9c31494b54488f53cae48687b5c9aab5a89391daa9089a447982c9c3b5aa4f508b1c94949170abca4ae6ab164a4045ac7542d377862a221c25f428c50e12ac85524142f5065466eb5938dc4c4c55a99dfea7))
(br 105
(br 95
(br 147
(k 7 10 0xa0d7d0b10d4b4d20be4b6d737ad85ca760a33d6b0a184dde3a0474cd345c93209e9b772a6bf9be16e92f2345d246e125041236b2fcde22ef0914c86193d371385f274c12659e1c238932b120a4c8636aa9cdef9)
(br 171
(k 6 10 0x74ae4748fd8e8888718ec250a9b08e9fa5774b0c2c8575095a213294442b70208ead5dc75de4c509142344ea30e9b1d0b937c143f49b9b5865dca45aa0b17748589bc424bb3895df273)
(br 39
(k 6 10 0x456a71d2430922a2148eaff15a9d1445d0a386be57cb5858b84efafe2ce64155f61c6c57c1bdddd20ad908fd9bdddc230f170be242a6a2ee95cddc3f5c35f398385f68e870b04997cddc3cd7d374b)
(br 63
(k 7 10 0x274a1172388bd1de74ae4af8fdbbb85625f0328691d4b2e939572095172e90b974425f64a49174a14385fa1c247729c5621d4f9094c248e20472b846e71509cc1cb213890a29a17ab938da43bea7458a83ea12710b984a143964a425725ac56c623a424679647597ba439be6969b)
(k 7 9 0x70c5c384e75f05aba572848e51054d91756ba62b630e122b1db18a2d06ce11ba097ebe0e98b97c1c48bab4be731d23850945e0257bbd2c1cab984872a84ad8d901212f91223cb848d9fa3f47e9e6126123a708e1476360718ea861273a5846d431d0710e27350c257614f090b54d8a29cd5ae93862b87)))))
(br 103
(k 7 12 0x3e4e90ef3716a8b8e116af57d88ead4812cabb834d7d771fe2ab9c58f91f36b52c82d7c8e8e915974d2e2f778dac65f03d612b93f81f69d608fb5c93c5e90913afb5c9fe960795ca9d250fea5c26ae9b0aaa4b1d56831a0d7214a4955b1b1d2b93391d2b47a88ea95e6b9040bcc7abe69a88dac56a3a285f3252f89b886902f5428f556ad423b0d7a8414fb4523a6979ae54f27)
(br 119
(k 7 9 0xb916a49ce2a124e7a83ac74e95cab45c858e9ab946eee25a11eef5714a2168b63399fc5a8ce2e426642b50e75ace4ee0818aa72bd0bd84ae42e50ab53fa6c5496a5c87d1458ea842d4fa48be488a3b555064ea7)
(k 7 11 0x25ab916a4ca6c1af0e2e51d03170f639499d362d45aae42558a5ca6cff2f20a5045490993b55171fa61d1b7aca6a20f23d6529b1ea82b0c7a8690b5c5b55e7279281e6b5142b9a58912531dc397c6189cb14c31f8be30c0fd866b2a2c51319498af9b199c1094e58af90ce4cbd5362a6f5618f51322655a9ba593e5ea7))))
(br 93
(br 95
(br 147
(k 7 10 0x162b9319fc5dcff588a5e0cbba367fd8d5a08574ae4a5ac6af85cd8ed71b1386a9222d41f682ed5c8a0d8dfead1da1ff631fe45829770e5a5bfe3a1a2737ca846e5f2be444868cfc1c75133e85356a5f1093882238756ad69a73105282852f88ecf47c9df41348475059ead44152b4139d8dfe47)
(br 171
(k 6 9 0x515de730a146b4422f2d2b873abf5128aef08ebb4769458bb9ea225b1d77d8ce6b922e11c7f46c573e845ea2ed3bd7313)
(br 177
(k 7 10 0x3fc388c5569cc42d725f0e5a08b914309b388a8b972d34505cb17bb95c25a57859172e41ce8a8da863a11a7308ea52715095e1218a202c542e5a7eab4af8809cd8a17dfaa17fe1c2b8e6588284ae7d25e5ddfaaf845d2a47509ce121da8d97c1c46e18d05179cc7684b5db5139ac5727f)
(k 7 10 0x72dcdfe1fefd2f8ff22a173a0bfdfa5f0d17fa1242430692ffc19cc9e2c50944cff5f1a2062eef2d769fd7223afd5352f10d21afdbb88abb509afe0ce623b0957c96896ad69a22e2aa84e387109bb8144e618caec50a18ebf70f73111af87ebe69a23afdb993dff4b))))
(br 115
(k 7 12 0x4f0c37ed8caf8e60e6b9b1bbc8d8445db3105f39c74ff3a90b16b1d282ff82a7cb18f94863652c3bce6c58e88dd7c3b6be1db5f8d857e5a8dbb40edafc6c661dad6c65f0510bac11c4ee2bf4b0b114a58944afa85da0aa7b2156b632f9cd721dea1105a5ae42987491d509115cd8cbf871519095f8d8508a125ae95c97c418952f8a16085c97d67429f44b5d25098a99b1d05fe7f)
(br 65
(k 5 7 0x129050cb5fe7f082ae64e20a6705ad44ff4b109968d18290508e554ceb5b1c9dfecf)
(k 7 10 0x1661fc3fec7112f88da7e82b50674f8549429f2fc149382e46ea9172af83fad5ff632f87f24e5f2cd3f4b2ae424e60e65056b1baf91b2ae570265432db1bfcfe2132d0ffbba871b1114143d56b277f8829ff658dd7c166ed3a54a15a68ad5ff4b6788287f96bfd57286282b5415ff1b061c15da0a0c9deb056ad7c2d5d21da74c9cd5528b50a55096ae97fd2d3e47))))
(br 141
(br 63
(br 95
(k 7 9 0x454c3870ace2b57212142fd70d7cbf8e1af858ae6c65f082d4eae506be41482d5c82d7e2b130ef5457254ce921270bf5622835f0e1afe7c61eae386fe39ebf63153ababf4b509cc709d2282c1d8ca0d4dde3a59e5fd5f1415cba60a2d462ed765086a556a092dfe836312353b29bdf327)
(br 115
(k 3 4 0xc5829dcff)
(br 55
(k 6 8 0x68ad45abfc172bfd7c64bbe4e14c1a2535adddfe9f17222a7d1dab917249df27fd2d6a2cd2764859b845a6bf133fc59c9e0acf)
(k 7 10 0x172b5074ad6ee771fe1f3275982d573772fb3c3045070eb183d64b8759c9e0a0e57fad43fc2fa16e6296b903da85725f142b31bc159f5f0ff5a85a829582ed3d60b5f105608e13bd6aff4f83fc8ed0e5b77076d4f2e092d95f2b5bbd2c44e0a1cab57f8a116ad11c2b31bd7d9e47))))
(br 51
(k 7 11 0x34446bb454972186b33ca7c45d662a4599e53e471523b4afb8566224b90950cc5cd4c4ed7e4eb34f806554d7dea7cacd4e6f076c153e1db05678748f9628ff2945697da29f0f9bba0a1a305afb3c8e09593acc4a94c989c2152b35cb3c6887c965fe0ed54acd72a737ad418a777f87fb14474ea2865f82ae53ee7)
(br 95
(br 147
(k 6 9 0x70892bf4fab10a292ab4b1abe3fd5a5f0b25c87eb8562282fd569bc608ff3447491d3e6ca795095a470957f8de5c8a99bd5f2a6555492ab3db18e54c47ed26beff5095357ca0bfd5a37)
(k 7 10 0x5051508b9c257b9917b1cdc395fe708c3186e12fd7c7398a314a5a85c38718618781a0a9652c468ef5cdce6e4dc8561c38551a087fe0e96690e17e8e552dfec1af93c7e8c533efdb58e12e6e621a82ae424b05c7cf6c64747ea0ac3a98e116b1d1dead22f258a8e154e9757))
(k 6 10 0x49c09e777fb9c1de4e63e6e2840c13bae5da7ac16be0d15a9f44144e1f22d5de27b197cde1ac5c91d35d5dce9f))))
(br 57
(br 95
(br 27
(k 7 10 0x828eac112a5d07174860d7d2508d174fe7576ae430ec2bb8c10e531876b04b2b91829537859048b068305af8306e52f9978d18228252706c12f8c14a9bdfea103b69b0d37abe5355527b417f8c109db4d355f0429f459608ff23b86a623a6f15143449682b976d7ca6bff06ad)
(k 7 10 0x1d4b26f0ea3e93c76a4a19660bb4eab912a0befd48870d7c2f8fe2113a1c295609bcb2b12aa2bec1014b04867d3192d1fac111a3b4c7631a860b84495827d182505fa5a8c1275db83278e10ea3e5c2fd1411a937c198c1d5fa1f25131a74dead075608318b5255c2591fe16ae1a9b95620795ab84768f23e53ac30c168838be4e12c90912b4116b5372bfd42177868fb7f98d5a47))
(k 7 10 0x3cd4c5ad8c314ee0e260a843c8c5648c317c609dd42319b82d4b9b1bd414a61ae4eeedaf83d89bad4a27d16a254ad6485a9543a4f39b8f3afb044e5f37826f6185abf6b282534c397fa0d7ed62e48ab04be212c13bbcdf69f))
(br 165
(k 7 10 0x3cd0d21a434b93be2c24b0576d4c3ce8232cb93460a7d83ea54535d2b95abfc648c14b488bb479aa725828f5052bcec247465bb43e966f9a9a741963776ae468842b4447418472eef365bfd6acf05a98376ae53a11186b84475d22ca432bf831518e9d5dab9c5848be40e2375cbb6a6bf)
(k 7 11 0xdee95cafc67877d4f0e54ca9b3ca9e1d06325051665c8de8485cc15da9faf8506a23b41cab9a0e2ebf8328a282914e870d0573535f8ef33cb30cb4359214568b3e0a831557087cd048e9f2d14e8d1316ed0ed4ec147695337d0572bfc990c7f8711d9663fc82823ad5fecf1c223b53778b516a9f7fe1d0621282bfc6896a3d482bb6a69faf81bd729d155a481bddab9a0d4d7f63)))))))))
(br 77
(br 117
(br 83
(k 7 12 0x2d45de3ee701aeaee76f95309937d5ca984695ca99eeae435f882a42cd0e57397f512a21519ea8353c39154c6ae33afc4caf8ff9b8af9be0af301e61b295c8af9fe7f5e8ff21ab9828bd12970a0acd5a90d0b95a8e172d444a6ae9b93786c957e832be27351868236a35f2b62729ed7ea3418f8992526f04a67341a8c7d8a234a08589bea22fc7c88bbd6a16ab123a8aa342f85f46a1482a657ed3)
(br 123
(k 5 11 0x12923e017377a2d6d4ba0c7da67f1deb711d50441d2d6a0b941e3e0a9f)
(br 143
(k 7 11 0x5c9fc63dbe37ca142850bb473b7d522af1d5444a4372b82b8ddda6f9d506bf1821735f09e835abcc0ce6f5a97e59dce39c96d5d4b1397392daf886afce7a5e0ce6296af861e9677a1b9ca58949c4434df3aa5686bf0facc888de2bf211331128b01a091d29652e2b8728ab3929af8a2d2e5f090a2e3f26af911b392fa5d057ed3)
(br 63
(k 6 9 0x1662e506699dc1395ed8cbfd6e5e6f95f0a560c14c94f8fc34d7257ca9e1ca8ab6331454291557c7683282a29cd7ee7)
(k 7 11 0xfc8995334cce58c2717a3a8654c8fd06424b5235533985deaf1331afc37d069f0ef14396a96b53b8ff1727f941c3afece5706f6f84f5b896acc398cc2d5666f166e74f8bf10d4a57f631fe27dbe50c92acd7f671be0e6bf14139b7f3e0de10d0d4f87c27cbf599cf0f5fc189f03739afc285115a9ce04e4f162671bc8a952375fb4eb66b)))))
(br 105
(br 165
(br 103
(k 6 10 0x56bd43a87d56932474f50a1a6abf8126aaa3dc215722b58e96bd54b25090ddc305c35f82870dde223d65efb25e3d53d2f6a623aa52f57309)
(k 7 11 0x27bd420af5279e48290d54d057a8f563899739fc4251d7495fad8811f67eb854ebf24a57c7f495f214f150a7afc26222f453d7e46ef1877b97e3785c8812fa9cad87aa9cefac8a731cfa7f1f8a70855e9327f73cbca2972294712b8b0e1e5e3ec4c8a6cc51d133093cba57e1e4a51c2992befb63891b845870e23485af97c4f43d4ff79af87acbf0f515396723b871875a92da09fdcf1f))
(br 123
(k 7 12 0x25ec716220441a94922c4e220cb14c9fc67aae2c69ec8c4a65f41a894155ca08c75665e23b2324b3767d448e88ed6e8216b1d2b74148dde9782866f2521afb67d17028525e47d8b544de4bd8e23b2567aa497877c8c56deb1fa09637d829529acb3e4b39)
(br 171
(k 7 11 0x14a5f87f2fceab549492bf48e85fd951d5567b0915b11a4ca9d7e14eef0aebf0ee1dcae4f42bd54a2c8c86cf11d5567b8184a141ad4e1bd865343a905379c42d4c33a8bd3799d1229c4f54e6f3bc475d2bf3e83d4765f9dea7252516f31f4187796b74afccf96aa4919113f6a229c7f222ef5a83d58f1f6187ab3c3f99f054a64b39)
(br 177
(k 7 13 0x1b8b49d58e25e3f0cf8f5f9ac22ad50997a8c57cca4ce3144a5ce3397c07d549322154a677a8fe5e19cfd2a43847f155f8a69323716a5c99ddea712fa28be8a844a5aa907ad4e4a20b537dce58ecf081266421dc5c9de3f848b32fc5fd1411d67d4d2f9e85fca68309428fd56410a9d4354f5f0b12f68aef2fe57df6cf9c882d15532535f1557a9557790d3ecbc4bed68eb9e2a7f)
(k 7 10 0x90a2a0852ab15a2d4dde24381121a2c55ce081266a72121224a84d4e8a8522677ce7567f282428a6c568a25ec79c9090f563ce49ce2ebf1f08a97e86ca47ea6ee139e5e4548abbc47552514b4c962a4f545456132fa98a8c84536d3151f224b8bb6842a049915354d54a9a94c5adb297ace6bea7)))))
(br 123
(br 177
(br 145
(k 7 10 0x82ae4829fa3f59b4520b370d518a572184ca0a2e4c5b0b5466d14e78f262848851cef217fa2a7f1e2cc435a94531da70fee150cbc5a94b4dd453e8a08c176d14a58cda2ad6620e699272b750bbc4283b6524295eae2e43ca34234852c4aea117a1daa15c8dc86285093b476ab49bbed8ecf)
(k 7 10 0x4a51d19e6f8df39dac5fd9e2b29f4a40fa9f07d4f9de4ae139cbc3f833a7e6e2a494b547095d4b2423863a94cdd06b5021a8410d42b941821a0f1e29683177a5a1aed67c1410b2b9cc4641457c790b6f8948fe832cd9efb))
(br 165
(k 7 9 0x86cbc0a18ecdd9e8fe0c3ee5e564436c32f8fd0c18b21ae48eb1ca2a87576789f33cb5109212425aa80d970e77978c3d84acab661eaf752c21eabcd144168b61c3dc476a12639313b69a534c721361a0d9e3f23)
(k 7 10 0x94d9d66fb01c48da8b1ece172cf31eae0b5ab9fc55d42c729c8ca0a0a139ac8c71090e2ed67ae6a3670b96789cb3d8f579190c5444a6a3677d86ac7c8ecdc5b8a28a5b6ae53f057989c9252e6a38f094bd672534a0e4ea31f25e25a9bbd4928b9bc8a162d153f5b18e234304c5c79bc58479a4e4c608a1628c11e684ae492b171fa34fd5e4673)))
(br 111
(br 177
(br 138
(k 7 10 0x14554ca2cdc7d8a7a9866d7daa0ed5ab8429eaea9b366f110e719f5355eaa28b850cfa9d9df6030cde6bc1d5467d4e6e4dc7f0f59bc9473b36bf2917e1df2d39c5a8ed969f61f2d2aad4d0610d969bc073e1e5b579c8e7a2a7ce70b)
(br 132
(k 5 7 0x2063a435f254ddec90d53f49ebb652141b3e0e3abf21a2d2afcf4a1c36520a762cf622fb)
(br 150
(k 6 9 0x15f26ea2be45368b0b43439c39e176721b5f98873cf47dd35570b386d7ccb867d470a0b3af9accfc1cdd9b110a92f37121767a298333e6f1d)
(k 7 10 0x3ec5c68b4110ba98a29ccc7a094505fa868b412a73794c94a98a2ab6163ed3726f5794c34a0a6ea582a616538fc54cfe30e166f5f84068b710e72973c7439cfb7e8e14f4768ed70d04a09531cdf70b056be56a2a59238467bd5f7299295f0b5a8d4c73c2c7399a2a6aca846793afb7aca61a1ce9499d2366ecd17239d372a56aed26eacc362339))))
(br 165
(k 7 11 0x125bcd7cb2b27671fe4370259e3b8717227d8f9709f3ff0e21b8730f21426bea723a3375f90b3c2e6cf1f0a731987c1921506be57dff43141c1967a99371251ea6fa9a22fb67821d7c47cafc45f65fd4cfeb3)
(br 201
(k 7 9 0x50c7e8ad9096b4113e2d4cf7fcb44b441e3c7ebf2864c521504a88674c8832ce5345a9b9c7da5a17efd4b6823ece747e8a2fce7ab85463efb085da5ce2523f22b0b2531f7dd145c567a88a2c7e121fc8ec2c6a9eb1f90d06a673)
(k 7 9 0x4e49cd454d25a2fcc762ea3411ea27329505875f22626e1f6aa4e53786a0d4e505091759ec84af99273ce4ff5306a91d7e27abf358ee4e529898989133fb9c61d0737a9d5c2134127329b385abd6be39c7dc25411297d9cf450bacf64221aff9ceac9ca8b0b12942dce9bd5ea673))))
(br 177
(br 57
(k 6 8 0x25aa90a152ae43d5921fe0a07e7f42df6212fb1da7fafa7c10974c8d4264cbc09f8ebf4ed2bf09c192f0deb6bf)
(k 7 10 0x2fca733c5397e33e77678dc3ed9e3ec749932f0a13ef2f5f1f8cf2feae7f1c253955768fd3084c572ed668bf17ee925aed5490c8583bbd5920fc8288e9b8a90f9ac669234699d3ec305ed0532264bd3485720a416c27f1923f60a430f53b4ff5f4f896bb49198474870a9dfa852420ed8e95dfaa95f9053ec769f72d0f26110592894bd5f68507dc15ea848b73b65acd1ca3b43b4fb96886aa94ce59e83))
(br 165
(k 7 10 0x1dac117e28b057d82db8bafbee431f1ea8a8fdd584149a3d53127d7d4e494fb20a2b5f647082d66428a93d9e16dcbd7c7d9ca2fcfbaac563e8323e29d927d8ff14e099969e63f4123eed17757e222ef117fbed07430c15f9257288fc749974833e3a2e4bf98cb45fbf5db23)
(k 6 8 0x2159e3b4fe1fca7232264152d618c941482b0d138a844e3abf28a9ca27051fa33e7323c990c57cbf82885a7e6e11a5fbb64673)))))))
(br 79
(br 57
(br 121
(k 7 11 0x571fcafd5c545423785cc1457c9e63c8fd7eaeb541bac3ca6e17f9b8c5a588d6a18f370a8a9affb5bec5698a18f5f05aa95833741e0cd616a18a777fd2c6288363d7cfe1055cd7ca2a0c5360a314b9356befb8fc9c1da848deb926ea2b46a21bd8a31c29909c48426cf8ba8c8c52dc293876c9cc58ecdd42106b72961bc83b694b93ae43794a68b160af7)
(br 130
(br 123
(k 7 11 0xb9153c0accb39450c72e4bf0bb190b0ea50c86a6fb1f628ab7688fb1455ba4e79086504b2d15c821885bd50b591f4b1aa6fb59a0c9c8595b87a9723ed4b39859fb2314bb3aa64743b4fb52db43368ae1bb95393c7c106b7689231233ed4a6b1dd8a04346b4476a46771272dcf20c2b768a0d7224f5311d7e94554e17230c99c892d8e4efb0852185e1f8436c7277da0d678f)
(br 93
(k 6 11 0x73d7c315cf4b23635b0c1793e97250d7c3d636639ac6617c8e8b91723b5a8be59e1dce2be3e47fd064f875fd8c5650b96a72a2a9642d5f2fe515faaf8672f890bd4e93bb0ec723)
(br 147
(k 7 11 0xa2c7c1be838f1f63ee8b0b52c17f87a6896a4a4e70f4d1aa9b8fe8fd06be47e9783141af9814f42ff0f4d2827c84a9db4d1066066f4135d7f064e4555d696afcc0aef37adb0c596be1ea5307ece6cb3785830337bcddc9cd7eb659c57d42b3e04b38a0bb4e95fd163f530e92fc1fb6531b3d9bd7e8243476afe9a5fc1bc86a0ebf833f8a6bfeb6504a0dfe1763)
(k 7 10 0x3d43857eed1425cb0c20cc13f9212472d8fd2c1ff5b7a876a965a4758342dfb630b3af8afae5532a616eedafaccfe1727f54cafaaec3adbac5f8bf3395f00677970ddebf530e73be0cfe17eabb0c5f94162abe57cbf70d4e3f1b))))
(br 112
(br 125
(k 6 8 0x58c84921b9888d7f567f14561ea61fb39b1c2c8588f91f85dad86314bbcdcff2be7f9fc869ff0bb1c9c28a4969773243539792128262c9616f7)
(br 95
(k 6 7 0x12713c8d862cde4e671d68d95c5baae0fe4e172aabb58f5b2361db1d9390924f411dab511d5a843769e69615376c9c254ada289586baeab1f)
(br 100
(k 6 11 0x928f5494fab508554a841ea7da694ac509b95c6f6f9ee3f43b85743450bfd07273dc35c6ec60df3ba154b1eea58cc3fd0b939ee83a9ab4978f79b84a8f67f378fd26ef73ad06b3)
(k 7 10 0x1632a292b7c31cd6ad8ed1da7fc36a218e7d3cc9c30caf1b24a37d66628b94758ef71da3b63612762acc93a362f966c337861c9c8ebad0622b6308ad8f066b0fb5b0d71b0b33586b2cf0a1674d6291d3b587279b87f1531d87d62c9c1671f60bae96b5))))
(br 76
(br 89
(k 6 10 0xf2c30b533d042d622711be938f50a184b047ab25ee284e75dbf473909495921eabb5ab14609ceb70837b8952a68318737145b3bee4f0b)
(br 80
(k 7 11 0x6fbfc16b4d7fbac779377b8e78592f2369badc5a90a216cd589ddea4be1205d2089c08c9e8b52ee9a279397dff6307dbdc64bae5e4dce70f22730d7bbd6160e21fac74193c49d6a537fd4c3b976236f924e830f993cdd6ec32ae638e96f820c5f516a21bf4d3b662fd6693d0bf45137588eedf1625156ef77a8a2bdc3f506c70b7b1aee1323)
(k 7 11 0x2c4858969de4e49d0b5dad42f9ce424758d7313a56aef0b77b9455d9f6106b12ddced11ce648e75b83d50191a342987ac8ce735b25762168dbfc14ce239c9680bd8e8b2335aed6ac51d62746b648669e42747b90d063b8eb35b2437dfefba98c90df2d6b61f72731e16ff1be3bcfd18ea964b36c60f2f71be5ab3646ad)))
(br 58
(br 166
(br 125
(k 6 7 0x1ff4b2164b5ea217537f8ff1067f42ec6df085c35724e5eaf716b618ff21a1fd0dbf9497fc2ec727)
(br 95
(k 5 8 0x26f2724eed12a570a5d155375a4f5b08d7596e1f2b393c7c3b5721df8714b8eb45fe59a46bb)
(k 7 12 0xb92ecd106894d72df0df49ea28d87eb1c04e58683b1bf4aa3f4f2df918f53e45b8b75dbb448d7648d8edf1276a9be1aaf50fd8eba58e47d6ec396a847c87d17c3b572b30b940b0cde3bc2345cc2c2edf16f274187d17c5c877bfe4e759bcb989d93a0e964b4b59acadd5d1b0c5a99830af5761c9e6e12d42dda5156377b7e46b5)))
(br 193
(k 7 11 0xadc9e6e21a8316b93cdeb30b2c60fdb1b7d1bb492d093a0c61e4ebf969cf632e60d66731c285da2bc9cf7b1cde923dc4197f6323eb3a5c74a88b903d5bf37b1d567231c9bbde9223ef708d22b1e9723)
(br 175
(k 6 9 0x296638bf75cbc315be938668b354dd6e72ae93841b7d9a435d6b59c85dd8c7d9ce8fd4e97111da2e4bf6392125aacce5bf23)
(br 145
(k 6 10 0x4b50d149ab8abe3ec7451dac72ae12d5091a3a45ab148594d722ab511730b41d5e8a56e6edf1fa6892d768629bf1d15a28572ed468b13b5f6f7)
(br 169
(k 6 7 0x24e7f3f4ad91b49e3ed50f57d87bbed3776c2c8f8adc866e4542e56a086b52ac3673110bfa5921216b1983273de6f1d)
(k 7 11 0x1279b893cb56a149b1c9df655c8324f3704371f27b1beeb30b14b7595752c669d773598acce41772d7fd2ec7111660ba93a847fa0c0fabbb1966bf9688dd8dce47cb1ae624ea1418bb5fcb42025ccb6ae21637d0757b982e506df1773eaeec6e7a2856ec6ffa588d9ef7316a49eb67bd8c1832750ab61d32785b0e6f1d))))))
(br 166
(br 31
(k 7 13 0x1fc5698618f0b5c9e4b18b1d7d1da589394a2963a85d14d54185464f531ea46c14d0b2776b0e6e37c7690bb1c9df6186a525aed1aac72be4b539b18f53f4d51317ebb6aedf91a84779d61873715a59a0e3a24b6330e5e1637eb7cb391d9bab2f791b24938fb1a2ef24eed5c876c9d862dcad10624b4142bb5d6bf)
(br 145
(k 6 7 0x244516c6f518ac72a6af8a89fc9cdfec625b513d459a6efdabb7c3451a324c5345fa314629728d325eaf7)
(br 97
(k 6 10 0x12746c6a87c8b66e17c53244de18ef52947e955072d1f23e481378c546c629d3279bad44291d2ed1b7e927598939bf371be6f62b2419c33be64e23aaaad5d6bf0b98590b1665abe64efb)
(br 177
(k 7 11 0x1f35b1070b0f53e45d8ff4b19824f5b7c9f47aacc5f37ad405f37bd4efc388a92fa8bd64a1dead0dec56fb240bb2b9e46774890a3693bfdf2bf1256f8ff938ff17f3fea3ab3f97f1ff27172df8583fdfdeefb)
(k 7 10 0x6f98e31cab2d0df56b24275d6bf2ce4956723f4b8e8df49d0d23a93cddf209bd5ea2df0bf47df31b3dc6496eebb9acc6f925938eb1277a9bc8fd2c274adb164f375a8a8a36f53ac7a94b75c943fd5adf6495b5f90b1517abdc7bd2df753)))))
(k 6 9 0x3ac424ef27afd6f8ef1372c5bef5acc8c355d63acfd73d0415af535a4e4f5278694124b2717e30d8abb6a9090b58fb0e36f906fbe59a3e4ef84a4e2cc3f98735d4dd711)))))))
(br 97
(br 93
(k 7 9 0x5a99c58dfe6396a11b2d3159250c7f98f6355e0a6b14e23905354ee3d4792d43258a470a11d29582b1cd75f16a1ea8d53819d722d48d6a8af5715f628f5242e9858c523486a85fb633b8752641ea8d15eae15f46a9c8291ac5b1b541fadfb1c34d723)
(br 117
(k 7 11 0x57f066b08290aa7258a112d25f5f50a0496886c16be20ad5ab9bc7688d2056abf35886bb4bbd6c82d7c4b6b61830dafc9c5c91114f056ad5d064f03789d5fa9c9613a47234b50b520a2ca764ebf3599c4689788d2a60ad5054b55425991cd61c2b50e159b24939575386b08550a9ebf053788511a670ff4690d1529d4c9ad7e43)
(k 7 11 0x15f35aa43fd5f37c9c3854e1f6a73385cd6ca741826ee921a843f592535f6a735d8c536ae42d5754f0e059b5682f9af957918670b5219dc0b53bbe66eb30575ca0c9283f6722b10d421eaa13156a1ab4148c8a941c18d51d3373cad5666bb1b7c0af9435782a9d8e11a57cf93789d5fa9ccf1b)))
(br 65
(br 33
(br 117
(k 7 12 0x20a415c24b1a2b90c1828cd3456a12c6f97e689553a1fce11e6d15cd145f94b8e85fb845fa64c182c34778821d4f2d50a7ab91f59f06434b91aa75af8869fc1de776f8e71ce96c7505abe3c548ea29d0586d7ec62e452c9e29d5b57eaeb5798ec2b4d18e9c2798d564853b07435f95c5a85e59b7759e8615256ecedf1055c9fec6ff)
(br 123
(k 7 10 0x5c9fcef17c4c8f523ae12168e90991b359233491a6ea1b3ca1b856a2cc49582b982891cdcd1246ad2466390d48e6ef52e4bf630b3105599fd9a26ecf0f2c92b82eacca9305021dadf30412a7960c157327)
(k 7 11 0x3cae40a72a8fa9d598ed29cd15cc14a98f93d61a7fb2450459e8305302516ce504a0c1537cb850e0557bbd4c2af538291f14ea0d0d7f93938bf17265bfc8293284ba433e4e7fa0af51fa14193ae60a20a17ebf275fbb6c6c70c72cc67ad5ea1fa552cc3f932b56687a9443b4fecf5c83ead47eb25c21730b1f3370ad7e88eb85dec99391d35412a990954eb855ac9172435216893270ad5fedf)))
(br 63
(br 117
(k 5 6 0x59c1460d145990560c3466bfc7f8a19d5ce1da37b060ab9)
(br 177
(k 7 11 0x29c57274336feb903b2756a48c8599e70dfc2d6224247da9d7d72df07ab348e932fd385620f582a856e334df5cb1c1d972384549736763bfc1059a16a573e88595d4a1f4475dec92bf05a99053a4fb15f82d4d7255c12e0acb638c1d9c5c96a42c76a9e1ccf14d7ddfc326224f60b5f868b916ac90b91383623b2dff27)
(k 6 9 0xc71a21d9720fdb9d9c4b70f1f63bfc21b832b86620b6133f0d1df7711dc1a3effa18528fb6131cff7991d3fc7f9523fcfab51fe305da7bc16a727)))
(k 7 11 0x1e65c8bf3f4f370c9c7dab653bfc349f656d057a86788dda15ca714170d6dfe4145fb84709b47a9c2cf25d8c4b5da09d82c9ce213ab0c9dc247dfe023c1815c4783a18a7a9c9dbe0e123ab911aa62cca9e5d7767a3f277b91d1c2792a470892d05e60e27982853c14add068ab90b9608b52151a514f754b54546e6a1860d7f4b39e3a1e429cf23b82c341ad1fa1847ea373adbfdd64f)))
(br 89
(br 117
(k 7 12 0x10a6f14da88a7a995f2fc53c164e14f052fdc26702fd0b1d414de16a5f99c5a9826f708c118305236c93f90ca9953829be177410a99fd2782a84205c2254aab514123705509922056a47af857d82e116a4f20a649fcde2d5272ed7e3546fcb5392ddce6b)
(br 147
(k 7 13 0x141afa6ef916b7cafc538f98fc143b82e41e64acd50848b1505649dc2d7635a99e6e137b199df6f709ba4460d054252cf54443352a19b4d475c2f95ab7c5a83e56a678d8cd20ad523864a0a430f9239ee965faec1f28884e9ae82b516346df2c916386a363d6a705af8269722e4de4f14a828f32756a4719a29c538daa11be0a23ef73e592431535aa3e53a5823f83a594df67f)
(k 6 9 0x10d4b1373b866ad4cf63060bedc21f6e167838a8b8f0a37f070ad54f533d8e123a70ad4e721884b846f39c20499628a68de8170ad4cedf)))
(br 121
(k 6 9 0x28449c908ff3fd2d42c7037c164e16a9d0a165bfc93bdc29dfe7d8f2c7a5837ad5d67b0f718e9b8af9bc3dcde63aa60b27218c12d4609bdd66b)
(k 7 11 0x23eb5324bba4ef731c1fc638a53fb24294feb5a5882bfdcf1b07f3fc0ff777fb9e366b020ab933dde360ee77e0e4ebb053d2cf61df4b1adee31c62bdc57c50a654e7f16a314fe4dc29e1a7f6f9ac315aa18aa707bb154f536f8bf638d50a29337f668b507ecd9bb7cd643b183f5aa354b921d8c14dda2ec5f90ec6c718e05ab35aa4335bdcbf23))))))
(br 83
(br 65
(br 117
(br 80
(k 6 9 0xb11e681132265554a63e77b4c3fc1427894d7dbf3715f58c7e2ecb93f8550a5d0eee20ac3ad85a9c34bb994c619ac6eff)
(k 7 12 0x23486a66cb111a7290bf17e5ad962223ed38bd2c49cbf34e7a2fca195ddb410d5395761767f2a68a21a7fb96724a4e5152d51727f1ea3d43d54a8d1297a8a96ad05731f6982be37b4e3e345fef33856a1c31d3fc88a3ab510d2835f288549edc2e55fd44709ce2aab5779375545a899aaa74409274c9f4a88d39bc357f2507fa357a133111723fca43f93988bfdce01ed729dbcbfe0acd))
(br 105
(br 147
(k 7 12 0x2dc1a6c2f30fa346a62b7394f61af9034d7eaebf24a525258e96b0d35f11d508f5476a357798bce3c214b4a6e7d5989d5f848dac3e33d5df2cf0f95a91da99531f3454ebbc56c434d35fbc8a9bdc2a7418ebd4afbcee22b6b715c7ad4eef1f)
(k 7 11 0x1390ef1de99a98a9ce509afe1c84850ae4f59cd5c678cf5b88b9098eb3cef50d2c2147e10ae11ea6aa447a4e437a729119e85a2846ad45b886ab672911de67a14d23bc848f5a590d38486a52f59c8b98ad7cfe52c46a96e125286c24385fa7cafc7ca3a84bbc6f632aaaf8a91fc162fd729f2bf252213292bbbeaf1320a1aa912b69d7c850d5e3e3e57ec3))
(br 93
(k 7 12 0x634683f50a556f9de571f277ddc6a8a15c89197ed51f248ddb2984d7c3bcbf1bf231bec7abc4c1e5eac30ae416beb08bf4168a3e4a5b7cbf86c9c938425df77a591752ca0aa2554569aa917cafc1b8a1099319fee655493c341fd4aa11fb247e89cd7c6e3fb9ec6ff)
(br 165
(br 147
(k 7 10 0x47c9b91d2b85abb4cfa985fc46be163af8ddfedf306af877b198357c37cef633c85312c7f84baf9bc5708d2b8f31fb5f3793c468ff3d8ae374e850542b1e046795b7f892bb6bf79125ab8ef7772b1c0de8db095f5c8bf57e1a21b8357c7620af53b4829ee2be7137ddab908d7687e4151d37a76a60fd25d7c6f63858ca25de86319dc16383af8c9c38fdfe7f)
(k 6 11 0xf707ec7408d3f97b09a9d7dbe17f731fa6f8fdaf9fd8e31c8e8fd22291c26bedf1bd8cb188618c869fa3710c3561a3f97a648febe394a08e1bbabf213f58eff))
(br 177
(br 99
(k 7 10 0x7ab846f8dc198cd259fd922a4df0fd3ec957e0967f4dc7ec8d437323a33cdf918469226915f259fd922443b0967f03712ebedf33c2347faf95f93bfdf6772462fcc92aa8d1ee7ab842fd171c323afbf4960cf9bc764f57)
(br 111
(k 7 10 0x570ee6d065a28a11f88d2f4ae852c248c76d7e12385fa9d15f4e84254a4253946d7d7214ae7115428bd84d7c767f05ac35619c8bd32612ff17a9b9253e57e3fdf6283530661fbfcfe3247cafc87270ffc78e148c4e45fbf646570fd8e972e7ab98d122948c9708b95e9648a8bf2f5fa2f4ff93a166e4545fc9c86a2a3851526e4968327c696411abf70a2a3073724b4193a147d97a5fc26be37)
(k 5 8 0x3e43b464be6bf532e4446bf0d185af8589524cb247eff1926a8d51fc5b8de46f7)))
(k 7 10 0x13786839d8fa9d5e26df2262fc77b26a6141bbabf532aa1f30d3febec90bf17e8d17e6f4ec14fe2aef332ebbd4d8f272267b92948cff6f939287111febf125145bbafea7410f75c98e3e4e55fc164f93))))))
(br 53
(br 70
(br 105
(br 47
(k 6 10 0x9ca842a4cf80de497dac515418f91f7ba4f5b0b131c63a6a2e246d54345745e5e18ef54059f63079568ad429272e763082bd69a7ec6c4f64e246730d4091b4545f8a51f56b276a882bd58f5f)
(br 91
(k 6 10 0x7abacaa3e9be4e2b0a975a4e3e59e3706a0d23e6a727678a689d4ce1e5e3e4b08f2eb5f93c274962375f8982031b9cd7dd67f)
(br 80
(k 6 7 0x1ea2a5aa5d2648e91dac8c32467215d767124e758e52ed4a3ac3319e33e4e57489860fec530c9685)
(k 7 10 0x1132262fdd661aa47aaec7a9ca3962230c75c461b392bea6a122fe222fccf8ec9c1b8bb49cce428c7678bb2be89a14fe3d47f49c21aa43491349d2261a14de330d5489275692742867214fe09f5358e5e2bf8706a9bd52eb1e63ccdf278f8eb45c42b857e07152354a55d82fe7f4f6c739258a8d7c77d5e264f45727b410488cf57afafc5896acf2be514d23e8415a2bf489be4ef9))))
(br 97
(k 5 7 0x20b5f08bd7d927dd8c39dfebb07928a93bfe0a286afc7c5170eff7382dd3a316a3272a57eeb)
(k 7 11 0x7faec6aa0a9bbac3f953355de1fc5f1c2424fa376f9135dc8c15f82c9c2858a153515abacde1febac14638a0d7dd66f19e6f8df8d9d7372be444afbfdbe1159ed7dd6e789855e2610d7ed344e5fb37b1b7c2af776a8315c25ea047eb56c6f79190c758eb8988d9d7139b8ff1feeb1fe6f9d713739579194c5f889b9e3607f336c6c57b91b17e3fdf60dc5791d8dbe49c5285784c8d7663)))
(br 72
(br 80
(k 5 6 0x3eaa455c82c9c4f75b0c49daa354c718e4b1395d95d0aa5)
(br 102
(k 6 8 0x7fa3e9906330ec607f31987633cbec4e8319f63646cca21aeb162df3cb9cb198e2c5be58dee39e36c9)
(br 124
(k 6 10 0x1aabf192632cec6df192f71925fc6c33d666182fc6d5219eb330e72434ef162cf0d1436aebf93b4c7f8c9192d521502414919a663528d51441fa373190a65127569e532bb)
(k 7 12 0x34c37cc6698c97aac4649ce69aec08586ac5a6bf0c9a18d331eb628b231eaa2a4ed3b1e4c18cc70636f9e6c63ac62b7c3caedce1c493a74549f43d4d238a145490a1f434a1453410cf8e8f526eb194a5e10a7f1fa84cbc8e8bb7ac7e823d19e549763d493cf44258a7acbc809eb1fa0944868cf8e976796987eb7c7e8a949dca24ee575b4c75b0d7e39472a543f6725d9096fb146a8a938bd59351))))
(br 74
(br 105
(br 103
(k 4 5 0x204cf152271b1051f90d31c58a164b27)
(k 7 11 0x42986236f52fb1c548c33ae73571f2205e7271025890946e8242489c6d7658d3d8a82fbd4e13ae727f0be0f237618fd899ee04564b73259fc529c22124b7b96d30dea3f1864ddea5fb1cbc1f9412f8e515f187532ae5c6bf8b9e86a933314a69af51451eb5940c35424244f612e5061d3652f52468bc36a31f1623d4fd349275144cd4c3ae2e7cc6cfa1023fb143eaed4aef))
(k 7 12 0x810fdab8bb93c141f4fe152f70fe8a91554b1d921fb1b2a7871276389d7583fa831307d3face375f829bc3dc30e4ac7378df06f54b1d923dceb166df5a8939feeb2821025959b7c5291b3f50219f1330cdec750cdc55e263f44ddc237b186addc314b50bea1218df59d8dee1f297d8c89b7d77230708dc16450cb2790ff84b25be631fec3b1bec5d83fbfd13226638d850ca67f11b7fb15d6e7))
(br 76
(br 63
(k 7 10 0x295ce5318c7ca2622b5f75b4c18e86918bb19a2ee46631dc347d8eb1929cc6dceff13d4358a176a10bf2ed42852f4be1b45db9c629e47298a394d348d76a152a0457c85698c9192e75e837c86e734c938348d114d050a549bc1ce436f99a79628633ad7e9d)
(br 66
(k 7 11 0x20aeb16e9e9d6d325e3fdd633d2f6981f59ed309b9424a3f07c97abea993da61d705067bd56e25e4362897b9566d337837e6eeb07e0f89ed35092c618ef4f433d6661c95a638461bec3eb4cf21d6d312575b0d7e672360fda6213233c8b70be30c3e3f0b373a46375097ebb)
(br 64
(k 6 9 0xfd0a219c6f23612da64f938279f5be9d06d338bf324be0fd237253299c3de5ec93eaa4315860e51946e279b43299cfa236e718ad348d4abb)
(k 7 10 0xc573bac37866b25be1bc62b9cbf7590c7d97e6717e50cc373a46bb1c2939278d8c919c339259a10c67236222ad6993c278c919cf2cd0635f992df4e89d3243313a2269d279bc34e4610575905ee15a33c8434c9dc2655487b354339745143acf34373c3461c8d767d))))
(br 78
(br 66
(k 7 9 0x6f90d759f6690eb7387d2047c84f5b9c60a6f0691867d3791b3adce7d9e419d86bf07f17e37bad6e2dcc33d9273ac75b0d02a10e2708a1384ba48c4f3482ddd669408282817aadc795287ea2e47cbfc096586d3)
(br 64
(k 7 11 0x1a6c322634d864f06998f2fb1869bd4d22d4d3528d3618f432542284d33ac8241462b247a8fb34c82c04e23d348c91926f2467b8f4faa9079d7e0a31cff9b9637d8c35f95f3545fadc728ef79d647a88e924f93885f93d6e6f69c9c5096a10c495925a8f43159279348649449298e35686a28f4fadf)
(k 6 10 0x334961bec57f9ec708e72fe4a1d6e766af46983e4e23d4d2d37095239d9a414bf93adc49c336027b1a6b7348c549cf2a5)))
(br 64
(k 7 10 0x34c72b14af9e62031d435a63ac430fdb9b4dc218e2dda6e505a3f84334d6a4b7a97c8f884bac3f63a3f6e6d32c9175db0c7b8f748e3a3f672394b734c2ecfeed16e69c743f94d7abf6e64e41e8fe6989b3d0d37b8f797c76b2424779e459bde4aa5)
(k 7 11 0x2f9e7272ec619d6370b3698d3798c70d5799cad32bac417d622ccf3108618fe24eb327bacc7259bc6a98e3bcff31c6e0d31f924c75d85b8fed31de54da6d523669b1c96246bb05604bdf24b7ad4d3727b4caea50f746cfe1c2596f90520a6f2fc30ebe1fc3fc8686e77580eeed2945b2905d32c15767b)))))))
(br 61
(br 93
(k 7 12 0x24f1315749e270508f9bf2759d2c93875a4f5f0cf570348a89a4b9448febe20b773175fab90e26bf23e61dd60fe5f319663ac1fbfc10d2abfec62bf1f8d8dd5761b9c30eae0ff2f2bedf15f638c65f30ec723)
(br 117
(k 6 10 0x1e66f1e74b0bcddc31542f3a58938cc49e7aa0862a85e6619bebf0531619ebe16a62aa267a995f0a182d5c8624a671512caa586bf2ee5ddfe3164548a9fca0c6c875f8982a57f570dd86e7)
(br 141
(k 6 9 0x3fc4164eb320a414fe05ea924f0519224f055c9fd661f35f1394a6be24b5f82b1d866f0829f47fab986bf11f2e4bbbfc1529d1fe595c98c77941afc4cfee7)
(br 165
(k 7 9 0x23e77d0cc1863afacc296be32ca8b15fef323e16a4b9792f24693c7cfef71111f7275980970d7ed8e46df08d0967f0be797e84b47dee1fe91b24a6192ff093d7e4a1eb5f187a8bfdf60e593d7ca8bfc939ff616484de6c7)
(k 7 13 0x414dec337c0fac7416be61c9c54d6631e377b81b90921219e724baf857e123731884b240af45cb9391fab8d171ebf9393f6be4b21c8c7d8af95f7d99c6e19c9d39ca111242ad496b36f812570bf5be4bcdf1fa8d6692c0e1b99fc379793917ee1272fbaf8cc3d59211aff7db0d8f63)))))
(br 63
(br 49
(k 7 12 0x1328dc38f9afc8c435325f0669fae71f2324975f91b7c6284e92d3214a4ecc47d5bb4c3ec7dd15e7271ce52d136f91322757172778b72fd2da62ec6f8bfa195f79d2e4f8b0939f341898df2be6fae44146fd06bf137383d6735f0e75b9df4b0f5af97cafc4da71b0e78d91b1f64254b46ebedfa19e6ff)
(k 6 10 0x1bc6fc8c3bc1fb9e864bc97c4da6bb0dfa59d61d7050b1af864922691928119d2caf9d622b5f0428febeeb40b4c55c82a831baf8f317a1c5931f9391f759bc86b3))
(br 59
(br 49
(br 93
(k 4 7 0x11a61c6d22370bf231862f856c9dded3)
(br 72
(k 7 10 0x1432f0df2721bdc2f8b18be3d1b8952b47b90d3bccf1b8f4338ae721f31b132448f98690c6188e90cde22282a1b5f2fc7cef93b4c7f91a57c7d9ce59a474b19239d6657c4e7073791d8c6e52c435fe49cb3b1becb185f8db9c56df)
(k 7 11 0x3dc3ec57e36e7a1b7c2f8894343e6362b099219512362b378af8acbf1f172ef93b4c7b88f99e4b2262e46e33c1c51ab915ce4409725e43cea2112b7159be3e2e5df27698afbfd2312b631022b246431940fb631b8ff02b938951bd8df618b1b739e46690144572435f606f6391a35be9d)))
(br 41
(k 6 9 0x52c98c4d23013e86eb24e10af5abb4e3e0ce93badfec3093b4cab917a5bae3e678b539c5ac9dbeb3077b268611f75d0ca1a3697b0dce105bbbd41724946bbda6bb)
(br 89
(k 7 9 0x1860ca71489a4699bc434fd2a8b5448df0b2d329639dbeeb4e842b4cf948a04379ce1d6c5428c93e52249c1be4f1f33da6991d613a4293c1eb27a9c7c3d69622e9d9cb3da607d4e923630bd4e89128b9c1faa52a93a48a845289d40ad5be4b)
(k 7 10 0x48c890718fb0c0d342bbc91b7cae1ce315ded31fa0423634d0aef226df13849da6ef246df2ba34335274a846e72f5468c749d2f24e132d31329399a431f8eb27c7d221f2d31eb2f1d61eb572be4f69c7d0a4b))))
(br 49
(k 7 12 0xc376d7c61be491bdc0a96ab0cce55c779878f0b9798c37cd7cc78d53e42756e2df1f05af8ac6a9050f5a8a348ea457267939092821225cd04f9c38f919d2b270f3afa3e5144ca3f2727d2c54a129c90907cc369b274a91d244468c3409274883ec9cf23d24ea9a285c923271864764ea933d5f1649c30d5220af993d5c1f28d0f993a44779f3871e87cb0d4b1517cc9c674ad7e36d3)
(br 89
(k 7 10 0x24f0507ad7c3e986f98290ca588519c548c35090ebeeb1f255e3e52dd622a21636236a9abd7cafa3a2af691532a7573ed7df3272beeb2186aa2427827add124e43843f2740a7493927ab8b9127a09f2f5af95f49c4e9624c93c4c99ea60fa1496d3)
(k 7 11 0x3e44eafc5f8bf828bf082c9ce2a118a416beb748882d7d0aeb11213ce21538ebac2debef9938f92dc4699c415d613d82d7df32748957062bd6c72f2a23f50d7c8b911ac533d7d0ad3139b188d04aa04919c9c43b52285afb1c679ee3fd8e24eeb1a71f4bd8653))))))))
(br 65
(br 93
(br 80
(br 99
(k 6 8 0x265fe5cb941ca99a0a3a47ccf1fadf918409334112ac382ba42e88f9762e33d1f3fd628e892a3ae50573e8ea0fab13f9c59249c8d05d19e30e3e8d96ade0af5)
(br 127
(k 6 10 0x1271be9391c6f86fd8e5a1bf27a595c21442c246494adf162318e699132435bee7b184151a1ccea4243bce69913bac5344cdde8a11a2428da6a144b64299a0d8c1332d77d2ee67f)
(br 57
(k 7 11 0x3ac08d296f3638b95794bbc29479123a28fd948b51de7ea94868a0d468a8d8bd8cae1faa51fb7c75892c86be2141dd0a8d4a5de0aea50ae5f0939550a247450994ad0613636f9fc3d5a629a84d8dde49c0cc3f7ad7cfeb7)
(k 6 9 0x12707edf33c2dcf28112d7692767ae45ba521ea49ddab914d9392758d870d0c3ab848e8afdb1ca40eab9468969da7505fb1ca54a7f6f8429bf6344c96876c75723d4f91a7551f32d86c9d9e57))))
(br 74
(br 95
(k 7 10 0x42ac45c98c84839b9c1cec693bb5725143fca5d63bd270fb637f99c06aed5c8548d48bc24e61fb238990922e2c61b637f83b55a6f9d5d6570ef7f8b90f63ad33310b53d9330d5687f8fa995491315234485d05faff0afc4529c3bac1fc9d625f)
(k 7 12 0x44c4c9cc08d7ac5e8a0f9446c6b9cb5feb513db19175c911759fee71fe29aab9854b3264e16ba2c9c93911b1a0aff33892b4cff37c869722b9ff272fb3c1fee95495ac720a739d2778e7226cf252ef58894bbc89b3c5a9cedf569dc3983b41a9f5be8d0be3fce539a65524a473bfc7f88bd8cc984bbc808cf42cdf60ae54a2e40a0cb5ff6373ba4ab884d8dfeef5892737d667f))
(br 76
(k 6 9 0x1fcb10733fadc246738f8ef1fe67679294356e63ab41cdbeb307c93c2b64e5f489292ef0d252868edd611a3d8fd25abb93e977324216b4d8687d33d8dfebf)
(k 7 11 0x414feff07d7f96e63ab41ff5148cc62cf2d8b98e1ce45dbe673fae41ec569cdd641482bac166ce51686ed5c83e9ec568755a95c416c6677fafc5f8be5b8f5356a23fc469aa7318e2e63e5fc8e5a698cf37c6f9fee71de6796ed31fa15dbe3bc1fb512ba362ebf56a446f87e8fedf398df1bed519ed31fee75687f0ce39dfe5d2b43f83f86345e868fd4473d9dbe24eed67a3572a5))))
(br 95
(br 78
(br 147
(br 55
(k 7 10 0x7f21a5a8dc34c9e139743b5a209d628512247d6a0bc28a0b1f3999c55ea61f353a58e92a6f96987fc75d61f3251f34d10aab8851b9d4e7490b92188eba5a647ce6ad0a9c2cce56d0b1b885be5a6105a9d5cfe067179f42bef9416ae7f39d8c55cfe55eb6c7)
(k 6 9 0xa5d7c23ee913b1c7c8b55c986d323e3e4ad0b892a043b4c38f9d47e730eb8f8c70b18dd72631d611b41828917c89ebe18c27679fc48813a357204e7fb1844c7c2d63e270c62a9123f758408fce667))
(br 111
(k 6 9 0x28b632471304046f452cec6c31321d363076d16c68d5c842cae42cdf6361cb430e8617a4ce0dfa08da2bb573090aeaf8a1c7c86e0c1fe235f9688fe3e8aeb)
(k 7 9 0x1720deb954d8c1e57247c6f22e577fd2c3a69630c569cd521734b96861a14619cdfad311f1b8ae57c4cc3486c74fe2beb13bc55d77a2b4c6995f288c12b4eb4b39877c849ed14a1a4256541a2e4c8f9832b8afc7cff4b428c31543f875114ada29cd52eb)))
(br 76
(k 7 12 0x2dc3b098923869fdfa22ee1768ff245d21ff1f568b1b8552c70fd3b5c231c3548bb1dfa7d8986f2a75fa590b4248a902638ad86b84428af9ad0b33b0ec6df14589913b2893975222dc54be58641463bf5c2d31623b56a1520875535c966e17a5a9ac5068b1f409432531f0767f8690556c5a81556a4f86c7dfeeb)
(br 74
(br 89
(k 5 7 0x1bc162f9869fc7e8fe30c86c9e3edf1ca42ccf7cb4c94876ac4fe4a63eeb)
(br 84
(k 7 11 0xffa59d65742c6388d3f92785cc437dfa37c70bb433d9eb6196b1076b7d728d3f8df34e16591be1c2468493a95c18eb1339bc948ed63e0cfe08d339ccc711146ae4428ce3b58f55ad8df34e167d0d33ae2a1a6c33fe5a444b3c15550c339dae4f1f)
(k 7 11 0x3ac2d4df4699c3e64e6f1be7599e8591522ab91be3fe83018f8c73b51516a31ddb2724e0df6385b7e62351be6780de16df31cde3f412239d8dc2df3acaf0d1170214e7633fb85fa384848219cdc363768ada16e13bcada96f9698339924369b110758aca5d60e63f18e47ce66f0925c875398f9124b913870bb58e7f2a67f8812e69a3fe164450b9b99e4eb1)))
(k 7 11 0x8e9ca0cc1fcfa6fb186b0e996c7d8673145b19023a4222b596bb572df0e17e8b974896ae5dac70ae21856d1488bb6a2214a29edcaeb12774a3e57c474a9c15d26f2deb6d30e9699d63a4d13864e2b6969cc234cadf7e8e106fb19a6895e8b91273f9f517728d33ac9ba3e85c9c0e6fd69870c764e6f1ca3f5a7170ae3aece3ac1146f630de2b99c1ac9ec146b7d5a91))))
(br 91
(br 105
(k 7 10 0x6f870e93e64f5b27289a9631c4c88bbf54329b19fc4245985f47573417b8a6a3a86ab4afa0ac323b092be2e6ce474afbd6a74193c7c4c9170ba3ac75420a17ad8c426eef70912cd322b45a97248cb543270f82e6964b0c716a575087ab1c52ae4976344cfecf)
(k 7 11 0x3d4ed0ed96ac7050a1afc3441450c34fe4354518665ad4a094b86a8b058f9cc93a3e48c3b60ab9b1828b41adc1484c8cbba0b270d55148ea5b7750bbce6f716367a3e47c47d728d2660a0fd3d69624ee53d4428f5468cc253418292ec67f24ea5c7c798be938ad09174b948ea2e4de52f5b1b3d42c7))
(br 111
(br 80
(k 6 9 0xea89b849bc9c7598615cc1939fa23ec333dc2770c37084a6c6c30c39be5cd630ca2b8460c9e3e2269d070d153b27679bc9387315d4a7f)
(k 7 11 0x60c939cc49cce19c5fcce577b99e0e6a53fd8c23b2d3f6c6a18fd358a98fb9c7c9523f83d8a9925b0b8502671521f3454ddc26f1fd2a3ac3b9d433df2444e3270bd378730e7272b9fcaaa52273297a8753e63ae14e87ab84428f654c66671522a5d622ecf709bd32b5))
(k 7 11 0xac83895dd639ac415352c7e7342a940df1f75b9c42c992181e6ae570ae1f28a4f04e922ad2bd8d136980fa71255928292d54ccb2a75fb18968853ea76967f0e94444ebe6d6414f93387cad49924a0fab54968a9d37b4e4ecf)))))
(br 63
(br 89
(br 78
(br 57
(k 7 11 0x7d9c2a114a689f6d30c13e8e1508fb1fa529f5a72f0b1af96337a461bc52a46755a8b9066cf5627d4b5f6df0a0b7d278484a90a6f15dd60eb2e90a951c562bf2361f9278f8769bc296ed5c9d47bb2d42037318f480972511011e8145eb29414b26f494809d257dd7176982be3775dcc93c7d7eb7)
(k 7 11 0xd3212bf17734c3860b1b318fb15f9ca971b3db3c5f87b91aa61eece1eca5386bedf037ad4bf219454e5a617f5324a4155237e835f8dc4c122f919f1da58869d47aae4de1bcafc960a0f75f0ea0dedf29d2d6a0cda6b7df644c21a457f2723a3356282829adc7ba15a60d21bd526fdcc1d48631c7d7eeb))
(br 74
(br 103
(k 6 9 0x15cbb8ed3ecf6b91772b8b57c892ddc3e6375f3db844155f8dc4c5f852df2b56f81f5f3570f94456aa9a0b4b2fe4b27)
(k 7 12 0x2467d95c286477707da84d321a94b24e72f1f208eb18b88144c54dfa21296bb44f68a66bf6c6709ce460cee119abd5a9270fa5ae5a737db7c898928f98d9ec165f281939d60ba33226758c6573e84515c3a8eb2b90d220eb429bc3edc2849ec2526f2396d0e3513ac37cf638b84aeb10f9176ed8492727a86be4ed7085775a04e6bf))
(br 80
(br 66
(k 7 10 0x1be67c2418d4ab90afaaf8b698bf10d536f85fd4c081babb6835f8dc4c3e8a524905162658695f33c3ec9aa54091d16e67c1573272be2be8122a5e194b9212699ee81a995350c7aa0a869db5f8dbac34eee3ee5e1093f6c72324a3ebedbe04c7b102375f893d7c7690b3a9bd231ea14a3f3eb4c849da2c4ed75afd6e73)
(k 7 9 0x2948ec6c2b87d8687cd5c9b2532c3b56e52880a9502eb19a4254a3aea61f45d9a6a58dc4c3d96e3243d9be5b9364a1bd9637ca50fa3254b1b14b45809cc1ca2d7e8f63945bbb4ea44c809a71b11d5b92789994809cd4a91))
(k 6 9 0x226671135a9136985bb4ce74524a2d6be0e689ad4c9239a71b0fa48d6a7d8b769ae49381c5f6f76487db9440b157e3ac7333d0106b69c4d4a91))))
(br 93
(br 105
(k 7 9 0x3ba84a50c5529ac748394c6b90d13abd5423bc77ae4509732505350ad54a5f2421ea77e1e522835f8d84b62f5729c4c16ef54c846bf45891ab91d22357e52ca2d8ddf0915f5bbd5421345317c9e8c94958a0b58fc14535cb9c2163a264a6d2c7d979632134b8bbbd4a73)
(br 57
(br 145
(k 6 9 0x15f2fc5157ec12be2e5095fd2c28aa57e8284c5a2a943b68a3b54ab9609cb9f05cb969a1097aa84c7af8b918a99092b14b93ba945c82c5fa557a87edfd4184a85be37c0afbb46b2da8ae450c257f63)
(br 95
(k 5 8 0xb9129b9c241a28bc763623572a90f60c51a10a370df42962330f61ecc62f5c894dce12a1)
(k 7 11 0xbea10429dd42ef16a12f50bbcbe1297a98ea118e5a9050f55bc6cff08d7ab1d426baf8cc426e6316be3fc5a8ed0ff96bd5435f6f88e8b52368b770a0d363a1c49996bfc8b88d266ee2147fa656b4b7791c1bec5117a8ae54a45c5cd7c43572df508ff0fd445fe95131af945143516fae4be12f769d4a29723f543170969fb417fa65dee7)))
(k 7 11 0x6b05fb1c6b39ec65f05aa548da84be57cafd5d7e2ceff0a0c6d6a5ce0b5f1be37e532335c4c3bd773ac325525087e964bc23b1b77ddc97badce33cff0a0d9dfeb519f058994c5484690a5b9dc46d0d7697d420b98b9dc7699a11bafbb4df5c97c3b4df5cbadce2844a50d4a9491be9573bac8688d2255250ae57e1bec51dc234a15cafc39c429daa12fc0f6ed37ea2b9b197e4663)))
(br 57
(br 95
(k 6 7 0x1d67523646dfa45dca911a25a91a0ed93d8c729d6d32fa843962e22ee95c884d7e3630e3e6bf4919763938829f5251ca4a64a76d4dd69d)
(k 7 11 0x11b2da0beb9b3d2c9190542482b45a613270d06377749c4a5ce2644c9c229a840a6e150bde460e2e517356c6e06ce25317c928a6515292fbd41f5ca0ea7d528f73aca6b969cbc69873c6c7ab4da223e8d29441473b94fa76a85721327c9879cb4c142f5295a6d1142919cec5358c3b4c4688d34d3a1ce7d3b542b904c8cd421cf638d8b18ce4ec53b8a1041477638d9bd975f))
(br 49
(k 7 12 0x3b4d12fb9c224b969a940e7a186f39cd3afc6c9257c37be4d3037bad8ae72fd0299014d734b0f8b9378b90cd1dd8aeb73885226a594da61d2b91732715b89bad7e9d047d0a5f0ed5c9e727a595f2fdd617c1ea852fce42f9174ed2da617c34458c6668a14be89b4c67c9cae3cc2131d1fa5fa5b4c44f06ebc588ea0b772871f2023b876ae4be076b9f0741898899dc3d50a5f69d7e36a1)
(k 6 9 0x24f4b22650850c6c5ac8cbe50c919278fd2ca67b11b15f8dc0523198eb29825bd4a513abf1320665f4092f3dd1b12f7e9d745c98a50aa44d4a31cbef59ca85a66b)))))
(br 61
(br 91
(k 7 11 0x1974b0f7979de2fcafa366b3dc9eeb23602fad505378b95fc7e4e414778d10f56897e3f237b9cc2d49e46c35ab4a546891a34097bb4c65f56b9d2207c8da26ef0ef4bd0da58a1bbc7ca535f8d93c50e972750aec3de3e33c30d728d172a52760ac7)
(br 111
(k 7 12 0x5ad2cfb05dd8cfd7389924e3aa756a1635dbf448880d153a8db85427705733ec625458caf413c827495b18256c6e19195c7db3c3e6821c2952c92711b1f3275dd050b5f5a81cc4aae577637399c33cce1641f6cfb18e6674a87eb9d0112a67a3e674e870be45a92a59509bc2b80e1ab95d2a8db0d278f8951137e9f42ba4576bf)
(k 6 9 0x7c82556b5f1c24e9be0a24f4b7b95f24f4b5db3c0a9d7df2674a8952be93b3c1ca910562ba55f2738d83b652951da55e267d1132ba4576bf)))
(k 7 12 0x1cc8fb4c22ea50a562bae5e050ae4e6d306e45c86ae50130ed3a58a0c04279c686eb8fb9c45e723d53723a8bd16961ee33b4c3ddc22649ba45a637b18d389b3c88865398e149c86bdccf9b8939297b99e9d928991d69d14a4749497a80bad3a3ac4b6031f4cb14fd738f91513e4869c4e11c2c540a7432d8a1cc8138a656a4b442902b9075928e32712339d76fd13766848a122b1f2371db1367b8542df))))))))

set_option maxHeartbeats 75000000 in
private theorem block4_1 : ClosedState 218 (0x2000000000000000040000800003000000000000000000000000000, 0xa020008000000000000008880000000000000000) :=
(br 59
(br 111
(br 184
(br 161
(br 81
(br 76
(k 4 7 0x62ad47aa844d8b373a0d011fec90fa3fcd29f)
(br 166
(k 5 7 0x2825ca7c12aa530d8e2d4a15c95cb797a2d41e55a5ca0e3a0ae8305e98b779ba4e4eff)
(br 46
(k 6 7 0x16ab30a2b9102414754fa0c142b12f55a8b16a568c3508bd7da4caf91fa08352945cb0c5097e4695)
(k 7 11 0x172286523249fb09245e8c62840e8b2331ce653a8a518a930e732526632f449e46144618e861949d41a18cbd080c75ce949d492ad076ae6462b48118a56bfc39d02b98e8bd0d22b8a25518a61994b08e7b29d6527109b246a55689312648d2a6573852ab45e8bd4ab9c2958b053c82e4ea8117a951a26287556a4d6a252932043f92a30d2675508b50eab92940869534af43a94a282955e95c82a7d0621))))
(br 69
(k 6 8 0xad1e42655a344fb52a0c8e84aae56248c91b3c44d8305529131132bb1d5a8d0c3528c32e60215c89d6d0b5692308348d4a5f24713172246557ab0d76a1)
(br 93
(k 7 10 0x2b8529023f1865c87f5295d06a11572b9ce48ca5318b9075368a53c8bd30ab4294811f839154aea141a54299aa48c9390c49efa535c8531aa29b0d2a3ac75b9c3b64e61c8d029f16a284be618573554a0bea530dce93)
(br 79
(k 7 9 0xac5c966431262e51a39c864143557247536433c8c51ceb90e78ebfccec10a6598954984da54ff30840acc933c8f55ac5cb9c738e77f984418b94d8eb2e6827f9e4861a210d734109549bfcceb5093936b51d88dac441ae4720a128a949b1d71b2ce314f557ca2b9a0852a4c5ca0c2d58a20d731d073b1527771058ed5dfe7f)
(k 7 11 0xa52842356aad06762b0c2e6a550b1c7d8762e452ab42b4ca5c876c13c8b12e4fe2d47a972676181d55a8308eb3c3c98d5b6363a6c0572a8fea527881a08404667f16a3f95536106b54c9011013fa84b50aae702b9fd4a61a0d26b3)))))
(br 165
(br 81
(k 7 11 0x5775c2c529722e4be17652ae473c35d614af519662bf5ff1714a5c8b92fc8c315fe25519b79190f939d6322ef5c190eb62d4529d631b152737196282b568886945722d4c94c95f0ecc71fe3ef073716a7db2d263142656a9f10d648ea5eab4c1a46bb4a9050572a972751760e45c9fcea172570572f8473490c2f911669557a9521664a646899a344d22054a5ca7d0727)
(br 89
(k 7 12 0x830b941a847598a1324f0de37126d1294bb939374dad44d849c6415527270939ba6d6a5d9b45285c92c93a0d3e3aca54c852c9c93880de66eeb49809321a7e22444f78ecdd367914a0cb2e683274f91b3ad27499367f)
(k 7 13 0x2ec9f13e23acf4d8ff2e47f9727f0b94352a2e542bb938ef12a50bae2f632364ddfe7582b486ad5373749c4d91d5a87fcdd270eb4aad4560a63fd07273fa7c21b2741aef0632c2b486a0d77172b656cde3d4638b565bfd072724e19536136528ac2189b344e715ad4c736979444f245cdec6930be5c87a876ae5420c1939eab952a0d7614a5cddc0a71b529113dced5cc9d3f23)))
(br 155
(k 6 8 0x5eaccbb9ce45cbbc9d875b09f93ad60ffa8ca4739fe4dc46c6fb052b2d8630d3e265660caa12c63aee68d2c675927619bc68b9d271b101475267596b2be8ca4d1713)
(br 147
(k 6 9 0xc1a2683094b2745aa8f5b0c8c7d9231ea85d06c20f93f69b0b989230f960e47599ed8c436461bc28f06fb31663a53239cd6c1eeb324d962cabb8982e71745051a665256e1a252f55ccf6475f)
(k 7 11 0x1d683c1ae61d6a3216c309b6184a5d75142d4741adc7c1fb41436ee2e444e16c70509fdfabb077d05eaa3b79612c258572f515bbcaab511f276c2c5849898ac7a0862a62c79c8529ccc30e661a54cb11631d7713a2bf6ae584c7cc4c598bb7ac2aad1430d13162619ce5227cadb0e1a2843d5768d5ccf6bf23)))))
(br 144
(br 128
(k 5 8 0x30cb38d94f132344b3b0d16875f0a5bae165cd4b8d8b93a6874d14a315ce26ea1a960b1d)
(br 142
(k 7 10 0x151bb89348ede0cf32cbe932ef23aad2c2ce964a5458984fbbc7cd46474f165a59555141d2389d52628c93b7d2d8a77cdc5b449dae5215556be4b6906f5a88416ef6d20c469362e546e71a22b5f220deab511651c8edf43)
(k 7 10 0x50ca7a868312957e86e72272315fa1846d7d23a7c6c5c84a69f434187ad6e476f08d3a57215b91ddcadd3dea29b4375d2c5d93607fa6d6a7d6587fcc50d568ff41450d870d628bb14acb1f2ad07fbad465db171ac91092b6867f959296a1be61618689cde222368fd143d627371571135ad7c739322d6bf6d23993439490901fd33317ca9444dd2c316a5de861771356c5a8a35095b45afbd64755)))
(br 179
(br 161
(k 7 11 0x10d3fc8cd2c98a8c3fc6673b142a2ff8ca820c92eefae70b95d99e1363b739fe8394d8c414e7a0820d5a9b2bec32c6e744e533920a1ff5f4168215aff8cc042d5720b946e45391ea639053e5ff510499362d546337fdbe9626c10d3652c9bb798ecf1722e43e9f08ccc47cc055a5cbfd0654474880a058a68c1420546425262db514dca4344b34eaf5cf1d)
(k 7 11 0x15f3276b0fd1ea82d463a2ecafa34fd80d045dae7391fe6591d5cd465985bdd2147517fd34142eb4187f216832f242cfdbed6d465bd6741b1d2c9c91d516ae26c5149cd05cea3ad823b418ba8c2731775936b7ace971f17624cada8c59c4cde3061865cac341b1c2c759835dc4d0628d3910b5194d0fe3fe17414fd8df6217554745de3ab315117ab09ff79a095ba6d8e9727))
(br 139
(br 93
(k 6 9 0x75d5c2e6a2284528e3617e8636de55c6294341b1bf6b62e4f528afdafc8c434a52e44bb1885a0c4982ac350624d67870b30f85741dddd74b)
(k 7 10 0x11d0c9568ad19256ddd1a1639ba96ad8e93914b9bc75964dd86931063ad2630c4187344cfe9d14a41a646185acddd6939c8b6d44182759ba4e3ab32462b6eb3fe9648c689ff4b11fa5c743f55ac9418bbd6c222b9324feadc8c5be6e5e9732b6b0dbe9a5b6be4dcb7d851d1d6c9d689cc149cc74749ff4dc2d2ec6a3))
(br 134
(br 194
(k 7 10 0x4dc93977a1859cde23652a264a235f0a1b2931425922a37d0f23fd9465ab6445733d1ea5cd2c2e62345b194542468bd6ab232b656cbed8e4e56cc14467a56c15af5b1bee6e2ccf52c226ca123861ad451e0d07391fe5c9eaad0e749874a0d42bb0c5848ad7fb268729)
(br 199
(k 7 11 0x21694d6c2aa832529e95985beec7272b2af939a7c6c2eeca2e44f976f59e8afa235520aaf8c317ab9b2d8e8b231ce8cabe2c2c92caa8d5646146991ea7fa4c324bbb78758bd51a0c24d42bbc19042744d93a51a04a1b087eacaa3a89d484824dcea3b0d7e5343)
(k 6 8 0x4154220aa14a9ec82a7c618c3a19ce931420a37fd2e22c92caac965132f91eb29a88565f2cf21691a649b965357232950866be419abd15a99a1ca5a355)))
(br 124
(br 194
(k 7 12 0xb356ca8cdcb1c9c56e4f0b1313f63a4749b9ff6393851b1e3f4b17632d861ea7fa1693d2c56a9b37498474ca534b1d7e4b2759c6c514689667d7e8a88b7ac74f9495c9f2f2a895598d7d4a16aef2b653d5b5dc9dea2cc94a16cb61c8c8e9fe21391508ff0a54195b299e866976ef142b312aad988c1a9b511ff3117661d05ea27cbb083599760b352996c6371065d87120d664b0b1ca4ae4fc9da343)
(k 7 11 0x15b29e85c9c2cebe2cc6196647a7c6c2cdea6195f1fa5687ed15a35b09f4ca55622533d2b661a3b453ec8c25466b456a4056631c41b343d63e8ea6d5a2b4609c49196315a9b94d6c27e4695588be901b2d448e856996037923b29129aa95f80a64a88ef94e24fa285512b64f1eb41a687da84809824aab5ff43))
(k 6 10 0x16a9314210b37a0cad5aa8c32452ae4a0ad4a096a294813457251a687b294ea2b43cad5329f0a385885d2c50a2294d7c8e3a4a11cca78294aea1a1ca506bb)))))))
(br 93
(br 115
(br 63
(k 7 9 0x25d8e12e31431474b6688bd2c25d0e12ef1c652ce61cc7e8b51f52b140fc7114e9628697a4ca52f95b0d33bca74b0c624e364146325d0eee177a0d0c51cbdd628c829745f14ae314a4354615b49a8cfb1719a27daa52c242be734f8931c67351ad6c6b9)
(br 39
(k 5 8 0x832cc41877b14ad48882b1516a50ae3357256a8c25215b772fd0dde173432428bd2e5e93)
(k 7 11 0x4bc4bd162e42cf63a1cbd265f083528b90e63d8c69551bbc22e5e15a2958a8b2f82b4a1a5546637794b166eb0c53ad3d3e1f0c54583d95a910c695186a31664a8fc18c3f4892a1f8f8a59cc20d4a2e418e861969695518dddf6f075c7eb62542125adc4a0d7ec6ef090ae6ee4155fb18b975a7e8630ca1bacbd8939095b8bd8e5e67)))
(br 65
(br 119
(k 6 9 0x2845694329129a7ac727079508668f244d5729ec1c9caea1949092132986d0c3a52a334669e5420a5b1c5ce63ad0b14285c5e1b4b)
(br 103
(k 6 10 0xcd7c82bab5eb5715ac708edbc2863aeda18b7bd43fd0ec606c285230ddbc5688b50b1e9e5f1a22b476ae54a52c2343a4ba33ac5ea2b69f234a9cc53ef628419d635f05c965db4353edf13)
(k 7 10 0x186a115a1d542550498ea71509fc93838a85871f03a95c145ea7331d422866394b39874d0d5b938c707e73af81d5eb2931c48cae2947e73a7a84fe028a34e652d8e14f2987e730f50fb0ede0c7a1ba4f593a863eb7)))
(br 105
(k 6 9 0x47c8f814ce689bd43d51a913fa842e52a22e9111d8da4d5a15c3d61a8d9f47aa441edeab950b3c8b9270730ee9f1b4988d1c446a2c0713d69f8b8da4d42ef)
(br 145
(br 79
(br 70
(k 7 8 0x38c719f4ed039d7e4ed10fe1d64f4f0d12e8ce1c67d14f7a9cde7411720575b9ccfe2dc71524b993a443cc339f4e60863b3075f939630f5b19cf0e10c67949799ce9e173050e21d5aaf50457eb8d8757)
(k 7 9 0x619d2951a276a443161a315c6c91a24f5da0e27933c3a5867ac152ab51c6618c5186712165d398c50ed5c9ec769c5220e273408b91724892a57172388714885d56d2a739383083f5b8649da3f389ccfea1))
(k 6 8 0xc928430cbe951fa2b54a2b65e8b0b93154a509fc5296a13c7aa0222d5aa546871b0c399fc3a84f15cf618cfe9150adc0e6b94a9512dd425988d294a10f54694a50d3d16cf))
(br 35
(br 175
(k 7 11 0x2d438cf91eddea10b9529422b5771ed9e31446586416363b51b93ae53e173571da07b89d5d431b77a4c5285cc9d3e126ef20a9f5a81278752bbc7328628c2e9ee9a28c7b7aae42c4e22eb1d42286c764a5424cfe3cc345430567822f19529428b1728da4dde1da282ed49ae44268661b8d3e8d)
(br 165
(k 6 9 0x4ab3c1729f1cca34a8cf49ad47791f29e79a7c52bbccf4a85ca7c1fe9ecf49a843cd3e8f849d3c2b46a736782b8c7433cdde8d)
(k 7 9 0x8e8a1a0ddc28b4d5a96442d3e13f57adc7c05095ddf578985ed0449ca51f142c70bda0a3a1df4d50dde374f186799de3bc284fe9f18c2f6828e94118f65c7d3e361d61731dbbbbc618d52e6eea0a7eae0c333a9e9f1a224cf3a7b3c535410e384c75420a3bbd950b5abbec743)))
(k 6 9 0x18ab70b393a7c1e6ef4586abcc799cd3e3151f0e69f82a3427d8a24566c910d525221e68b638f30a38d99451ae445eb67302a98d46817786110c3ce9e531e62ce361e72f3f8f3939cd3ea1))))))
(br 147
(br 79
(br 57
(br 121
(k 5 9 0x4dc0ed1ac51f63ec314d1528fb568ed1a3fd375654228a7f47d06c1)
(br 130
(k 6 8 0x2dc3ed22b301b582a1488418ff7dd8c5c98b4ba0a941c56a1d2c30bac1508e94956618676a44e910659e97415c9e4245f24dd8f1d24ddf34fb18508b74690d536a2910f7b0d06e2d1)
(k 7 11 0x445ee7cd2c849a2ab85cc247bb0d23230add2c833eec63b47dba46485ba9542916185c8d529522a115ac90e9a587ad04e984ad64632452a0c2e51a184c528ad1509927f0ba3e8fb1f74b18ac30e9a5c8d1a2b74b3ed26b51922dc5f5083eee337628a11aa795ca44a34d0fe858a161871598adcbc50ab72342eaa3ed23122f71623fe970b7e8c114259b0c10d5a59b24f21eab71227abec3fa85a299)))
(br 81
(k 7 11 0xc51da3d031522752bbf43e5e64cb4412a812e5a30515a25532305e63450d14a2e52b71829e4274a5599055c99629447e0ab96081a3055ca547f972ad308769d50566a0c6294a0b9b89e45ca1a1d27cd5e6ed18286920ab90335cb0c164815ca94d1308d114a415a20d0c24be167b16252bfd9ab51fe3e61a187714360a31532c9)
(br 63
(k 7 13 0xb946c8c798a52844a9dec511acb919ac20b1b2385aba55b1222554a1c573430d12e2795c8c10064c2ed52ae542304f912a5cba56a47a597105358bcdf6930ea79a46223251f2b5af85aae5d213a0fa5aa749b2513acb0535a8b8d2e0ab9a087d3ecc9172a148acc5299a296c23ac77b361a20a7924620b4176d3cb18749e6475f5c8cb334b52e5fe83)
(k 6 9 0x61c2ccb94e88fd0d82830c12e50660d265251f59d2c0a6b948bdc3da6e173234dc86758b926eafacc5684166e935ca3461892c15662cc93216cd3a66e3dc55e930b91ad63667))))
(br 91
(br 63
(k 7 11 0x992261cc5cab68998d429112579a3e0f3bda1a632be799cd4217250cb350a44674b1322656f2de292f3afc24488299d4913e8294e6e54cd3d422643ccfa6b132489e6734687514ae55ac8c688b94694643486b453214a46864468da730e30aa73468e30aa494da7352b444c89946b1d4283)
(br 143
(k 6 8 0x2865ae9683038d863f419cc07d50d7d2262d5b52cde15c6f2e45aa8506a31290d1b8ce482a9f1b14185a3b4b7a9e6d3)
(k 7 10 0x1c69d04348a0c218914c8b34eb4c4a4345eb39ad850a45c6a30f53cce61e6835187312341a8ede12241b4c475eaa3132244c734d422654643ad82cd3a6b10c10c56b4d3a0a1ada4506c71ea79923b788ebd6b6a337d3c1da3aa454656c48a8685d2c3d47ca854723278add24c70a18e8adbb47548a8cdf2f)))
(br 99
(br 81
(k 7 10 0xa5c2c3ed2260d0652ebe1ea495f2a19793c7d92a52d06af83ed2a17a554195e9e5f15a3e4f35083ce47295bc7ad6c298f5ada4e9e236ada4ca0a12e3af9bc1bdd20a66f23e83252d3a0a122c658ecf290a1a48a4c36c76f2831f1297ac2df6ff)
(k 7 10 0x37d8d0d07123ae937b4c4bc6f7a87a9ca517481be0ae960a841fe731c67fb18e58d83fd8c663fc608c176a34a11dab18ce969ba9472906129369bdc665841bb474b4d722947f1cc3ea745ca0c419aa4c93d42b1))
(k 7 10 0x183a795b978a1246c93cebea329652ca314241bce9e297875ac52d237b978e552c64c8c4e9c6f3afacc1cec64194b02063b295c8399fd82a12523a982236935c95b5c4a5c2448d29b2c357ad307c9663a568a1a4ca53a8955e848e5f394cad546ef))))
(br 102
(br 99
(k 7 12 0x2b4a52263154b050ad15b4da1bec1e6f51e6ff58885bfca52655aa117a11a8b3b5723e442e86fb56a6c2063e0c929a3abed5a29af550ac4bdaa8c5232831eac910930deaa19495915ac952a8c5c81ac7da7b2c2764a76ae479b160ab7)
(br 123
(k 7 8 0x25e799860bd4c95b4367a6c2469e3ec7b4d8a11d639a741e4e29b3facc5991107b88dc56a30c76a22eb1055090673688b5237371fc1fa6e1989b419cd4a136b130c1cd0615ac91cdb44c9373391f1623939d5c4dcce4ca44f29f)
(br 117
(k 6 11 0x2d42f1feb62f448ce51d8f8ff09b40ce57256a8c5a89b9cf5b27939314feb70a193d6a284b551bbc07b90cbe1623f43286e733851ae4b33f885c743786f85c6c475362964069b6785c7eae9f)
(br 141
(k 7 10 0x61861d7d6a1feb520b5f39e8617cc39ba7c5b93235499488ce52c5a8b92d51a33ab84fa4566730cf119779876f5ba2c3b4b9b44b35b9423444dc56d2e16ef15f4dcce3bca888190c2eae9f5a89f0e6ef1a25c9fe1bd2c2e4c37fd0dcea3)
(k 7 10 0x41c2c30c3e56aff85cdc648c314aff5ad0c052a7e3b435abbc1fc1a291b79be0a1fd6a2d45aa941fd6ad11062e56aed3cd3e2845287fd3427cff2faaad5de42d1f28642c7d95ec76f0ff85863178dc5e84f9cda22d47fc749f13e515c9fdcf4b)))))
(br 156
(br 21
(br 99
(k 7 10 0x244226b94e92944d229328c49889ae4df250a35c85882ca9572932862e6469b46bb43d69e245fe1fea512334d9ead4dbec2446285944d729d3ecde4dd230cf91d5c3d4ff7ed2da644c32cb9bb936ed1fefb1a634d9e34c2e5ea74c4e0a18aa579d3d1a2343ed5f12337283796083f56a945c8ad52ac5428b)
(br 123
(k 5 6 0x931da2b5f69b1368b11a51a7c7a89f469921625ca8d427f)
(br 117
(k 5 8 0x918facc56c2e4ea9127852ae4fea32b639cfeb70769fd823cda29f)
(br 105
(k 6 7 0x14f5c9fea30a5bfc47e9e6fb7a6c828e55c86f17dea1734f27adc509722791b1eb5b4989159891c94274ffa5bed36cf)
(k 7 12 0x13a4f4dad448936a116a9f21a1a36d5245be9f378e8399376f0e63b5373153d720ea5eab41fd6ab97fb9c6496b57065d2c2e582a1464a18b1d0e96294739b8a1abe7f238f937a359e3b43fa4ca15988999e8b0f93d4e61ce962d4a1a79fd6e3443fe869bad43fe96af8a1141a5abeb5a79fd3f1b)))))
(br 30
(br 81
(br 115
(k 6 9 0x1230ef1ccc39b8b93fc5cb0e871b06f4d92234d2621abd2e42e646a59889b344528ed3aae63a2b4b97fd2c4949ba95a22f45ea44a1a3e20d66a55c88bc455aeb)
(k 7 13 0x14f1ea2e3415cd7ca4cbc3debe28220e53432b861a865e07bafa0c1eb4130ebe5f122204e62558630ca1978be3e314f51a653e52b91224ab0cde0df41143af9a6c309bb78ad8594b8fbedfec718630cf5af8b931d061d65caf49d6989927494932c550adc2f66e30494932c5508c123640ae492a1a34525aa8b93ad8abd69bbc2aec109529632d1418ad20a61a95929f))
(br 99
(k 6 9 0x6f3b461a845c9866487f30c9950a9424c8ec8c61d8c735287aa3420a71488cec35c8ff3dc4a53167a22fb56a6c4c9051eb5f928a5415da1060757aa851a6d1da52a4586b7)
(br 105
(k 6 11 0xff569175cb3c3bc3d4ffa09f6911929d5684e9bcc35ca6c48ebe47dce2443d6aa89a759eb307ac7c3e1729d2783d51aa11665ca74feb7)
(k 7 11 0xcf5c93e8d068a953e1229f5085c95acf30c42d2233a7d1a7313e48c919cd6e2beb77389f0e2b31ca7c9eab7509fc8d82359eb9106b339859c6c2e4b31da9b6793e4304dab4b3679052e4994f9cd22196b92364d89f32ce6b33fbdc1b8ef2dc9e2b62de964f55ce6166e714373a7cce27c4fd5cab9cc52d2f598adcbd6e4f488a0d0d4b23f6719273cbcfeeb))))
(br 39
(br 99
(k 7 10 0x9d0c346a444c9fc3154a2269d0b2a55c8c324a61b049950a4c89a4638c98c8ce644c61c8c7ddeda62342e51a41bb4698ad418ad7fa66969b23e618619d5ea3edfe3d48298a186752b5eb711f70d9487a9368324c9918a568c47f9369d7e94aa3)
(br 123
(k 5 6 0x1725ea6c599725bca598a3acf0b16589932d3632c4e8bd4d9c5667f)
(br 117
(k 5 9 0x2b4a594b21a569735b51c7c28eb72f2b6b726e44d6e09962a8424e6ed32221268168ad546ef)
(br 105
(k 6 9 0xc33d49491315af5276de8fd6caf88b9f6cfbd88b9f6cfb7cdc2ccef8995b1661df6faca5313bd87f2e6930bb9fdeab78dd3c5a99e5dc8dd3d6e093a7b9d723f45ca8dfe48ccf1fe91bf5374b)
(k 7 11 0xb9304858ffa1ad410d72a6d6a3d4fd122d15084ca847a90b7f9a2b57783454a244935cd3c0d2c13a97a126b55cbfdcf4b052ae4ad30c0e661dbccf459233fadd1a2e4c117259b3c2044ea454624aa51a2f53fadd421161cd5f3fadc30da22443fe86935ca8dcf1b)))))
(br 57
(br 141
(k 7 11 0xc37ccc4aaa92b0bd45a96e3e48b94d5ac754634d1d6785b942910c34696a67306286e6f74fcdc47d7218b050d6a106e27cfeb523e3e55a2dcc35054230d1a47af862c1428dde4fa84329d2b59b8930b93d56e7f69d3c2dccfb98678feb72d59633d6613273a8c67acc5e1a6912585b8d15c8a5345422be335a8116ee53739fc50bdd3f4b)
(br 145
(k 7 11 0x20a8d3f451936328d13b5220fe652458e31c88ae5a6314d12be3b6de9b1dac722276ae696172cf0b976b1c5c5fb610a563b8eaf311de56c8fd2c8299f7d157bc979ad94b98dbd727185cbb452b0d8f1d16631905506ce16e6307f5b99f67b787691ad11eea55c8688efa0b4cabbde52f5)
(br 155
(k 7 12 0x679fe34ede19ec70ed20a45de63b57bd89f4c430def1d3aee70b18e699f76314f6190b2b3257a8bca9ea103dd3e77d36f2a7b163a1a2ef75d6c27cef32cc95198323b6f6986788ea2ecfb7b4c265de55d3ea30b167b1c8221b2f535251fe75c5ef25c54d2e31d1de34dceb92aeff8890b13e53c41acd9f8317da4cbdef4b)
(k 7 10 0x34c33d4f5c9fe1fd1d3fd4675d2c27d861d68334e161295ca0d5f3ec799294db4eb63acb711d7a936d30b12df1d6990d75acc7387fa653e2e28bd0463d36f213eb539ebea3a5c7c2bf63238526be7dd6dee75875c5c27de60ed8fa649f3cd477b1f23a5da56c2cea36d8ed26972f))))
(br 81
(k 7 9 0x1573074f17246e9e20d375f2932f0d36181195c5a9fa33378993acfeb714223a7faf5a62550d15aa19485abd4b91022d57aeb68bbc30dee3cda224440ad54a9f0a52d448ab5fe10ba5dbcde2b492af4b5779230ef9b8c33fe871b2b64f9437fbacce2947f87149ae45e81d3a8bd3248319a6cfee7)
(br 105
(k 7 11 0x26c5b9361eacfab89308fd6dce9b33ad412ab90955caf43fcb9a09f6ad4d90133d6647d6e911860cf5cc8c3fcd633c66162ad2bcdd362656e8b0b55085aa856e122755983f1cf1f01d4e2335cc8d367f)
(k 7 11 0x9f03155f3da053e3bc4648e33ddf4349ad433d4218ac373a2c8993e27cb30ff27cb3a1a4d6a0b52959e2d172529b5427f09f19e59d3c50a6cc3218b929f1b3f83799e5f19e9b30d16f70d13154a0678fb9d665b8b539c50dce6719268883739fd3eeb)))))))
(br 165
(br 57
(br 79
(k 7 10 0x25f0b21616ac50a70b518778cc67a17238dd5c5c895172a5345062e2198ac0eca2555a9922e4c11e664cbdd618a3b5732301919ad40d55287d66a10a6e78d9fc5c91a649d62e44c9d7413f8414e2b90c538acd22f7)
(br 91
(k 7 13 0x2863a7f032a45a6b321624402599522b369b3c245de1fb78074c8e9e8d4db3d8e28469865ad4b29d1323d4e78d86ac5da6913fd8c5c9a21fd6a132cf08d509fda61da4cc7c4c9fc1728d4d95acf63a0c15ad3a294f2958e1427f8b8ef33e6ef3)
(k 7 12 0x172cf19f2319e0fd432f076916649621337356d432f63834e3a52ae4729a6b507cad6364448d2aa8bc75a6ad67a4c1f9321f6ad678a6bfe3e2b45cb1e4623acf0e73f8ad162fd67c8c7285f0aecf568cf1eaa55cb1ec69b101324fe0fed12e45e0a19793c2b8578f97c7dbfd8e2d43fb047396aa503ea84833f96a9977a8c658488d33ac5f1f7392f26c2656b1b08ea455a424f54cb4d9eb3)))
(br 39
(br 77
(k 7 11 0x47cb516abd1fe48549a7c1452b3c3164650941828a1aaa4469a825ad6a25eff3aeaa1d23f11669af4cf8eab453d461a71f29e24d32ff63937246c7116d367b949298e34ddec90ed4958e13279598cf47c678ad77c8c3be46fd6992c2aad315551c8dde4142baf41e572ed2be7fa658e11d3c899b2d0d2317256bdc2b4999bb4d9e83)
(k 7 12 0x5269e172d305aab4fd69bfd9e132b13145894a484e55c8dc395724c8cb2c41427972ae682ff63a4c13ad33d916b719e34cf7a78498bd5de9226e91bdcbdd6b3077ae6be2456e31c3d4ca5cbbeee3f4a50718e8a556966e73bc52834e3e498bdce778dc6383aa456e5fa7873cbc436aaef7587e9a69325e9911b525fb4116fa6bec7990baabbc498933a97a075137c59f526d31ca24e9f9b5cb9dfea3))
(br 48
(br 81
(k 7 10 0x85bbc1a6b97f83fe176f3785c8b917d6c7585fb7c2dde3717745eb68590b3bc3bd6a2d43352bfd3f571fe50869bfde63cd6e3447f8a54dae45e850d4b052f57301325ce39d0d20ab91fa3ed4a2e462a94a632c77ae4c51dbfd3e7f)
(k 7 12 0xb323a1054f9e5fe23b431729f199ce93050b3d268b13e2927e8fecf1fa3ccfeb3a78a113eb52468b0b980a3a7f4dbdc8f859a7d222162165984cb053679a1a7eae16a9f7b86e10541ae4b70b925e1f50accfeeb1723fdfa2e46795a9101bb3d22995987f5b8ff0ff56c443fd1d9bbf449a3e47ede5bd1f3fb9d36d3))
(br 81
(k 7 11 0x53d1f0bd2e5363ecb97fdbc5c91f0b985dbcde324b9178dc3b5363ada21da752943ada3015c9fc978e71063b43abd5225fb78993acfeb705b92f758e75c8beb63143fdcebd858a50ff45cd273af4feef12f858c50de3cae47f9d6c9ab873bfcfe9f0b924a568b91bd3cde1832bd3c295225b8f50669b41c7cbe3cd0525e9902e5271b3791f4cd04446de2b616082d3dcb418fbedfec7)
(br 63
(k 6 11 0x3149b1960e2d33b53624cf71ee355d7711d7634fae413a50b4c2471d3d5424c97ceb3185c9aaa1132c741adc32e361e75f7b8f74d8494505aa1f50cbdd6b3)
(k 7 11 0x9b9674f056cdd9e4fa6c13eb3106ef85a3e23a8fa7eae1729f7b86eeb1664d826d9e43ab87aab456ae45c8cf56a6c5be3e1eaad22f1d67accb74e8b90bda29eaad073c7c73a9f2356838c25729b09bb791b17a991eaad67acc6783eb748b4c0acbe0a5a0bfc294715c8dd2624cbb8fad305cc8e3e1418fd7cbe2b59e3723e15c76863919a6504b717a5741c7cbe0f31f23efb7f87d36c7))))))
(br 57
(br 141
(k 5 8 0x51986918cf2cda757090c056e28dde0f568972b769d3c2dc42d4a3d5f21a2598ea8dde58d9f37)
(k 7 11 0x42c3d66e2dc5ccde161de33c59d9f4fb1a6c33d72b319e2cc4eae4feb791b4c858a39182b5372367bdc3fd5b7da5e2532f0222ad4dd8df6cf9b856972cf1fa8e86aba61233c9b1321c6a152c044688d52ae6634d0fd4a4ae29e572de3e5365e2e4266f2b73fd04728ad31484c36b6243631d31d16e459dae55cd1646c7))
(k 7 11 0x42d4323ab50a7c04990dea35b848dca7f28d6a48c2457261a2c173370f5a1c8ddea3508b728616aff56a3aa373c6c5259e39e3e344adcf42e4e70b94dbbeb74191844d6a26e9acf9b849c752311d89a6c2cc9b35a3e136599ae26e712615a914d88eca51646c59c4c2cdfb313fb3c5c8918dade9ed3146101afc8d3622c1629945a6d9ef7))))))))
(br 63
(br 151
(br 164
(br 165
(br 121
(k 5 8 0x3fcc73eb2c749f65a99231dea9519a335fe09165a4c2c59649ca69f6aa8449daab3)
(br 175
(k 5 8 0x76ae4939d6bf1d6b30c77a8eb0d5beaa2f5c6b245a9eb3928b01)
(k 7 11 0x6356d127aabb44e55576e2464a7280df45cd6faad6456d425f88fdb4acdcc7f9f76baaa739521a6991d5c847536e7202ef518adc74c993874a543a63ab90a3779729b0d375acf360b574a54b35daf41663b5371db787a9f22eddb55404b7839dbeb31da29390b3769d27ac75721d3231ea5cb4d8ecf1da75859bd5923b6725b5731d2d312275ace3b17)))
(br 147
(k 7 10 0xb7af97f1319bb481fdeebe0e6a105094ce6b92eccbb3c8ca88e35d821a2445ad34aabbb7afd274301cefa1ac84a96f7230a191aec7e21251c8d963ec5be9aafde5771928eac2424fbb78e953cfba8df5275b)
(k 7 10 0x11339c4751fa183ebb626bf09322cde50d135f822cde5fc4c508e9325362ed7f23bdb1c7a9f28e839d3cff1d3135d84dc744d97efb1ea7fc2c395762ed6a9cc4eded30f32cd3e3d592738a1b9c72afd769cbac48e3a2cc4dd0cfb7a8a123a2f647012e626cde2ce46f3668bbd6e72f7)))
(br 179
(br 147
(k 6 10 0x9185a8c92d52a2d5721ac5350c8d3e3f17e7d89cd0476961505eb6391b2c71a2634458d3f0b44cde7d8658f5a6d8c8e90d2f874d346e0952188f6363d0d7e93)
(k 7 11 0x42cff44c0ed31d0d7218e1210d3191d1bd0dce0b931afc358cf599cc3b6e65f91d8c39a265f89b44e46534a6a6c5154313bd8142a92197e9b0929be16919cec6c72161febb7292329f139c85dc2ec61617a97c29b0991a6c7dbfc5467313b7b4c50d3e28258efa7fce5a647d7e34c2e56f1350c8a8d14557a8bd8dceeb))
(br 144
(br 165
(k 7 12 0x5943a5ab5b05abbd3659b24f3196404ff2aa2f6ca8bc75d2405ea79b1c7f85abbec6648f919ef58e8a6bbc26d7ae7808a12cde6a305ca853e0c959a7e3e24a5cb55263151d04daf5470173bac235726281ce997f84cbfcfac5093a1a1a7fa8416ae749ae4be1ce698d331c69946ff3eb14928c580a84405de354b574a2eb9298509cc5aae4eb5f85096a7324d66bb)
(k 7 11 0x4245097f450f5add04126ff26ec6474f57baa44d87fa85163247fa86c610150a7c58e8a6f39dd6cd2b6a194f0e675d6c6297242d424c9d745bd85f9ce731435fa47773fede0b391835deda63f2b69324aa78f384dcc2db093aeb692d042fc76718508fd733589359d14424c62e5262e5414256b73d0ec6bb))
(br 189
(br 165
(k 7 12 0x2b34f123c59ab5b0e79ca0234de6444528bb33ee6b324e73c8c59976f3c38f32cc79b2e9f611763ec3ad6e5d94da61725f0eb5b94d47172b63cd9648c3d6a224b23acd7e3ef904dbfe222e41df6129bfd761eabe873b34f5aca8c7a8ef7fb4e730d)
(br 166
(k 6 11 0xb1dcc4544d99649ca52ef0f8d0b992b945dae717b1d8432e527dd3c3cc77c8c5d9614db4c7e3cd961d2c718a5f176519a663d3c729a65d9cee75b)
(k 7 10 0xafd847a9cb5b094df63a476b60f594b4df618e6f1d24a5ead389d3c2ece589ad648c75966bbb182ed73130e589dac91d8ea24a4fb2be2eda713a78778f348d3e1ded34d8fc79b2c406263af4eb7b9eb73d1f62eda6166e5899135cc166e589d86be1e6fb2be1ca6f639a713a78a12fc75b3477892c8cd619e7359aeec745)))
(br 139
(k 7 11 0xa5d8d7ed30b9b19422e5c689b1c3be96899d6b30ebb182e6db1d32696a30b92722ee7b130e65dd6ede1a7611eb253bcbc8f5b0c2c3f4f53797e5dd6ec65855b2dce77589cde4a0ab235473436f3252b23d63ea8d3c5daa231c5dae6835b0b1aee22445d63cdea47d6f84d8697ad07ad6c63d34adcf6de142a0d6dd61ea5f966c90e9b696da8c74284b377bce9799)
(k 7 11 0x56d430ff88d2c50ede56cbf9387faf696bb2ca3d6b219f597c83ee4f4394d5450ec23fe22e5109609432b6a1c9d4bb0817b61a5d6417ec7a1ca415ba5d664e3e56a9f2b24a58252c39e8650d59c3ca6c2c9b1848b55597294f0cd3fefa1a2cd192f5acd2e73a3))))))
(br 161
(br 179
(br 185
(k 7 12 0x296b70f75b88e475011eeb92ba8c2de3a91aec3bd065b8b9282ef37eef630bb5c8572ed8e47696222a323a4047ac748ed15724461a4458f4bbb80daec9311576882ae511a08bcd14d58eddec65f23a1728352d3e58d8e083a6d8d1d1de509735714da08b98882e5be5f20e3b4b51bfc5f85fddcff82859b24bf888bb37cd53fe3aeb)
(br 115
(k 6 12 0x7529a6c5c8c5106b97fa7c19ab94f97eeb14a1bf295c866c446f89311da5c2c4fb7ca64244fb7d06b97f866abeb975898a3ae90ed5eae536a321252d098e8296938ed8cbe2fdd6bb)
(br 171
(k 7 10 0x74c7494d3d1324ebf1361eb1da5c2c2022e6236d5048497371c48888b994d3c31e5341be84769e8491d6fd944ca0b41a5bfc899364a69e5f854463b9707274f91d12a5cd3c16572a5474ae69e254b976c9d9f23)
(br 31
(br 125
(k 4 6 0x26c508a5ac6b94db1c6f90548e4e9f)
(br 65
(k 7 11 0xbb1763ad3eb909f75acc195a224e9f5c833dbf1313eeb59d846884ebad661ee8b3449cac6ed5cd2c9b0688715ca7e4e2cc38a7dbe294b95dad45d8d559b2491a3a48c4252218e821f052ade4e475095d95cff2a86fc4ceb3fe16a1)
(k 6 10 0xdf1eeb5226a11667b850acdd6470a626cb364849c76ae63a531d6b350863a6c49d422856e4f94cb193675acc661367fad43fe3aa123d2c2ee261da3b63b4b4d86b1de35a7c71aee4f23)))
(k 7 12 0x26cf72724724e0c95e95d363245718e31cf2ff14a939fe9f29816a755ca94be49ccf3fc3fe3a5d89b3fd3eb517633c52bfe3aa123d2c17aff6f8bd0ecff938bd3fc2f5fedf1fe5cb1ec63fc7fb3c5bcd53fe3adf3dc8e972c7a5863d7ca7893ca5de57172173271d85c94d8ecf5da0c0f2ff93927252ff9c9cafb2ee10bb1aecbe1734b23adf4d8218b931dde4ebf)))))
(br 144
(br 111
(br 142
(k 6 8 0x40480d5431cb9b58e731cb9b6d445ddea2275591dbc4d93e5ac599a283498e90a35c97ee74f1aa27c5193e835c8930795c92e9e22ca511a93898e939d3757)
(k 7 11 0xe71665cbac2e682ab905afa6c9195ba68b8c8c6ad34528b531d320aea518e9923ca507551eaa696b30a44eeb5f307571ea57e2660d8b16dbe521de5c8b93d4bf7744cbbabe57e96ebb894f5dd5f1d24a5237ac6c5c9237a97757dd74b24648e9f6fc6aec1d75b62850a7c75afddec90eb8da9b01))
(br 93
(br 167
(k 6 9 0x1322f02f63b57bb867d445ed069624cb3af91c19ef53bd6a1eb292e47ab1d42832be2dede29aa1252b916f6fb99415deaf23)
(k 7 10 0xeb0b5a5a263449f758d11729f22264c588b984e1652b5b1d7caf8f5a0850ad485abeb91b95f89d5c5fabe3442e6d70d2be2fd2628c9628450a94778498edceb91bad6c657c84c8e276f1ea2e6225be460f3abbbc24d7e0a6b973dbe3a334eb0e75c85fdbcbeb5b590d23a6516a82ae5a25e4739e456cf24b1deafe643a5de446bf6311a48d3244d2644d7b6f849130c552b54c724646d6f82ae68377))
(br 102
(k 5 8 0x11f1724db9c57c5cddc2e6ef0925937570f5898a13ed36c70e72cc5ca7da2eb)
(br 84
(k 6 9 0x3dc53e0a3bd4f8eae4518c711d51b14bf7a851ad45b9274f23b015c97c1cf1d8dc4c2f4b5738fb1f76363880cc480bd5ee9b)
(k 7 11 0x5c8f548e9e39d371d23a246b72fdea0f6a11ca935c859ad42e546e7157bb82e60361a7c8d4b1b07da79011ea74c75a2132b71727aa6d8e20a7d074c74fb413ec415723d441ae496d1518ef2171f16e868d54fd7dd626d0d14d80826dcf6f8eae47c880bbc5063ae95c91d7ac6c42e3e4346aa7ebeeb3089b3ac53484c8d07553ccbb8d1678b6bd69e17c9b18f4fb7c749f4b)))))
(br 164
(br 175
(k 7 10 0x5bc5a9ff1546c758eb8da2a4251b7b85d9e71546c3cd77135ad04809fe2826aa7dd61ef87167773fe3e3d4eb3fe361e6bb89c145ac89b456243458d6abb5c87aa82c91412c6c6bb51ca43d66289819af74dd1513c397d5c5312ae7b98f7744dda55cbb52e1323)
(br 183
(k 7 11 0x3b40cf76ae53abf04eddc9693b447d8bf3ee4e5c6c7290c77d817d27632ef275fd3476ce449df70d1064753619e2e5cf1da58b912d138d8738932fc742854a19c575c8e32588e97e932fd8c94c4d7611d1f947832828eddc5051dbb961c1e1cfb0b98e96ebbafe4eb5)
(br 171
(k 7 10 0xc19fe9f19e4d83b5728de0e4eb50f32e673bb4d14f83368aa31aa49d4ba295d6b770752b9093b6ee1da8ea129b8f91d05cdc5db2767c8c5f99e33d1319e5fc9da239d1d246f31ce2ee477160ddb29246738768ed91b1eee1371d171c1aef278f91523abb17e61d76456ee4b177131712ff06356ef27778c71723d450b04b9bc8b954a7dff41)
(k 7 13 0x11da5dac48c51c7696474b689f8edadd78718730741b091d4a4cbc8eb633c31e82ffb1c9c7f97e1ff2713ec38d53fec7738a8eb1ee3ad7f878f8f744c639fe3bee715115758bebac3ad272bd870f1fa086894b49d3a3b4c15cd145ca4ed50344cf4ed5433e9633d7763a28eb2e5276a95c1dab95fb1cb184fa8612ff8e87ba4eef47e4777))))
(br 184
(br 171
(br 127
(k 6 9 0x2228ea7ca588889b82ae5ce2e506a32961de715185cb35ce28d930917254864d2e4e31480b2546132a163d045a942628b523a4fb9d72df)
(br 77
(k 6 10 0x2474b2462ccf22127171d7ccf0a9809ea849dac71232b87ace6be38c3b5736f7399ea304754a474ea8339ca657c832fc3a946e7258b539c762fccf2e58edf)
(br 137
(k 6 8 0x246df2cc17237d8ea14187a966df91aecbb8e718e284df5cddc1dabb37edf5fb2819ebe1da752baee46bf)
(k 7 11 0x11b31448dbeb92fc20d7246c4189f42e9620dbeb9518c50b7b9ca6b95d8b90a15caed7e7913e2e4679decd0b941b7d462bee301dae54671b9cbf5d8b90ef5caa41de5988a5257d11988ef2fe3abb109474aedf1bd8c22365c8977cd867a3a47c6fa7e838307cacc31df2836f9df77a591d11d23aa16391d67ddd7e17f6f09f106bb63831d4a952e4aedf0b9768b31eab96fb3e4727))))
(br 175
(k 7 12 0x3e4b91ff010a37fa124e56f1f27fd2deb1f1bf130f72969b7a9fe1fe768b2db4b3a0ae47f8f5688b36fc063637c6fd0627051397b9397585cbdc26cebc3db46fd8e1a3d4a285dd8e0a2c5eab98da27291361ec4d8b975a7eca0f75cad5aa2fd6331c7f8b31aa7176d2c4dbdd26334ebb985c8d52e6ee3144f8e2b9b1aec26c715cbadcf112625cc172f5bc838ae5da5fbb8638ed3cd2c7aa12f74da2723)
(br 183
(br 115
(k 6 9 0x1132e4505320a6653aa6c5bc6c5c88317266a54960df24ca641ae5fe17a6fae536a3071d047618d7e21abf0eab9418172a5298b951ddc96bb)
(br 31
(k 6 10 0x2ec37c509bf0b4d89b7f8cc226b36f8b942c3bd0d2e707270a185c4d76830b90a594d729b63bec639761c62e506bb9393723)
(k 7 13 0x9b3fc5ddbe5d8ffa5a0c5b83d5761eab951b7eee4dc8c2e57652d36434b793afcad867bb57233cdf31c31cb910b94d86723d4ef5a84759e172ed3beef270c7a8c4f5ebb1721eab98ed2d067d909504aa97a1b43407b475425f44d761664ecf0bba2888c34c626c5f5e95d7e93)))
(br 187
(br 143
(k 6 8 0x34a37db1c9d0446f0e354ff8ea475510907964d72f79183acf5c9dd4939423d4bf87a0d843563b5b)
(br 115
(k 5 8 0xc60535ca8e96226952e636ef0b98d85313684a16b951bfc354b2ae63a918b97f85dae636df)
(br 185
(k 7 10 0x33ca31558eb7c08eef5d9beeb1723fe0a1ff05418bf06fc26f280d146fbfe3b630ffaa8ff3b4779ff09b2876ae4d50a151bfe3b4b1667f8ff0ed51966ef508ff11d67acc508795c97c66059c75dab92164e4c8a863aef07aad526ff2385db7e471b)
(k 6 8 0x31c2f9671b11d17e36cf141202df50bfc0b376c763607aa9682a17f91c9390d6f8df6385cc9c6798ea5a85fe8305f31e966f8bb2f4122992a8dc768837c8df50b1e4ebf))))
(k 7 12 0x3fd6b0b92fd7648c48d7649b3eb63fcbf06fae4ff418fec727141c188995ccfb584a9428308323a39c18832e6829f088a834b4fbbc4185cc4696cf1f82cca36fbac7587a9d6c5a4f410849ea9bc5c8ec21aa63c76ab4b05cc75360be5cd2e4e474aaca4f775dae3f87)))))
(br 194
(br 119
(k 7 10 0xb1e1c85a4629b63282ffa5893aecff849e76f14152883297232aa265d8a5c8c5caca3a5415ac9d3e49852d767fc2423bcee74f0bd9397644d63226df2c7275f88ad04f31638e8bb88c26e6132254b951c6c84aedcf77)
(br 124
(k 7 9 0x4cc249b2aafc5b88ea95462db5f106434c64760b7725b4433d423d57e1eabfb6868b9c31eeebf0d1739655dd7f6d3891d05db46db4f14221ad11d8bf19e3badc9d064443d4ffa5c6c504ff3e94b274aa4ca59272fc5fabef5272d1297914a9294344e682506a2f5b6893b442f8c737d3618f4d93bd6b71f)
(k 7 9 0x2aab194e1c1bf23b296b88ddc8594f16566d7c5ddae2237c7a9d6bb29e5a6bf631fe53f073994db416984d96463456b54539828eb49e2257cb7c25274e56394d6c88a521d693977112be49eca5dca6c6415ca2d54f2dea7e0e72b9)))
(k 7 12 0x58493c44424f5918d529ea8a565242ca8c168a2e4eb88aecb789396157e1365918a7e0c24f6b6a841992b31aa4caec60eaeb7ac6ca41075a0da35f94d54859319185da4f6b53e22e52deaf859a4ebb127a8b9646162f51091eb4f4a9aa20c49d4224f83ab95ce73aaecc4afa3ecbfb587fdf4b79f65fdacea30fa1afd8cb194f7f94f14f2be1cfb1fee7c18d12c45c9a2e7afce653a3))))))
(br 165
(br 145
(br 77
(k 7 11 0xf547c3f5d2cf282504b9a7bbc748c52125eae6de2d45aae5dee7155748b17a8b1658edb7874c768a0def977842d72bd11d5e876af5736f202ef73a8c2e6c2a499e2733d07938ae63ef717e1253b6aaa98891d67874a2c5c4f25fbb572c7)
(br 147
(k 7 10 0x3bd6a5d80e2734f94c2dcbb39a0d420a550a0c14aa129876a95069f14abb5c8fcad85cdc4c185cdc5be9f2986fba45d9d2b906f33eb6bf418799f36559d5c86863dc5e62e30d16616b715cc45de2e4106795ca7c66972a3768a3171988f35c6833d0b7a4d6deacb)
(br 57
(k 7 10 0xb95b873a8dde5fe2c16f1f2f8bb5fd6c7b96f315e64745cb9c2e5ceef5185abbc84a843f4f3a78f739e3ec51cea7ae53e531de31ca310d7a98ebb508768c167aed720ae54aed7e8316f2f35f1ea6791b4fe7c7e8a367d3eae2aa7c93f4f8f8ed1db1d171768a177ae45bbd43b53ebb19e2445bb3dea0f564d3dded30edafbdc7eb3)
(br 47
(k 6 8 0x5d88eba4aa976f55b8f923ae9172a3c5c7c5d84aae57ee71321dab93d42e542c7458cd3cd1b5b8f52e546cb)
(br 37
(k 6 10 0xbf20c22eb951828576635f876ae450b7cbf20a9f0df4e84aa96361bf5712ae75ca8ca629285d5d077702e60a9f1ea2554a2931d5ca8ca614663a84a8ae5074f)
(k 7 10 0x22edf1a62cc46afdfb0d167b79da2cc41966bb84a440a0cf4b7b3cc63d8fd66a5037cc61ed76b31f845ccfa8acc8eb2dda28cb3778bf73ae413a570cc15d463b599210a541acc508b941aedbe0fccd2e465a8dde32c2e63a59ba44ebcd6f4f))))))
(br 139
(br 89
(k 7 11 0x3b42dedf1d077dbcb3c556a86c247489111d50bb4f35b85cd05df4f0572edea3d44ec742931d4ea8d9e0509a6b91eab58e934ceb498ea745f9a6915b9414e42550252aec5052a48b25de730d3488a16f864c2cb38fddeeb)
(br 95
(k 6 8 0x1a6730937ab2417250a4cbe5cc8fb4ce71d06ad25d23b474c757224c5da1a8312c28576738490d12c9312657d8e5d9cdeb63)
(br 81
(k 7 13 0xc52e40a146a1a5cd6d767d91c4990d2e6b67d83fd8ac93cc7a9fe5cc76e65f08d4a9421f6a539d7212cad8e2c528aa103a4f5b7dce9e6f9ceb98e8c56481ad3ceb1deff11ce7236a79ff835d94c5c8efa787a9414256aef39941176a12e5fe3d4eb1eb6f43450bfc5287adbcdf8eae6e60e65cade3e83)
(k 7 10 0x1eb7334c3ed8a50bcc5c87fa0d1a1d2b92842e5fe838e8508a12e506ff63a4c69846ae4a13994f03cce76f6891d53ceb5cb4ca62345c9eaa111d74b4d06b709511aa13987d264763fc3fd42f30b97387fa9ec577b4ca6172ff0a17fb4c68972284295beb91fd8d06bb))))
(br 143
(br 105
(k 5 8 0x4e5375f29e1375f7ac144d8a7df56f1eab7dc7071d0f55b8e775c2c2649b1414dae5ceff)
(br 89
(k 6 10 0x1aa49e9af929e93c14142eb6a8f75cc7464893be69a12755d3f714e6822da3de92b913e508eba4b563b830f53544fad463535f226c495f23dcf9b8c9e0b5f1d64d8ae2e32730eeb4f87ac9d6f0b)
(k 7 11 0x14f5b8eb2ecb774a841d67f9d5054f88ed3d6eb910b75afc749451eaff145171a2c14e65b50520a73dc5ff411f2ba9759c8f5b881f29f939ff7182d7f262e34d1ce7f81bd36754ec74c905ca6cde5b92c434b92b96e8312731429582952999632c8e94ab941a7f06a3)))
(br 147
(br 121
(k 6 11 0x63c9498ac21ff61a0bbc1a3611ff5506a87fc26cb87b0d355977dec418fb285fe4447ab3c3c88ead6aa2c53eff65888915a0bfddf710f512250966d53fe823547fa863b49)
(br 177
(k 7 11 0x8e216a11d21d49950bfc608a56fae43b542b70cd868ed0cf0ecf2e95ca7d063f2e21415263af514641bb488bbeee3d4edaf8b916aa37fb2c7f8afa757e1d2cf216bfad89f60c4360b5f092ad5be572925c60a5ddf31b5995f1fef523abf659712e25cb1c749eb610e9afa1688c34b38b92aacb5a8b54342ecaae92e4cb50bfd0693)
(br 89
(k 6 10 0x4450b1970521a2b30ba487b99e77ad6e2c90cf85d5430b05a7977a4c74a689ea56e233e0a8e83d4cbb8c16be85e8ca4a1a292d52ca37d4facc357621a8296188a4ca489142ec357b88b8d263b83)
(k 7 10 0x52498a1aa4aeca4c742634d4f8c71769517c836f87aaec5ca0d9e03aa45f256e3aa111d13ac57f711fe0f3116f882ae4ff388b985911566aa0ff29b147ab2d925146fbfe3a2ec29a7c1d8a6a7d763251d08eae2b54f91ca621abb21a7fdc51d41d5f06a3))))
(br 127
(k 6 9 0xef1dea3080d7d8a16a935c9412e5de3b0df11d764f85ca7cdfc1853499a0bbda60b977d347787390921b9e1d4f0b973862bbee7415194c3e47a9f26f4983bd8a990efa08ef5a9bd46cb)
(k 7 10 0x7e877dc5da254a10e6b3142997cd04b1921bbc2c2589f2998a14d420e70159852cc41dacb688cb98dc43e56f688bf2cec62ce9f4948c7476880ddc8083bb18ed33d4dbbcc6162935f292769017bd3e0a16f76dc54f0a0dbdd3498eae414d4f5d8ef518b724c7cd7d4f1de28c9329997772f8ef1963e69a8edbc166b7b7c2c1aab382d7ce6f5))))))
(br 167
(br 145
(br 164
(k 7 12 0x3b45c9512d35fb1b1c5ca520c94d9cc94d8d8e1315c966a58daa45ccc3af2616e763af874dcc334b9afd8c2f2b0e4c5cac38313e2cd9f73be87331eef57a88992dda6bb16e5853e33c475da9fab95f2a387b48a1172508509ac833ca7c33d2a1c542bb1ea72a3acb079e0ec2b3d5efa14d4f85b8f35dc75423f05ca7f2617259b3c106e55ca7f075709f7a8f389b2ef327)
(br 160
(k 7 11 0x1615be36475be3ce4eef0b76985bb4c264b95bb1ce623a4a44dbf6c6c7549291329f0be234d60fc994a542b75d8831329f163b793216f6394b2c32c5be3a72a856e584c18e5b2d353e3f93d9c9e889972bb17ae52de5ec75d2395297ac8451872ae56e58ca3172b7398649cb1b1e6c7548990419cdea14a6b62add7717)
(br 152
(br 93
(k 6 9 0x7198ea11fa5988dbd4b350c94358264e66b31cafb8d43010df3a46ac7cd6418731065719e3759a547184453eb57492745ddab9)
(br 126
(k 5 7 0x23ab32f4f904aac5cb0d05bb1cd33984db1d520facb05196f6fa6a864f67)
(k 7 10 0x3358e9911b65d7cb796fbb8e31671bb2bbc3e47ad7d96334afaa60246c8ddbd6377c8433da658cb1b34a8dbd8e29a3276fb2e164f6723a22c60f0a2dc9ba8d8d9a11d5cd4428edeef6f9a305a8835ca7c7e3ccb7d3597851ca4f9555197db1d9e4e7923e127799363f779090ef8dbd62e2c63e4e6c70e6d31094f8b1e0eaf27b38b9099b291bafc041fbbe42a5)))
(k 7 11 0xb3778df1e6bb2dc9bb28b3176df22e9085cb94deb76a84871adf1731b2a3274f8fc545bf1f17211baac85be59e4ecb2c22e479c9e2224a8d87b6fb2df2444f91caaaddc728e568d77658694d2a2e51a663bcc3d5622658e0d6c55baee2e2125cba40f2e98e9ca09f5cba5776511bb98832e6af77236b187ab2eaa72d7e4345))))
(br 141
(br 105
(k 6 11 0xbd2e4b31d77a8cb30a12fadc598a15b9cc1ea4a572ef5184a6e6f514d57dea6b2e56e3a47aadc8bbbd67391d213259542ff45c4a5fe17317076ffc5d8445d2950965de0f535a856ebb)
(br 55
(k 7 11 0x166731ea2857232cb339adc284e61cdea25465a85220575129aa0bbd0520a94a8573391422cc59d7dea1058e9cab30cbb9a4c6591d39567635c8658b594a4c77a8dfe1271d0bbc759e3d652a1072dad5fa4c1626a90e31ea49acebf27)
(br 175
(k 7 10 0x72c9c28cb9adcbe1c69f35a34166f9273054f827d722f1265197cb37286b12ab312962add76b509cc15723d4b90b15d927132f8f505bd254ae31495dc4cd62442e4a55d87b488dd66a10930a97ba8ee62ee2644cd618a44d0150a941433982ae5c61cc45d76b0a940f65d1ca6510c4e9264f9656a0f6bb3949f50ae56647)
(k 6 8 0xc70b59494b3901eb2950c4d7618ebb49bfc29b217fa3a45d859c847f0e0f551c16a32111da8c5d5377))))
(br 137
(br 105
(k 6 9 0x11d2cc949498e966638b3306c7ab863d5c3d4e5828b78bd6418b1d749837aca6f7391ea4748eca5de09994bd44cbbdfe142133297abfeae3d45286b50bbedebb)
(k 7 10 0xb2accb708e2cd06df117458bdadcde2e4395736741b1c41817b78b716f7b2bebb9382cd06430993fc8e1da5941aedbeb50cf59841ca494b8d6e3fc3565280c85be2ae831e6359064ddec2e59a6fa2d8e0f59487aca479933417fd5c7fab37b1be5b8df23d7c3885b8e2f5948712ddc637d7238c1c4b790a2ef563a0d76a1))
(k 7 12 0x19a4dbdc7b9464f894decf737ed6fb04768b7b0d1698f766d25e75b18e2edde08e2584b5adccbb212d3084b45a6b718a1a75719a54dcd42c77985c8f366b1df7171113e6be14d77af62545196e35a84b3a49bcbd87319659ded076b7985ee721063fb1e0c15d661a2f92cf414fdadf727))))
(br 147
(br 175
(br 145
(k 6 10 0x3e542a527246e92f50e9888b3ce60ab90b727c4fa0c7e65e1c172c75d8245d2952e45cb2d3e32c55489d26aebb5fbb4162b1de4b18a179e0cbdd6e930905553e64cf61a51464d8bbe8b9b1cf6e2df)
(k 7 9 0x125145bd839b2ee28324a142e32ce924c449b8ca4850d2576ff23d8c51929445c75b26214182dc6c23b4ff252556c6f5126bf65882dee4a1ea9123e38c72acd23413fc7c8c1aed6a61571a0ca6931b1da3d57e1eab141858bd53d07ab4563495d8aa9d6bf8887ad9cb8965bdd84b8cf60a5c4a4bce8313))
(br 171
(k 7 10 0xb19acb18a69315b29a8c85821b91a4af6cfb18555671ff49b1c2cf3cda0c265067682e6ce2e542f50f5a4c2451895358a365bb59e2ab7713e658a5599f213f557689caab292535b7adc5bf230b14a9428297a22282aec63b962660d1305cd05630aaba4e76f2e2df41c8cde58c49e0c266925261276c8d9ebf)
(br 173
(k 7 10 0x11d16f49c2c2c6a2d9c5b9476f8596f2df13bba0c2f293b18bb9775da4e26bf06fa8cde2d5050f58fb3f0b4fbec33cb8b7cb7adc509de585456f9093bece2e2dfcfa7c7e0f54fb7c7d8f7631924fa8d9723)
(br 101
(k 7 10 0x2449928425349535eacf1dadf1625556aff14916f7aa0e16bf0ae42d3e0d6518b108eb941a7dfefb05bafc11a7db8b3e925bc2e44facee2df3d8992ce3be927d2524a6921ea7298d29b8ae6822cc79adc6796f5b88db3d3f873ed2323)
(k 7 10 0x19e162b9050ae6e22844254ab967c8d0607a9daa15ca0c0edb3a850614283a4dbd6e12ab508637ce6a10d62d4e6fb0b12861a53476a2a74b3d72834f8fc0cc50b1dc62e4a49eaf3598b52cd7e27c172b51eb6f37afd0693)))))
(br 145
(br 171
(br 77
(k 7 9 0x167a0b4c639e67319e1ab1d0c56a8a55acc5ee265253b58ea90b7deece494988cbaabb68a33c92850bb59f51059bcd017b8ed63d7e92cd03d63929263792822c6f54c5db61b88f524b314745198f6f17d92b3ece44cb1a276138e9339)
(br 137
(k 6 10 0x9ca2d8f6f22e7e9663d4598b37e8b97adc4315fa505eb175db7c2ec31d8aa9b888eb7c6fa521db71058dc5db6faf9795ee2ebba282e5da122b37aaee92bf)
(br 57
(k 7 11 0x74aa446b7c31496284b941a8c8f8f75885f992b11bf1723e24af758a0ee6b31722d56608363e8ebe2ab212aaaddc5be9f22e0fd98b1ee212598c5c63dc6722cc8eafc92df42fcbb41b1e8a1723e4e9166bb496a29f0f759d7c2e576bfa4ddc4a8995099e2bebb17662b7d3e0bb177716fa8451874b3cdf5dae5063d47ac94ed146cf0b0d452a586e2df5991b2e2df082aa4a15c8a10e3177aaed7f63)
(k 7 10 0x3d6b6354d6bb08352972df063a7c4fa8d9a10755475be0b931d6c6292a409ad7745065b1ebe5dd24334f551917b79715256f23b7d5c9612df314758f3909498e8367867a8d9a33c31c3550afd76107611fb5b0a12e47eb2ec22e47eb1eb7716f835851ce428caebb59b3c05754962b95dafc4185cab6951d85ca543f6c257b8b7c6f63))))
(br 175
(br 162
(k 6 9 0x5bbd4f345cad972c7076d8d722e4aaca636a91e62e5da166f37bb346a9f25c474d8c3d9cd3edf02fbd63eb9839966b28419cdaa3f24aa4dcec637c5bdbed503a5bf21b7dce26bb)
(br 164
(k 6 8 0x528f7719638dcc48087316339c6dea89aa4bda263d4809eb1b16329b1aec9483b59763638ed1395c92559ddc71a7280a6deecd)
(k 7 11 0x11b3344054a3dd9b7b0b78d98f6f0c71f872ac44f906c7b988098e66dec5ca036fc59cc31ef69b2e61636f0edb2c6f0b6320a7cac645cbdd9c7ca2eb3d443e64ab3d56622cf557ace47c87cb7ec62f2f921a769f37d0c91739358dbf595566213acb07e4daef5b1631cdbf597a85db7e273d)))
(br 183
(k 7 9 0x9b2e45caecfb0cd2e4f5b8b7c7d8c91eaa3226bb6fcf43cd05b0921586f230ae95d49e9096992174e76fa2c37b0fb37cf7210e7629722c6bb48c5eb20a8de5cb7b18a2ed23171e674c869b450e9c29857a91d4242dce98ede42e2c58ec0426c8be2ef228a138d35b9cf0af5a686386b3f577171797adc6c341)
(k 6 9 0x8f83353689d249491f63ce6f60bb1fb3cefb1d9c4f8a2a8dde28b518f87bc7ef63bc2e506212e939b7ec777))))
(br 143
(k 6 9 0x136f7041bfd4623aa36f8d363c2c1ea53518bb1f331101c5bd4e628dff1b09f13abf75839bec45ea2af8b973bad4607ace56e39c2c73873ce5465fbada63ac69adc27daaa2bdde75b)
(br 93
(k 7 11 0x678e777a941c6e77797eb90a619e295de531026b6983b08ac5dce2921424763ae6bee3b192c253612c6423d4505df314762e11c2e5c6e717257c38c5deabfb18a1314b31013be631d2e6ee730efbbabf13141898b91d890d14a88e950d04e714a5c94145d2a50b4ca645ce90e94ca2ec50e644c8e69a84d6ff)
(k 7 11 0x14c299962d45f5496994ccb51bfc729791055fdae93131fe648bf8e86f39d461eabf599cc1cb179e88ebbcff2262fc2fef2ef98dc68238cb9226bf1ea7fc2c1166f8e9ce5fbbe93152be73905196598e70ed3f634057240433eeeef0efa0cc458850bbec7498e837abea308b9bdde5facdea0509bd96930b565a8dfe39c73d7c65a4c1eb295face26a9)))))))))
(br 79
(br 76
(br 145
(br 99
(k 6 11 0x3f405f569ccea1f2ad26d2c7d8fbaa9faa910b2ed8a2fccb3ec9c5884186aafcf2526ab5b9396349d7709050aedd2c30a1142859beaa2dcf26295acd)
(br 141
(k 7 11 0x10d035d8cceef32c57d5739868d5e1605fbbd84399271ccd6204732fd7d577b812a432fb54a794f58d612c4d62c566735dbd46584335aae32c5db14efbb87d1bc7b0675257619ca62ec7ad24cb219ae4e1ea7690ca30cbaf8a1a795fc193c0de813ea4431576299467b2f8556aea794c629de21850c9491b08b71eb25589ace6cd0e95d8abbd5ee2aeafbdeee55cbb3dc86c3)
(br 106
(k 6 10 0x17b0be792c6ad8ce6b0e621830d821e439987557ce3c60c3d6b757aac84d6df242648c97e850ad4ad3cbdc648235ea2360b5b35838a457e5987919a6707c234c22f9cd2abb)
(br 134
(k 7 9 0x7331418b1f3987cd5d9b4b0d61cc9e28666d3c1facf359ceaebb21633c760e9b0a123b5d82edf3491d27ad6c5270667897a557619279344bbad89ce7270f649c868585690cd63146288356b34c30f8ef2ae1f2f5a792c358f620af53348f27106c31d8ef0555d8e9358e741d14779fa5d8fd2ec2e73cf4e6df)
(br 162
(br 57
(k 7 10 0x1a2f91ef210b1aab57908a0d2c568d17ad5ee255ca58c32b64e790aa3d642d1ada0c93898d05f223f4b0f798ac357296335093f42ed42f5abe46e2950f712a2dd42bb7cc9420d52344b3a58cd16ed17b8d11a2f5938952844692a3b4e9509ac93acd7749)
(k 6 11 0x12532c37cd62b4c34187c20d463b24e5c5be344e516b717b8790549ad3a66934d10fb494cb35b141ad864da543e5c5630ce49d06a30fa334c335aec7681))
(k 5 7 0xa4bd4cd1d218b0939d2c3c9a2f737c0d139d8c39d56ce3d69327))))))
(br 161
(br 65
(k 7 11 0xff39c0f8fc26cf20c29b909419391c3555207cf2f72d61549b3c86b4ebaca089ba59ee5ac4d9ce797593c55c4ec2c3e305be30dee8b2aa33cf260864bd4eb5987a9c4444766968a8c2fcf67f8fd1fe6fa4e79a089b3de22c7)
(br 61
(k 6 9 0x5096a4718efb05a93e9612249d52bf638bf19aa1458c5122bf0cda585f73a04123275fb1d76530ce3542057f275dacc16a5f6282fad52a1f2f549d66a3)
(br 53
(k 6 10 0x2ec26def373ec0bf939fe678d93746d1649c815d94c37cbb7a85dafe4e2c6df4d8a12d45da4e274e2454bb77afce775acc11533afdd62fcdf09b9bbdd1635576c3)
(k 7 10 0x3dca5b1c10234a6c9a26cbf388a112471204249f6f71425fb1cbe0be7fafc7ba6c4d89b38a84a68b0b37590b6194d1d71146d1f7f85f8a34685fc2d1671146086bf599f53a22ca31e4c9176bf6382cdd62d586710bb598bb14daa976535f9f4334a616a5311d461847d59a550267))))
(br 141
(k 7 10 0x7d42c73a165f0f9415769b9ac3d60a7f89165846aecc532ce73e87f9cc324760e68d29aec0f6492f88fc9c761bc5da8a73204a6b54aa8c6484e99d7e2c642d7eafc9dea55dd6b30a293c39d05422ed1f11e0a5f8abc14b5c2e6ec3)
(br 147
(br 177
(k 6 9 0x18a65a8c489cc1ce6e20d8ecf16618a5f1661f39aec04e7335bec7d8c74dd9e11d76f31ea2eca30e6c7868729eb61111a6d547d8729eb71a0d25ff0b)
(k 7 9 0xfb1f6afd6c2bf1f378689ccff41d2c419052730b2e27d628649cc7f9713cad4bb4ae0c3984be8a9bdae16434aa9cceb04e324e691a5acc3988313abf20a4265efbad8430c77d9cc5f862c5505b099c8385b0ca0911bd8419975f4dee231c7306a90c629cc46f70ff23aee96f3))
(br 143
(k 7 10 0xa3041a8e17570b59cd9a41439cbdf6f72825052f25e03b79e4e835f1069bad96b10dc78cf5b166335075785bac758759fead39813cdeeb0869cf0b759cd660d1399fe6f2824718a2cdd6315fe4f02f9e4837fb1d474b)
(k 7 9 0x66c84ad98e335ef11088d8dbe30d6b7bbec22b638892122b4d1be7b87367c459a7fd2c7f8f53fc219f2c3ab8c36385b6b339187117bc2c3fc9e19c3d8a1398ff27d2d7617e6b13a37c2cafa964f10b3784eacd7e67758f306f2fe17630b994d0b7fd2d8e18e86b24fb0628f2f35a94b50c947ac85ef2f))))))
(br 103
(br 147
(br 65
(k 7 11 0x4dda214b5ae0d5a3d93c1dab9b882b61a3b4475c9e4599721d4ae9d21b7c0a6754e83e984a18d1119a50217491c34c78b50f6b3a293a48e1a471d82b4aa751d22cd119ba1a692ba8c28f06222b526eb1c2c56a125cd2c1eb575a868ad4ad0ba52ae51b232b9151ea10dc1ad5a25c8e468874b45825691f346163f4d191a344e730a1589314948eb7d5a05c4f6ed2a9e572c7)
(br 95
(k 5 8 0x911023d5231823da4d72bb0b3b18a2874a369357076d26ae586ce1f47a9cae9ade8e4673)
(k 7 10 0x16619d631664782c6c5c8478d8c7049aed42172b35a91cf6192b30cce74b0249f54611da1b7c5692520adf50b1cd62b45a95af315ab30d63339cdc2d4fa234b54a94912a2d567614e8b51768d5c859d8c65d7c6885376d5e361be9515cb89e63b20a234c15dc340cf5713d4a142d153d231b358950fa568df4ab241ea95abad45a87497c6b5685a9d2f54a874876ba6b65f212535ca34e723)))
(br 77
(k 6 10 0x2b4446c61115ca0e9622c4860b374343ed4a47506b9a1b7c076ae58256cdec611c7b15a6f8df36a0c0eaed2b42b63a6d41d2c14d728ba18a914a3a45cbb696c10e67dab646c7)
(br 57
(br 177
(k 7 12 0x15a6b20c12a59aee463bc6095a6b8dd5c2cc48dea9535b7c85812afd358b30bfa29acba20d47231de0c148c74cd35c6eae20c2e35791bf50b6f95c3a43bd662a4df5cd84166234d6bbabd16462441df1d334d7578d99c7d8ad1d2b9918ad3582b6ab233f506c7)
(k 7 12 0x5986b1997f572964c4769fa669ea4f11a46da291af8c715af32aa344ed98d7c344a646cd62366bafaa482858a8deb0b23a7abf6af230fb7b8c7a5cbc419374bdf62cc3ecb32bd14c708d2e65f63cde96296b30ce37772360b38ec6c549fb23ab9be1231b2963a64648e37572363f646df138234fd41ab45488346ae58f4f))
(br 47
(k 6 9 0x3d4b9a1bdc0ed8ca0e96131a5bee86c714b8e831ee74b518f761c5084766f715cbb6871b056a8d238d8c922c66a0e974f122748f93b68615afd1daa599a8d2a58f63)
(k 7 11 0x19a832ec2b8575dd5cb394348e1adf0fd4185320ca19ad42c705cbde8697a3a102a3146c7238a5acc7a8a4a763b437e8a30ae28e375710650d9a20e96f7778ed1662e4f61daa34191c6f8ad2cc5d9ad9231c48d5adf41bf45d8a32eeaeefa786b2866fa0c7acbc6f851b2c5dacd922ed7e31c4e8a556b7d06fd10622eae2ecb92471b33bbec64b)))))
(br 121
(br 147
(br 164
(k 6 9 0x31c284d6fb6a8fb7f8c1c766f630d53fe823fe3a2ef5128aafde65f4b1a2598d17b8bb398a13dc59aedaa2ed8f23)
(k 7 12 0x4f45dd3d4358c9ea4a24aad6389323b831f668a466e2961aec6731fea0aeddf851fe8f8d57b859a557613d4c5aa9523ec18bb3dc95f21febb77dec3998e2b5fe0b3a0a475f15f9ed8c75977432c6a19438f8889c4378815ab15ff914a8b1a9693658a59cc7faedde2d67323a2d67335e0c5183b3ece6933de6f71))
(br 117
(k 6 8 0xb30cd5aa0c19daa11a4dad4de305075b0b509b1bdab5fad859c66972f05ab342ef0e2bf49abb54a5bfc8e3048d1ee8b0d166856b35aa7f93d0743)
(br 123
(k 6 9 0xc50d1b8a96a5123b8883bbb349b841c7c23b7166cdeb6a5829552c70ad28ad1afadc68b1646731716295b4bd4329a59c8c39cdd9a9b)
(k 7 11 0x3fc2955a5c58a1cc5f24da24f111039bbeb71d5aa3e23e54d1647570952865e1c743238286ae6b17c3383152aadd14628953168b63359c67391aec2a4fa37829552cb2b696bd91d2332f0f25dc8e9257c2354a48d762848d66d8c5095b2ee9f4b2f88ead638cfbb1893a5cdca490914fb1b34568beb628576149a7a135771c8ce61f74b55c24e96abd2423a90d2cbb50cbdfec7))))
(br 130
(br 145
(br 72
(k 7 13 0x950e6a108d2dce61c6a135aec9ebf4526ae19e86143a4d5e3e3a41cd66f704f38a8ae3afe1c56e962e327a18e9a492722c1cd8255cf6bb0b31c65c9c6e2f7d1818751a4d5c46d271e4cf430509cd662cd762e3457185dd24d75f0e6a58234d7575d9717bc7f0ed10b0ae474b1ece1ea9507988ae6e2ed054d6dee2878f93bec10dc2d6e4e2a51624e2f2af1f5182dce6a116e0733ec7e96939e58f4f)
(br 61
(k 7 12 0xc51c7013442ed4262c9c47cb705d9a2733eaa68a3b468aa69e1613c976e93b64eb90b92365cb4552315be286bf255760a1c6e73712736193bd42e4fa2a4c55087b98ad11ee2a5eb2524aadb7c2dcc521b27ad9c74f40854c954f0aa54b7d06cd11d6289cc959a3347d90b76ae58e9b)
(br 116
(k 5 7 0x3ec49eb6729770d11f4e58e152671a225586735dd9c3c91b11b1d688a10fa40aa57749)
(br 171
(br 17
(k 7 10 0xe30a933b1c53d8e136f7358bb49cce19c5cbdc5cb1c5cc9ce681018a271daecd60fabb338b92ec76b1c35b7ce68d28607dbe37c68bdce62e58e8314a0d6bb172f73994553dc60cd3cae44680fce64d50a945faed8e8b)
(k 7 11 0x52b147bae45dc6c5c8c566b1c37e1637ec2172c79c850bb50ba4d8c50d726fd3c3b4d13386a8f586b7cd641c9c176e3358fd0b0d0cfa6714528abb719ad1a38c5f9f4509bc17761719ad161c663a2d06c30c3515c6334548e323a0c2e59a5499d8e9b0f7345498e89b1a2ed1a2f9668718cb20e8ad14941848d508e35151d68d258658432ee34528668873206e3494e5ea4f))
(k 6 8 0x17752493d2c33472d147bbd6ee0a9b8b7e4f5b08d5d9273d6e2728e529614b61a2dc596a4d7c2d4adb14d18e91d14339668df2934d15bb89f5eb83)))))
(br 161
(br 175
(k 7 9 0x1aa3b572bb38c718a593d4624dbf4f146355ee548ed235760d188dc4b9c059a101b8d85211771f61d14355766f8df7b8bb3de3e0fac32723c8bf5d97e36f527246e02cb8b92958f39eb6236a517280a96797b835a3576eb)
(br 160
(k 7 12 0x24f671278a8830fa3c97cb71275dd9c7649cabc8716b924e2ee3a456c20d6df0e735aec76179adc84759be93dc716d538c5de3a75842d162fc745cc9e9617ceb738eb49d7f1b12a06b19d26dfb3855e029338c2e6af1b0c551c7ee2ff)
(br 166
(k 7 12 0x16302463785a89798eb45012c23ad1f53cf7211873deeeb1d24ad8d515b9b8bf41a0461e42b9bb87addcadc744dea327c1816e54cde3693e3c5fc7d221ea93ab71f3d8a8ad4fb202df7fdc47b8c3bac405fedf8e858ddaeb37e2a3fcf51d65dac2a58ee4f67)
(k 7 13 0x203214e480a364051b3564224ed53fecf5128a14f0e52da3490c5b68f547e9218a39d7256c39d726ad5c9f8f3fef247d862af1f2c661a4f8f688d118a41d4446cffa8c05bf711578d90127238d01a8d9c4e58a688d1102df80dc63a22cfb39cd12ec177270b975a4e2fd7757c7871ae4e77fdc43fce775d9e2365))))
(br 141
(br 165
(k 6 9 0x57d761fa5dbfc37dff832982fa9476ae596931775d91f08e931d8ff24e49dff832985c9fe9365a8c378859bce6b3)
(br 167
(k 6 9 0x11c599466f0c7b9921584c7af8549461ad8ea51e48e24ed1292fd37a4c5666e66949272c3336bee3)
(br 171
(k 7 11 0x26e2ed7e6b2e2a49d67f8b8afc3b6e337938a49524dd8f939aec62fceb149a0bfee69301f37193b466e42cff738c51ccffb99273fd96a3093388951527d0de8b0fa676585f9f45f9cc468549f450a348649810cfaa97e9bca6c319a23ea911a9b96373b34e62a5592c239d7d86e3)
(k 6 11 0x9ee3d4d2fc5c9419290d02e56793a0dc6c35f049e3cbe11adf29a8e89cd8429acd475a26face3ce61d359b1835966f70737a8c71e433b45863457193a4c66817d72c761b8ebf37))))
(br 147
(k 7 10 0x1cc28cc3af9632738323eb197b58cb8a8f07597dd6c0f91f2a3c1cdeae2728fa8ca2a72c3ad95763c6fae341b1c2c5455986841b7ee2474498f98f87cb44b9addc48e9370a6c52e6e3835183ac766f15f8f9cc4357b21a3dec37112647afe8c5e561bd82eea2e58691fb8e0d6657cacdf4436a38507b3fe9a5e683671762e5fe2cc7fa0cad9967b6fdc6c74b)
(k 7 10 0x18b20d465dc2c51aae7bd6c638f75995f2be73172acabf4f2e61734118b61c3aaeff51d2c5369e294acc9452d3d8e24b5f7b830f1ef72b3637d95b2e6f72b25651dc18c71a2a361d5e1618acd1664063a9b10611dc190d46062643658ee0d274f0e7a78e76fbfe9737)))))
(br 58
(br 166
(br 90
(br 93
(k 6 9 0x77b1433ae48d859c94b9a58d50f633ae48e09eb95fa4c5f8278a2715ca2c17c57a5a460a6599c57e81)
(k 7 11 0x46ae41f331466e2ad1cb251ee3ae9620e4e1d7151463990727b88df48c41c9ec6485490bf759365cb94a2a4e3e63e22c93a0dff71b59346691618a56b34c35191b1deff7592731493942c324f09334423147c9dac3187090df7c8ff889f49b55131aa8eb1fe6a841adce72737d424444d5c8b91275c9d6bf2223e506cd569e4508df5c99aa5))
(br 95
(k 7 11 0x2e446d520e61ed8f639390b48d76f53aca58531667393bec08163aa5ea60c1cc85dac939e502134e2c712624ec648ce650cc18d64ebb5c841ae5d6ed157549f2758ed23e730530a67d858a93599e4ec3)
(br 80
(br 93
(k 6 8 0x12f0793d91a46d2630ebe470b35c81e48eb91da5f4981f39d2c2b6b72f836ae4732122e5da913d8731ea76c6c61b8cd723)
(k 7 11 0x9531586134795c8ad97c618add3e46535bc9c61bac35972629862dcc50a6418e95bb0e4e31426ae424e361026b24c86c36faa420df614ac39c8832e449a94c3938f96f87fbec2a88a1ad861729320c9f2709320caa1ad36df3c852ce4498d727488f51ea3547ebd5871d24ab88ad80a4e37d1af95482f8a70b52c858ad7fbec809fa186d508eb8ecefd74c8ce6c7))
(br 125
(k 7 10 0x2c502a315a5ca2c8f8b97f8df167277cdac4e95a37cc758d54246cb58bf422c3fdbe3fe4ea3658f76184d9cd63163551624d3f58e8318a26d8e29f1112245935728d24e37d160cf272e25c572df65828d2a255732761842e3eff0e6df0f50912abb57211a7356c9d8e79)
(k 7 10 0x3acf71ee0ff6fdc697371863fd9a06175a2ca505511dd67b9e5734319a4de3a286c37fc9c848a22ec98a42517f854a925126e2edc7718e862b7e220bb61cc4fd131a4c24425d321196122795c8b937d4f8d9c6a2c7455d16848e96fc46468d)))))
(br 175
(br 136
(k 7 11 0x15525e71d6c668b3bda420b3b8a4c59971b19e42cee2bb93d2c5d8b3ae2ed090a4d767bad47696acd2f85abdd361715cbb42e2bb5c8e9adad5d7431722e5da1cd01202b90459e572e91761ac4f458b9768c52e61291468f7127add54172e9ad8b97b9e45caed6b23)
(br 145
(k 7 10 0x49c7a9aa3d4c37cc9456e4e0be39ae576ed1fa488812784346dbe38d761bc6a8f93692737cf283638e516e7d1da305064f083178ad3ed5c4a9ec1f461b05f20bdaa2e4c176a44e6a10729e4bb243656a8b8ae5da14281212831524f15357083549367b7cad43a463d9cd23a43a495bde84284953991f5c8a12e52371108c17c85dd8ce5121a1891a28849db8d17779a4d55aa8d)
(k 5 7 0x554a49c75b0cd7b8ed242d575d0c485262d546173252d46f1ee8f9cd674b)))
(br 184
(br 145
(br 171
(k 7 11 0x18b090b3286924a87aaa50b5cbb43f6c242c3150bb0aaa9510bb0ae68adf19a0a95fbb58e9b1da42429572edc785c9eaa121a20d8e5ca35bf27062acef7236f58e8c71665fd245ab8c6590ba4d15f2272b90a4a72f55cd851b0fa3d4a16591f5cd15dac3)
(k 7 11 0x86be4edc7d2424efb2c6eda4d6cbb9362e4f50d641b7e4f4321606138d2476d870e42438bb4dfbbd2c93909a58638e7770836fc9eb64f10617e7d050bb69695398549f6c74d8bf2841d8a35c98e83939ec424fb3be9212786d26b647c61c6c2c367c7c9e862625c9678fbb69691))
(br 142
(br 161
(k 7 9 0x1dab915a28cdf5ca0c5d883638d5296bb76a84759762cc2ecbeb97686b1665ca0dbee705da849384997d76b917663aa5dabf29238ca3aa9273ac9e2ece53e6da23675a4f8f1071f3d8d5038aed4256c6c76ae6ae07ca0d5a79051a12b9b689398b9c56a2293d55feb5)
(k 7 10 0x1de80a96988f93ac508a95fb0e93570f5618ed5a939ad8eb0b57f8ed85a8c1ee9babace971f2920c3adac7495f8ff56c62967550bb38a1247ddb49a5c9c292f749c60d6a1e4ff61d5e161de673b450a2a769be73149c1949b1c9c37ed62feaec38d87cbfd6b306ed062bfeca7b826dce6f2aa83c1b7e9737))
(k 7 10 0x61cde36285319389b872a464efb07aa85861cb277dbe48f97e1c4c150bb6b30b17e31420dbe20d6b6317e5aace962ab4b127a5de43c9cedf0e75c94b7fbec7dd6458c49d2dbf6b9b94b58c9b851a4dff570c5a58bb1d65dae5cf09063bfe96fb1277fdae8711)))
(br 142
(k 7 11 0x50d0116b312375929e2734f2634b26ea1d55f3850add5d4f9c83998e2d5475553e6e1da2ce9ee5a5dec15176c8e722af651272cb937fd4687672ae37c54565a7c8e962365ad1b550b6b7eef51a18c31656fb9caa96d72ad66f211768496a2125aa0d621276aba43b5aa2d4fa7ad5d0218f43028d734384bfc53ceda5cdeee0b9305dabf093bb5aa72a86b20bf50d3761bfd4f0c37f9ee63c7ed749)
(br 145
(k 7 10 0x1674854b0bb1ce1b492c252ef658e9246d61c4bb452ce61cd8e24edf8d8a4d8ca8d561af9161b39391279c8fd02394a5d8dab7d21aa58bda434b408fd52c8490986d0ca8a420fba8c368698d3d625554f287092c7271765f9431774f4acc5f3651ca59e4e24b679c8e52137b1df21a58bb0f9989eb2524f090e593bee9359)
(k 5 8 0x15198cdc26f31a8a97272e623f579c927a581832539e3e6e3b475b0d7e52d370a3b1c9df759))))))
(br 166
(br 31
(br 65
(k 7 9 0x2a41b42e08caedf1be0be573c8ef1553aeb1daa585ab44b930dee1aa50cae797593cab842eae3f42f236f8475535b52dee217610b9b085f90e8b230a2bb63ec3939cc42d8630f15172df282f7a18c31865cb7e468b)
(br 95
(k 7 10 0x23b1b286c70fa3d5da1ccc38daa4474e625474c74728729e54576ae58e0718f9cdd74b1d60da46d227b217230fa1b484a44f6936385bb0c97d8c1ea9121884a04d72339c9c0917a8935c8d6c60955c9227b48c1223b572353da4e4e7591b25e8dacc8d92f1ad8c508ed45c8ce6bb)
(br 100
(k 7 10 0x46d832f6a1ab60c3bdd9569c1949b5cdc6387198f5fa1830ee2f73be6f110e3638f79b872c86972f077d54a50e626eae26cefa09e484a027a9ed2a18af73d52224e7b9bec50e6b30c530aec7aad50323)
(br 80
(k 7 11 0x11f46c8d9cab1c9458e9613dd62434b638fb58d4393cbc7ea6e37c7ab1df6176b90c3aed731b07cfb24e45cdddb0b25e30cb749caba2c74b1e6f1d1ea3be160ef5a9cc8b2a8df2ec2ccfa5a9cc37cf22cc398d576b9131bd94b50d57b8c6dda1ac204abb8d767b07b4a8531ec14d8e93add022dd22730c7ad9392731b718f53f5768b528c70b93c85ca55220f4b5409cc3f5c637d7bada2dab23)
(k 7 11 0xb93dc37d728b11f938736fb1c3344d90c8a2546fa6d2618a6d1e42e6222ed62953d93712749ae40e385a4da2b10ef68a94fa2e4242d556936790d1528d1589f44e9da12326ae5aa589c51649c77c74a4a3a1cc718e667b88ec4ddeac51767a87b66a54398ed3d839474a53e83eb44369dabb388733dc5d9c64987dd8c3bb08719ec738f99cbeb90675da9e08e67758ef3ec5da121f39acd02b5)))))
(br 100
(k 7 10 0x1ce6edf07356b1c2b4e21ccda16ab318e9b3c86149c3dcbc6fa4ef926f113ea4c7a8cb849372847d61a443154226c47632c5127619bea1549215a8669cc5197697ad462a45668114a8487d0faad26c30986a9ad861aa4848f57ca46b129830b551115256bfe3283)
(br 80
(br 99
(k 7 12 0x2aa0461a343ea4415adf2ec40ce4d6378bb38a2ca7abe08332cd62e4ae8d172b105e6728b2b8bb1f72735a96ce3f446b14e52168ebd6e205af5395f26d11d9b84094e161bc8fa0d25a596b14b8fbfc52e3f0b7d90905ba95c7010e571a02fd28a6aba64673)
(k 7 11 0x14c8591a4895c29848acc532bd5c344d64f081629726182ba056a09ac309ab92b648ca659add232715a659510f961b8cabc2c8e8b0ff8fa3609eb5a58811869193852c059aeb23656e5e2364f2375757c8e2cc298be0e2ff23a4cb18b30f9ce961cc1ed73451eb1b14fabb8e46bb2422960224e11a2739d6e463d428ab5409ab5b7c8b3a94a2bf45687d28a815abe616df))
(br 90
(br 151
(k 6 9 0x1233385c97e96bb2c6456bea5bac526822e5a21727fd9c2ed734128ad1409492c76749c9cad8b9315caf7)
(br 162
(k 6 8 0x3355a15acd4d8b91ac9b499e44d84d3455a3d42fb45721a2ad1ea68ae4f28d11a344c51ea629656623aa0a225f5ca042ecb38d17cb7ec63e63a42c88ae47f979abcdee27d)
(br 41
(k 7 9 0xe28b09b136b93991d0e727172bb056444e64d38a347791d388ef1dec5073849c5662941c51ad15ca04296bb0df2369bc9ef2d18e8ff3145d9c47c87377a8c39c9c3be369bb7eaa3fc389cca5aec22b1b77a8c185462e4e727068c6dde5cb7ee27d)
(k 6 8 0x5c893a8c3e66edf3ea4c9ba2c7791b17323ab88d9ce965547ca17572228eb7e6e8d24652a2210991a35aa3ddc624ef944430e237b0c324e4e8edc66f5b))))
(br 125
(k 7 11 0x2e4aaab424e7156be42e45ca7516488553d4fab101144d38ab4e607326b1c1f58eb10df52ae5161723eab41725f11cfaa5518d5246fd4ea0c42c5cbdc47cb97fb1e9656ca1e1cb3d8c2e5aa52dc5be2442c741b3a946f89191a5eb116656be64e791ee3164e0a37fb2c3e9ea28c733cb1d5a2828aa946fa4e0e727a4d8c48dea88dc5728d)
(k 7 12 0x589f458ab45c95a31cdf8eb541d64fc1a1649dfea514b49c49def71628a58f7b8b163a484aaac6ff6a827e0c911228acbc68c2c2e61261bfd4a0b984b547a98e4847ad05ab7d2f6abb8c809ca46deb711d2396922e5417a8e50ce8dbd6e23dc425aae91aaf5ad8f41eaa56183463ef75b8a1b4422deaa55c94c405221c6c7748add2493d9e832f0ad7a9a2ad8f55c95b77d16468d))))))
(br 145
(k 7 11 0x106459147aa9445902d50e53e8ad2e8ad6abe4394345ef110c35095a4dbe5160d17bc445982eb4542f940ad43451b7a9317e85dd8ce56a8ef1223c9a2f70df49eb671ba6220e6f50be434e313d6c84b047285ab47324245dbd6924f0b52edea2d613570fa84a45f28d0c117662e643d6e260d5c5d9522d484d665e7b408d523e354f5adc34549eee34187b197091ee7cb0d22c9)
(k 7 11 0x1f456974729ea8d04db58c37eb54a5a8624aa18dad4a58eb18b21a18fd2e4eb8db9c9085cb0ce3ad830d1a6b2428b2c623b24335eef93167194341a1824341a1a4c15af95a8ad64a8c519763786f39ace972f24249ce3ad9631ee39acc5c6b63acbb3dd66b1c9e9616af71ee345ce2ecf75aae42d5f27bb349e9152d48d259370905c4e2b55c88116a6b5995b41bae8711))))))))
(br 91
(br 69
(br 55
(k 7 10 0x136cd216eb29e868cd35c6c52c837789b6787c5c936096651866b29e8369891dcccb19a6b8ddbc658eb358eb4d94b26c9633de64f15a021b34e299658b919a56e9ead41b1c1df5b10620d8656d375f919012b50d2429191d5ab165ef7)
(br 39
(k 7 11 0xa665972731237ba6c50dee45dd65ce96292f791844e6eeb24648dcaf72ed6a1adce29e19e4eba63a3ad0b72ae41d6b1569ada72f0a3294b92b6e63dc39c6e463dc286adaf9439bbac52896399374b5a91373bbc42da62df1ba18d3a585bd871b0ad4cbac5ebf)
(k 7 10 0x50cb9bad4b14a39aec8d91b52c20d5a296735aaef0e37032dcd234691d5abdc52c758eb85e1c6ebf0a535848c919ccd71bb79237b8548e72320c39b2c399a61cd06b914352d2346a6d9e571a632d6a1a76f3dd0652c31636e70e61766b8d875c2cbb0f87315a1034341aeede7bad5de286a5c2c75952a58dc7490bb58359ce468ddbd7e3f)))
(br 65
(br 99
(br 103
(k 6 9 0x2f4f51ca2527d0eabb22e52da66d06f468a7c9cbb3ea45eaa1143768f550ae41b54217c2868a8c95d222864a22a7aa462e1cc37a4532ad)
(br 55
(k 6 9 0xf31e72752c5c9c63dd6349c87231725694607d54ae4aaa1a3d49195cfaad48824646ad4c8910a6a08550554690d22a91721aa751f5ea4a42c4fa7abf6821442e8da43489cd434f)
(k 7 13 0x14324f4b05cd2e9e4709128c733e89107350891a32572ed227d1429956891252a3069a327d48932ad0e55c8910a92ecfaa322e737aa86e614c3eaed5b2e4176911525da84fa1cd32ad38f1e3cc56ef6a5c5c7c83c95e9621c8d9611d30c8a3a430ebef7a6c8c938a90b948e9f6f49d47431729389b3348a45ccd2e4b3c9c1f3314c9da9ba68f9908d30638b85dd6cfaa17ad2e3e5f)))
(br 123
(k 7 11 0x913d4e74b0f3a5879d2ebe6f0d3858d31cc8eae696cf0246deb39cc39d2d9e38ca31a25483e9bc1f5a28d3287c97c56cadd9e9a7a9bd2273afc8c2821a38348d3c7e24e4a4c2cf51d0c928e649464ce66f4d891618cd14657ce723ad8a3a191d0a11839387cf2430f941706919ce971f)
(br 105
(k 7 11 0x8fd2c2964b3782659e52e3e3f29e244998f9bce63d4f31ea5ade73714a7991f7ad2c3f6f0ad6783f47e96171a0ca4506e24de3b4b13248815d42b54959e24b5b8fc2dea2ccbf52df226f7105ae6ead67d2de727)
(br 93
(k 6 9 0x1230a13bc3f430be34439a1aef1bd2c30c7e12920543431eb1f2f923084ad5d253d5b1f040a8686ef1bdbc5683d65257056f0b237a9cd421c6a11027197e3e0e64895c9925286ab4435292ba859f27)
(br 81
(k 6 9 0x143739bb3cb1829572ed8f88b9558f9bc0f6f2e63a4b98f8dca580e62346b44a1679431a34f07a95c85b459f8f1ea11d54bb5731f2f87ac2c58e178f0b3aac7cdf27)
(k 7 11 0x1151026097c1da5c9d49ba47052f8d130cb937aa46886897c6f828f517cad5aa6452e827487ab447ad051f2f86d0e936b0c61aa42ce8274b04dea114b8c80e9c3cde9682b3c56afc7e2b447632d13b4468344868d368f3246cf47d0d22e34829cab18e33ce6e086d12fc8b5907ab459f0b2f82fccf1c8ae7d1e609b90cdb05509328d057688fd72886891ba59ed121ab4de91))))))
(br 77
(k 7 10 0x17b6f42cdee70a0a466fb7c7c52cef4be1622b434bc6e297431de5fcdc9bcbc9eeb0e34e65e272a313c3ad9a47a195b0475c79badcbcde3341bebe730ad9cde61ccdf1f9187a99b4317323a5bdc7b96324b23a58919cc9195c63e5e4f24628dda1d5865f469231310750ea6d2fb0d1a264c340ce413c733e8f94cd2d42c7)
(br 61
(br 72
(br 47
(k 7 11 0x414cb11a5ca8c31c73468393d5a6ad0bb0f53aaa4e6a11522354231c6ab4c395a6bd568395a6b902aaf4e55caa439c7a9cad3288e31a6b931d7aad2523d45fc14e639572a13ed0428d721de659cc39946b903e944e66f50bb42b90b33ce3b185260b4f0b9ad91fb9d2d4605d39a857623f4b5bda6334234a19195b69bd5eed1)
(k 7 12 0x142b3296d31a6cf0a63de462edceef1d60e642696d3b7afc48c93923778ec9194d1a38c7bacc299660e6b31c4530fd2c7ca9a196d177c8d420a6bb3ac8d8ad5dbbdce52d273ad7e4f1057b92f758399b451a3434c7eaf682ad2c8c52747b94676af44e58613b39a78a934c629434f298a95fc14e20f5588bc588bf32d9e390a65f8e32fd5a1cd42571c64a417349a7a030529a74fa6f))
(br 70
(br 58
(k 6 8 0xed1d830e724f38ae417e46a3061569722267d5a8b976828ae43d5a6bf61aa41cd52474bb2791d84839aec5d8e651d2cbf7685f1525f9392934d9793d86a1)
(br 103
(k 4 7 0xed8d99a3a4ed5caa45d90969a8417d42a3)
(k 7 11 0xa31eaad061d24d62e4bf2f061bdc8e15239bd4c32fc7c8d846d7773a5a46ef18628c7bb445dc25de5245d9ac28576ef27828d6ae5152ad2fd7c236ad3e87d5c880ae53a0be610fac551af4689ca284a30a11a6a9278e3519641ad5217d4644c966f0d3179ee46cf737c069e152f708db0c2a586f7808c313a5192e3a6f1a6518a3258d314654bde02285ca5f8f83a461c04e569aa57f05)))
(k 4 4 0x10920a6f1d61bc61a85ee2f)))
(br 55
(br 72
(k 7 11 0x4bc9cd3c3f4c550c9c11868914a7a2e071b88f4fb05628e50ea72af46282e9663e38d730f73d6b71f8e876d6e17055c8afc6c1d5520cf688f73d69f1b11dcc1da753e98a18e4546d6d425f0e317a869c4a590da7c158a1ca1e95b52dcf2f24649d4b3c88ed2dcf4f5c92724f4b0a23b4ea8b8b9d6e532f0e949e4645c8e9fb05a5d3d4253)
(k 7 11 0x18c73c54a93cc979eae51e61ca3994d420ea7d5988091c1c4ea1ce0253141699d666860d24ef1d50139acd3a8107325854936020e64d798d11e68eb0418e718e438e3b592282597cb210c53279c58a09e689c6471864ddea152259363a72a02530ea344c2282f52c97d428d))
(k 7 10 0xc539c0a6bb278618198c5eabb1d4bea1166508e72853a8118a1d57214b5993dce25e2993c3d4ba45ced3a97d429111b3ddde09a52d76ef278f304526a44be1144f1c67997c1e6451327993dde09f4f1a2912f9c58a1c66884f5dbbc2797d428d))))))
(br 95
(br 65
(br 51
(br 161
(k 7 12 0xad48bad270b931d5adf02bbad2abb22a234899d6b30bd6fab52a2c73720489b1d321865cb7d3a37c4d84dbb5cb6724e18ead6f8468c72aa5577711882b5be8b0c74caec376500fededf4583d6ae0572e5da15cb97adc6df1310225573275dc8c04da64811f8812f4af636f84a537a4acf150aedf7584cbac3e9022bca454ae576b5)
(br 145
(k 7 10 0x1051d2475daa90afc151a08d398b91bd8c1eebeabc4d2a44c5bcbe17daaf54caec858e95c6de0e630c73b18748997ac845cdc6df3d08baa9762df552ef265c6c745afb7c2533d25371b18114fa992043d52ab95d89506656cdf0512a20440a343b6a26f4eb3c1029d378fce727)
(k 7 9 0x10b34dd75b12a4c835a7586081a2b4c1f367948a4bd5ff63858514b5ca6ab5b29205fbdaeedf5f89c9caf9be47555242e904c8fda6430b14c9aeb637c4a5a76f899291297aaa42a4b5b5dbc5a692adbac7c96b75c9e1737)))
(br 43
(br 165
(br 117
(k 5 7 0x3c8df4e9d48590b1bd9c23a75c1d5c5c4ea2b57b3713a3190b13b1d3a8792446fa757b1f)
(k 7 11 0x554749ea3a4ea33df36b0f54e898c4537251554da16395ff1f08ac75d224c9172c5c5c87911aa92f90d2f5170f25497c3b57237b1b7c1da1b89e8d5485c8d53a3b43a4ed5cc8c469fe4dc7cea37c5cbb4769ff1f5e9632c43a5521caff1221abd43a71377a8e0c549825adff1f8bb1c7a92648877c5ce61ea9524431a9a3712b23091254e717b1877d9c4a9d5febb))
(k 7 11 0x3e44dbf5522748d12a5153afd6f8431ec8b87ac5d529107ebd4e62a4fd89a557723016aa913ed76f859be42dd737113474bd01d486794a88d5481d63b851830d4ed8dbe068af6ce27a445e90b07594c353adf7586fc4c58cc69305aab4f21ea5f2de37ceb130df3abacc2951a267a457743))
(br 39
(br 114
(k 5 7 0x45af5170c793a8614b30aed5a931763992252ca18e691aed16a907fc7e960632f6971f7598e9b)
(br 170
(br 165
(k 7 11 0xe7273ac7589b1d67585927499bc93b3c136939b87524cde2049d67ddc4ea12274812656aff0939b9271d2768d4eb1f87c9d71f0ea49ceb4cc2cde4350910b2647e49ad5fe370ff5d8195328fa6da626444532657589c11abb13693bb9fec7)
(k 7 11 0x75a8b5b2be85ad625285d26b7270a2aeede31c1f9ce4e44cc71862ee8adf18e56ce727af9711761ccf593d243d46fadefdb898d11fb8adf9318f7bafd16af2323a0a97a9d6d3858b5ab47e9ea3addb7b11d7aad62737116122204c73ec4d761273ca64b2995d743))
(br 142
(k 7 10 0x1aabd45c17b43a59766987d22e9156a4c3798e1ed761437f87f9d663112e5161247f8755c9ec3aab41f58f230de06275569cd1aa914b69911548731b4bd0e68d5c8bd0e22f51a431be935aa6c7c94ba4876a2f4b6387a91774d2da6143c7be4a5c5dbe9d)
(k 7 11 0x912b69d152df07548df2152537ab1c39bac2362e227434983ea4404e7518d5a3fcf68d548d50d31eb17a5bfc46a86eb4caec5887d18ef55486a832bd4911fe639f56217d6a991ea10263c8e262d5fea95d8e718e7a9728d16234ca1aecc2930920aaff75915062a93ea646a9297a8f91171516235532f5a092352cc78ba455b71))))
(br 47
(br 147
(k 7 11 0x2aaec1f8369227faed2624448b1c3d4c6bb4cac41f85a9be3f8686516ad31fe5caed26176639e532073378c75e9334148ab42c47e01cdfe61568f6230c791b2d1a3d4409febb31d3231c6586f39d044cb4522a9)
(k 7 11 0x132371fa173635484caa576c710bbb8f51137e9eb71b7b7c6f98e10b3783d4e954ae6eedf0b95db1e474b01f8a88e90da5ddc244b91bdbd7604dae46f6f6f8431526b0c62655a54aed8f430858de2a15b4b0adb59d207c4f6f698a5d6c6b63806e934dad48b8eb4c8b549ab43583f21aa5bf37))
(br 99
(k 5 7 0x127372e68b87f86d2464eb149d2c769fa1228ec9dd23e4ed3a48723)
(k 7 13 0x8f9d4cf12a13a8d1bc8cb18990e6274995ac7e9647c26e3f4bab81d5298f9cc4c886d551d4e8de4eeb2960e6a484c9ca377f872bfe2f4bab98356c89d7c24696ff1d252e3e731f264ebe030c157294ad50dc18b5264505caad7f83aab4e63793b4c2e6162b4adc7ce60fdabc8c0876b89cddce2ccad1367312a305363088d26ce6b51324dcda2e486a91272491f4d8492f572436de2d5174366e39a746edf))))))
(br 69
(br 93
(br 47
(k 7 12 0xb9a4c6381ec7e3183f69d6edeaf8f557c40c1499bb876d7e272302b5df7329653149a5c75721334b7f96f89cbc2a4ef2be57ee2bb84724ec6ed5c98f24c4c92648dbe16ab967dddea20b1b1da24c997adbe2743)
(br 51
(k 6 10 0x234a18ff0ff3dae43d646732c8f52461eb2350ec76707ad6d1391a87713eac4990e99186b1eb233983aae40b4fa81076a0a813e82d165727b899134bdfea9)
(k 7 10 0x3dd5c20aa189877c4d266508d5092323562c71be50d1a0589c6af13498d30ada36c7232c743318d32842bf1babc4cff3dae458c0c135a36c7578d85462e2e6be8d01ee0b5b5cdde467315b91811ab95098e86212ef46c45e13233985357dfe5cc0d5a2bd6df2317215a2e5436f1f8616ca5bd6a9323643afd0e264f)))
(br 111
(k 7 12 0x42c3b6169d13750cd6858a19ad0b4d8f549ac448ede05fb7c8e16a9062dc417146a860a1accf5f9bc042c5fa56c469631306a8fd58984ad88dc5d268d2488d6397c9b82c6835b919cdea0e650c7ac8c875b2270b5c91d42dd6ad)
(br 165
(k 7 10 0x155b7bfcb1c8c32d9e7305463b173983f682ffa186897c1ff872f8cb398dec69310b0ff58d56862ef171732312f45c25e6311b171ad8d429339b1c2f85bcdeafc8d2f3989b45c3eede5f22e7293d9e1fe5f0509cd8f2f23a1fead72c5d260fbb78b93eeee2f85c8fcfb7fbd616d3)
(br 84
(k 7 10 0x44c3fdeb6302c8bcf62e45690b3d81ca485cbe1cb671eb491cc7ddeccf6f17b3e6173709b1a88d0e233a04be067ad929b1adef58599f230671623f399231cede0c33fedf438580e95cd8eae733fd9f1b)
(k 7 10 0x1674347db9489cdc7aa624067a3d485ae529a0c8c808c3395621ff4156c6cad85693a1ec8d5089b3599ed391857e4661d5c476c661cde367310d9b90b39472bae863ad6a3ec86c247a9d7632163b446bd4b216a74bad371d11ba19a634c7d9ea75a352a50d36e55882e5de504c560a4c7587fbae9a1d767a0cbc2e4ea4cb0e3d4eb928b1c6e2f371824a4b23be82505d663d0d5b15)))))
(br 73
(br 93
(br 47
(k 7 11 0x282ff23a264b57fdbca58a5bfc2e616add8d13b7cbc8d96a3b44f0ef5ad15722d5ea2d4434faf536856a6523430869d5ea0ed25542750ca815c858ae495204fa3d43fee2102535a8ef869f4da15a99345221da2d4761a2b9add2ce727)
(k 7 11 0x2b572751f41ea509f41cb1d50ae41daa15cd0e4e2c49509550ae4f6790e2568f50615a8ecafd6e4e1173feae3fccf45e96ad8d9cc3be262e47fdcce60ad8bae4688a11fe7aab62e73a587505d5ca86864f0b57f8e650cc644c5abfc89cbc3e8769eaa189d0e52142285caff2c72f16634ce658ca8942e57fd2e2e57))
(br 177
(br 111
(k 5 8 0x61894a3af593c6c23aadc9cfa4dd2ca191d7a89eb25865723a26c752b56a5f)
(k 7 10 0x1940bab497d6c3452206aad0b97c7f8a10f2b5729555691c2931db78d10fd8b91d3fd9637a58ef2c6ae2444705056aef7fb2e4f1b06f0bef9939091bc730ad399a223a979ceb7270fd7f9d245cf99b8979f35b938de96d306f0c13c98d720dab115c7c8353c8da631b8318c18bac43948b95c92a2e6f1aa84e61a41923b47a3731a74509cc7687d13a489ad62212495f35b509be4ec7))
(br 9
(k 7 13 0x1721d8cfadd2c5bcb7d5f162025c63ad150477c5c45d27af8c1ab917a58ecaf8573feae6bc196f22b570ff7ed2ee71b15f9392724eed1ff17a588bd2c45d4273b99270b93e89b275db4ba1b1c72861c6e2a57c568d78316a7c8b5245f75b9385693649c3793cd15a9b4474fa4da740f45d1730d37868c9cbe91a5b4c2029b0a5acf278ead4da50c8d91b50caec34e860d739bc6ce6df)
(br 57
(k 6 8 0x1bc72cbcc3adc9c8b9250f57ec5d421ff271795ae4f2f11d2ceff72c5da74b2be8b882d7cabc5c764dcb5d5cd62deb5cdd8620a8bbd4b5a2f1d23a476823be2b571fe8bd2ee71b)
(k 7 10 0x12724f1b22e132a1a1d2c5a84e89126e4e93dfa4dd093eeaaffa583d56aa116ae5027bd56aad0fa5acadd263a9d1620565986856ae4ba15a372fa464ed315f8d91d938be29657e3647687270abdae6e28682d7e37133e80df858da7586df)))))
(br 77
(br 111
(k 5 8 0x14b4dc409720b9b8d945cad51b4323e1ac739bc044e8618e644cde9d50831a7552c9)
(br 99
(k 6 8 0x3ec2987d95c496464f318469f65739d2c394ed918e51cafb0733a88ea05caeda5901102e58aae4658e6264649f67d0fb919ecce1ea352e491beec6a9)
(k 7 11 0x73424588f538ad40e71f378279ec8f98e860c637b1d2c5ad1372894a7aa0c8d22109075aaa52b533c8ce64049b937a4ad62a0672d66f131729489903dde525a2d5529b1c8d5226e1d497af6de571fa4c8f6cf1ca8e8a6bfd2f1ec3d4de4baac7e96d3)))
(k 7 11 0x898cabb11391805576c4d02675d9f4c31be35576177130afaedaa40c9cce0dabb058c4e360ef89aed02673e98633c698e593c7c63c23d7e3649e46bb077ade49cc74b5dc248fb0ce6950c3ab91321a424e74b2962a6263d4e7576984ac24256136f0f968d5d76068987572bc6c898d148d4b39aec9e48c44e4e2c475398732a43ece72794b4c3a9277cc6cce91)))))
(br 99
(br 77
(br 47
(br 143
(k 7 10 0x3b4c3039dbe474f0a2dec28d8676dbe475b0c348ede0ae8308d769875fc3d0c7d8df3ecf615c76d7c769be472583ac744e5db5f0ad679ec57418f9106ff23adf3b6861417fbeda60e93e6629908d5cbb6474b)
(k 7 12 0x1caad11654aded3076d2ece3b476d7f1e15c76d8d4b2a43b4ad99ea9b1e3e9f230dfa58a924491a2d4206348b3c3fcea67916b1dbdf6106cf11d67a8c7d8839ca460662ba0c0333ac2dfefb48d476f0ed678669becf418df01ee52b941b3df763c7d0c1728ea16cf1f8addec3eedebdb3f1f37))
(br 39
(br 65
(k 7 10 0x296931a60bd7d95ca78bd7d8b949d2e86ff17a1cc899b4769bf1d5c9251ec1cdbe8d0f932a655acf0add44adaf75f9186515c9c8f9389ee861e45698c4682b5f26d3d92331a7454832a34631317ca655a4d08d3988d0ad469cd9e5e8ed153233195e971f)
(br 51
(k 5 10 0xff2922b5f2183a486495f46d26f723ab8afc8eb61d323a1c7c9ba461eb7b6487d0ad74c8da72f)
(k 7 11 0xd32461233eb3d463b4508ed91c76966322644ef629f13699ac2f4ad2867da96b9468e36481b526265258fd2cad9ee3963f23699ec44d439b9437d8cf05ca04c63dc7c930cf318ff4754343a5854dbc2e453e3e71a59eda613246335461c43e64b23a597b34cd614a475a74b099a5cbc14499568afcc51d15b4b8fc8cf64b)))
(k 7 10 0x274729f691039916815c9923d5a72f1437d88ba59131a74b01fa5d0d06ff115287395c9521437d8fb69ae4f62a54614311b2351ba4275dab9609230e6830d3a58a591c9491841d2e86fb56b3c7d8c93ec7d9ce461d323698f514974b4e5e4bc1f739b7d0dfe0833eec74304eafcddbe67)))
(br 81
(br 47
(br 74
(br 143
(k 6 8 0x3317614a79234ae29442cea7914260a34667318256c468cc5e95e82830ad3fcc3388a7a1661d341c8af418090b11441bb4419f5227b)
(br 199
(k 7 9 0x38ca285ca0c85bee4e0ea57a1b7c8b9be7488b9bead7ab3c20c3d616fbb18830bd1d6de252330f76f85bee86ff24e20e861be7522f419192319a19a6f9190eb618254ba40e466c8cde48dbead6787db3527718948c34ca85774f)
(k 6 9 0x919c648c3f646bb286576f83d62e6fab59e141b799f171be67d0dfe2234b3cc94879889652cf2986d0c868ffa4c6c7d8bb5bece2a6932319a2359e3d47db8d833126187ebd6836f2bc5e9f73)))
(br 69
(k 6 9 0xad069ab522246a1469bc6188da79fe712b63ee8633ef633c56996ffa595b50c9bc6c2e5fe33cff48d2c4303c547190b0fb85d0dfe56c7db8e9e67b345ca02418a12b68c855a2a355adf)
(br 70
(k 7 10 0x45d0d3d448962711ea6089121b23589f45c5821f67faf4e2c517a3192308ec6472296474f3e8549fa831cc3187abf4ea20c727d086ac5ea52ca5b3dfe6f8b87a9c47a92339ac5bead0df7e9551fa4f1ee5559e273e8630a922aaa370df5688ec1552552aa10cc6493785529652c7e89c5e4f1fe8f98ce6a1)
(k 7 12 0xfab1058d155a5c8d3324b17a9d47d906242395f67d628669f5429924671866c8ca0c9c863d4ad678a4d8c2e616fb176859f62936f106cf8bd2c1736f42df7437f82a4d3af9f42e506ed0837fc5c29aff10717a5bee3e1427d95c4c8b9918b17d8cc589328310d9185698b393341c94238c91e0f1f271eaa9948c515a2f58b271ccf26f0ea7a8699f55a2225cbed0d629ee9e91))))
(br 55
(br 65
(k 7 9 0x10d3ecfd01cede67bfdfb4b296aa95f1facfb191d153293f69f370df948ffb79c6ad8fd56c1eb5550850b7d2511daad5d5acfa5c9c33466d7eaa2e54f0a273549fa3e494909aaba47484aaaa915696f5ce3e4f23)
(br 41
(k 7 10 0x48b34829f42f4c148854a6480af4fac514b0f34f498ff1c6434bd9cca4938e67948ae419e9d40893855619d47ea4e37c5e7d4983ad3c28982ff19ac30e2c948a8419b4f949fa39442d27829e431523295c8b925e3dd23a7b0c85bfc862a59e2521cd45a09012533961d3c3890b72bfd8295)
(k 7 11 0x93d049c99a284fb93d3cb89572e6460960f9a58d4e6a19787d8fd5083ca5a472125f7ba794f050a4e972f7f8336b74f0df2854f25e0c15293a7854d7e6e06e66a865f6311b2c4dec62364e3cc2355b5b3de9e1e72714150cbc6690d23a79c264f4f7187ca6f630e75f163216a5884d06c67350cbd9647)))
(br 39
(k 7 10 0x47c1eebe7d8509f65ee31a634d721026084e735094c1ca48875395267350b2c48d9a5ca3210c7bad891d3d7652c45e965720a2e5da12e2e1f650deb292bd3c3d706afc9e3e2461ea738b9bead6786781cd5750aee2e534bb8fd2c7d9195c87550d0dfe83)
(k 7 13 0x66c8d271021d5060c4634688d2e7296088d529cc11a45ab5f634ca5916fb2983987adbe4f6302e4bda6c7df61ea4a8469cd420f8bd2c469534341bfc58d1a45849a84a648ca10b1a348b56bed960ad669732307aa34d2334b95e860e4e493a8b93d82b6aacd2e4a34b0ff5689503a8d652bd5cd0d06df1424643aa8448ce61d48d6fab506cf25e1a71b4bc9c91f1f76f41d0dfe45c8bab59e67))))
(br 69
(br 55
(k 7 10 0x334808fb9c91c3351a830809cac519a71408cd0ff82841c1627394751aa10e21069d5c848ce634d235524617c83a58a5b4e2ae51fe1a646ba5861d3135cce52a3547e82ea551a66a0c39b9542b1065c4d724a51348858ae4918a846ae5be1a63cd1b4f1191eed34a91ab9117a7a5ef52c669a16ff39825932a110b4c91958bed9aad)
(br 47
(br 80
(k 7 12 0x334bb58c4a6de2de833ed9a079d26df172822650b66d0e96ff04b18657528f346813a34e219e4b2275b4650256c7bd2c3dc1748d8b9ac4e1e68d48caf6f399013cc46a4450ccf2abfd9a33c23a464b0ba464a55695d774f08591d4a1d323568a591c505fa74c8d76132fd0f51ff4556a3506df)
(k 7 11 0x8b88f1934d062468a9be30cb99ce3d7346a54588b929e912de6fc8d1a1174688d1ece74f69ab47f922315e62550b3148598a394f3a58c5669befb3c86552c15affa5c545694f5c9cda63ec85d2ccf07b1c8da4748e95a2715ba58fbb7c5cad890d44d3b7c8ce62559b4f1722e63a56b7d1aa5))
(k 7 13 0x39ab49780fedefba1bfc588d320d72cf0cf918569ac45e2691b2d1a0c6ad41b7c1cd4a123299ce96142359cd13698294a61a66b56852ca5430b029d2d4258c29d2da63f0f31e6cb5081cd1b4b50ca1a97194191958c41d0df62e46097256d2da62f7f87f8f546ac4295a627506b90f5588bb74982a167856856a0e468d0b9106ada1bec5354a4647da9489a355a296535d82a8e68d41a85be57)))
(br 73
(br 55
(k 7 11 0x10158c85ce49cac686c9c93b4c8588eba50b2e90b0c39cca462c74ea060d2c9e831cc65852cba4f41a451aa10699c9ca07eca4db270c9179cdc60e23686d649f47350863658f70f2ed10672a8448b4d72b10356927aa8437ee2c5938a114228522cb4694f11d74a84315eacb29e4747ba5a0d72a9)
(br 39
(k 7 11 0x1528308d5288d2a4d6c511a698cb328534741f696ff41ae41cc6f965962987d495a652cbb17623a752965d9e4a6b924e5d864c9d3a7d24e549ac52e5e732385dc4c6fd0c2345d9f4394fab97fd2d06a1)
(k 7 10 0x798a6a124e0f392b16c6d3054bcc8e1e461aa50630cbb09da08b991e2f4b05ca74c62349d28a0d42202c52e5a6ff12752865aa4274a2a141b7c5c8629973720dbe1d24734c628b941d0dfe152d3212648b1295a6952e65e67)))
(k 7 9 0x67748737e87199d1a950fd2f84c8f7057483da547a8ed3da3572a91f21f4df8cab42aae61eb17a581e4faad6783a9e47e9cdbe1ff4b094dcdff131527488d7ec8c33e263a46fbd587432787a9d46f8b7d0d86e90f56f8553d5fa5d0f558ab47c9d224efd39a64bea1)))))
(br 103
(br 51
(br 81
(br 89
(k 6 10 0xd350c34e46a185bcfb2323b431bd8c2d6361635f153570e97e9df63919cc55e46556861f27aa542aaa195506d127b0994848ce6b54e95f50c648f95ad8e3727)
(br 86
(k 5 7 0x11b2360f558d8e47170a294b1b46b447c89d4a5ea16341c9c98c6c41d0dfeb5)
(k 7 12 0x246ef938299de17eb72339a368d07aa34be0e68d46c40a75deb520a11b3fd1b1d5ab2c2d64e0b57ac9e4610bab8bbb19cd430b13994d4456a1eab5b782228e95eef430be5c6a323a283ec2cada72a195458ce64794c9da2831273fdde08348c9da241408aef93a94ff60893bbc94b45760df1b20449d1777bfc3fc859066254529408f90ab2968bd56a95)))
(br 73
(k 7 12 0x2ecd31721be83b18812e627430408f55ca0d7669c9c172d37d963939cc08356b7e86ff0b0aab45526be2d4b32937317205ca34b3315688eae4a6599bc56b4eae2eeb50a52e60a8d05cad63a1d482ae4ffaf91e871b)
(br 89
(k 7 11 0x3eda6910f5328c910b3990b8db4cfa992861a64bb182a59a69c6c3ddf72f39a261256488991c23a056b5f07cd5ed6d393a5469957918132bb6fd0e263443e5ea698d31a7451a65299123446aa799233983987aa04aa10255b5ad65220af53a572951be216735aa764e83)
(k 7 11 0x1db2319ae455d230e7292e62936393bfd5a9907fd8c586f6adc4e4e11a749cc74c4c748ed3a6523b4e95cc9e46334a52260aa6694a811ea5295e4f29048d1b717aae6869505a97c779bea55c91b2e469869a4673358b91cd07633fd2a8b))))
(br 43
(br 77
(k 7 11 0x7ac2d430ea2c5023d509649093b51b231233f5d226ef93d64a3d5453fe122842cd429d76d2c28e8650d234681ee96b31db4316656c8c919724955a8314951bcd422cc39ab5f6f72c68987d9187ccc4979f2f5a58b9149b7cbc918b997d2e1212252d6f60cdca5cbdf6d3)
(br 81
(br 65
(br 161
(k 5 7 0x6fab494a4611aa108d5aab4bef5059e45da12c2a86546c9da2910df49caa568df0aa45995a2a5)
(br 165
(k 7 11 0x3a47ebb485a543a48ebd62f6f0f53f48b89ed3258a52464e14242cfd34d664b123aa9e7274087a8f585ad4b2a9b1939d141f35566846ac45094daaad5ea1befd21698bd54b3705f0f2b50f593aed423d4938f546ad59623f0b1f327050dc64edf45d5aff)
(k 6 9 0xd39b8733fd272aa3dda28b87ac9eaf37c184a4de68be4688aad354929aa49bd6af5b1c2c689d216af50d17a9ce161a2731befda78ed3d4cb0ea46868bd4eda4997631d215468ade8d7ad5e4f23)))
(k 7 10 0xffa587f965966f2965cc3fd6b4b659ccbe8d0b5458405025366876d0d22a11ea08e7ba18e910b5abd4a6216b50df17bfc64a9596951427992721648ca5c2d927329449cf91ce161be1cd6a470aa6f3db352a3b4d31cd22b3))
(br 89
(k 7 10 0x49e220b55cd2d762372529640ad4fb39a5405d76aed427d897beda6910568633d9f57615a4f37c2e8f6bb3c86f87cb7c92790b53d866ab4c2bb10b939d2734a82132710caaf70f651484ca4aabb0f6514fb56b4d223bcad187938e6f724652df24a5fadf08bddc4f15a73a582b56b4b93b4d3a83)
(k 7 12 0xd30c62864743046a541746e50e9ea1919ac531d22f437e325a90c30ac43d48a8b9a291568235beb907d58ab54a076c6484bbcdf89d3c5c8ad7fd2c3bd2216a1eddb6f216df2f9870ed5c8ef42e536f89d0c529093b4f62c4631ea7f8ed5c9d43aa4a2448a50cc67b3089187b1d6c61da6f88455a1e3c7495a609be3f11da18ad3a647573cc9d4283))))
(br 55
(br 81
(br 141
(k 6 8 0x1cc284cacb1da45caaad44aacddecd1423bcf945c8e87346d3d5a45c4e5df4f284a62b4b518298be596ff)
(br 145
(k 7 10 0x63d570cd8697c3715255d9b4f252205526687aa8a9da5a6c284959390b1717ac9d061eab10ad7ac34be3b5368083f56285bd5976f095275662ae9b09b2b6b6157aabd48bab4d141ac51a106d1068a35ea4f0ef598dd6a73)
(br 165
(br 155
(k 7 10 0x1a2f53076524a3d62e3d60b591369383bd6af51ea9b0f341967274089b0c3dc5eb27399172f465915aaad5ff4d1e6749553f73a3f555c49450f53f4ea3a68a834e841ab42af493ed3c20d6a48b451739860cfd56a0c6fa6cb2b2dff1d)
(k 6 9 0x11f5bc24479a363a12ab382909127a6927afbd56a7329e4d868a0c9b20ab33991f0ef3d56a73a289511d25a0ede9d0b5569935deae173a6d54658de3e1dea1292ad15a8332e2eff))
(k 6 10 0x4aa6f272ae23b579bd6c26c733feae098a54d17c8b129a1ce92b57ad8c688e75b938a684e5a36f7b927abe0e6f0b))))
(br 77
(k 6 9 0x23b4b3cc5889d1f67356c8c52e3e58c4755a2e31db1905475674b44e6edf1ca23a29affaad2e3e2c42e68aa5c243f5d254872ba50db7d3e46d3)
(br 73
(k 7 11 0x5cba6960ad468ad8ebfdbf1711da580de96ff44dbf370d356a26254a108c9df555a9be2f4ef69ab5fe0d38ec5c468cb1cee2ed129456aeef196f75cc6c8ea3652de60568ad6a106ad7f9a40dd6a2d4508c6b34e9f5be0913d8834eae47f94f8e8a89ee52ad6994b0b8a8b1d5691d5cd6ce727)
(k 6 8 0x334325323d52b2720252d5223b7c858ad948589b47a9cd2a1eaad4eb4c216f54c84c91d3a2740869d1ce4e476f839a6417273a2a75a683))))
(br 77
(k 6 10 0x13276a6e732deff0c139923b792352c4593e4a14b979ec3ce6ec17db4c2e52665bdc44e9e3040ea433c81745ae42e506fba18475720b920ecf1d7fd0e9611620e3a1eb71588fc0e6ad60a4e6edf)
(br 73
(br 92
(k 7 10 0xadb4c02e835dd0c3d91a9b827aa4b9aec469cc8e69c6c3a47aab4e60f6ed0f63463af55d85494ad32eebb278910d13b47698577270ad22c56ba5a61a7775d93c2e050aa576152bbb89ec34d1a568ed50ba46e11af523a1a37188ab5ef4b)
(br 86
(k 7 10 0x3e91d6a11d5556a8bd2da6ff06fbfd6a294349314686936ad44688e305a6a33e9245d8f7528bb0b57c841c75be177f8d328c69aede60eab52445d83a91a617f8bb489f486650a92d47b86e8da58d1236c9296465278d898c9deab52385917623af522245e3a59b9874cdeb74b1498ea4a3fd555abcda673)
(k 7 10 0x18252a34468ef0e6f352ad48307e9cc64a3483528df26222c734683fe9659395467d5ab2c2f493ad45e952e97f868ad5ea2ec60b454a9523a1a634d16a52488e9f2ff0658ea94519de4bc51c9da6f55a9054741eda61842e9f47b239943da0576a1)))
(br 81
(br 57
(k 6 10 0x244799228d08d23b2ca583d4b57fd2c4e1320e54a2c51a2768a0c0c22708f1f16af30395d34b8b9236f9a2b146ab46f90b22eff0668fc9d822b72704e833257608e0c34b13a34689ed6a95)
(k 7 11 0xa52f4b52841389189c922f45e92cca7d1ea07932aed2a46c8ed2c5ad0c3d5624916225576655085abfc469955a7b1de0f6b50ba46ac5ea08d8b9620f34b5a89dfe12c4c85692a689851a2a824a942955ad32584512a553d85cca83))
(k 7 10 0x79a8420542285332317291b4c294b14a8b11ff1f5690b3a57248c1a6b11a6754a933273984cb444c922ad1421231368a0458845a94509ee9611d7698e8685ae42e37c162ad1edea1f0f61edda16a6fd2dfea10df5690b4c9cc8e83)))))))
(br 55
(br 111
(br 81
(br 145
(k 6 10 0xaecd01d4af6366ad486af44a966334f522e5222d7232c598aab457194b34252f5b8ae507390576599a1d2bd5cab42e355a29731d)
(k 7 11 0x11d3acb7917b98b91cdf75b02f5072915a2d4b941c2ec657c9487dca673830b97d9ceb72715f2bf2945eb64a42e3292bd8df7370c590919a687adc419662bfeca935be3a42cb8e0c0837fc2ec620a85c344c90d46dc7062319243423b5562bfcbe939383b440d051db8a1b838f8430aeb3173391725f16641a3a64bac196fdb7926ff0ad24c5c9ea64d6cbe10257598688bd2b9722341d8e2f4b))
(br 89
(k 7 12 0x11d297012c611d21a1fc1d2e3e9b0636081d2bd9395444d7aef5a8c354891923b1b0c0ae5524e8990d5239a05420553bdd6b51277aaa53225217afd8b8951dec1c195c4de2630e466b0b5d2e4f1f4ea0c2375f58e4e58c49c7124ea961c6c24f1d8d8792e28b99ca298494cf6c6eb9b84353a7d0839ea4eeb1360fa839393c20c93a75d64d8de9693)
(k 7 13 0xfaff022d525f7ac6e960b2ad3fc7d8ef2356a7d11db1a269b9ba4c0bea9062aa45ca86e3390cb20d531d9188e96bb8c4c65bdc4e9435b9b8628286e2a930815f89dc5530518a89ca67a18b1d0a154c151b370835095b1ad8b2749936c3)))
(br 81
(k 7 12 0xad92fb184dd6c97d8d52186d1122b90c2b323e9bb7c8c978b91731fadbad1b29e3be161729b1d64dace3e42c568c1af5731f0eb17a9b8facc6e0e6d121653c6995d0b48926b92cc91a5e121b1cbd7a858bd19a3ae0c5057a4b8fa6ede10b24d72531d6b327d2c42e3a2e6363071d17259c5cb78cd56c395832bdbea323a791717293172608d1484b966c2ddf57)
(k 6 10 0x1724e83716313d272f59bac3591b498849015ca5484a645be9e835982a71f1f2b6b1cbc277067fa475703ac7541212a087e3e4a4949852f89894984572031f91dbd36d3)))
(br 89
(k 7 11 0x952e2555a85741c8cfb03e52abb24d6a2e31341825552b506b1aa7caec9d2ca0e475f0fb3e8409ac571171aec61632bc5d3a592264e9134c90d0646c7787920d8258c2aa0d6aeb49cdc5c8fa10244cc38dad4184ea204aae7498b92f43045caecc65e92782a046196324e57948c39ba4c57c30e7ae7948254aa611f32740a64127637c91d27b05b3a750743)
(k 7 10 0x2c6295133ee6e930d62e4ad9ee56e46cb46884ae5062a4830b5548531d6a19adcec54983a4f91ea5cdc6c64dc8345d0d36c30a90e6ad17291d0d1a0bee7498bb8ed3a6de22f6f7e8aaa3444cb2a9afc8c9197115a5c967a2d7eb60b9b8c8ec7271a223ead9484091aa9116a55cd0d06bb))))))))))

set_option maxHeartbeats 75000000 in
private theorem block4_2 : ClosedState 218 (0x2000000000000000080000800003000000000000000000000000000, 0xa060008000000000000008880000000000000000) :=
(br 147
(br 95
(br 73
(br 63
(k 7 11 0xe943697632923bd4b5d9412075f7294352cbd27b41649030ad94e92bb899f4589a22c67b2156a1a2a13a94da583ed0994ac4a16487333c285925354118d635f72bd41d34d2e8e92beed1daa15d8b1943a69435ed05cab90730e23b296530711742e29acd3a1eb413ec3d4fb513e47d9325f58821bbccb0512c9cc609f668c354291)
(br 57
(k 7 11 0x90ab4afb94122b1aab0c504e5698d394dac5055a3585f0dcbfca5f6282ad0afa9ad35064a6bb1c0c5841eb254edf72eafad65d898d7c568afbd59629b77adc86c74b0ed1f8b911d3293e3bd25568ec769819489da6d6cde23a619db69186536c210ccf1446f551ca6798b61cc9a69e47c9da30cedc0ca48f53)
(br 93
(k 5 7 0xed286270911d8d52865270ec134c2e524b1bfc2d4e542ae4688d57ca446e5f)
(br 99
(k 7 12 0x28721538e5125afa7ea63f11c9494e394a6a7cfa4241cb531fa9d226b1424283e90d3a53842ae4a10869d0b93ca9dca632524c879538435924f8d44fd4c3d5f22654e14f13819e44fa146493e435429d3e88ca971d1da5e95f32b957221abca9ca4c247cd05226f)
(k 6 8 0x58d4b0b11f2a737a445acd658c31d6e96e515f37a9609137a9c2395aff14d3031d37d4eb64315b1c54b8e91d091539ac2454e2455a3b74856cfa5c9e5775adca37)))))
(br 79
(k 7 12 0x91504d69d03b6162135f0fd4f233d90335b1c628aa29ab91f9669181f2536129129d0d2314e63c0cd6bb0d65985cd0d235d810f16bb0a7a99530229f486a74e9532edaa6b8199c4642328aa4b87b4d56a6091aad4dc20d59e8489ae9a15f536a6ed638feb648d7614d8495148c8c8a8a6c564a10b6976d4d9e73)
(br 83
(br 63
(k 6 10 0xc952e1a1ec76f5918e514b91bd4a63d4e531b2c04ea6522430e57a92910299488ccd65545caeca6b94c703)
(br 61
(k 5 7 0x11b1d2861db51918fc5ca262468988c3b646b91a856c84d2bb)
(k 7 12 0x475d2d30fa1f53a1132e53ae52926713a275ca218b908d5c9e4ce3b698d508190cfaad0a689b958e630914c8332647283f7aa45021323f4e84687f43091aac0d8e2935b084b56b6b1adf23129434c70e505f48bd6ab6f15b21b1c0c2349930ca8a44861ea852a2911f872b84869876a9ca911b83863a30daa8d0f54091d7ca44cf53698910fa33a34339fe3e45f2a23f48a65766b)))
(k 6 9 0x2ec37adc54ce513a7289194c7348bd5962aa9d0cb0ed3ae51ca58c5ce2d3a04e98dcb41659cc122992582054258d094c9ac66254a13acb931aee067f))))
(br 105
(br 83
(br 55
(br 169
(k 6 9 0x7ab2492a1af9074ac5260fa4890cd62142e5668923a5cb447c96f0d7698e8b3649e4a34d07d7a90948a64475263035b23a7c9ad221230d13b1d4081eb55b7ad387272a491dade050b29)
(br 99
(k 6 11 0x554868e56aa9a94df492296e5a8ba4b192989829b84436b75fa5bd4a5881486c6f30144d6919f58af9)
(k 7 12 0xf31e76515170ddc44894b14f335d8c49903c3dac79879d96fe3cebe66c2656624c8787a5836de4242ad2d30d1937dafe4c29b21b2951486fb97161c089d9c8b0e043e51d4eda45c992fba4dfeb613179ae440d3ab71726a8b93150a9316e2527cbcd8a6b0b93196667b18ec15535d8e0618664cf4488c918d34a2daca2ac7030f570a8a42456ba69b23868f50c96abee936f)))
(br 53
(br 169
(k 7 11 0xa699c2445612258d6b72ba42347974ab46e4748133b3c1aae9384428852deaaf55696f5a42ab87408618b50b291794686531d26cf0814e8f546b863a14a142f570d55ca4f10d475262fa650ce7923aa1428aaa3a729f430c864551d52a140e4e4534fa2054b7d0f3510f2c31d8c511da7da4778a174d56b2214f50993eb964a3f)
(k 7 14 0xf51d8febf930f528438aee06504fb90dac9e84c8e9a6b56420408ee7a378685f2fe23492a4cae0fd8f2179864ede30c86aef0e1ea9924a434799b6aa939086194b550a5a693da0890a96aa121aaa94677d0f5b0a7aaad448698f25c78fc1eb611eb55408c53d61a5f81d8cb79630636fa6859703972c284dfd3931e4265c3a5aa38440e061b7f272fb09e1fb1c434385cab57ddbe935b))
(k 7 10 0x1735b172474f540d4c5984c9028eacea78f051bccbea99632c6f5a598729a242f3b28a4bceee5721a21b552bdadf607e1b90db7ae4395eac708e8779c69ac527265c84dbe9ae9a999c3d61a484b97d8325470db797eb693)))
(k 6 11 0x15359a8c29439ab4d62e486ab4ad8ec8695b5cc941cec6adad4be930f55c850ba41e72552844b5552c549b1c298535c88edbd660d63dc2d31d5bc9e929aea78f2c689c0cf6b7))
(br 125
(br 79
(br 57
(k 7 10 0x21b670f748d7c356ca8590bb3890bdebf8b2be57d235294f85decaa95f2be42d3277598c50eda4a4de74b1666187707581a4c8694190bdebe1ee314d70310baab0dc36b1220f618b3d48d7c568f52958a395395cd364618a509ac7f939509dd875b)
(k 7 11 0x35dec0c986a4d674b0ad286183437095cd649c0c304c32beb3bd8304d65706b70dac3585f49d7e06670f30eeb3bd83861ab3121a1d5492a42f3a58629acb5a4e067f0cb9281ee132519662bd42554998a4252e4b454e87915a4269af523292bb572494c115ac90330ecee2d2b3d34ae9116a26456b85927b8694b50dfea3))
(br 83
(br 81
(k 7 9 0xc31d833bd8a2c850dc59dc908ff64862d8486d944850d4e8eda8d56df430f5a884850d3ce1eaa495514252179d2c30e922425361af79c95117a5449e6f569090769d38c5beaa2f45f7b84f09e3b84c35935b)
(k 7 11 0x1ac64ded4b19a488bd0d6535276f728bd15a72dbc121b7d555a2f5ca6b0b95e8ad3265293b5c0ca1925908619676fbd8e538c535ca90dbc5057a554c990dae06670f32cef603b64acc13af590bce96324a6b94728c93d8e531dae067f))
(k 5 7 0x316ad8fd3d450deb0d64a8c949494a61abfa7224286dadcab3)))
(br 145
(br 70
(br 79
(br 121
(k 6 8 0x354eebb0f519653d153a18af7292909fcbb6a9aca305f1dc7631452ae4a60f54769f4518a3171629b87b1b54d673)
(br 103
(k 4 6 0x509963b5729105c88ce6e90d6a7)
(br 76
(k 7 9 0x869eb551da86b443e58a1fc673b54ebb04f6cf414a9de5e486d956353bf46881f4fe6b7490d21aadb143fb2d222ec4e9552edaa6b53d7c6a868a74a11ee356c7317e8e590a123447aa9c2ddea913a61b4d)
(k 7 10 0xfd021bd54e0fa7f74b54749ef111222ed4ef9122172f55387aae5d25fcadaa3672a3692a3798e93d17d90d6c848b1ba6fb516a8486fb632c6a8a1767a0d3415b6a9ce9a444ed2a3451ca4250d445ab6510d61a12544d18ed352275))))
(br 83
(k 7 12 0x15305ee2c5e987533593c17cd68189e50c79b5456dea1e63a6ad4ce321bdc488de151a5848d7c866f3183ebccad3db1cbb0f31b8792f83ebb4f50faa1d142985be3ad1a1866b44b29d338316a65337a8c31448c34d50965e96e431e6bb0d55c8f32c6675e8a8b8d76633b90d47454d0db185ba453af52963d642f36596f0c60c521a750d35d8cc583bbfd3e067f)
(k 6 10 0xeec7062996e52ecd60c53bd3c3a543492e4e63945aa12f915586a8b1116a61a122e549a0d343e945ac8e5888b542461a135916a61a12b1a69d40eec52e53a1cb4156af4f6b731e3bd96a3)))
(br 80
(br 83
(br 81
(k 6 8 0x12253c79bc1df43c79ec3d89d254c61ea2dd3a4a98c5e144436b23ed6c315c34321842b845ba4462b246677)
(k 7 12 0x40d4d3e6b063a58d523a265ab531fae321bdc7e8e93782768a6a9bcc6c70aad4d8a318488cd3db147e6590d192749ea79c8423af331b1c0fccb2985359d4e960aabce436f086b145558a433596753b187698c54c33629ae067f21a3b6a23b4869db4d0a5086855e63af33c90d23a3fb1e12bb))
(br 79
(k 7 12 0xd52064f0b33d9093dca68187d0f6810d6d5219fc3583ea041ad024f7b921196811da5ca44409727b3fd4c1967da99ee2e43de96b33f82452a432cc2461a6b5d95c3fb1c355fa2cc436b6599ec768f535966564a291af8bb15b42d02e9072212e9aca441deb6186d50c36ad85093582e4fb092cee5298fc0f2f56a83cbd47ac24fa992a28485ccf50b2135b729469a1ee531ade673)
(k 7 13 0x1acc707d1cb595885d945f20be732ee9a14a13d86f70b52f9cdc20f71d05dd35d23de1c0e5a6932733b9974f1ca1cb21a68fd70d044357613150e9b6f1eb65728729d27d50e3b093fadc3b8b9212b732cfeb30f9c78ef658f32c7410c51c5f22e5eab72b63f49ec7099adbbceea3)))
(br 90
(br 79
(k 7 10 0x3d4908b0ae6128cd347a85da0572f30fe2235b17cef0387f378732421f61b4d85ba40e638d25661764349b5b62866d0c799f52a07776d34f35c9ec40cd658cce1acb32061fd34f30f73d43d8fe9b533f8ed3cd76a7)
(k 7 11 0x19e9d1dcfeb311d3b82f63af7067199967f778cb2f59ea31761cc5da869962996089278cb3fa74f61dcadb1546b70be2b4de17cf6474b97b8f317286c76121ea64d4ce30fa61cf284c352a2042cc1dcaa7d4087f5292c08164d2c52bccfe33d46532a2718e31f8331763f17a2ec7ea9338f3518c9102334b928d341f8a519af471bccfe7b44903166670d6384c93cca67f064b84a61bccb25a8d3aa7))
(k 7 10 0x505093facc316a6197096798ea31863e4c39e8914447a8b37bd95325050930c1eacb84986510c5489de1fdea54c56b55ee99a68b30b31ccfa2ce129167a7c4e9aa3d49d51838deec309eb30d579aec629ea58cbea33b8f51e671aec3d61aa30e13dcfd19accfe434a51de7ed543e53a86b1486bd4f6a7))))
(br 165
(br 100
(k 7 11 0x434a1314265762b67721292d4ce69f0bb091869aa734f9533f81cd329f3bacc3f87f5385092154d8a9f398314a786d8c628f753867bdd975349854a9c7c94e29dfec503ba9deacb5183b9469f1267f0771fe9ad5024532709ed3e13227bdcee2f4933fc35663310d2faa61fe7f316c753886df4a9d3472b1ca983cd4e1a534f363a9d263fcc515ac71e624deaa751849a7c51a9d666f)
(br 90
(br 55
(k 6 8 0xa71cc4741f642f353a8c86817ce721b1d6c394aa955b2839b96c34da989329de65302e4fe934f879a8d4eb3)
(k 7 11 0x53d661ee6aacde67f0fe24273292526a6485e67f4989d0cb4ec74f351b3c2cc4a890ba572933f8f352449c5402c498b36788f167b51a7c07f59d4ec2486a2314ed435822e5250aeb3181a68ff90aa6a3177909cec60e7772cd761677b1631ff517ac841e465b06cb530a8aced21db4554ecb498e84f0eeb32a62cdd65da4c21377908b7a99cdca33))
(k 7 12 0x11d4357929a4754da9a935123a155bbd2686486c75b0737994624363ad8a32e4a61767b1dc6f598799ddd66a94d5268614d79c8433c63bceef490ea172ed67d4d27652828e8c3dac90ddc538b1d4dda88de6aa0c1a9d54386f2a9d8c1c3790fa3b52753aa8555e63b687770fb7ba49c4539418a8ef86c86ca2c62b76322af390ddc29ea7790356136179dee9a8d)))
(br 175
(br 100
(k 7 9 0x213531ea3d61aa307ba9acc4355a1fd962263d4fecb49824d6a24ccf5359b3c7199e56ce349b1cb19491ea928931eacfb29ed15a98c99fc84a8cebada7c142e310371a4d8e40c56d46772cd3e1e6219ec71a4c434cd719667f0436c6e33d8a9bd526c72b6244f9252f5a9a8d4e6f)
(br 140
(br 55
(k 6 10 0x1e62b4f351a9c3a6a679a7c0e348a8c461da913b88690c2a6d549bac599cd3e0c37190c719e6a35395b1c61ab4d74d4d8ea11533cd261c6a35b879a4ca9d6d3e54ce32b6a9b1ca98e3ada8d4e8d)
(k 7 10 0x3dc51adc24dca524e35da9c3a4a70e66b21a3de9ab3a9a7c27c28c7bd254ee3ad85ed4ebb8985953f4f1814fd5439b9470ce6a6a10728be1ef4953b8eb62ee260eeb705e99d26a727229dcacf076a9b79169c58b9c3df5262e4e69fa9a341cd26518f31e6936383b4354d6eb49d4c454e9186eba9d6d3e47))
(k 4 6 0x2ec9f13e6f81dac5569b63)))
(br 195
(k 7 10 0x40ecf6b20627ece5457953c71d5643632c654c993853e1c62726d3dc0c3d6a6a353859a26129aaa9e076b0c5538386aa81a9dc659d8e82c907ba7c1c72151a9ec689965524bc871a4eca16765a4a8c5963aaaca4499637187b9ec7b8e33ba8d6e072933dc649453e0fa6290c556de2f6caa353d36a719)
(k 7 10 0xb196b81a9c8696353853bd58e932b66087fb8ec6a3103b58a724c3ce2aa31aec62d62ab03b1a9c1c703538f563a4c8aa8d93410f34f8a6d4d4e1e69f75871d6c5393949a52a6d4c14f55535e7636396718a5ca2a424c9289552f74d94877da4c09dee35ed4c386aa9e8eb2aaef30309a4d6d4719))))))))
(br 123
(br 144
(br 125
(k 7 9 0xf524c9b0a2bd536a70f54d87a9e47b39a7c5a8e631586c914531572514acb1586594236caad4343a8b92ce9e564b7d06b76d7ace44293e1465eae451b8438c8553ddcbe28cb6ce69e14dada9ea310a3eacc31702384a59ca7ce6e5)
(br 105
(k 7 10 0x296134d1e7410f3a0a743d68248d41a6d8c92a3a79d147a8f3928ac953a4cde3aa916e29e8b5382b59e930c3a98ad3ce6ea735857cff7b1e6378ff634dc0c7098630c40a9e6e2e6a9d7c68b161a2751d10d2b65253e3aa11a214f5352a349bd05eb39)
(br 145
(k 6 9 0x4e54115ab5282526069ca3456853ab4bd5a903292e50a72b71a2b56fbebd51b4514e23446ae61272d347087d26ec55e942292a718abd07946b8586526125e4a6cc41f55b3cd256b1d)
(k 7 10 0x186a70eb62b94534e614ec561c34a68f5494de495e658dca64d0429ae32864a16fa4d94848c59cd361b190c50e161939a7c75921664fb94a7a861f32543732652fb4110a436be476521465f30cdea7508a30f34d8d514537a8ec6a728a5847ad06c611d79a9ede850f3928a9d263aa9192799451eb654fc0d6b37))))
(br 165
(br 169
(k 6 10 0x11913e8ea848c9191936d8ec2446566273111cb194fbec23b51465262329339829d3e7705bda76d586121fc9f769cd6763069d14a4a6f1d13e3bc6566eb)
(br 164
(k 7 11 0x11d0e592a328eae4af8a75ec3457c7f538b724679a9cf614f6f05369b1d161ed664b109a2886d94e18c8e10e2f39292513ea12ccf319659b3e3a731a61a70d598f30f35ca4cfd0b924ecb0d8c859ad498966f392850b4c5ee6eb315b0e6b367829a4c5ce6ea72cde67916634cb370dae3b4f1434f89f1fc8c8fe7759bac3b7027e9234660248d031022136f25b4c1fda6bd0a19189369b3e3a9b)
(br 189
(k 6 9 0x11634cdea72b69f40c818d35cab623a799ecb09722e5e68bc597c2067b538f3458d309e771fd674f07f1dd66eb20653492a86464dc2e4feb548c37a3ed316a4c4849512f64ad3b68d3a7c0e3a9b)
(k 7 10 0x2029b09f40537310e598c7c58d01a2c443349bbb6a20f3849317cdb56a3d5f6444f369c945469e2db511015ed663e24ad3172b598c742e6222fab6de47db96624c45a9cb254c891324888d3acc757a23363084ac531b6c769a26c17e23631365156b9517d5ae9e475362e4b331c5a992a7b1af4ba8f57283e54264acc88b4e72514bccc52527319b1d7f470d))))
(br 156
(br 169
(k 7 10 0x564509751f78158592f529e7091a19a851870d64861c35a7110fda78a761853a84618285eb293854ed39bc749883d4fd48a7df61229f18a2f46ea71a639acec63b51d04acc5ea23602a51da535ead12024a9012567aadbf587231da254e51db651b85c9d76518b0d688ed33462b0dfa08d76d942c675d95c22f50b3d11a69d3453d9e5ec754b19)
(k 7 10 0x7dd7c81d3c699299ba17632be57eb25d4bacf4a35b26e4a6165445853da2d8d5b9184656f4f2b6fb8684f9860dea7a7dcc14f0d698a70a14fa6e476381e3c1f7190b2b4586192a2e06bf23b995f48c75a9f191a691c76b749))
(br 162
(br 129
(k 7 12 0xafd8c385e61471f72dcc5053e58c4d9113eb145658aafa864b37173b193d1cb31b79aa14e4dadc3cd4ec53e8344a7629c33113e18a5f13e8eb0d4e6b262af8bfcc6c69b46870d8cf92be1cc6b15f4fa6ec7251da4fc242a73d525c31d50c8c5b8a7a2d4e0b55698e9309962a3a2c6c5798c531d5aa73588883fc25e68edec378f317f92ad31d3fd8d36d314e18b0d4f90d18a7ac95cafb)
(k 7 11 0x23b2324679a3ab52468e9e6d3136fb15f17261d4e4654d1d3cda62230d173519662e5534353ee57d9cc1ca8ead66e58c72dec4c6c753918e57d858e3b3715a79a3ad33ec58563c793d22363a9c8d0a54c1735391a8429286ae61215a8b14c9b6385f2e56ed321afb39dbc85a3a15b114756a4c4f32931d0ad929498ea844d8f64455a7993d5263ab59189b29df6cd))
(br 168
(br 129
(k 7 9 0x3b55953d8cafa228eb2431d263d4c50c58e864b0deac7539253cd1d1295c8de2e4ff634db4c3d64a4962229af56487ac95cafb2621019ed64a4c26be23a35a441ab3d8083854e6b8eb0ea62b47693d4758aa715a23a796293d4c51a1731d0ed54b332550a6ec723)
(br 169
(br 57
(k 7 10 0x1db192325966e12a475967b14ab58a51f76b548c9c0a467a5b457e32919f691c9e2c425114653e29b1913d508f723808cb34c152c51a6b9a6c8e3ac30cf499374f81cab737c6449cdd9648d3713d91a6ec907f84b4d6763)
(k 7 11 0x27b7927a98891a9ccb8eaa4b09232135f9ea6e0a78cb8c9b84fad4ceb36692c8ea3226eb366bac50919379192cd3e232c9a7d920d6d3081a6c8e3a58d1d0679189b90ec645a7c1fae34f8771bc1be465353b542453e8108ea2dc64653723b2353b1d9a2528cd348c888a326b4f91944488a7d923d6033d06b698b52034d91c7552c3))
(k 7 13 0xd326f5b23a3ccadac6a79ec8c69a6e0cd6acf64611a6492c6a83cd4ea15c97c9188cd7d3775aa5cb7b1254747dabf93ad9190e172beed60d58ed6ede0729cdf76b076c951dad8d312572beed79f11d6a92363872beed6afdec3d6528ca3b6f0d357e323d4e57d95f91e4d0a072bb6333d15a1d62e69ea176c94ada471d5487dd6d4315b9291f8ec8d9b49)))
(k 6 10 0x446bec904fc34a68a59ed4ebe10a4f54d65d4cdf1908cdb53da985b91959d4ce62535326d1909186d354142831d41539ac27b5f504fe9b81b4c0c6acefe81cc69b23))))))
(br 129
(br 99
(br 105
(k 7 12 0x244e63a43d63a7330c61d4c2fca18494a0a9628fc4887150afce661d8cd693186070d563b6b8992617ba8a126f19e14a932444a522bf33ec63715a476d61f27adaccf1303f3389174b0cd6a7094c747f23abf7c84a6c70d253390a74c88d2269927ab5d229aad15a2969a47454b24c3251930914a4985cd4c9ec314b278fe495091f8338ff632ab539494170a9dea9b)
(br 95
(k 7 8 0xb9101a6a1a40683091fa136a78e89d5462684be4506c639825d8c735c898c955513b1d4dbb40fe8ba4e2623a0a27fb1830a84d69339909494a59daa91521c592a7192a0aab290649f64a848a976d7d36f5)
(br 100
(k 7 9 0x3e48abcc66813f4d4d9f452a4aa77cab4389461c438a4cd633ca356929297252a29ba96a90ce13e939bb0d3618658c54d44d633cdc2354645c6b8987eca4e1619bd4ef523a19a474afb36a3250de60c5602e3)
(k 7 9 0xb707b08e9e3a586a711d7c8319c2a716f37a8ddacb23e0adb798c675384c88caf8cf1f4fa6c26d5a305519c87995329e4a6b4f87eb8c1eac335a26930e135939898e161a9cde11f5186353dcc31b2c3f8e98fa6e46a1))))
(br 63
(br 115
(br 175
(k 7 9 0x2dd8b26c35603211da48687630be38d461dcc58a57197d76cd126172bb0c618c96bfa185bae4395f65bafce624ac940537092862e56e359360bb76c444068a94c557eeb2a2455124548aade021c438a4dcb13)
(br 139
(k 5 8 0x910e60bf43b18b4dae26930a598f160d76b89a9c75a8cd38c6718b6d0c961add6bb)
(br 94
(k 7 10 0x18d4e3b05c9ed4e29576e314a394c6458528c6b70f671a9c5294366aeec65f0792e56e3588b5fbac475395b8e31cb454e54f131253781f2cecb95c8611d4e892a75091ec04424c2c9538a1b8c4053a212a18ec849eccab951884ae5a69b)
(k 7 11 0x1094441773d53c542eccd24afda891369884a6c66a1b1114f15b19146a8e366884aee1b2118a2fdd60c580d153989a7417e4354f43848cd39829ec6910d55fc044346fa9b253613abf75e9ca88e6474c94d8aad16e61164eade261518ed9c0eda8df63a21b7d596ab6fa1875a2739212c9a988ed148ed0da3098d16e60bb2fd9e8610a1c526bf4dbb44d931a28434ed1bdce870911590d06c729))))
(br 95
(br 117
(k 6 10 0x4c9ac809caaaa2c458754d8ae09911344adeaa8b1635e8ea2ba6d3a4309d4c94352c476876f5b872d05766313673)
(br 77
(k 7 10 0x2646a8997ad047abec0814cbd68213b4d21a994a61363282264bd848d57c85093a811434d142750da6aa65eb010d5849250a9a8ca4fd19629d330d7ab2452e8a4e95594923297254a5ea354a89c5db1d)
(br 137
(k 6 8 0xe52876f1caaf8ed3d43b6de5bc3edae929daa929a0d4467955769413b4aab953a1dab7941afd55eb45)
(br 177
(k 7 10 0x45c72be450e1a6a8932b8d53e4bbb12b5b952235431a74571f222dca91258711421ab411c476b739c24424a71d8bba194313150d17a5c75da13b4107629cbebd28221b250b739a768b5f72ae45bd16142930c613232d526324ede8b0199ac7298edea72f84e8494de9d1dadce6f5)
(k 7 10 0x1da1cb1d3890190ae42548511da59c5621eac9395f605c4247112232d1445ced8ed2d3a3b5b9cc4093a7a972a58a11329d13a9113222d3a71176489ea95176b9a185051a76853de4ed868a1a85aaf507a98d96474e5a1ae4be3b4e51ace777)))))
(br 91
(k 6 8 0x992f439c24495ca1ca24ae52f98d96a10ee2f86594ee537839b2c2f93e33a582fb2e46b52521ca3b5c8f51ea1d36b2bc4d420be3b44d4ed3)
(br 83
(k 7 13 0x516e60d633c5c8c1d8d6d3286384b905cdbcc6648ec5ca1b210cb70d4e46099318eda7630f5648a1163b7ad4325c25bd163f6c70d0318edc2b99187298df618c085628cd026b0bb428eda65f0f93955569c4c2769654c28deb4b6484e93e430370ecf64355321b2646151a9ce4a98f5436de0f76f519c6c97d88116a6b04cb15f22e44097291325eb53026643631327cd4d8a58ce15c8eda69b)
(k 7 10 0x68ad4699f6b91a2192f5152b565a8cbb132398358cc9b0b94d9cd4211c770c5919ac18b23359cc354b918a6fa58356127391a6d6a151af96a9b0bb358e62d536c50544faf558b2c378e1afb8d92172331215cb8c386d628454b14d62d4ee73155628d53f50d64a6df69f)))))
(br 39
(br 83
(br 77
(br 105
(k 5 6 0x324bdd3c869924c8ad0bec970d2c2e51a172f58e8b5265923a4648624cbd55b53)
(k 7 10 0xad3cc568513cd3e8b0e32766e314e12f6966f1023d47221af51e6f92970937b24434e95e87ad4d863d4a5c24204fb4f628ed0e12355a79dbc3d4bd3cef6709f56a3d4a8cdc7ac3479a7593230628f590d446297b45a98c518a9f1216288b5eab6aa117592a22435506f3390dacca58b539c92148c9c951929517ad4c3d45f70d2d92fb))
(br 97
(k 6 10 0x26469dcc0d77b73a478b0637d8bd738276a20f594d4592fb0bb5eb9c7617ae70e1a887ad4592fb129384d6d3b7dac919ce1ce7db1464b4d262743a6463d5f673b14122517db840928133b4cd753)
(br 137
(k 6 9 0x126c91c29c88b72872ce542122132a29364cdc1ac339ca8b14535862a051616b49aadbed61fa7ab24a796a455924a517739bb4c315220ad17b152618a9135916e7)
(br 167
(k 7 11 0x3ba4c4c9262a693699ac0d8d32f57634de68b14633462a4471c5c7d144de1a43858a9128a7d0d39c97ba89375ad431227da2a045458aa18e15ec69898cf58b450d362d44fa9d358e727d431c28bb4d162301cac59ba04d61e77338c9f4594b22ee734d265f)
(k 7 9 0x72b14f54741c2d3a2a8624c314bd70a2e970d1f6b91c22642658b4514335b8502314bd8e5a5bec3954343328b9b4c3cd16b51b48ba857337045d279773849dae8628aa8c8cb7d0c4e4f3396b3739b8e12aa12162a2dc28107da2dc30d0e5498fb45ae6978b)))))
(br 79
(br 125
(k 7 10 0x153121aaa12515875f10d90b84629722428d3f4be4445064a88d44a20794dc969a931255c8c518b2170b8c7e8b92f8b939b3c15b51358e5384e61c21c536ad18a4dad6aa26484d7c3d87abe47ad34e6c5061d4cd611a3139b841f46770860a12d54ca6c9a2e454eda2feaac96be9b1da7ab84f31f)
(br 100
(k 6 10 0x7aab4c51517aa6c48ebea589296a61b143d6a652d538f9c69b28d34a88e53d63e5da647eb3c9b886ab4cb6790d8f9c6e1)
(k 7 12 0x67ab43055a6b1868fa6caf84da4e4a2a31f1761ea6ad4c738fd7c5463e24435a0473af9d4556be8f9769933e46a103166e8b118e619e8b1725b91f62dcc126b9a5a6f430e15ca6ee32f8e10eb4689bb05c2ad026b866ec535845879a4d833706ad16be1ab5f8fc8ca68c18fd2d36b5)))
(k 7 10 0xa3086d7cfd0c9af8b9a9b152607192ee75f1252e6be1734fa1a4d763ac38d422ed5afd519dc5c856b245c8befb0fb52cbed349852d929197d46cf222918a14d92339c9b8e8c538450b2dca1cd23226d36784d9ca26e6eb502f6d7133db9dc621a718e34897c618244e329739dd76b7)))
(br 51
(br 95
(br 77
(k 7 9 0x7ae2c5566f431319b8f54951da882763b25a2d4c6484e8fd864c87ab251d58864a3ab114158ca42e46db28769f6b944af4af6f2a2bd955a18326bef53b47a945aabeea71f0c918a8da68e95e8c90c37ad9652a7)
(br 69
(k 6 10 0x11d03f3987ac7586a91ea75ab4afa7c11a39bd55a0e6f51237ab0d536f0ed2c4a93991d1eb55bb8ed3d6c6cf113c58d539489bb572bb246205223b5721ea13e8d5c88cbe20626a7)
(k 7 9 0x9d1014eb0c4687ebe52210a0ceeef52f8991329d037a989119a05866b05c88c435d94d17cc309612e9a244eb30d329d1223d4be758a761a04d6554489441d755283510f55486b46d16bf1f0fa1f5fa514d608c917db3ce69f)))
(br 115
(k 5 7 0x14abb1763f0e3518b1112bd1630e75394a4c66b8d366f)
(br 79
(k 7 12 0x1650d64d8a761d4c1373d7e8e926ea3630ed5c884c7dd35f24a1c2f59089b6089b29d861fb391fa33ebf512131f1553b5c3110c53ec851a394c109d53b0cf2fb061cdd8a3ed5a47cbb4c86aa6f5f58c38d361366f1eafb568fb30d8a4dc66936e3539445697630c9d538cd71a669a2759e0a8bed3b53111a894f3738dc2c9)
(br 83
(br 105
(k 6 10 0x2c474976a509b4987952b147a9166194527b55b189b0857ab0ea644cc324c9b494469265f9b9949b8cf1377a97ec628ac54de263a4931ea629bd8681017e8b6344d161e76323a2c4e1568fd36b9)
(k 7 10 0xc31865f54c1db4503b61a743b68ab998870af45e89d4db0eab631c29c8c3368c30f54253763a0865136619bc1f862a45266d9b861a7424b634d89b204bf3791b24326d624ae51c6c9bb8f519323192484c91fd0c9497a4a4bd1583c8ca2f6aaad4e47f534d8495eac9151a9ce586fb))
(k 4 6 0xb934c698b91395c9cdf693192a3)))))
(br 27
(br 183
(br 83
(k 7 10 0xe71ce2f9095f9ac264e3b182f9ae467b14b48ca190d2e69643486cde467907da6eb9a5b94bea3076bce463950926c408ad898e55c91d4d98d7e0a59e4c679a6c26c795e8813945c98d7e0ef4b48c569e631136e75ad8c7e2b4f31c23cd8a3856a173012444868af346c8c72bec40827468ad1029b15ab931891286b949afcbe8b)
(k 7 11 0xbb1261dc71a6d466f0fb1f65f498a5a465f51b3c44e522e5132f876ab4524b917bec21271949632f9ace62d424e960be9305b5cf298495ec6734d8b90a93183c8fc7598ec66b0e5245422e51356a4c3e5225caec3ad864251d17ae50b540baec657c56b15266f45afc45936109ac9cd7e17e9b28c6591d0bda0c05365713673b8cde28446ad458ce69b10d3969691a8cbeb7))
(br 195
(br 95
(k 7 9 0x94d44395a70930ca983791d2030939d2e3e1329153a6c396121634dca4b1b963a12b0944c2d6862a3438997d760afc25374b15a30c92943093595f1932929b1d4dd8ce693126758a1aed51899533e4a4b9c948a1ca6a23acf990d5418d4e67d2e3a8b)
(k 7 11 0x496bebb0fc4d8e3155a98c530ec729499bc44dce050b950abb2fadc2874f58dce0b1ca5ce790fba1936b54589b22c8998c3a4acc3537b18e9a99ada61cb4b0e12e5ca48cf2132d629b1d386960c51c6bd73c76c68b21a4ddc25ac3149eb9e3b6394b4c58cbd05450b1db1ca5ce1172969aecbea71a23851353879b4cfb948e5334b1b861a24669c7469c54a48b1a9e46ed3ed72cf))
(k 7 12 0x316bebb0515d8fc246699c61a6915d9ec9b2fadc38c9b8bd0bd45b8dce1d21b66e6b69d8c7e242fb03eeca8b34e6f4b0e32e4bb728e31cf3745937092bce6e8b69dcc69dac38cf617ae7458b2c3492a3a2e62af32825a69a2068b2969d8cbea714e425a23ec5bab4e614ed311691bb4fb5c89ca875f1f76b0b9aab4569d8e523ece514653b861acf)))
(br 183
(br 15
(k 7 9 0xbb1014e82bb4d3626ce3519bc34c91a8cbecf0b520276901b1884b2652732b89b2645d98c2b4d65d89d16bf0e64d8b54057e3b89b136a334c1cd961c473a83014d95c4d89b39b8cde34c918b92b5a68d1ca69a84769232b56a9b18a689422ece55aa8cbeb7)
(k 7 11 0x930a6b94f33596ea70de0eecf0be05f35ca4aebf499cc1f65f6782b8cf5a9dd6e1e65682e8454698e46395f63ccc50fa5cab5a65f5383f2261aac3359bc24dca234ada5862a84ad194de24c2e32c49ab54e5f5fa2c080a84ee6f5b84e9bc50c5cd2c5ca845ce2c922848d16a498c51638cb902f31e2cc33c97d4e17d9ea3))
(k 6 10 0x1facd474519ce16ae137adc0e2b51bc962d45cbed162bf6b0d55a9936339a7c9494b39c7c2f8508e3449ed6e48d3e5faec1ac359cd3e1cc8697d4627c570965d8fb2b97d16cf)))))))
(br 117
(br 95
(br 63
(k 6 7 0x8e91d42444c8686514396934312588d2d671f0eda98bd05db7ca4476929098e860a918d3b4545626e7)
(br 51
(k 7 11 0x475211a6292a6dee435b0ffb38a1d9d532037b02bc961650e3f93a28858e58fd0d532a77b1ea5ca1763029d4d3a858b34d97b4fe4e4285077acd3ebb02b53353037ac52a4c8b4ac69935d6c141adbfd5b0b4595b216506423f2871f4d8b92cc29b5ba99cd3f15)
(k 7 10 0xbe9b2267b2ce909638aa2c4dc7c4faec44e1650e3e121549638ac2d16370530f8e623a571cc54e2a455920e753286c544e3a374d872c840c6371d26fc78ad2647f1522280a422b62b0b0d309a809152c6a9c746ec337842d15151ca39854c0586372f9ad176f)))
(br 115
(br 63
(k 6 9 0x3b4bd08ed0d7a531170a094e43435d81cd324ec8490899a2c0444c734cc556ec504e98c5097c2957a535b888bb4a5c045e8a9c84a6e5518a594d6329290d0d76b9)
(k 7 12 0xb52e43582e4a75349b0c40917ad9292f6a6127532735b5c8ed272adc7d36a305ec552a115b7b4e3e0d628c0cd46bd2bdbc674d827529a984e51594d4d17b199c315aa193539493d26b315b35852c64c54997623b2111f5ca6c56e2f195194b122bb28614a48aec7e3b4df6f0bb1f99c90a326293d66770246a6146b35e95ca99aede0dcbe394769cab90a99ad16ad03ba4444aa66bb7acc9eb7))
(br 79
(k 7 13 0x9b2cc7fb19c2c9049a6ca9ac6b333c645064206ad363321b182cd2719a9e1c28711454cea483448e9308f91faddec9e3b48fc545d849a6cb39c96754e2ab533ae42134d909632832129ab1ad62ad58c8b1b555313a50c516a91d935f0c9908a49dd7624c9097c5ca862e566a1049acc2e56673a480cd72b3a9ad4a989b59b249e0496134d6aaccff4b)
(k 7 11 0x127371398584de3b39adad4bb2c6a98b3a586a97a1825e8cf7fad9663f0b9272bd4da4da67f0b78a4d4f0f190ad9bede45c7a9ca4da84298a4ab53651ad49f370455736f5996316356d72a32f82048b35d4c1ca5345d6c9ed3c78d5424c314b170a3b792145e961468593c39472c2d462434327dbe6ea10a30a1315466fb7939273370a1315474b27ad4eeb7))))
(br 105
(br 138
(br 165
(br 77
(k 6 9 0xe70b14c55a1c2f539d930d0fe5563a0cfaaac422d4f112f6bccc55a39c496b298bd593530933f96b8e8869aaa719ef517267bbd5a39d9321)
(br 127
(k 4 8 0x12a18ee67d779467f31c569ca264aad6d16bf)
(k 7 12 0xb716f21011b21628ef5ca95762ec5da55667f11767a4c2eca30be45a9c46505090e190a825fad8e145caa8a7c383e8bea72e8779ea8b62c86e777056afc2fa9c3cec31706f1cd675319e5f8be1fb78b7242a705f538bf0b0ba57e90a4ca7b9e1c6e49498db56114e3bcf52f9610bf398a76a8e911aef5cc842e52651c3477730c55c8a329e1b5b0ef22f734aaccff63)))
(br 169
(br 177
(k 7 11 0x7295a930c9af9d21fd6ea70192266aa6f7a8997799d4e0674ab3c729fce6b307495d9e0daad53ade2fc931553788ecf47e1163f7491d2beb977a9cce0a7aabd4aabbc555de9339cfe9b0ef679613bd4e2fc9529ede12615a9339b3c52881248a526d1603f9b99461a05ea4e5dea733877a6c8e932264b57aa9cfe6b)
(k 7 9 0x18a256728b2fc3a4ce1924f19cd6a7031e735b45bfc7aa8a6495b0efbccde3a2be2f4ce33ce754de6729b0c72fd261737a9bc8e88519dea6b5393717e31cbf35a4dfe514c11eb21155b4ab2c926e5a47a9d321aac74778779fcb08b177a9d6a31ca761ce5378718a22d2a5f91d16ef55385fb0c989454c67256d558eba498a72aabd53631c2e5c2262ad73a6c72afdff6f))
(k 7 11 0xbe29d375fa6dec294ff5d8934d89324a5f15a6b14590a129b6785a68a315250cf31a0833ae4bf1713626ccfc3892ad450572d5338468febb0be2828d33ae4772153d8c7f941728cf28ab916ec37482b6a3aac344a561b1a8a1ca2feb76f15a5fd8e83677ac2c02c5fa7f5ddce8a516de2df5f56c5da72273671775f77d16f713)))
(br 144
(br 165
(br 63
(k 7 11 0xff0fb0ef598e15cdb53a86bd44264a424ff3861ac91253d54253bcc5c97a0b984ba69a1ab092e64a2b6ef2f61abb155b1ad61a25cad473b14f5b68ff09d689c4a71d34f13653c9b06874c34ff21a7f90d7b3a8f33a68b49b28ff1aa869ff0921a7fd3eb71d)
(br 99
(k 6 9 0x39d6c2c438a85ca931ea19e7998c4592ec60e17a9be9ea713a2e54653d4e2dc72c2ca7a9d16530ad14eadc75d2126c57c867ab5ea9b)
(k 7 11 0x9b1e63a63ab92f82fa348b5b82b8a92fa4c14d768b5389b05ca4c92a6cbecf2162e673265264dafc53e16b70e94083b1e6570a15c97d2645a9f0e37166498b30c992a3a9b0b949aee15b254d97d9e17c2167b1dd3c5d916735b879a4c3ed164b22e132b312cde22e6f4f1ea2e70e3d6a624cbe3845f0fa3a63a8b25a6d4e4f)))
(br 177
(br 156
(k 6 9 0x4dd5523af31538e931556b21eb5516da6931a297429cd1bf8c726d435349d94bc8f5a094191d6c3fc7f97dcb0b)
(k 7 11 0xc523b5b16a3a4f54a5275315a708b6d555b7a863bce4b4109291d77e54c5aaa520ff569ae160cf33a64354849d6fe7fadd34748e9568ff1722e55ae9a68f93ce4a384aaca4f37a9552ab5129e5566f5b8eaa422cbe17d6e2348b5385c88b5f845b545c94a235aaf353d345988b5f8e90a535bcd4f45338e909929cb923aa574c8c508355d2a553bccfebb))
(br 189
(k 7 11 0x3f4db3c8eadc4c9162fd366724a0e14eb961a2cc9b8e8b33cd1da28fb1375b15b729e75fa69fc49453bd492b24f308b5454e4deb71d2789b3fc92b24f314e26f79adc74cea90e95b94e17e8b29cce48cfebb04de475b0efacc3433d5a8e91f2a75b46856a9d52f5278adb3c5166e3d422e3a9ba9a9cce2a75f0adc75367f99c3ee9f590fba7c5cff39)
(k 6 9 0x2936b54c3950bb5aa7450f5a491da68a9bd57f2e6f32ab1da28929457ddac7a9928ed4ea2a90396174fb995514e5569f7323a556b21ea9b186a7136a149d96a739))))
(br 132
(br 165
(br 63
(k 6 9 0x73b54ff125a9877c961a39cb0d4d110fda8c5d22535175dd8c8b8d592bcc9290d5447fc7eda59551a795921b7bad8d52d4508cf4dace931d)
(k 7 11 0x7ea3a71a491d29b610cf4d9cea62e6b0d4c232e516a3ac74e349b289b29e3e2dc2c677a3f4d2b871a4a9f3e3714e1ec8bb188b7f82fd72571665f9bce60a60e691599160e1a4c7464a3acf4d95c5996e6f0fdbc475725988ea6d9e142bb2cc21566e55b8e511b1d22c42d3c778e98ea6d4e4f))
(br 177
(br 93
(k 5 7 0x17e434fee50b3b383f94f4d86ba42657ef90fe1de6b1aabd9fd4ef3)
(k 7 11 0xafa33532ce79d044d91753919a995b2c38f54c3f4f54dd9e474d1fa494a0db492adab0d44b09e7292475ba688cd4e7a04dd6e9b0d05cbd4e517f8fa6d9c162c749936f31424a863a543d522b94d898c8d1959d4ede731674768a29c53d4e7a13d8e84d84b2ba9de66724aada829e9ff0228b0d0f5a6d9c29b1753bcc516ce57d199ed4ede85))
(k 7 11 0x72dac72a3b531362a69b8e8c71fdca79dec54e3a48c5fbfdca1375b79dbc395f63951da9859bf51d246afd345ccf6f65ac8e95f9ed4c33e3a29de77b0bf8e8ff54e7a474a9cf6f667c989eacc26d4ef30bf39a267fb948c9539e85cd4c79c66931db7a1418a2fc899fece476935bb78a714d6ac8d13bdaec26cb3a98a7798538b3a4d4c91bcca9953729e673b78116de166e557ef71319ba7c8d7745)))
(br 126
(br 165
(k 7 10 0x4c41935970c94a6c6453ab68c8c90c770b964a17cc52cc53d8ea72b6b7be63b7b0b6dbc7f599fe2b2a8c953753059bd4a298ee11ea1930d70d3c70886b854f64a6e4a15ae7173399655469ecf1361f69e142c792b863b49232466daa49492dae5a8872a6f2516facc35c317)
(br 156
(k 7 11 0x30da2435f617a86ca69f5914f85853cde27170e953eb242e2ec718e678c72268bcdd4e67153498a7a4d0b45936538949a35345cfe45c5ee8a9bc8c4d9a35333d8ca794f45e1618eacd3c0a727a2e6f738997b59e461ac9b08e9fe9ecf14d7f8c726cef8ea4ea787123379133ed9e314a128c1ea4f61a6d8e48c5987ab45172fd8c3d50ac35b8c348cbc846d653a2a37b9bc4d4f6f)
(br 162
(k 6 9 0x8bb951d24b0b1c25064621695949498edbc38529b1870c94386b21c35192dfc4a6df63568b2e055148c30e9292d4e3a8525230e4a2c77b053ded4ab39186722cb39fc8ea1626bb)
(k 7 11 0xa98fc8e9335b0a1459670b125bdace15a6b858c3a9d8c94a3224d178edbc4f6ce1c2e53ee92476a64644b23264a3a4f1298c89b6499ef60e54a64b411c28ec8c8cd4ec619ec94748ea325e47ec711da991d4f6ff8705fc9616253254f4ff63c988bdb51902d6a7aab8553a4c76de851864c42feb653c8daa0f958afdfebb))))
(k 7 10 0xff10d7a87fa7a2ecf22e2b51653ca7a2ca6c71ea116f5568995994145d72b70a7c766e4761a1ea810f53cec68992c5556a2066e5f708448f535a742845dba63a815290d0f3408f3a785bec6f38bc7572a7)))))
(br 99
(br 95
(br 138
(k 6 9 0x9ba8b5306324c8eaaa9ba1af63985563a59dff4344c7fa2676d4d176f1fe2429ba18aa955929cea74b)
(br 144
(k 7 10 0x57ca9bfc91848d4e8545a6c4da82a99cc3e4f52832318c8e9f27aa4d36282937f92354ce74b1c211d53d54f94d8864748ebe5411ca284629f2a75dc247091629d374331874ae4848e5a0bfc142f5308949aaf542a6d2653470d0454d4cad8f93d64a03550bd4545eae98bd2ce763)
(k 7 11 0x54d6f1da0ff637291323238517a0d8f2626c44e92a7b7a147faec495412ab230c648ccea92eec63b5411498ea4689a9edf451165253607e9b9184654f0d14e4dd2426ef7233188ebfca4925a9a6d2623aed1c325049bd6c71739d2c7285361b191677ea9aa2c8ec653563076ae5376f39891a2648e8b6f1321317edce9a264d214e8b14293a1d8d7709)))
(br 100
(k 7 11 0x24aa4bf414b21929138abcc54be4092b9563517e8494caa0ac612186a94d889bf5150a8dee26a58ccaf953518a099b09b189306aa3a59bd4ef512567867c744dc964207951d2c28e93512df157a88aa9de6ad0fe0bd4d9f31d3964214660c062a4744f91915566a84de494a19bc86c6e3)
(br 80
(br 145
(k 7 10 0x8ea8223ae96194115957eef4fa58f329e8ebe461a3ae9b1c848e8e5a6a8a1cb5b334a69d280ab653aeec614e7c9d31d04ad344ad15d30d1130a6732ed16e5b7c240de6529df214ef9084d8ecf41ca9091d2c30a57ca9ebe0e6e302dce76f2ee1216fa2a5586e9a6839b8dc2fd)
(br 155
(k 7 12 0x5042166f5c8b1458b1a276f53c5c569135386b116719cd3e1cc9cdec4994f4b27827995410f8adb8c0e151a9e974f2b6359c6a0822e5510d464b53d8c1c2a7bdc4cdefd11dada860d6a724a50c66770f318a3d398e9458f54d943538fc30d5239a7c2bea7a98a7505e66fb18f51eb454741ea734994ef30c61ea933bb3e9721)
(k 6 9 0x1390ffa6c84749097e90d1d321a181cd264fd8c8f5f2266199a404cdaf8a6d4ccd1e763848951c68b1c2e59c872c2479bfc79d8e426f15b8e86aba4e59088eba5fb4b)))
(br 145
(k 7 10 0xa565bb4a08e11963354e3358b451c25569f1d7c8b929b3129a5be871d74c84799498e84abccb91f279a9d76172bb0b98ea6c798f33a4cdb18f328af95da9edf090e6538a711d6793f554d8728cf98a942f49e23b633b59e9b568e547454e6286d15c6fd)
(k 7 10 0x14d2be2b5137ed443a4eda98b2d45fa15aa572ce44e5daa18769dc19d4644c664f9b8e31fa5188abb596730a779bfc26e6d539152b5171337dbc484a89c23389c9ac8f5f1c279cdd3e1ff6f14e66c2490d54fd37d8c8e8a770874c34e5908ff5045c8e598bb62a0a98ebb414ebd7fba5fb4b)))))
(br 93
(br 165
(br 144
(br 63
(k 7 10 0x74ae4ff1aa294319464b5c8930ed5b7fd8c3154e39c5a9cea76a8b539d9a0755aba5727fa2c475ce5084762ee75c8e717dfec11dea1a4614ed51d2508a76aa9418c93749deb9b1923286919e7770a714ee72fcc61cea751d8c961df2551474c74778e93beb63a4ef59d8cf3398a71de7994dff09)
(k 7 12 0x1725f116b71ce398779cd42499dca702dd427b22cae1ec5fa2cbe39cee2d4bf434a1c745663b512b68695b50e3b6317e39cee11a7b03f3da14749e68b53c24a296318a5f9ce1229c18d1649afd720fa62a9dfee51bdbc92a9a29e3a4551d03bb15cec105bd3e9253b968a2343cd4ed5079a9e467d23a16f654351d3bcfb4f1de6296673849153cc77ad48b94ee75c9fe4f))
(br 164
(k 6 11 0xb33fc8e8b576ae430459b563a16751668bd7fbf43568a1454694f23798bf48c9197e731da8e83cd3eb929daa86d3cff3885a97e7b1dc3b8739dc9e3fd3c33e3a19ebfbb9cd6709)
(k 7 11 0x17acd232ff1de98a8a344b33257a23b4316556dde3bcb28b9b7afe8763a6c24a7ab65987f7996f1de7f21a8ad6ec61de0e63b527635fae480b344068215bb1bbcf3a683fafc4768677b9e8b09ccc5c738e73f84693c849cab53244f8ee1f0ff53b9ee62123b8ff4f0e70febfb99cd6613e7707727e12a1325e61cc1fb1d21a5f6a309bbd6e477b)))
(br 183
(br 144
(k 6 12 0x3a6b6808799d363678e908d8ebcc7f11da8a825f0a697ad55a866d15f229b092ab1d79d8c74b0d4f2329a2127f869238e8ff7c94d1734372afca897a18d2915f8496a868dc4263a86b0e86e7)
(k 7 11 0x1c65cc8c5cb9c73a463248bb9cce3fdca2847f95f89afc86a46e7a28bdc8cbf19e48dce3fd7eb1067d9e460fc8b9fdce226ff5f9133fdca48cc90fee71febf33a16a2fd0a4c4d7e525ce5ec5ba2767918254b922b9cb096186af723a28b38b914e633f88cc342e4fe5385065257498dd7f430539d256dfb4d8680fe375f96f4db3c8ec709))
(br 145
(k 7 11 0x3cd6a73ae44f54db3a1a24a334cf7b1870da2bf40fed514e1ac733fac292d16f6504a8d34a08c3d469ad5b39655145f9d27e8fdadd361b0905f1dd1619b4504f97ee9a683e51aa7a2b54ce29a53e3ad53344045aba69a8697fa2c241174d74ae4ff21)
(k 7 11 0x76a42455fe0931bc243f81fdda3749ae43b5721fa1afc9c9418a894d9c29e3a94c5c406ce2025d8ba1b4502e62ebf2b80ddde770f85991d5cc5cce21a3b1725fa4c61e1a129c3c36ce6314e143173192cff090a38e894d1451555bc8a2de6e7a73fc8686e7))))
(br 63
(br 144
(k 6 11 0x2022fb2c869f2798777aa8443454d55de3e41f4e67fbbd3e196f90b9a88b77099ef58e8b379ad41458a7990913b257cb24869e62e4c53fd3efb142435722bf0d6485ec560226cff45e3ae7)
(k 7 11 0x324648e78ed2418a598b3b1936c992877cc41ed6326ef32591d4c8e8b1b9e8a1c27ab261b1723a799533bca99de79b183abb4f31e6768e43988eef6087f9ea92d4c7ac35923fcd107faf602ef73c541dd6a1da7ca84434b2d25da7cad4689638bb9e3a45c7dd14ff7987ad4c4758254c9d5eb9e023fc739f2474b18a12cd3725409ff532623e64a3e5598ec359309))
(br 39
(br 132
(k 6 9 0x45452467c7d5b7c8a49658ca8452ad5da53c7faf5cf1d0b91bd4e21afd17ae7a7859a7c59b3ce62e49f7fb944f99e53d4ef3)
(br 144
(k 7 13 0xf53fc16af37a832d6aff8e954658cb2f55a1ea1f6cab7ad4e78e853bede63cc932730b0f37a87aa84e72ca29eaab58edbf0e3ccf51727fc76a28b0a57c8f98e85553efb1fee73be1a19e68a84fb11733e3a79ad5ea9d0b5709922e44695aef13eff8a8fb3be1a3e43fedee78eb0429d720935ab3ce633ca707dd24a7b78fbb2d1456873708a733deb3716a29df6b9bb853bd69e27dfee5)
(k 7 11 0xb7b7ae47adcc708a15cc5c7d8ad384b97691d1235abb6ee7f91d2dce7a7d247f9db5313e21a4de3a7fc651a29c8e88bcdcf5b9add42474539febd7389290d53bd454e4a29cc58bc74b7bfd92fd21a436627f91d3cd6a73845c721c2cf77ad44fb247fb9d8222ec939dcb15)))
(br 27
(br 183
(k 6 10 0x11f1fa2f01cd8d1f4d9bc3788e9cb0d2e4beb701c2e53ce42fb11d508fd1f6e53b8f33d83dfe3b472e8c465fb491fe799411fefb72c84bea70ed1dae1658b522e68cdcbe475534854ecf)
(k 7 11 0x22b7db1a9c72832477df6c6a70ef56ec67784e6447d6e5159f171652cb19b99512f4b77e8e50ffb9aef1d84d2429c6f5c8a7153aab3dc229dfe0cf386c71714e3ed0d14f735e89d5bd2467d4dfa1bd1f2923ccf62330177a9c2b94ecf848779dcb71ca3ccf63cc7d405de1727f8a13ed0ae52fa9c29c92ab5921372fab4a75a82c5decd50b3e4387))
(br 183
(k 7 14 0x599ce19250d8c3f4598e70651a856a142c86c69d539bc678b92cce7379cc5c8e53ec4c8a6234b9314c62f142242e10e150b9466314bd18a51299bd4eff0ff19270c35151c21726f7ac843cc629c2b990a2c8b83d0b57f94c092c542a84de2e42e6e131642ff7db954e5f1fe1fe4dc7c1db634da2e57378215662cce60b973bb5366f2462e445d23375097d6e1cc599197695d9e1f)
(k 5 7 0x3d542b72f67e8e10ef633fe429f0a926cdf1f1378c822cae2fcdd4217c8495d92cf))))))))))))

set_option maxHeartbeats 75000000 in
private theorem block4_3 : ClosedState 218 (0x2000000000000000000000800003000000000000000000000000000, 0xa0e0008000000000000008880000000000000000) :=
(br 155
(br 79
(br 99
(br 60
(br 147
(br 53
(k 6 9 0x1e60fb2cad0953359656a0c2dd9653c141e6b165879ac54e0e681be4a556bec20d5a41466bccafb849213c6190c7d9cc7e42cf9414e2a114e2863b7074d1f35f7a9530f53e94271305c2bf)
(k 7 10 0x8597d460ecb1abf5b2bebf499bc2e5da246ad0c16f93eae1dab90cb3e87d20aed5c90c1c2b13e83abb5724f4985d296e50ba54c2ed2dcb652a60ab7754e063869751539252321dab986c8c5b8472a64f5c94f05183a58f929cace0e9e2ae53d3ced67c76b68321658c2e44723ad8b948c5c923ab8bc569575cb3d06086ed15b928b976a4d7e73))
(br 129
(k 6 9 0x1ab190c33a9517aa4af90709e6f590a325348cbce4b410e1868336a2336be9b929251e65359b5128292d16331102f906994d84dd14496b2284fba2d7def23)
(br 165
(k 6 7 0x259bc8c8cf5197c82a3254c3ae0e3a23a9b7b91d233050bf7cb847d9f29b90a0c928ad2fe3a465ee4749317256b3e4273)
(br 111
(k 5 5 0x47453c8c8c8cd91d4461c6c918f5a98c38d8f550c74c8eaf21)
(k 7 10 0x384f50552f89b0de186232f95517450be26d161368bab8e10be466bf830adaf99e4bb1c84718a0a8cbe29c25b1e5f61c6c9295b0d70b38456e469ba294138491a6cb690d0bf7a9f5c3570b9828fb868e18e94156d8e427326241632928e1067539722855a9b043539728da2891ded6d246a724a125bd93c86a9e47510ad8e8a124aad91d5dfa17c45896e31c653b0e36cd)))))
(br 82
(br 80
(k 7 10 0x279b48ea4e8d94155c40ce47a38c9e2043e1d5226b13608e852f8c31057e88591c8299e9b9c94cda20453e3a8d89b30c3e6d0c33698447505719e6cd35a2c4d9c611753358a6a0b417d88d20b0b048d14bef71ee9cb8e4673)
(k 7 9 0x33e1715484394ed858cf8e81db39b8c75e719038ebf317e8719cde617c2f9cd9f2312a46d1d14f217a88a9cc17ce6459f572334799c6811f445a826f8b1c85277d9cd8b0518224a852b4a73388935860a6c1350a46ab4e6c9))
(br 126
(k 7 10 0x15591a6448d5a246ad46b3d4d22a314a92869a10a46906ad678c524a52541b1a860b1d093d069a12556b259e37c589422c4c92a6a129d3458b3e3af518a33d0541846662a946840552a716233e02ad64859646992468ed3454c1542cd02a6a683928a7648cb0e2719cc4190b38ce6850e671adc92a36a9508939522f68553a0c7311b304859395339a4d7ee1)
(br 38
(br 170
(k 7 10 0x12715253b0c3156e30d4f0504eaa58638c27a9d360cd4cade0a8322244642938cb3149398aa724eb7828c529c81a6c718e329dd2c391a348e9c624e61bec8d8e2f55391519af923a455f6f556b24669ca23b4f29de6384c32431d7c91d127828d58eb0dd2a10a7748f93b63a3e42a67393bb5c215193bb5eabf)
(br 181
(k 6 8 0x2234590a4ebf0735fa34494e6296a6c44a4a9b1d1f88ed643d63b4923a46d277cd36aec911b7c90d4961612149c61d147f7f15babd3e3aa1)
(br 203
(br 165
(k 5 6 0xc1a9d0b29a09b27a0d4edf1161f6c9398b10aa4dab506cf)
(br 195
(k 5 8 0x24773123b9892d66a751246c1b1642c909218ed4c90c8d3661d5c91890e1545ac88ee36a763)
(br 30
(k 5 8 0x12515b72839beccd40def451156083594539a35da2854d22b5392d5c10590a4b8d7b8bbd16b763)
(k 7 10 0xacac35b394818fb40dee3ecadc9c406bf03cc848ce62bef781dcc605ef5bcfd144592339892c8d9a23292c44a2c8e062e3532e35b93d44a29151ac48dee40e4ea71d2c3bc8b69052e323a2a35da42d5b2072324f5392d5c54d5fa898114f212463864b51c28a9c0c20b79a9c86da33d7119a81ddc3dd9a4652381d7e8b63))))
(k 7 9 0xd6a74547a8ad4da0c7aafc3cc92a1b11125516b71d41c643156e10ac35383eb0c90a4efb5c8b7419234957f0515a38c7aa9d866f92121a54e2b3149c5364ef57db24a6862d6e3a474cd2a6476ff87618f96f90d20a0e5a6e0e1b2721b217d830df209b91d7def5719a61a9e4aa1))))
(br 170
(br 5
(k 7 12 0xa324ef530c2a4fa18fadaa427522c16292a3144ea36a953c14246a5a656e08652ccb93a75528315b30ce35b952127bdd4d4b46d4e297712065454bb8c841b48193cd7277d8cb22c7c9dacd1319ca069b1c629dd2c391a341f5362a4414fa99122564da7153866be47da82f556b24819051d64e1db4314135c0cbe46c8ac74a0c9d2250d637086710a54a2a3b4f581a9d36bf)
(k 7 10 0x61c450b0e1728a9b84c38a8c3336072519a0ce10ea29b81c8c7a8e10f553b0d3a3e4225f2f556870c45238692309b29d252c88d62c159b2114628cbe0d70358c8197d9a25419c9346a9c2a4a6a161c6c56c82c6cc1748ed6681cd7eed7080d6a786becad8bf88853bee0ae914e29d1aed4894142c20ea633d5bb1c15eb27))
(k 6 7 0x3cd06cb23658e4eafafc8a9c2678f788893d3453893a0d5acf7cb2442e1a1ca56be430e170d8d8a9c2c30e36236f5568c386be64aa1))))))
(br 111
(br 103
(br 57
(k 7 9 0x59c74b1bec5ad4ca9922157a9bf4749837ec9eb246458966fd0ab273ec8c8e8b3828b516a59c16a624b6327290d4df6166911fa648b91ad1b59074c6c56967273c8b37e9f6462711a3f459c84485c2325fb1da9963485f61731916259bf64677)
(k 7 11 0x284346a2b5304a98b37ea7411d41d2f063f646286218d610d06e123a86bf6c616a2e5063bc7476c643b992fdbb92c23a8dd0c4651d3c9712c5022d61b233585285ac75734b166658b307cd5e86b52ba8c6493a608a11464eb8566232795c90d072711d568b19e566414763f50d54d1920b2140883475729b))
(br 130
(br 83
(k 6 7 0x336466b24ca5868d2c86830cd2184b0968d4594b46c8b49b142759a27410d3a7711d4e92e9e13a8316a3c8cd219dc296363849d3c99e4eb3)
(br 123
(k 7 10 0x30deaa10a0c9d6ad118648cfd35858cc139a94619a2b53bb1418685244ee0ee7dd7c429232310d93d4ce613c42903415a821ae6732a6bd941b188119a334e1b99cea26703992d220e6c3a09dcf2334c302588655a09dd06b3)
(br 73
(k 7 10 0x14b8ea4e8de0c0b368e0c245822ccf27793874ace370d0e78ea2a23ac1d0c29460bfcef4b938b503be6d8662d7337d7ce78ddc45296a304314e771469591f673d7e1a02cecac1a5a37838ec8458d579c860a82b1c547ece63a39c7fd2c3d63b87908599bc298710defd5999c629d23fce9be876b0468ad6f2a78e9599de4f53)
(k 6 10 0x50a34e6a516350841d8da2b50e6484e10ef2752b0413ac3548419cf391fea8c856a4319a275867e9232c7971360e65454193d8d427939d6a09191d8c49d9aa1e0d666b))))
(br 112
(k 7 11 0x2a2b523649586a111b9287a96b1b4969af90ed5a90d495f62428aad54b3eed63051910d316328d09d53b2481903af921b58a73dea6b526841d2cc91de76ad486becf3111062cb273c8b31537b8f760ae56a07356bbcfd64c744563258ca6d0c4c61a58e2b539397321a3150d60971a8d4e42ff)
(br 76
(br 83
(k 6 9 0xf29b308e7349dc3d53a40c25862e347f23669ac5086a93a7d6696626e06334b34193c468ff26d9267)
(k 7 12 0x568c3336a260c841bc4e9dd461627739c9c48c7fd2e422b4c92864e432c622e8250e4e09e61c0c7ad0e420b348e142c799a2886a0473b8c0cb18cf272a2ab845c34b99cee321919434843c8735aa22316723a47cb34f590c8eb646cff07ac85f3410a8c3486c859a4341ce37217ac8f066b0a0ad5f249e223347a9cc41983505ea314b348c9c3cb0e46f7))
(br 58
(br 193
(k 6 9 0x50c6c285872522a8cbfc908909ad9a4844e5fa86b3446bd4e60edb8d3486c84a6ce64f23037d96b2aa8d1a68f71ef4b11b398c8c5296a1b046292160d54599adce1a2f9243551a20529373ce56b1d)
(br 166
(k 6 8 0x93dc49391123291ce6a35b15a15351418ff508b37d83994ad118a74b0d6a931f640d366188e91d4dad6ae18a93c8c246535ca3522f7)
(k 7 10 0x2424843b5d339ad89cd147e91a243452a32561d5def230f7172598d6cd3987bae43de06cd4d87bc8e4f110f223b65455821e6c6187232c7270cd91c86a24544662291d8c8890d9c888c364351ad88aa42ff24e2a30d7fc443bc835a9430ff9cd8d1b73c75264451d28a8e8c539c8c4468a0f31186a3a91119889538edb5ef71)))
(br 166
(br 40
(k 7 11 0x15186c9d1916a649861516a9eb312a30d8d8236a154b0ca5a6e4af928a28af7629f6152c5648a5c9c3caab255ac441aa791ef6ba58cd3e56a19653465931d27257e4e49ce919afda88f52223a6a327ad9851eb712e22cc9e2e4c548e2c5c98a505eac30f556ea619af5b8c9def23)
(k 7 10 0x119b8a8428586b50c3b581b64eb5a9c441ef83a58a9c956a64c746a8b529f830eda7a9d9a116a96192729d5b1faa2a361226b20e4e56c62bdd878d2c9273f45ee4f5528b71b081fb573995c7ea4ea71065a95164bdd0b23))
(k 7 10 0x3f48ca4ab90f59093d0c36ae164af9151ab841bd54eb89810fd7ba9456e1a3f4f519a3d50b7d588a71faf752886b232cc33342d586669ea5d0b3938b361b55f32313649c458fbb1a9c16446a6e8a98bdd723e42e6064f52591bdd9b11)))))))
(br 123
(br 57
(br 160
(br 175
(k 6 8 0x15b28b8528a416da9ec843b54206f709876382c6c24b6d4f6c698903a2c645e6a613d90dfec63eed727)
(k 7 10 0xc53249398a7aa6447592e11ea1fae1143058d860b964e2a2476ae49ec783079c9eb2384f3b1dae424744651d85957266477329b6bb88aca3b3923a4648ea860b63a9dfc8e83f5424760a538d87ecc51d9190b40c7eaa2818b33f44cb46739fb9951119b891da291d55e4381246242fb5287abeda339ad8acce49cc742a34db4c9ea78f))
(br 72
(k 7 12 0x476a63343169b1d14a142713cc16462465163b7310d938c58ed4f1e2945094ac5bc9192170d1431d57ed6c304dae4f21053eae51a2cc42b0c49b0542ed0c53781f66323165768c582c651a16685126c150b44af96b8593149c4c6a73907ed7e4f3d2c62e4c3afd1646fb)
(br 39
(k 7 11 0x2ae55e3a48ebe55efea192892b14f509ab97d85cab957a98b34971e48c5cbec6b10a214f2b3af99c49646516d626292c8c9192192d6f1e23290dac529822cd2566c8ebe494fb11a5767a6cc3ad62a7875acae5a71e3163596667af850972532ccad8b3a5a0f0727)
(br 28
(k 7 10 0x2e4faed1a2c513d47586c9125858fd3b545496463b454d715950ae13ce3aa11821f50d5c9250d159972619f50618a1e64b117d885ad6c33ed936d29a30e3a42ca5c750621a8eb0d9249c4e70b2521a928b33ed94a49497694b92c75423f54d07d98a9a5263aed15150c964783)
(k 6 8 0xd12a4295665c9f437886ae4b19631facd07052062a70590bec385f6c90c560868a0c26e1a795c9051db231831d0770f2b986a43255099357)))))
(br 147
(br 39
(k 6 8 0x6b1a25ed4bc1a0c29787125a5e0d065716649dfc24d66314a0b546299c3cd8aa73589d17b81ae448ef6a741d7c59810cd641ded4e2f21493ed963b7b18a595ca2e43369aa741c0ea78f)
(br 51
(k 7 10 0x24c499dc1a249ad48d5c94c7e9924951d5aacc3c83bb0c51b141a25f14d26b9468c5102b364a44b1827369a6df71e2e31b1f6a4d8efe17c5a9ac7e8816484b5aacebf41091acf06b591d0918891db48edb2d3505c78fb16a32486b31861aac3468f35a9ac3cec68da4ebea7)
(k 7 10 0x77142b31924963a9324a68a0c6197230c20ddab93c8b342835b0c6aae55341083569720de930c5409ac8354841b34468552cd4237b0d0aa70414d55c94cee102c910aa15980beb9468a76482c299bd261bc8d050b154ed535a441f7397e87dbf69a8e879ab74d9285f1a21a2b92f9bc688d17d8d10a519becf2649dd221bc9d0af97d061075f37ae4a6afe570a8e3ea62937fb1831566431725faf9de82a3)))
(br 97
(br 175
(k 7 10 0x1254649285ac94ed53636f92725068a9289d2daa917d4ece6420f25f096519dc3b916e30cd3c84333ace3705076a8483458a2c14a337812581a6cf2433b86b1315ca6c4daccce1bc1e48677119768a8bee0a674891b0c923497633021c6cd3c90d4f23)
(br 199
(k 7 10 0x15d068b05494d461ac4cd0517230c514e6735c0c1c38154466d16f75b11d23b0553871c141ae0666c06a2296735307d1bc5a9df0211a77085299bda223a770d7033c8431056894d460a582a84830b912e0a6f0c52469ba695d162a33114e474fa1bd8b050b38da463345ca963ab511b6291b2b71dbcb24cf57)
(k 7 11 0x6897c299dc2d4ae1453d646b54c82f94155e468d2a22a6820d63f1062153657abad69a8b19a2a77946c9888562c651a47459c6d921671b5a9f631b570b3abc2c5169a29e0b199199c269033c8c540c9b0b8d66af0b3b8c907d54936b516b2f90b3ba34160d76331a5ee1640cd162d5e4643)))
(br 77
(br 69
(k 6 9 0x991232468ed5d420f94455ad538d6acd1394696b16aad66898a3aa923a14f4555e46cd24a57e47036aae48296b1e6a5468f30c2995085c9ea989356ac5)
(br 33
(k 7 11 0x92a8471a961c3458ca42b5048d0aa72e4c14683a97c2447d3589d421c641c942e6c7230ce3e8e3355063d49294591b350b810e39291190dad6a4d1824684cb14c150bf460876b3e960eab51c2c181931173192072515b9189199c929dec6444afc8e07450cf3bd2d9a79)
(k 6 9 0x2b6e30a8cc545af86fabc8c4985ce0d074b2fe4643ee237b48c3596a37842a84a2a42b55285ebf0315b7195f12566d5e46166056ed50d26b91dee3b19231735f1195c8fb71a360667)))
(br 47
(k 7 10 0x40cf31e64f092ded9a7995f8190c206fb2787eb8452da2b921a4c3163a40cf31aa245032366882d0d032be35523232bef35ca2c928ae57c79105476dab55ca8c81a0a48ec2798b9324b5498f53f4548c5355037a8910d591a9d9a6b05cd7eda2e68283218f50e3529ea20d73391c623a751a3055caa54763)
(k 6 8 0xc92d42cd223347099a795a9ac5c8e1264d55a8e12323547e9254ecd42a0cb0842ad4fb5999c3d4e1418a08b968a0e72a3))))))
(br 147
(br 57
(br 43
(br 103
(k 5 8 0x7d079c8d728d1662b4b392b248a8b95494f1eb57296104728a8f310da89e49daba0cfab5)
(br 193
(k 7 10 0x324285f2c329a18a6b2ccce1ad52b5079b169e1c29530c3d468c76d6f329874c2d666f2fe29a7c87ad3446d94a6d10fd3d69b41ab868bcc608b3b18f9a89d69f231fe53e3a30c3a58654ad450525abb26163d54f29e510b2bd5a2759187a921b5b45e683)
(k 7 11 0x2445a95a5999c508e959b0c4696ac50a18e91db58ed3a45abfea64c5114743ea44c3d4cbdd5e4630e74ad45abfc111b4e2e9f232ae46c8dad4fbb5b0e9a0830c192d871f5370c2c5ade61e76b7d860986a113a79becd693)))
(br 51
(k 7 10 0x14c772fc3d47abbda20fa8d2fddb230b516ae916ab311aad608619f679a9446ad58a0e29d1e41d2795a876986a921a3407574b1586915f9ac3158661ea622b83292608e93b707710ed61daefe20a2ceca5c6477b074b44a648cd61f2b559e0c648b5272b30d63f5676182d4f1f0b16b7d88d56cb5becee2b430ca25ab14d693)
(br 59
(k 7 11 0x4d142a52c7510c5798ec305435948c42868a34ad218a590ca2086a11f6508d617250bb4ef21a46b22d4ad264629ac4295a433ed6c2dc82ad5a2214bf9fe8d628a12a65fed7413fca254c769057c8c972e0ca48edab8c0dc6d77f20a30cc918705ab9791dae1a9e3eb25445e706a9830d431bbf8a11da792365111a7e8c930cf29923b05a7c8cfb0b079518e12968dc158256c3ce82a7dadf693)
(br 19
(br 73
(k 4 6 0x52d8258eb6305f65f16230d820c161dadf66b)
(br 103
(k 6 9 0x15ac90728aad44c9a222ab51d899346b20f315115569727116a393ea0c2d5065c85ca345a972836888c24ac9074a0d7305c1835ab5520c1d44f2324b54ea0c2a3a36895110da89e4fda7c8cfb57)
(k 7 11 0xb187d3c87d4ead43eaa6c930c284d1298d14190c598797483948679a8441ab42b5e63b2467d8fbb59de1670520a8e89972a87075960846a958a6b068a0ea6274a89f6ae3a5230c148d423e56b831a2ab8c517b8dd5ca2215112c47f4d2a62a23cdc7065c561bdc169e1eb512c23a47ab46e357171abdec61daeff0b)))
(k 7 10 0xbea11a283091299232f9153a5063f18a3a51d0c5d3dd3231f87a88c2fe464f091afd02418ff066b18607550acc1e5a25f1a217d426f0be68bd45a95b1026b1fa53508a12a741418fe9e3a430d251719cc16b230c751a305b2e0c7ad4f1f0b)))))
(br 81
(br 73
(k 7 11 0x4ab04276b6c50fab9125aa882b14d1a889d3f47760bec3043a58692ae4ee0f9689963922a3061b717d9e4304c5a0951688e961868b045c5d2c38281c4cec3037c16b656696c17da347d9ea628379f6e156b2407ca04ce37a54274467d2385cb447794d68a54a6076851727506891e367d2f870982ad0ea222ff70b1423a9421ac15c9e442cc582b44eeb5)
(br 133
(br 51
(k 5 8 0x16a53749eb7112559be55b05374892b2c92bf5c22d5ff53)
(k 7 10 0xb95fc2f98a385674f1f23d54f172ff29d5c868bdc148e38443598b3166fd166415a2384af5754ca78f0b5a58472b257a987c944a58fd3d4e9a9e1d3a48c435fe4e71f531ea1a30db88b2bd71e4947c9713ec36af83a88b91253edc25160a0c5fdf230c83748ad1e5f65c4b49f2436b3510e95ac6ca230c298538daa30505c90e0a7913a1ea74c6c9d29ad4fa77))
(k 7 10 0x1513e43ee468e862ad43cbedf27529a7d95150cfb7f8793f63ae127a3c88ed5c8ed8da2f315f588b955cde05f3c83337a44ee494ef03d53323469513a60a3d4e93cd3c875b0f9708c110c761f43c97414cfa714e8e115a304b23b04fa89823444665a042d4e138a748e14ad13061a2f5a1ad4aecf)))
(br 51
(k 7 11 0x2b6be48c30474b0e478f18b5f4689d2c6c357d7e6b282649f6930bf0a72340cd61f2c303d6cb319192382dfc7698620ae92caf959d7d4e23a532ccbd87494c7cacf1ec35ae160f9a69c2c9161b881b14cb22050a2d65337ad431543c783a46897343abe3c58ddb5fb8c15271b)
(k 6 9 0x9d172bf1321bdc2cd2a63cc5fd043355a3ecb56297f23c18ad0c572ad440a441328d628e15a87cd357e9d539ac507061c311070bb62283a988de3e8693))))
(br 129
(br 39
(br 167
(k 7 13 0x5a8f339a6c9c8f5a08fd1821f54a2b59b51919ac70923a889b2e4099469224588cd632536c5ac8315026b072a45021924856ac54e8c9419162326cfaa70e17c873c9622e303cc90b86cb77a589ece6a693)
(k 7 13 0xa8bd6be09ca76bf8316acd4c9ac3345abccd61c35f49891a64bf88dbd48db86bf830e1408f345a9c236a88e1a0e3c60a375fa1a4eee5f1237a8c52fc5697f4117f8730624a76a227518a7aa66e657c9195a5fac4334e1a8ddea797358314608a6a66b4982e6e711719cc7c92124b53a08e312170e5c45663551e61e725669c252d654566279889533175f262af879cc4f52be0c40a9e469b))
(br 51
(k 7 12 0x2ae2c77715798a9a3ecc970d4e223ec6b13a30c9b4ca9e477f2e62fcf339871a2c53866ab5c66b17e76951a0d0c38d324b0b9198cd65c70d4cd673bb829e8a3067398c8ca0a4343262465c3534d853c8c495237ab24b9855e4af9c183b69a9d26d4ebf61e3c13aad385f624af909b2fc9a1649b52c8d861f325334192ada0b87061863ece75cd0470c45275f)
(k 7 11 0x37c94b54d8496aa3d4e150d04315eb23359cc38622e30669e6574da9c2b89624d862bea792c5f84317e21d4e4616a5753866c45c69b1f20f992d7e4654d26c3458a08f992d8c88d4c26365b8951b981f84f5fb1c8c48d7e48d364951b17e2fdea2a587410fd11a66d469f2335e0c6098a619210575f9cf254da4ca08b93343364ac988b8ce757)))
(br 141
(br 51
(br 97
(k 7 10 0xb310559dfc23b05ab8bcc150ba2ba4b594e4168af515215f82a9dea74c846a99a4744f552ac8a98ec15d207494d52a72aeb5c2dea1525cb445c9e42e4ea1729329e0a8d0a62045ca4d66b576dc47194eb18cd3c84894f4d125476ff0564857eaac55a81f4a6b4aa57ef9)
(br 57
(k 7 10 0x952fc3255a2d58a5f91d336466b15155f1e2834d55dde11d6894c668c956829ad5a220ac910ab559dcf3f0b18a93051929239882e5cf791722b2a6bbd9b2520a5350566a3ad1b98a8d056b5c4a68b8de466d968a20acda8e3eee1c31d292bbc142aab58ebbec6e3)
(k 7 12 0x6b066d7e46a70a8b346684159b79a2d0f1ee3066a354e5198311dc1bbdc7630334866b9194657c739df731de506bf43498498415c72162dcc70a9a32686141b2941456f34519b512a2a0d0dc78f1275fbb8a723a28e0a475dee30ea1eb5f82a4ec65f)))
(br 39
(k 7 11 0x1f43e9925f1c633c506869319e39d277705cb8d234692350d3cbe8b0b92987d15a6b4982b4d693b98bf060a86165305bbd4a7b161617e53c19ae461c427076d6542214de1231d1dacd91c2d662e4791cec901dae2a69d48ec16e63e4e7afb446287cd7d4d50992334a6abf7b82d3dc673)
(br 171
(br 57
(br 113
(k 5 8 0x1250d150bf439ce95cc1415ab5929fa2160aa9073d1616074a55865cd160b150fd918a4c560acd)
(k 7 11 0x70b0c385425fc747ec8c669622a5232fec66b16b5985fe0e3a17ee99187795a59d8c4e48ceecf07770837bbc778e8776183f4efc1c743f57ee1b98a6d04529631d35a4c15a8d2d4ee23ad11ce5aae4bf949b9a9f2305191ad13e8b509537c15d262d251d268a931d50b0ca60f5477063369f23358cf2b2e11257cad410ac31f8ed405233b94d15ae12ba85670b))
(k 5 9 0x10b0c55a8432aa345f27494c5a9de1641454be526c32c61f2cb0a1a6b8d868b))
(k 7 10 0x21a4b053859dc19f731734f29865b8d868b0bf8e8b585886963628ec609234c9af061da6b0d615d66cf2027c880a863a4060ae3035a734d809712730dacc2d22514a6c2c56aaa4058b1d8a8779c26b29e7c88d264b1b85dee32e2b585c9c38517371b9c2e8273))))
(br 171
(k 7 12 0x50452c74214429c5063791da792cff0cd0e5a9ae37988a82033cd353b1de441517418e8c358e4b150314cd8ed2f060e33eb3467e1ca9c942b95b9c8e38ad0460e974f25877d2d531e6a988337859b3cefc3d8c47696546474f39871ad449d2c4f5c638ef24f683537f91d1eaa7d6c3e55fa1a4d8721)
(k 6 8 0x324fb1fe1ff1d7ec2c11c6492d0639b3c418be399211fa90d6490983165c1c2dfb1da7832e3a7d96a9322a62c2dfe4f))))))))
(br 95
(br 83
(br 69
(br 117
(k 7 8 0x29dbc244ca4f05524ac4949295885320701172835e9a422aeda087fc769a242ff0a6435071d5e84b0b98a8438dc4c50e422e62a8382a34456523fc46627058085eb9cff2d62434341a270572844edf2105d5b90519d0a0fdbf450e23394329943419532a72969c563a81)
(br 129
(k 6 8 0x2dcbd16e76a344e89d80832af54d7298c11a5f76917728bd45e8ab922e22e8db9840d345b923294dbd4728ed172ada08ed1cb115e9532a755948a8dce2f13)
(k 7 10 0x6924c8bd2c89917a5b4c8e894bd61adf0f540489b96de3a486bd50a47474c5c749297aaa5a63d47a97c48d297ac4c8e88d80a6dbf2123a54c3197eee3b446d4d3663e2608d4185323a8d4dd4c4a6be2ab29bd83f63b77c3c4dbe129bdba42d4a92363af569c54a5a4645e862be47686e95c8475172fa4ec62df051f2404466f2e582d7e271b)))
(br 65
(br 105
(k 7 10 0x4d9c2e50eb24ef5aaca48991327c5c49ea645ccfa588d24f5328a98d2cba456271d1865564e2f31349dca3d47ea1b632c67ad56520e58993e2f512d62447e10d7ac9c3eb71ca7a89975c945a867d4e4e3d489e3c9389b7ad4e06f9)
(br 99
(k 7 10 0x1211da235ea9d2f626d27a5b9486a968183d55243909230866f93d8c7a90a33963728cc2bee112ec63d4bdb95030e1a9a3b639387289d3949e3944f7717ba9ac75f4dc94ab8990de912a6e59384c86f4886f72c9ef6152e1484496be244e537c9ec613b2529a63e52f581be457dbea58a9b1842b849b44dfa0ed3d6ee9b44e0652c27926df125b18c6d4c9f5f0aa2795560d7f219be4f51)
(br 117
(k 7 11 0x12723a3c870a3454a648633d8c1528d288b121a8d70b94a6881949329d099218617289921a3708a670329551ae5428cc709868191d4a6c7251ca495da11350d528124250e4e9d8282b96a152994ed565206ea949dff51)
(br 111
(k 7 10 0x26c93be4898fc5712944e0652e4e9d0c628831a349b338e124c2a47e99218670e14690c33870a3454a648685198e13f4275368113621a4e4a1c34540c10ebf277cd8c3e4ed93a9624479226858194b0b986c0ca213231c4d4b10a5dd370327840c4c18c3f93d8c44caf033395f4145c87ac84aee1034ab50a9313670a648751)
(k 7 9 0x910bd5c87aa65237703d532f94889d39494932f9544fb130ed949ea1f2e53b41ac96622350a545329b0e5988919f5ea8985493b230f57ca4494c4c0ed524a4bd4ea6cde3b448dea17aa911a5ea76629b0ed94c4cae67)))))
(br 53
(br 66
(br 114
(k 5 9 0x142eb24e2c48109146962cf24ee18ea2ed3222588eb5ea2f03)
(k 7 11 0x4db7c11aa10e14690d86eb1d2385d6d305f4699c7f8d37587ebd4eb2ea46455c23fc2ebac7eb84b211a9b4943acff46881a647e5f33c04939058d86fc8c4cca6c60708ccb26982193c578da354239c70bf450e4e38527919278dd546a8e9869ea1ea6d7ed8ea2911d634cb2d452211781d8c6710c709d6a6b4d1a3d4b1a36df0f593b4d26ad))
(br 64
(k 7 10 0x49c3ad6e26dbe791a621adf4e92c2b93a670f223467548eb37c7ac0d3b0108abd58e40d3ac90a2b4c7ac0cbe34ca93e9174e8eb0e2d31eb034db9440dca1f48da2886c9c24f4d8ec6df21d71b1199e8eb5e4df86c9c4c9ca24f297ac0ea291)
(br 62
(k 7 11 0x34c9d0574699c5b87112c6746b946985709e2fb1cf21f23799431b1d5205d3846f32aa4155250ca13ca38d218de9d4c926ad0a9639be394c313648d52f581b246a9ea468f949810cbaf911ac706e0995d5219c456b60fe06990571b86ac35a60dd8e933680577ad45624c84346c0c3d61a23a1bdf3278da4c9e91)
(k 7 11 0x136df133013242650d628692653a0506064327a655a1924cb14819a63e532ad1329da6a3a910d55a822a598d95c49da66fb548aa0a4562ec74891d0c38e8af92d232722261c0d3a26c2a50321bac549c240d22c737856b1445e42f515a31dbe31cc522ef58181c648f5568ad14193bd52237d034dbe475adc8190334d5a7f8698acae1eb036397cf28d))))
(br 73
(k 7 10 0x2e48bc6d0aad1f23e5178d82bbf486b14f5a8a443e8f20be7d5688dc4c4a55a2b5632a88ebd6365f4287eb8513206b18738de365f48b7c326a24047ab24f20f53cb24a88a8d05ea355f2912371337b1c3a5013c842a023e50348b0c7ca0248a6cae0faad0f5568e91d27aab49e851aa57c76ad87cc9d031ba44bed3)
(br 77
(br 51
(k 6 9 0x9198c3b5323f089c86bedf0857e8235eb538ab4c4c9be1cb1307ed38abac3c9292f4d21e4649f53211a3f57b5ea244e9227d11a852b844922650f94490191a74df03)
(k 7 12 0x24ae50c9a893adf08d0c581be4e514b40d1a27bbabe1158988d27606c93949e54440a7492932791fb1c649ca21ae5086a8890a15cb13143c7c0dd62064851340eef5113250ca6319e5be10246848a3487511ea325fa1fb0132606790c689b958e20223662710eb23ae54091d46a15a65f1ca2747cb247cb96066f))
(k 6 10 0x89b1c14e02545220a691938749f291131048c8dd2275f36f8d94ccec30c93953a1ca9d17dea275861c36340c7c9ca22ef581c4d8e63))))))
(br 73
(br 39
(br 142
(br 141
(k 6 9 0x11722e37d0aad0fda2ac445ee6c188bbf4ef1a24562ed3075608f5bfe0f16731a21df412834937c9c5056b459bf13)
(k 7 11 0x37d6f08b6fd5c4d9536f9533451769d2c8b88bad63e47aab4d1b2ab74b6987aac45155a8b09b44eae26e96c16fc845895322622c74b06a7576f9535bc485ea68a2f4b69c5412353233830e16087ca453b77a581f5c34b284a98ed37e969d638c10c5284496b694da58233d3b53398a9c9428582d11de2b5ea7cad5a727))
(br 100
(k 6 9 0x1ea378f592d4c386823d62eb9c6c434737a860be4f550b1c1f286a8439d4e4e3f5c23f626df24e1f2fd898f9073a8d04a5c5deb03)
(br 86
(k 7 11 0x1bd4c3987393b7c5c8b92a8939552303037a99271c2736f876c9d1381b048987ad0c244893ec4e068b0b5938f53fe963d606d316b988f945682454738bc6c9088dbe481ca4e634dc21034e89969ca454ce6e11be26622919381bdda3848b94b7c07da0a4462355122be949f56b038994124e24387a5b4dff5510355cffa99270fd39c5e36045ca5ea0fa8b76b7ca8aa637d172aa3b4f9a8e0d530bc0e277f)
(k 6 9 0x2265a911a5b7c7a8f54dc0c4d88570809990d2f0eff14b8aa069b5ab4c8d87ad047ab7d623f5290de689bf272167c9271bf1382c6d4291))))
(br 43
(br 111
(k 7 10 0x11b11b50844d6381b153ac315a58d6a3f4306ef43708a8a7440e528b9f4aba36e18990132586431962067ec4d221234b2371311d8d81555a857ed8dc22c4628a1a8c0c708b12146a9ec6d86370fd589421c2c91c2ad65846c5e065ac3cb845347ad46e61eb5111a6bb1c5e3673)
(k 6 9 0x18ac3048ca6c69b1f25cc047571257e8de3b83708fd3862f1b1226191b206912b4e652c3fe97211871b129619f303ab84562e2b64afd29630e06f918622a17d06b9142c3cfba46ed3))
(br 47
(br 27
(k 7 10 0x12760c0c22ead30c762e4e1b98b9b84d71b1275a88eb548148856a142052255a8870ab4355421cd5a910e156ad6363b44d8629cd22a123a1f49249ce139ab41dae15688691b7cd563ab560b7ca591b52dfa3f435522a123ab57c856ad49174b4c52e2a187b1986e90b956a14b98d6738d9131aa911da89ab6068b)
(k 7 9 0xd346c1f94240d221cc3f2262756a2c6a8915083bd0b255691b1a35b39c9c1c3731eab18d861c6dce2b460a645896b1710a5ab9c861cc7e90239a448b9ce5043f683177a846c5d1b44d22a10194c67d8991309208dbbd0e1a277aab516df))
(br 99
(k 6 10 0x3aba63b2706d214fa1243d5bef922c1fa7d4ea0e3a22e45bd47abe5223e4868e6f564ac47c8909177eb7d038988d3f47eb2c7a9fa23399251c27ab243d4f96fa464ea1)
(br 111
(br 27
(k 7 9 0xb30f948ab4569821375318703b18c33863649081b048e9e536142b5618a11f250c34569425d48b544688ad8c60c75362a69b818e18d9cc45d538ea2630e36105b1a44a5c343b58603b7cd8c7348d4e4e9d)
(k 7 10 0x24448936c10ad8696a0da5346a744da064948ed5c1dc9c62aa64dc0d3a57c70dac7ab463673019bf522164284822846af53983e522a161a2c46df213ac922644e4e81a454258c8dc4d5a4342b50ae10b57ac4cc3218f530d162711d4d84322e264749084eb2607290a18dc1586e7))
(k 7 10 0xcb1c23071d778a0b85fa3bc7ec15cf5707d4696b14156942fd708dc2c5864dc0c5c856d4eb603490dc22449d2cab47646d53091296a9b16c1568eca9876ab4b228862d4d835b0bc9c44d5a3a430dd27cdbc6e4745cd8c7cc4c73b0eae2c6c32bea9c4e068b))))))
(br 77
(br 129
(br 53
(k 7 10 0x7aaa7291f2a0c8c3d4bd1bf0d9494191d8c262dfa1898c94c3a983d6bf2948ec6c9076cc6460e3315eb949095f5e6f64a6c61f2c31ea3d69ab1d06476f00df636f87964ca5237a8929da948e524b010729f64a7191d5c929da24652a0d8e6383)
(k 6 9 0x30ea224aa0cc5ca7aa964944c42b1b9414941d652f539e7ec614d91b9448cf5152f933b0c19ef691833b9e522271148dcaed115b092117a90dde863b498ca434deb4d91d06de57))
(br 117
(k 7 10 0x20a72c65250699cd8213c62a044097b3d1da21ac55aa350a1adbf1d177b184c8fda6a99772b8396af53153abd8cb1dbc1fe3f69aa75b35883019ed3532a68b1fe1e1715125c78589f49d4747e304ae2876f08522ac924ae5a0d6cd721)
(k 7 9 0x4caa43d6866b1731511a3853217a9d54bf42656fa096321b5726254e3b4b9287a9014caa47f872a232567d2e421252b96333ea6232debd91d23affa596324b5b33ea63f8ab4c54e4a8aa424748ad8cd6df)))
(br 69
(br 103
(k 5 7 0x2de73296b797c45449696f98e890c74a1071a5bfdca4f0b73985ac7482ba5731b)
(br 133
(k 6 9 0xb91435c70ea9232534b2a34a98edbc515a63fe96fd0b54c9522a461a65a63ad225a4aaaa7870eb5ab4e3a2265070eb7bac7597b5bcce22e8d2fb4d5b151871b)
(br 53
(br 183
(k 6 9 0x39c6ca091b13d6e24763091c0c4f772fbd4284a990837d147cd8c9087ad06470181b0c2e31546e3a4a51d618c331e4c56b1dbc8819bc81b9dbe46d2112329143152b7c7c74b9b9e82eb)
(k 7 11 0x8322a40da63f4deb1103138df37a343ad6a48515588d5488ff3ad5a990eb46e7a1a5ca11db1c6ce647475ab5be18630c7e6781a7456863205ca1ca813988d2b5be3ac270eb1393e06a11d6236eb5b90322a23b2598bac6e3d48aa06c333aa47a87a8a990c8da620c73242c36f97b11d448314ce9d39952415bf2111a54c80b0c94b4d57253634c86154c55d75b))
(k 7 13 0x22a4043981fd8cbef530dbe5ec50c9e6fc84ab8dfb1c55d61170a1b1c8dbe091b7e2f632f88ec5c2fac4e6f5296ff1d27a87aaa54b698c30a18085f11a7356bd5bf211fea5861b7e87152328e85495a5912a2b4b7549f4476f2e98a9054a43bdbf650bd2760a8915a5093a7390bac5f5b))))
(br 78
(br 43
(k 6 9 0x45e96731520609cd6b4b67c843d6c65ee26df10d8e874c75255e81cedf2990bac8b9d6090d54eaa8ca6df03)
(br 51
(k 6 11 0x758eb162474abc955537c9cfa1f47ed45d23ac2647e0a939a467d37c9c875b081a641ea9948a344e2641f5624953271132a91f9ad0b)
(k 7 12 0x6b52c23a90d8cd685bacad92785875d6dbe430fdb1a4e3589124f5b21b1c3ac2a921182d1aa953748e92348727ad99e731a67f8df39856d5233e96d3908aa8e66b8190b1052d5022b5320ea4340d62f507eff14b1d2d38e84372ae437e965be06504df40df29103f3580fea6430b9ce4e4f)))
(br 76
(k 7 11 0x2c6677a9ac608671bec649e9619c3eb848649d031860fccf63086b846e6f0be067b1995c24335b7c2a64248490d0c86243430a994d8c20b43253631bdbc2b6435b3586730456e4f5185bac748a970854b8486c70f50f8c70aa1e4fb7103f12dc21d6a910a1ea3f54b84fb55278eb3a43fcfa430b154461c947e2444e6b1251fc2cced3)
(br 74
(br 89
(k 5 6 0xcf37c21ac185bac24eeb8599c39a26619fa17a8ac2dd657)
(k 7 9 0x379b41cc75939f4759be69b0c126a215d96206574145066293b84ce8d0d31fb518ba820cef522b31435924542b99e3f46b310ebb799f0d72848dc2fd24a1fe678ab4ceb1ca48d821a63f222c12f84892921d6d0b33c9eaab12064552922a89aa94d51445582751415c923518c87595c69c2c69b3e6211769c2ccf1be639bc0e76370a2a06f0b7595e1aad))
(br 72
(k 6 10 0x2060adf11a1f5caf90688f51fc9da6b724e37d177a87d45dcb510b758810c9f5f24ee12f51a1f2c740cde564c715146c0e2e0fd91a53630c18b8e17c86b1fa5721ae1a8a35bead)
(k 7 9 0x18e6b066430d6218c7429bc7591d40dbe571235ea0a5bc48d7b5bbe8fd484484fd8ee25f26715593a321fe3862f217a893d560b5108619cd622ef5818ad1da8575b9409d5a4750a1cc1f5b86b0850d6ad2f89c9e1d29889cce22ee522f151172d62b1d484aed3)))))))))
(br 103
(br 81
(br 55
(br 90
(k 7 10 0x11b4a92156be43e64e4585688b2a63b558dbbc419732168dacdf22848ba0c1ce4aad0ad398a12aaad4ec75dee10835083ea0d5a23a8bc548ebe596ff1be7b88b8a8b0d3c85a4787938f914e2864f1d09529e4e24e4739d4c93bcd2652e2e1bef71292c9e61655a0e63e503513dc345629d41c9cfaf5)
(br 80
(k 7 11 0x2ae23b639191d4944770317a5b8492a6c3fe2e496a63d646df03d65223a78650ca63a44be272c10ada29beb14dbdc3bd6231d6e3dce54943fd5adf4d8ef3d59b210d15b9826596310a0adc0a149a0a68531c954f708b366c6c3bd052aa6f90d3e64aad70883063a9e9e68c15224345bb4493011d449d5b89d2b4689f31d589f5ea435051e61630d779eb5502c4faf5a7ca59b27)
(br 100
(k 6 10 0x23a23acba9ab52515a4857b2a9153ca9c658df5691c24ef553996196932f23d62e8d09d1c91512b291bf551aa0d5b310952c5961c31b24e04f6fa6ca249d4d5b0d19a3f5c2b3)
(k 7 12 0xcb0a7b1f1e46c729ee63cc50db997c2ddea3052a18e5f122a7a0d5a730a75885469e689f5063d6af2726c2c46fab536162454e55ecc456ba52210d60b8445af52a2cafd07d3fecaad136668b2d2dfebd182514e556b849394b6f939728d11a258de448ecb0da2c751b191271d31b53824e8154893ba53aa714ed15b8953443fd2ae9608e5344a994ee95e84a853a553ae12028d881548f34eb356705))))
(br 47
(br 73
(k 6 10 0x1253e470b7c3ea2e048c14e68d6883b052b4ca13e924649cd5ac109146af43fcca2b50d24870ab4ea0772709e223712343ce4ef91dab4529a215b0d1ea77b44d225268c9d1b7cc74fa1828dbe4e6b5)
(br 185
(k 7 10 0x329f5a2a51de2bb34194962b8b528562f516a8682c5eaf75091721a0b24a8bb1c6f9ee3d58e330a5b4cca1a6f56392c2d6de2d5ee3f4856f95d5a2465721a1158ed2e626568a0c5a852c742356a86bd5a222e8ea34b51fe22b7141cc48e9f31b02c4fa8d48c8d5a73)
(k 7 10 0x91a2e48ef62476f14f8b89b91deda60533cc8c1eb4fc18cdd3c74d464661e86839394f0cd50d0cc18e9299ce378f14e1c5a61c4a5b4c961830507d79ad4e609993ca43d64ec71ea750a193927ad809d8273a5873b1b450623)))
(br 43
(br 65
(br 147
(k 7 11 0x1faa51e67cb3479885a462850dc3bd56a08ebd4a1c1c2c8ea1b2368dbc306ae5bd57c18b32b383a59291d27adc47a9692c8928f5aae16c38fa98ec48c74c5474d56f21935310a59c8dbe6887cac6a5d647cd4e4a510fd454f9489c247423b837ae1d6a2d48e8caa523250a45a21a2692f4436a2b1d5dbf43)
(br 127
(k 5 6 0x2848b8bbc5e964f1174748ed8e86df08ad0cbd6f834ab56b57)
(k 7 12 0x9cd4c59d2c10a34673837bc2cbd89d6f88b91d2b4d2f533474a96960f79ce0d230f55288ebd642465fb4ba7869a031d028522d38ec5c37e3a17adf8bd0c7ec8ec64b11722eb5a587ab447bacd571fa7b85bb445bcc5ea3905bb466216efd59a469e1bf5322eb50e9b98e1abc8ec6731ee1e7570d23f61a3f6037953827a1afd05bbd6a7612c6a5be64a9b)))
(k 6 10 0x2ae8d29658d4b50c947f81d6a6ff658cd1435a8955299a4b02851b5350eaeff298811974f34ca14da2c6889526e4624e3d6ae5319659c5c5655adf648435fe45deacb0cd40acd6a73))
(k 7 11 0x1cc59c6c7a936c7116344b539893a0c258df93ab46f9257aa6d8e4f046b95366685e162adbd49b27840863a6481388b11fa2a8b12dcfa91334ca4b066d0ce2688408d35892e4e07119466ad4d93d063d4ff0c769c9c938544faad21ac94d93c568b13fd1606558d0d234d8dcc6a7))))
(br 69
(br 99
(k 7 10 0x26c242f558a84428795299a106cd1faf558a9c3c89d284de11504ef53898c798d337c37a78ed4d94d4e14aa12348ea0a76c6c82a3a28b1d23af57484b495e72114ba79299c869d3d0af73b89b18c76821a34e29114342860a35da48dee34dd31d20a3a48ca963a85c04b88cd234a50795e91aa790bccbeb9)
(br 123
(k 6 9 0x5a8855c97c2a6cb3cd6a196399dc429e65f5cd3c3d48eb4c4cc8cf35888506f24a779c8fb42c8c429be80d0c76ad6a1bcd729b)
(br 111
(k 6 8 0x24468af45c85ca0df62e4831f647446ae50677a984e57277a1a6c5292305f91c751a232234fd42a0d7a4643185d46a4562a7)
(k 7 10 0x2944551a48ae427a8423a476b69d5c9dc474f58aadc3cdde5e88687fd2dfa8abbd622a452b047dc55729b09c92c469c48ea15ea1d2570af1d588a592d6e3a458de61a696f51eb155ca9c25832edf633981c497771721fb1db184751ab10b15091ab974c8d4e048bb51a11ae982ae42e542050bbd737337c75271b))))
(br 73
(br 99
(k 6 9 0x54ba4254bd10546ba552a70a19c8a6c04939433982886b4c808eb053483b62f391194860af3468f73043a62e1c3173a90d92c142154e0ca8592b4c9293a22e9d7488ba949d60a863ab9)
(br 105
(k 7 10 0x2374d142294fd56c745694b8e9f243486c74f93ec94569d22b4a51c25ca341755b1d8dc5c3997a0a990a3572fb02ea95721f2c1509111ee798dd29090c442424faac76964356ad413b2513b175c8bd0fa0d2e164a743f63a8b8fd7d890c45531ef1d92b055a1eeb92649291bb79779c88ebd696ad5a9dc3d420c9e3ccbe851297aab56a21a2a42fa155a6904f8ba3414a790be857488358d2179c7572a7)
(br 111
(br 55
(k 7 12 0xad091a9a74b30a9c753a9b106608c13bbfc2351d89c6c0b33b63b5345d3a4748ba7423a9b4e9ff53b189111d56966e18d8dc56856a6ea644e361ac56854c75fecb1290fd4eb255a9bb18ac5696a2d5ea21464a7454dfab311ab53e859d8c32ec61f32759d2d137090c6588e9f69b0ff1c259178be304fb4d8dd5a73)
(k 7 10 0x3246e8d9ac24f5323b4b5449e8303e9950a3dd7a14d476e2f71ee432967bbed6a08d68a94a119250906ad6097c1cdee2ce36136730e61cd92ad2858250c737d8c13fc2b5829b1365984ea6d8223434a86e15a90d0677))
(br 123
(k 7 10 0x3b57291023a78ad23ab90ed5cb05374b0a95c823a7832ab4298a141ae64e6f1820caad296f55a882a142145c6329182a351d5c97c344ee3ecb2b255a4744e892c761b053ed7273064a1636a59533cce63cd4324a15aa14963b4b4d8475074b3cc3ce974311da58c1d2de6106ad1dab9a99be4e4f)
(k 6 8 0x659bc1b84f239052d4ee38465ae4df7315a4756a196b5196b982d8c648f316a2d6b763238385921a2f95a91c1d2b954847582f31835b5697cdf27)))))
(br 77
(br 123
(br 59
(k 7 11 0x476e2b30fb3185090d476e2b36fd8c8e8619cb4c275be12956beda62b1662628eace963ec4c8fa42c95a64f0dfa1939918850ed5c62224aad85c640e2b1598795cc76964316f988838c8b92ce0a12210d589955b637d81f55b250b1ac652fb1623d52556a65a673)
(k 6 11 0x7356c8c2355a8eb4c4194212320c86a1246a5b4e4a039ae6468d0a598c86a176860ac20e72348ce448d4fc7ab5f65717c0b194bece620a73798ad172929637d9ce466f))
(br 111
(br 144
(k 6 9 0x7aa3aad17250d5a850e6129a9e1c31d2d0a14b5308966aa4325557d9f2852a84a55af515b0d3cd443ed4a252fb3e55ac1)
(k 7 10 0x11d15b0d0fb079199f6ad1f6b33b8fb15764ab4b337d4c3b9f6205524752224a73129a992946522102c90cd409bd5255a89052548eab4a1a26295066d125a99cd82064d0e3a2db6392be57b10d94841a0b57928b3304c98ed4d3b390e647505252fb0fb98837d4e5279b18ed21a56bed8315))
(br 99
(k 6 9 0x1a50a508991a50648d1aad054e62fb76905325ca24af53eda71520a2b5f20ad7cc95ea15b29046bd55af97dc84809ea3d43b63ac123a474fb0111a4191dab8e591cc55afd)
(k 7 11 0xa72ab251f6496ae2a24f2a7574287dab491a645388356a745e966859c9250b15381decb5392c76964a453c741c30da7c8edefd0ad7d932163c3838a9eb29d9c8f53fc5564b114769654c844a64a2c442a4a835388e8fbb78fcbf15))))
(br 83
(br 105
(br 65
(k 7 10 0x2147703f442a943f1d0ee2c450c749f77a5850a4b1d1fb171174a6defbb192c8a91d45c9e2d64fc39174745523aa51518bbf515b7c4c318b59ea1636b798fc5de965e6a61ca86d647ca1a7db595c861e76f0e5b59f3590f91d2236b23af51533ebe45e6ee2e4f5b5bcc9f27)
(k 7 11 0x23a1421ea76723f50a4b23a234468f40f5fa919c889a44c26316a13d0a2542b4e527a64264548eb1c49d42b712a2051ab57a88a902a911a5b893b95327902355ab17ea2a1253ebd64e85708b52368a8b0bce4e791024a51d508f52843e015dd31d5092cf327a154a0bef523a475f20b17c8d43e63b5393b947c846ac50a11a819cbf5226b))
(br 99
(k 7 11 0x46e3a376fa342268d9c8f96fa7482846e728d56a44b1882ba446bb64e49c93d8de645c72dacaaa8a4323b1b899bc06e3b51d48d8e8614a2364293d8de6105a9c9c22e56b94877b23b1b899ac55c5aca213c545224e9bcfb2706f72866bb6462021be9f8f14f9c9de277b21872a4425d3c03bc1bccde23476c7470922e53060c623bbd449f27a5843246275fa4b07a9a4a11db2337c9ec683)
(k 7 9 0x21848d449d25acc46ee21587f8870d4e98c48c15deea2252fb142b3076c9ee211a5ac348723b189109159be4488b374c8e366b10a4e89d10a474a9d44f223aed4ec9e960a17096a9d264a883463ab94ea348683)))
(br 89
(br 59
(k 7 10 0x11711d8ba9452932b51424c8991c26686ea1a78495629d0915690aa50b1325c29939bdc7097216ae14c8fd0858e9d2b90a68b8b1b78839cb853a45c8c85bab432a668afd11b4cb9522d31210b58e9ef6325a26162a18c83ca8499236206729d091d44e613aa19c8a18da45c20e13e51d4ec142a6e191bedfadf)
(k 7 10 0x4293216ae14e9bc6893a0714e9f56a57052ad6962d4a1244862749139bdc264e62e473a8876c7470be53a44c14a4ec764f4b16a1e5423843e64ea14e90c13a6f918246c6e17d9ccaedf02169939dbc7e45c44d273ca849122e56845d62ada2a74aed3))
(k 6 8 0x1d23ec642d5232b8e91a2911fa943d5a22b56a9904cab45aa2e1fb78ad0b50fa84508ad5a95c0e699568991ea1f508fe4ed303963249da691568e11732113292848d3d2537c9d42c7)))))))
(br 111
(br 83
(br 115
(br 141
(k 5 8 0x2e42e51a1aa5f3146e9104c90c4898d5a48d1340d8a6b105628ad5ea2c4688ec158a4759293)
(br 168
(k 6 11 0x1210b986b44489230fd58ca55acd08ca5303868797e92948eaa236725044353329568fd41602c523290a4a3fdfac9)
(br 177
(k 7 11 0x94a846e0cd5ea14ae831da628b981946630b320d0a17b3951862ca54220c9c8aea3669dc09988a53034d91d1118691d1dc5ac46e2c5252215326490d265f20620c4dce61a1fa83918f98ea7448c31ca61a20c8e98d4b7e8b8aa7418a9e4136ad9484dc7440ca58a1467dab40ccae1fa0d7a8b)
(k 6 8 0x94ab420491a36e21a4819491d82b1418a8589829466574191340c7ea94eb56af44769657d2317b1d9c8929133ae530352c2f6468ed17329d))))
(br 175
(br 65
(br 177
(k 7 9 0x4c6461ef23a28a8a7b2393e143548ac645a8bd7d9a6525447cd14ac93d5457fc2c9e470d23222b1927329758a0c9c8a89b1eac734ca5f65145de4f652722a3274e6ca8d2ee11a853294563be647711ea4e49ca532786894b362a0dc3f09c8fd6a6776848dea92ce486a4b27165137259c9259389b3247087eb58a99c429019c88b8a842ad4c99392cd353)
(k 7 9 0x8d22b010b946b1c7691a31eaabd1279184dc94cdc9ea6247450bdd4eab27cca7428d73ad890dcc94dee265ed3953c90c4c518a3c1c9e4644c12eee89dec26ef73931a12d4727a9d44908a310e4e1295cd0d36f7))
(br 51
(k 7 11 0x8b2c6b324c62819b16022cc7ea2a1f26356d8df679080c846627305163a8a2250d1382dc63224df610c2f6c65156344d16330f9489134598e468d0cd1123ac4b40acc939cad48d84b21849ec72331926c9)
(br 59
(k 7 9 0x2a3271425060b1b1ee18c9346862a4d433924693886c9cf2464358c7234688d2529350d8c628486a68db160a24c66acd43011ee45863162a3b186306358a8cf24840868b7fc6444d161728b218c7234692324d6aad0864e5272467dd44f75187f9fa3b09398d46fb063938a370c8ec6c9)
(br 53
(k 7 11 0x126fb113bda4e8dc8c59863b8ce424df60968d0c54698e46ad04b91a26c919233636063b1b248d8a1b1a4c11ac5b18935691546d9399868eb46e4244c336471b2327f891598a14982358a9191d8ee2371920a14886d24593636a85aa0480a16422a365236b166c59a460ce8218c48993296a8ff22b2958d8ee23f)
(k 6 9 0xe2c50b9328e3390bd46ab41fe2f4589d2c68b568c5404a888aa2ec622d5afb3c81c45e8b4047f9f644e46ad46822b6398a6d9263)))))
(br 127
(k 7 10 0x52c4588b2520cee1a994ef7130be0a2b1192993b94b2828ea53631428b2ba8c2f44757b63868672035108b8eaf60a22c90b140fd3ca4d8a91508a318b511222554763648cc17a8b499430939de536351bec319362648619ae124c155024754a54592668fd6a29ad5045c551dbca9449ea6319c28d5c888a528cd8c49d0d4e8214aa572a667b1b348c83f1a34342a2d7a83)
(br 43
(br 94
(k 5 8 0x1fb1d23a44d1622d0323b4bb1a0c112b38e82c71d75b3506b532449c8258c70b2622fb)
(br 148
(k 6 10 0x11659172851922e43f5164eb15112c90a8108b0a9939d763b58c53ecb5326a6931d68889124ec60f5a9a4c64a46a228516b1)
(br 112
(k 7 10 0x20d0108d62c74c90fb888b53263a10643106850eeb19181bbf4aa883a9c54456a6888fd3b6f3273c88d20659a0416592831929333d8c7c890bee2218b0d1928191d444445ac74107772191d42c8d1a2229cc8c7cc75029d)
(k 7 11 0x3145cbb4c9222fb0c57d88e95acb04944d16c54699323081d3ca9c9e221d6b53263a47441d3c359072724ea591875dac1270db5891c6c86d46e32712621502a906b4091d49b1466a4e888a34663a53c546e32791a34a21728d32441891ae51a64c9cc74d))))
(br 187
(br 19
(br 145
(k 6 9 0x46c4cd8d22631433190c5e93aa32a28d8122e11bd8c7ac6cca031c6c9e4b11b868dd3a6b07aa448e9eaad46863a460a2e4fd0fb5cab57a8b)
(k 7 10 0xa29931d0775190a10b052ad443ad718e89131e0a50a2c40e962b45c856a2d8f511794111d7eb24a1b19e42f4a10c548c151611b4862659dcca6a230335846c6c818ad23a9da289d9c8b50a63ad67058de6c8888d2f63b633b87c31e422226b28c19642e124288cc592fb))
(k 7 11 0xf23246497b631b83357b6308d3e88e9d77348a04ce6b0bd2649e49c2148131ccebdb188108563a643348d63c16a2831133389186a93a7d8988c48c9e414cecb358829320da388712364e9d2788d064b02fb15ea49c64be4371925f4884951181bed36143a593cb199c23b71b1dcc7ca47034198c8e9033ef0a3e4a5beee23243c8cefb4c88ea957a93))
(k 7 9 0x4844cc45292968d9053de42d5081d8e52b11133585c6c74b41c744a6c640642243295894b16341acc90c4e3b6b05adc6c6485ab2314212c8ea0aeb2f6e112981a6cee2024c8fb5eb844c8999ca6d0753))))))
(br 99
(br 73
(k 6 10 0x26c6287ec4d96670127a9b154b052a624652a1af9dc13b4b09b818e932ec66754a0c2a60a628ed11354c159608d7a92213af561aa5426f)
(k 7 12 0x4684895b232f88d202234835697e2e4648c856b35fb63058bf55a7a9214657273232c33787d1165f232908ad485f20e9a8c9ea62b47c905a8ce4414f9abc9c5e9c2fd919bd46139b1a2c15b5117c9613874d44b18cd2e50656c8cdea321d6c11a95285622527311750c4d5a1d4326075f15f46ab5366b))
(br 59
(br 81
(br 123
(k 7 11 0x4350350c9483f4e156d94c564862a3ac323a5ec9d6b53070bd5422c47330ede4945998b1d2a6fd288fda1c8c2a329b1a0630c3eb1620f0f27a9862b84b90f52e6c65f10630739ad8f520d5bb1c9c488a6c3919bc2c83321a419f2509cc6e50cfb3186f186a10de24d4291172839c8431cc3e9262d6a63d563293e55a3146309393a949e8c534b848689ec150d62b0d935f)
(br 73
(k 7 10 0x50e96193271bea79b0b18e8330ad22144bd5686f15aa13ec5e28665c3a2c8194b869ce314eb15ba9c9cde9d16232cc518ac95a8f92a72956839e4a3164353bfd4430d160ef5e8f42957afd3c87faa67eb2c7a91775d6cde233393f5cf63)
(br 173
(k 7 9 0x2b417327bb9bc568ab9d4649a46f4ee6c2477745c6615a326863261a6916215b0d649d44e24ef90f5b8a4f8307d28b1732971a0ddcdf632a20912cd443cb9c660ba7349c39887771398c9fae7138c33ac93a74344b975977938cb202b961d44506ee1c26184328ce45e9872791d8cde2f)
(k 7 13 0x22f5148c7087fc6491b86a23848c94370d464221a3e51da5d645961a2763b4393a0c8c82d63a419ce46565f60b37c9251f30d7dd664f630cd888a543470bf646bf82350d06313171238694552e2efd1228688cd2c6f1ce6498d43b88955b486a978510d759fb458bce6c64348e91d3ae86436a32122e1c3231eb17a8bf4f2056c54591d11722efd9191748e06730e18bbad3b6f))))
(br 89
(br 73
(k 7 10 0x10120c56924145ce5095c809067923a419026718a568a11583718a7920d023dd1b0edb89f26718a1c4c573a362b32a44afa2e3842c9063718a433789120a244e24a536c1509277d81a265a5a273922eeb73a74619d60b2831be4e0ae3e53aad0fabd08350b0dc23accb629130a536b5)
(br 123
(k 7 9 0x30cac8e1406e25eea763039bed221f41f63ab54e92338441923295095c05c96334a11f888bec3c907053390d20c68be4a11b87eac486d4c3f6a658c8c6096af9568911865290229522a12a60965939886839c830e362831bb194341c14186cd82a86035f)
(k 7 10 0x26c2853670a7461a24910e14c937211423152204f237cc9c20d4230522314475f2e14e879232a19083853a1030d50be424a86d8c56fb9395c8d880a04de4c8e118a9926d6a44c619cc8ca86eb738eb0ac290d561c05422ae48c8c3c98c8e9423c84094ab52851214a7514a7c9e4a1488acaf6f)))
(k 7 12 0x16b5f81bdc3160a2a7057d8fb1fac95888ec343fd6386d14c51228309b4eb24fb5683e55aff0ef569f4b18c158c7658c569b3ec1b837a58242ff86e0c86835aa4c468e7242415ee8d5286b101908ff114c119a86d8e735b14a41602f7508c507ab2d1a324e762a9432596b1073468536028b629622044320d6aa149819d2619c43a9d8c8b4844a672466c6f703256b83358f54984a6c75f7bc0d36c3)))
(br 55
(br 81
(br 123
(k 6 8 0x12717194d8c4c6530320a17b2794832e0ac31424060af59085064eb518b058ed4c7a8bd145b990691b18c55bc5697a5124e6186517ab92faa672106b93163b23)
(br 73
(k 6 9 0x1bd6c569861cc248dc6495d8a56c875115a2b717629868b02bd445aa752a2a249ea6c35094c45890d4ca98bea22e29ec74618fd1bd4ec6cb)
(br 43
(k 7 10 0x22f4b0e140ee61ff17a5d444e5279191d45e9681a74938cb7e84e6e31d27317a58436a329073ca61b597dd8c253151458bbaec624317a5870917a2d8c2355b219188d17afb102458a2cb13a53158c54540f93f4e7239cb329d0eb18b038b9551fb3991d46f76f)
(k 7 11 0x204709868d0c36595a5c9d4234e640ac43ad06506ee2c4bd49c2f70a0ea8117a8328ce647631ea3f4f55896a5c8a0ddc93c8ec6790eb30eaa80861a044e652b9a8905232779fb23b1a2c7c953948f93f64a07ae146a28ce6469d15a80864c9c75ead3a48d4b17230723abc9ea245c8bbac49d5a27b719cc8ec643))))
(br 89
(br 73
(k 7 11 0x1551f31d26c89c6c46cc19c892a522bb063aeb09d1f2b53c9390c19ec144e89d3c9660213a8d8b516ae1b19f55a52c428a92b8c36ad8c3853975b0493a9624f0d75a7506371058e9862f444a3a82b0e362728ab9c5e98254d3b050e11b95329ad5d6672a68d8c546d2744dc22d4274ce1f4eac522e5ae3a46455e1a410b8c76aea08d6c620ac5a9b05d6162214e246d126709d93aa65a921739d58643)
(k 6 10 0x1011d71303f5c3231825ec5c58caa334c339a847e8eb1fae78ba74356a260870c8c39a27174a80fb0d93b044e62e954ee0cae27acb8dc2a45ea74c3b1c8c4ec4cd683))
(br 97
(k 7 12 0x2349d09cd35295ca8423b879089c8a119b2390a0c2c691139aede0be062ca4d723b1ce480c86b62533915362c75eea920616acb588ed2a70506b82883475057ab2c122a9ce5032a3219ea4ec55489396341ad48d84a6c7033591b2988d58cf72746e234533243293a752182fc1465a4516a950a4c4583d6538381876907290f55ac54338b57ac0d2623294d8dee9b)
(k 7 10 0x2636394c0c475ea9088b7e91d244c958839bd48e894be4739cbfc3d51dc39294c51d1eb15b18f91e4a993c8e8de969b5a83e636e111b3edea0c931c6dc27307b8cb838e81bd8c2d6c6671f2c1a9a6c7d94b60953b1bfc19516142ed8dc4d5a93))))
(br 89
(br 73
(k 6 10 0x4051708cb0cbbc9c7088682d4ec649c1ab5f546e24657f232618bd8dd6833ec30c09b3ac5663531198b91d1db179c8758abaec6e7)
(k 7 11 0x28751738e74c9acf70731f76329a398e1454928a57ed46c6591c24e90c294e618751070a964673115b8a2f632cdbcae274430470aee14a866a223f16a574ed84238e7198a8a147e99358a5141b1aa673067270e624aa52748ca16c6c30950b1c953a384634ad85022c6595295dee83))
(k 7 11 0xf70c5898a9828bbd4d136482b96b31419f693052ae42a4d6415eecb4683d646a9232b9418a90a906cb2830a5058ccb3d73aa4be2a4d6c5498549eb7b1ee8288edc6c74309119432c552753192294b973c0d36c3))))))
(br 119
(br 91
(k 7 11 0x2228b8f390d6c60c2c10a6f18a2d63a7342cb9a9e0474f0be77296738593c39dc638cbe50c3f51d39b8cef6f518398a787368c8c39b9c9f0b04f918960d76339dbd171b1450859dd476f1824f508731558595b0ee4e6a70b8ea8d6aeb)
(br 59
(br 81
(br 90
(k 7 11 0x9520c7b9d44285f1a466aaa7541ac43d63aa50e39ca64436b646e162048ba2c2048645875b3527aa9ce758e95a3ad066f059b79113464e4842f9d639dbc2987097a59238aaa83637f890b147917ad137c9e3a19c2a8a7bfc7a0b1d6144e622f1d5cb445cb9e7293)
(k 6 12 0x52b045699666ac4bd07349eb60554584356851419bc8d8cd623844a562cd5c8fd60a843d6be21858d0a137239cd7dee1d61543aa457a22cd15cce52749b4ca5a4238c22f1d5c9ce36e7))
(k 6 9 0x2b4344ceb50c956bdc46cce2d4e7270e3589728689338d6a103451724856a7302d5ef23a2dbc494ae7bd2c5c9415893226486af4939289323aeb5ace5a69b))
(k 4 7 0x216066b8ec6678d85ca4c8dc2eaea3)))
(br 127
(br 83
(br 117
(k 7 11 0x26c416a66b099b1a0c8b14b8e8a933642a32522d45490d8ca0c286c66b078dca28a1b36725054d3862a22a6ab0c5c59fa1b3506037b3480b0ef7211874511d45d7a4658739828cd0e58ece4c388ba0c62a4ec7155a99ca58ad47449c56a6242cd07e37a853a20dca56c506ef4321a72d4ea327)
(k 7 11 0x1fb1d0a9214de54d37210b8c66f23ef0e37093c1821d96a60a1a26ca57286632ca20ac3d96a66f4e905171a6d2c82a7353a88c52d47aa2a435150d652fb254a8a7a3f465a0c642f51a18c5e8ccee2f4a10fab54997c3d6a65049ea3379718f54541a447297d9bec727))
(k 5 7 0x115aba4ca58932530baba8c067b1ce52616b214e415a6bbda6da642c85bac34d0b8ed2d4677))
(br 55
(br 167
(br 99
(br 83
(br 80
(k 7 12 0x8eb84214be244868d28c474f240d229307d0aaf54184eb84419467d4085f1134890c8505542a0c8285f7a9faa34688d11b3de3a9149aa4192419f5ea2527ba0d9a0e52584f41a14234b23d4f7419caa370ac4798b19497b89841ac54611b89a34489e6c549ae4938e91d3191eaa9288f71eea32be1c75fbd853b5c6e0a40dc2c3)
(br 130
(k 6 9 0x484486aea8c9c359864e4396735327293c4c877b1e61e727918396ab39a9a8c7aa4e234394bf1d51862c84a88b972c5ee6475e74b19a49c89a4d72325015455231b5f0e3afdec29dad871b)
(k 7 10 0x5564e818fdb1a0c475d27ea8c7e8fd988fd868818729c48610d4647462bcd267919afd46c6472866c946ac74495c2fd808fd04ebe506cd5691b0933caaa7d2724a6a211d46a8dc25451b93cc458a6270c35eac9)))
(br 73
(k 7 11 0x31462a44f30a95ca0c629397083890c832428694e4e31462996c10299d64e52c29c9cf2b95187a88db84d6cb2e4c554c1482b248e905618cb0389f53a831eac95887311b3de3a910653a5eac35494d4347a84063686a548d82a3b4504f237139c830cea53548a33a4f393a7572a1)
(k 7 10 0x4c9053f4e5509cc44c48a867215b90aa539b195b0fd122e550b8e4e43123b1a961f2cd7e91b0b156bf48b8b1285fb39718f34e4588fb5688d1e71d4a542cd7b8bdc4c5686b5bc843cd21b5bdede8b1531c2415ea414a9bd6532124649ea6fd2c63a64e17ba9c9dfa43ad8fd0f5435f64e6a7297b890bec7e83a64f5328a62d6c49ef71b8ea84669391fae15b9295cc15c6a3)))
(br 83
(br 81
(br 147
(k 7 12 0x33432523b18c94eb844148db0e3a18a61c1522e924610d314ee550ee79499054a4fa129b1d6cbe19aa9106a10935c98b0521bd44e6a629b533f63a0911461a4e63aa194bdc52d638e91d58d23b8a06f3)
(br 123
(k 5 6 0x3468319242a99514e637050f34291b7ec744e6a729)
(k 7 12 0x1534a4396971d0e58ea069b07aae3218b9893f4126429ca747e8fd428859cb963a0e33c97e064745c897172f6b78d88d243171fa728f52b2a4bf712274beb96731d07197e2e91c0c8e8b98bc6c3f6f242384e51fa7392e2e243450bece5657eb963a3cc39dcb172469b818f51eb1716f7e96f1d1ea3d5a245cf57e92e364f23a1cb059094181872a371d4a6f640c819f4739453757)))
(k 7 12 0x11ac544c2f6824f5198b8f92d64e130993c8e54286918a649f53a0c93c9c2c54888c89a4c2d4bd7283ead4bd4ea0c495215aa3220e469b041c9ea603c9fb834992579c769638e3620c54df2465e6798191d18af3252345728309386890d4c406d71b618c362c14418f3628835c828b058e8cd3c9a210a435ab634e6529161a84234d63450649ad486f7))
(k 7 13 0x45dbc8b854c848bbf63a242b92788bdbe06474436472124703aba8c8e8a4a2f1d7ea421665723a7ec2c9e0e661a2c1a2233b83359a8c45821566fd5193e360eda08f5244875130c2e461d0410cda9150b04245c603ac750550a45d20868331468a85ea38de62a6e308d17182a4494a0b1d749eb0bc788e85348ba4346462451bb888ec2cfaf5232f33ba8e4eb7)))
(br 83
(br 81
(br 141
(k 5 7 0x61c9461d047ea4b23192234c9396f25c4911d6e5a0c14718f51737aa34962a2f5b1825dcdd717)
(br 177
(k 7 10 0x192486e25106193d93bee422e3191f23ad39729eb2179d042d5f2505257a886ce47aa2b4175991254067c8ce466697dca4486820857288df64e47aa2a6775c5cab8e17e8fd1867ebed257b87ea0c2453919bee4f23)
(k 7 10 0x18721b79217596153494d564e3856f2723cc8cce6deeb07dc365230e0b27a8862d04f924230e4e242eb7992124e633f673057bd6c14642144649e64e27239642eb1397b9254e6a3278282838b93d4449e82f794d4c61905ab8e905efb1f2f393812c7d8ccbe61dbd571553e61a3860a06c2f139c58cdf727a88f524e415257cbcc4147ecc6f22c4c37dce5ef23)))
(br 99
(br 177
(k 7 11 0x235225498c3d470a7491a5218e369108d7a90d48986723d4834284949921a0d9a4b1223ecd60aa3341955494258911da0c3e24c235e66b25291a0c87270edaa9297a923928768fb86a442f46619c768342846d92f507e93bedaac3)
(k 6 8 0x54d26302a2a7492aab5141c9c12725d4d8611561848b964f532b649cc61db2741c8c877b08d7187a98cbe32476c8c3e4c6e393864a0a632460c73982a342d74582b8d871b))
(br 117
(k 7 11 0x91619ac831e6418506d6f3062a4c3b6b6c348ca5422cc6295b618c39ca44e52d6f382c9c252a9a88c322661d460a4a420ac593c4c82c6d435727244d527b82e5429344d2222e8305bd0ad582acdca35446adcc5921add45e64f1263349141846e7315252204d19cd4441b356a07159b942a6b313ac393d446187d4189d59b360a67)
(k 7 12 0x49cfb052343e522938f9416261aa4687d4e923056198c45dda18689d45d2930f91cb0589893a250132586b314d495456189198c488fa40a0e4e0c965b0e364f5253b4a0c647c9e63d6a619a9b1daa2a4a8391cc4c50c3496522f424506c391beec619248ce38dc9c9e24664b0c414eda9a472724648ce3938e3192cb61c6c4364e4f4465db1b1c25cbce8224f0d949012b430ef39717b4959a8391d8c86f7))))
(br 91
(k 7 9 0x459c71b227030b1a0cd628482ae481ac68371b1c0d1489dc1cca360a0eb6132508912183ea64505faa139a0c54e827c92579a8dc7271d631c1e6c575a2cd624e73142264a119876c70b968879c6448c6e828ba8dc76f)
(br 73
(k 6 9 0xbd2c4c51e62730571906b916258d721eb53152f3659cc7986ac164a20ab9768c52e420d7325192e31d21eb5346e9a20dfaa1a0c9c3247aa86520ee41ae4a98e38da860ac3)
(k 7 10 0x9ca2ae3162f70bd2c6321c71746d145095a79817e468cbdce61ac2b5fae3bb86b1fae3b1b344693a23542c32ee61925938f9246fb2328d8f5106e19290d41494bd5f76320a21ac97a8869f61de0b395cb0dee11546d73050e181c5c8289cc6dc23f59b6328292c9dc6a3)))))
(br 83
(br 69
(br 105
(k 6 11 0x8152c76f71789ce414b1d8bd2c3cc913495f18e5cc5d1a4a42e5ca2e5d317206f35289c5c81b9eeb9528790d5288853cae4394f32aad5023f14a13dea1e6f55a8f356d7293)
(k 7 12 0x2446297ae53cc214729754a204799a47e071c6d220c24513c63a8c5e2746c144660620b1b297030ba27c5c8b8fc5772ad450871c6c9cb1d1a46ebe3cc50ac44d9c6a501e62ef5519c68d13881bcc44d8aa122e81ad4ae1f20619b1bafc8ce7))
(br 73
(k 5 7 0x52c8546cf7093d8d1bafa8c7c827e2e2e0e927c5e9608527c5e0640cafc9de6d3)
(br 77
(k 6 9 0x3bb943babe44f1ec71c2798f99092918ee17eb4cb78629a602ac963a0a9a03fa2b4d5118f6391c0cf7)
(br 53
(k 7 10 0x1e6f70792459205542a9411b16a1496214668150824ef3af92c819036189c45ef6818cd1ac708bc749e30cc72c4b72e84f1ca28a2d25dcc43607594083c9a43ca940c37aa850a3ca052a10a2eb1c2b50aa518e2158a814882b64f2316263d3448ebee108da06e50f83f50a4b278a8ba58f1724e45d2325bcd1ad3)
(k 6 9 0x34c214961e602430855b8c3284c94c8f715f45da7633494b296532967b8c9298b1266364910a34ae44e2c491c9caea3)))))
(br 91
(k 7 13 0x2b4345eaa910d32a8248876d049115243a88913c8f302bbcd42b938d820a521a288faa103fa6a52a985bd41aed6f3699cc20ae339849d435b38c86c7113c7a6c1a677a58859de361fa1e5728310c5c93641b8d8e0d37a8699e6d111a0c34dea2183ebd6162d4799ea832b9de4ea3)
(k 7 11 0x12627b4c7d88194441aa5ee106e38b8992067d0e171c5c961f63ed1a2b592e31621427d3f48da0bdc252f52e5ee55505172fb71a0c4e1c6a51d2a11075f14bad89cb15c638c8dbdebe4b2b65bdc658c2b521b79ac19a7919a8d62b8e2e38c7bae438c46cdaf89d1604b7185edc70313ddc90890bedee24b110b988d8d2381d7d36c7))))))))))
(br 161
(br 147
(br 125
(br 81
(k 7 10 0x835c95d8f4f0a7bb8c1c34106c62e7072903854e77bbc8caedf109539ea8a8c5828b8b243354eb7d544358e10d3b89564b0d4f63a69151070d2aa436a2a710d4e4455078363d9c4358e4542ab8f3b9870d53d8e52ff21a82a4618e079b8c157383a790d1393ac8c4157217341b38b91f34d2ba4f1e2ce932e23f95549d35fe9f)
(k 7 12 0x40d7e930c75f8b8a448314b418b198d8f7707ca0ec6576f81262d50941dc48a94d21a77318868dca695c869dd06c7bbd2c4267a8a8c3454c79870d9487f21ac3a6d8dfea718f298c719d861fcf30c12e5be2e43fd4a773f8a6bfd8e830836f82e6834f3fcfe93a58ed1fc31ea7639ac63b0ca0875a68ff3fa0ec618f8f18e76d06069f))
(br 145
(br 81
(br 59
(k 7 11 0x5b9daa716e1e4769227095d4e1727aadcff4f0c90bb4094a831ea3b54d7b840c34f517761ee2ed5dae40c69138502a72bb7c314c12d6eeef1923bce95a83d85cbb5d2b53a8c33253220ca7ae448d6e0a9f)
(br 199
(k 7 11 0x4f53b7c3854e384b916a46a9dbe5703a4964f539512f848c74275be53bf4123512d50a63bb41d53af52b8b53447a9513b6ca430b5b38e913afd13af5bcac43d56a3f44ebd5a36133b3c20cea2ce6718a2d5725f5d877ad40769db3e1c306c23a6a61dafd3d4ae63a0d9e9f)
(k 6 8 0x5ebb43e54e3f8c1c3486a9c1dabb5c9fcaedf0f53b706172572ccc18c7ada0dbe9f1058e8b8c154a1a2832cdea2d4c129ddacf)))
(br 93
(br 79
(br 33
(k 7 10 0x18f2b631d2a224e55cafc0ed7255e36670916a8551aa2461a8d1d98f2446fa9d498d9ac14262a44f54a8a118379a357208d79d5d4e2e43b69b1b06abcd4e1e6c15ca369e1d27508d2852af50ed46ae5be77)
(k 7 10 0xc730ebb8b553daa6b15b21a8dc14ee0ec5907974b54768a16088d1da50a46130d35b0c21b83b8ace2444cbe40b98e8ed6af3a884c91c122244aa575084a95d6a6b08ed5e360811dad57267c784714e6b12ceeb3))
(br 63
(k 7 11 0xb70832b83f5f2635383188374a9d6f6f14f21a0368318ee38721a12a63b8ddcaedf171684bce651b5397e6f8ed53c8690dc18ed60b7cae17e6f98c2b87aae476830ae15d6a6facd9f570835b8a70e953adede0b952a0dbe1721daa18ea0d9e3f)
(k 7 12 0x5ba84bf08d2b83f11a5748b7c2e4860a6a3486570aeb36f9dc254ae142235b9775f9ec48972264f55b91d02f89c47775f853b1c0b9b8bb6a23f23a5461a2d2c1c369a2d2c1aaea19495118e5490d3d484b1ceb831f27a8ad2a2c73addcc79eb87b895dbe2df1d047529b395d2274d4419c5095ddac118e53dea52b959e83)))
(br 141
(k 7 11 0xbf0635c9fc5f8cf3f8df3bacc15c3f61c48dddbe1de5707e3b6aecf338bf0ceef3d9790fcfe1f2632dd4f3bc294912bb7ceea71ee2caabb3c7f0f70b5abb3cce14ab555cfe535983f8c39fe9ea73dcf6334c383316a3f3f8a12fc86ef30e3e6af4903e60eae1427f1f98720b77598a78bf4ea44cd21a9cd69f)
(br 165
(k 7 11 0x2e6e29f09f13e4f41b3c10c7b94eb33b82754a2e4869f19e506ae13f61c38a73064ca0a9fbb87c678a523ab94f9713254e5741b7c29ea73d8df56c2e53ecf0f321aeda8a9d06c716e2dc5ca7d0620ca70832bb7d66594678b94f8b959b045deaa506cb09ab8831de16f0d1d21da749e6e2b941a7c2e4ef19a4e972834fa9c7e7f)
(k 7 11 0x50852b3e925330c1dc3fd5d4e040b3c3ba48f733dde9f1be13edfa788d1d8ef13a913dea6a7358608cf5ca7c5455a648769fae12a6cdaaa9c2e53e2e54e29cb71f86fae4bf29eae7f13e13f65a9bdc6f85f8ed86b941fa754f97f65c189f678ed2a34553b1d0643)))))
(br 95
(br 127
(k 7 12 0xa76f11faba7c09f70a0c395729310699a08a6a82e520c0e2e13589958d069f8494b29a64eab0911ba98e12e217d3ee9aaa97792e274872a34fd7082f9ec32f631b8f693038476e2e522a7eb84aa0d5b898d134153b1c618673d93e4745c60a47e1b512aa5bc7e33e3fb581fc44a70b8c46ab1f5a869a0b9506eb)
(br 187
(br 130
(k 6 9 0x489ab51538a929d06bb058cfe9d4191d17620dd6e50bb4889d75d454e11d3faed9e4fd5c155b0d4cfe5446abe4b8ae46abd5771f)
(br 160
(k 7 12 0xff3d1131d0b94f8c72e44707f4e926b523281a7caa354c730c911dab9448729f22e47a972c72e9544e9865ca24c74d0918489e986d5b8a22991d609950a4c242c109f4b49a7d8ee1126c996a126e518e2e6a683769534243f9d6b5888b79c31d138eb083819fd6ebd)
(br 142
(k 7 11 0x29c93292544a158d26c70b8d461aeb1518494e10653a05d70309f5d85f498bb778bd3854e2f4e118f791d686b447a99e70bb4a69c30921817c2749bbc75a9dbe384679c37909f40827ce2754eb44a8b7c70c2523551da17a7f8480c6a75d9ec5d98e8311890912b90f53b5727f37c29dbe76b1d274b)
(k 7 10 0x18e832b621a8363a4c122e5818e5151a6c35d62e2bcd647682e54e7b0912fa0d7623076ae5761caa73b58e93a5840bbc77a4453bac31e9b031daa2872c369b710bb77829e3f0d75c842460675d4eab11))))
(br 169
(k 6 9 0xa0a0cdf05c9db05679fc28a126f5b4ca70e0a6a716e7fb7c6c5084fa44232cf72a9cd623ae51ea48d5455d3f4141c0c5b93eeb)
(br 181
(k 7 10 0x58aec5d84cc7c58c0c9e8315549955072c46de674185cc154b25248c0cfe06732ca49123231aed82ae576cf1d61ca5beaa1734141c0cfeb70ce0d64f0f62faec4e8a0aed7267c38274868305c99c3d8fca6bb05ca9d0635c0c3e17241d0441d2c5464240e8239420c9e93a5e7d8e9f)
(k 7 10 0xf61eee20f74d20af53b4bebb04fb787abb5768311d46c0ed5cdc63b4b3f848c6c475ea6894d31b6507adc6971d76ae576cf07f72adc1773d1d61eb515dd360a52459692b3b9455e3f71a09590855dd44a4971a8acf192cf41159c28708eb9fa487116757b8d2e3a9f)))))
(br 165
(br 130
(k 7 10 0x5dba4becf2e2505fe9f2426a97137e1a3b441b7eee23a7f1a220dbe9f7fd6c47d6e5e476907710c1b88e93fd3c4469a6895759e82ff4f89313e68a0c3cc2367bb8bb4bebb22213ea2c46e2909fd9eb90765ac628c5206e272dddfe11186e0c67daca29512a371bbbfd065dcf7176b59061d6ffccc45211be16e37c2890d3e775983fbfcb90bb5cbccb33d82e69f8305cbfcf37741dc43ea7)
(br 100
(k 7 10 0x1de7f598df5395c8f92621a7f59a7c444fe6f89f0efa6dc63663ddc18d4e314b8a9d46ff1424c886aec1dd76c54f8ef1def30e1628a53fde67b5384f9dc8f9de27d4e7f5987c5387c9eaad638b33d46fa44b5a9e77c451d86821ac6ad067b7d5aa3292088c35de77bba9dfe83)
(br 90
(br 65
(k 7 9 0x4753e6789db084fc761b8313e13e4f6f8b71dd7623aa523b0d09f33ddab93fdac3ce8245622524f58e8f528288ae6c207f67bcc519d63b573111825255a3cd731da28bd17b1d2126f8eb5ed361a570215a2473f85c88e9d5a27f4f8df11d86aee7f539512ab0905753af4b1b3d46ff)
(br 25
(k 6 11 0x28b71024cfb713fdac484a35c5722e61a7c84354e3fa4c62a8dff4d049d34fe1c293518ff4f4edb8d04599262cdd6e509f3f875a7c67ddd661729f1fedf498cf3fd471d)
(k 7 11 0xb315a2ed72930ef519dc33d46172f53cd6647414caeef0ed4987cc7636cf5d9fc3968a3b545b8867a8c67d242ecdfb8aee7f9e6b98e8e101e47ba7ae5763fcfef3a084f0b9498b9599fc7c88d94dde3e51dc183d9deb979aec779711f31dc1a8e9a9f)))
(br 65
(k 6 9 0x31cb0d04a28e567876b1ee247e1b110a79bf67a29710ebb5c7c14e9f569d22e5dadf86c742f2a76391d29b0d59dbe436a217aa728e12ff)
(k 7 10 0x18e51863a4d3e2f37153bfc37dda11b3fee2a70ff798d5b8ae67a1aa37c9f76ae4354c3de6e2a7a6d04435da27cc71daa35c971538ffa4c742e229ed71f3d817a28b7caea7053bfd4629d1d6f97c3ccff4f99e474981e6ff42a9c3b53e5045cdc5e6bb1ca1c5226313e14edf1fec719a4cee8d)))))
(br 130
(br 205
(k 7 11 0x4f94eff09d5c8b94f8b953d4cbb83f99ec13dcb23dd0aa328a5c9ca33ce51daec9490d6889f5c89f1d8b97f84fc34ffbb90d09f86b44a78bb252d13dc9ca52ed67ae44f8ec6787f4f8cf51bfcb243427e1ad119eb91be3b2ce37d67be81fd47291bf5bb8bfd0b63)
(k 6 9 0x58c675d86728dfedf23a0f5a9a8eae1dab9172bb58d26306a9accc8b445d929689532ed72ed33b3c6790d11fbbae4feb71773f8eb1728faedca7b867e0cb2e3cb7bfc8690d3496568a043fa76a2a7))
(br 140
(br 195
(k 7 11 0x444346cf1d19f5313e0b3b0c7f222a2b58fc3350a27a7c51b3d4e2aaed145a894556e4472a9aa8aaa2ed865356ba2a9e3b0d11513e455beeda08a8ad4c2c3486d162229ea727c544e2f3086dc56a72bb63ab90a31921d2bb508fe3e173671231d07ea3aa9b8a9c5194e4f51d2a355b895dbe3cc16576ed3dc3cede3cecf1d17651853c0cbb28caeb10f7818b51ef0351d4d9f29)
(k 7 9 0x5cb1dca54def931d27991d729677bd14b2aa628eb62cb775ac4a6d63ff2ebbd6ccb810aabfe120f3bbd352954def690c73dc9fa78e122ab92cb1d29e172bb2e2a7c7ca5be3844a6aa70b1caab7dff63))
(br 160
(br 90
(k 7 12 0x4a44a6c6675db7cb0971a88dfb1a9c5ca3e77ddc3bcfe186e1585530c3599835d89d2ed73296f8ef2c6df5395c0ae7f94adc28cd153bfc146df27dc2798b5c7c8a9eea3a9858dbe57948a71fca37fe6c2f546192a737c28ea69f4e8eb1bebb23ae13cd7229c5396b10258d7152ae4a76f95c3fade5387)
(k 6 9 0x1dc3be52a71de4e98f7707eaccfe31dbe084e0d77297795c53bfc5d8bb778454f9b1a9d5b9b13a37c77a9c7a94e6f95e5387))
(k 7 10 0x23aa99fedf0a9e36de176efbbc24a980aecfabd9467d8c94dc71f4f1328485ae52bb779033345196b81b846fb04588f563a2294894b7d497fd8d5b9b10d8885bd5a9d0bbb79eb0d8e8f3226f51d65dbbe5387))))))))
(br 148
(br 95
(br 93
(br 117
(k 6 7 0x5310d62a6425486a64a67b09539ede1321da5d4a98ebe7f0f53b41f9cf0d16a1f4c82fdbc3a95d2a83)
(k 7 11 0x11b126b11418d890d147490b1db7ae4285ce435da5667a33c1fdce7cc252210986a0c86a0a93106505160feb549ba420c2e85db998d024248b1fd26ed5c83f87d0edb7ae5166312ab3258df05d7edbc82905505d243454abf1576ae40a9419278f42ede4851bafbd4bf631411762a4245d6290b7c92316fc6915389beb97681fe068dd7c22e571232b9fc8b5885ac6cf6acd5c254994192685dbdeb13))
(br 129
(br 77
(k 6 10 0x1190fb1d71e1febf0d14e3d50986849ad45aa54c7abe30541424bdb7d9507550f5274fd1faa7b28fb3d450c261ac9036df6ae1554668b3d1ceb9c7955506a71d)
(br 117
(k 6 9 0x2a6850a8a058a911fc4e95386ac61ad55198538c76f8ea2c03aac71a1fd7b6f2b8aa952a747c2aab5389536fc784f152589febe83)
(k 7 10 0x16f23ab9093b698f538d50e73fc351d48848a0c475da8b1ce935c82648b875afa74fe83084d7cfe5559e8b258f939c8aa1a39c73d155a39e3ab9095067b7a6506117a4a651645c8d90caca2d26f52fd8c5bd3a2aa7f1daa74584c9554ebd42ab6f7a86c3d5921db8d8e9748c87a9f6aab5418d5474f90e2ed0b5b787fafbd52713)))
(br 141
(k 7 12 0x15305ee2ededf187231fa5c5be0fd539727f8a09fcdf2fa4cba22c9370d8c2265998f413d9130f9b797d260f953c4c238a0bfc9e5bc779155cd7cbe9345ab47a986212eb3f8ff1ecc35387f1dedf49b243f824d7363a0822d2252461d4d271508b5aaa6ae24419d227b0a654d667f0a9e1f461747aad50a37d09061a275354ad6aaa0a2c6095515b41428fe0bf3d6fa4edf1d)
(br 117
(k 7 9 0x1fc86c5414edf868bd17ae12ca2b387a9c362a2130d2cadf11670a42a912188c5507550f5848c5166bd8ab2485a2a10daac84b8853a2c83b5d167a18ae109b22e32386ab451362828145c54a0d5ea71d)
(k 7 11 0x111aac5447513186421138c91328d562b6f2421eac9848436d3575bc7a9f63ece1b7c850a09570bf553632264f41eb218989097dc2426cb6f16fa991330e425bcfb84d7eaa1553b54e1c2a74dd5ca0a3255509b2dbc55e83178e8274b3171ea42ecf6914efb11db88f52e9c345053d04af570499d71eaf85fb3a2f150998687ac353a1daa7116830389d56ca7ac87e9f68b5ec26c6df)))))
(br 115
(br 63
(br 93
(k 6 8 0x8dd7c8488328d7212641ae6de4153d126ed1da28c8bb8c96cd03abb5723b47eb8c9709afd8c1213190685ae6de1da5190941ae6beeb)
(k 7 11 0xb198d235f5bc0be9118c83afc0c0a6915c848ae6beeb192084a46bf0d20ec65bc5be729109d5e8b15ca0dd626d5313641dbe06027502c54890c102c54894c4e9927b0b99c90964837daab923a7eb147eb2522638da9c849367f886dbdd612c20dbecd0b966a6c0b95ec35beff1da68876906b9b7bae720b96fd9c5c936778a123684ae5ff571067593626f0637dff6f8e85ac348690366b8d92a3))
(br 83
(br 111
(br 73
(k 5 7 0x911522a4855687910d428374d95522c51220fd2ab14a92d536c9)
(k 7 11 0x10d3e88eb15023729e5f20a7d8648cd48ac48d976993e848ac43ad76994289d0bb8298b5910dc28435d6bb246e3693ed026b08519a325fa9158881886c9192356b20ca6351a453224284c34fd0b6e1d63a79393b4fd2a31db79044d93a315222e462a4577451093f592425775f409dc4e89d2f5023f4b319abd0e22cc433b889d4c9e3f06e5d98d3283))
(k 6 9 0x1097789cdc464d05fea3035a04868a966a0c6e23739155546df1d8fbac3d82beb5a2e1c30ebf1b084baebe102911069927dbe3e425debb))
(br 91
(k 3 4 0x3f5dc7c84a36ef)
(br 59
(k 7 11 0x5adbc315268db7ceb02f1324fb795308311d408aedeeb01546e122b92be3edf636faccb78715bc2ded1c78bdd65bc3f509af8b91fa619055cd06df1b7f9de2b45995a3ada2426b6711095e8154eabd2ba0c61e16334bd0755e95d0621a5742ec6b96fa8c146c346cc384261aa1172a3b7bae3e2134f7787688115d06a105695d2241840c3442502ed5ca8c848c561a4dbebb)
(k 5 7 0x2053a1d34522661cf532b308344d6613941d8c9eb1586931869b)))))
(br 125
(br 111
(k 7 11 0x9cbfc15ac10a6b1b69154e4ad5ca6c20ec61fe06242ad2844e57256a0d16c72628488aa2d9e22a436728b7f91506320e8a5721a2130d41bfc122570ccd6454a93191506f0d41e3ec604554ab9419154e5fe8b0d5869f21f26ac350763afa9c2e43d4bf8f031d5a831ea5fb69734f2b8869dc3f8499091bdb4ef4f09898e6353a6ebe0f953d8c15ac986ce417253b787fb3c55fea3)
(k 7 11 0x26c0b970dbccecf03b50d5cce4648a0ae452b25475f3f845ac69b67bdc17321b7864a1412aa386ce45485cbd6735f7b8244c75f2de10d50ce69e8b16317257b78e320c4197303afa6cfe106b90f3428a19c84197c85b1a2c272834596901ed72f59c90a83b1a6d9e14622d071558dfec7))
(br 145
(br 141
(k 6 9 0x1fcafa8c2ab5fa28c998a9c1dd16c319a1bea707b66bbd4233cdf14645a855a2e47c89576a9c7e99e3d4ed5c8b8bf41c4dfb8bb54ea15d8df14e7b2127a9fd934f)
(br 123
(k 5 6 0x22c5ca8c5187adc45cb7e72c3139272a38f99e9b)
(k 7 12 0x1d2192cf7ea8c3e46aba50950a2c0c353d469e3e43f6caaaa8a0fe267f8487a99f1327a14e8b285d27ad3e42bb09b3f94f47d761eb713f49b6790d3f47eb258f570a2a2d51a78c32a222d86835d951648b79137a9f355326122fabad7c51d5c45dbc18e8b28eae47045c4eea1163d546a1b8ab4435d22856f42420c8b61dd5eabb326420a345dbc3f5425183f4eea145b0c2f5d21768b7ac4e72df)))
(br 65
(br 130
(br 111
(k 7 10 0x58c1a6c6772aea72de61bfc7f874a429ce24a8859b7915b1e14827bb3c3f6c614f93a996755c4db263b54d9e34474d9c3bd5dff9b1ea304f54d8bb688a522693598f5176d128a5c6c6486da2ab1589accce514c8ce42edeb213b85da2c7fa2609b40d95d7753dd4f5f)
(k 6 8 0xcf08533ec630cfdb7aec22b65af9391395cdbdfeeb0a38f94f16e648ed50672a9d7cfe2a6ed16e42a7221442d23395c84d90c8b66d3d9ef7))
(br 140
(k 6 9 0x58ca7bdd0323a1beeb868b1c35ee4754f7ee1c47cdf759ee2a2df1fe1ab9145d036fd8dfb452be6399e0ad33d7c3554e0d5afa9edf0d0ffb1d9dbf15)
(br 100
(k 7 9 0x1d67f0fd5dbbc1c3497eab42ecf73f858a84ad63bd43cd5a3ac4261abb77884aec81b3c84b1deb550fd19b0d7b8435befd1be4e69ef7568eb1fabb77829e7b4c9035ab3cb199e454bec71363f68231daa31c4dd5d15589fdeb5f)
(k 7 10 0x5d9ee1daa9758bd4d9fe0d134ac47ba94fea71033de3e0aea1115348f553caed13fadc5d89cbb5527b8176b9b799d862428a9fc23b39b1aa426d15b1b0cf7cd876aa4538933090b1fc8e570a530deb17c387ac84b3c56bedf))))
(br 175
(k 7 12 0xa7c6d1509bb8a2a6fd8ca28c346ec62271b568df067b3636172173711fb4942c6ec60936fc36729182a843b4539bf053386fc546788b5bc6c4986fa4d4e5bd055ab52ca19b451be868cf5dc154243426dbe6708d9ee936796e2de82ad0ee3f8f96785f0bea32648b5baed6a1474f136c70a3569663d4df4d99c26c6fd8e12909050f761c3430e1af59c9dc505094d87ba85c619af7599fd9247)
(k 6 8 0x79a3ab90a324d9e23eb7a0ad428c7bc7d6e3dc1fe9f1b67c1477815ca6ef4a83dd5acf176ef4987f0f563c7c7ab3d463bc28d1ba7b3d66c9)))))))
(br 152
(br 115
(br 141
(br 175
(k 5 8 0x5f41b6de444a1b6f14e619fe61407fb1aec4994edf31dc68365)
(br 183
(k 6 9 0x16576a2446c8c0a7aba25ab1d2465963a0c391c3491d94be949a5c76e2751237c9637e87ec8c7ed067a1875348e1a990a52dcfe1413fb8ccd538a719cff1fd46bd)
(k 7 13 0x1bf6328c1da4c99cbe0bebb17247626123392591d5193e3f517049bb541b897c3a97a1da86d843b54671d8e2e4b5d9fdde1267713e6711d4988e94d46324a8c7553539fdfe3140632fab5173b8c504b29ae4febb27c3546a9fcd6498d5594c65ea9dbf7705d9fc27abba0d8d137791d27dfe45c5dd9448d328bd457f57)))
(br 129
(k 6 10 0x16f1d72afcdf28a5f56f8e9d414ee58eaf42ae516c683316935fc5c8e93e27e9ee30e51d426ca7b1af63b0d)
(br 117
(k 6 10 0x23adf0e55f8ff8ed5c8e886a8d41474ee39490a228ec357e21b212966ac74fe5c51d7fdbc466823954544e235f)
(br 111
(k 6 9 0xb1adf1d0c1b8bfc8b8758eaa30d08ba94e98e91d6a8c986c8413f71546462f4c52e2d58ebf41656ac6682594c9066d95da2af6586dc64605c5736376d14b1c362f09)
(k 7 10 0x3fae4ff42453d3e2476f57cff2111d9096f57c91abe9b07777d3e1a3f5ff4b1212be1fbb848c34474eab9a788bc8457cfe4fb8c1e448ea27b4fd3cc3ab92328229e126357c282e33faf54f30ede22eb90bd09fb8b563afd165b88436eeaf9fe2f0922e5f54b8ec86c6bb)))))
(br 125
(br 129
(k 5 6 0x15a7abe4a294f5be1a58c33ec7778ac446389317263b3eee31e9f17)
(k 7 13 0x8abfc5c9a23fa7c14c5299d3609b918a6be6428ab94455fe48d2152ce5160e58abfd46042eb3772835fa4c54395f285c86962137145c7ca2e4361721b1b1c42e1a58ca9dbca9bfe2a3d4459598a864ddd4f86c2e4253d390bea3012d1721b8a9f9391b7c13eed2ca58e9b0d8589cbb46689fa59459cc3622163a6ad64227218e61ce7275f5be46f7))
(br 145
(br 141
(br 97
(k 6 8 0x7b5da9c5dd76c70172a53baed16df116bf3163f41dee2bbab850be47bbb47e8fd29e5f1698e99bb94d0ea334f25c41de4cab9d38f5dd96be9f)
(br 167
(br 100
(k 5 6 0x474cd37c31cf64f4a937cfea51ea23a6ab8e02bb)
(k 7 11 0xd12ae6f8be9f172e51536f8529fc3a99ea3448ef1a2a945c743d4ee598ed5c93d3b4f953aec22c45b7c5f4f8a70679fedeef8e8b97283ac754b3342dd4b3f89ed2ccd45a9463aa6fd808f93445c5da7ca9cb91ea5291d7cc0576a10a914e7b3f871a9c4f877a9c4617aa727d2c29817a9e0213d3ecd027a9c46a945877b347b1fc29e964b0b1b7854b3f1e5f5189f28c264a73fb8d768d))
(k 7 10 0x77a8c5e51a50aae11afd176edaf8458ee457788b142776fa9c12a793d43588d539decd4ca7c0ed67a8c6f8e93b59ea72e21fe82b7b794d45c388b972a72edaf84ca9c76945b9d7c5c9715e6be9f0ee4f96eef17653b7eee5f)))
(br 165
(br 77
(k 6 8 0xedaf9fc8eb3c57d4e678c92fca629f21171b7941b3971abbf506c710103e6a98e9faf85cd9d9ef7)
(k 7 10 0x9c9e8b1de14a4f2be5ea2dbea713d459454ca7c15c5d9512e35f53dbdbe7710d5beea2e379a2d5c11d86d469a515411ef61b88639eeedaf8df1ee6fae45f88b6fb1c6f86fa958e2f3215c9deee5f30a5be8a2a23d4c697b1dacddc9e91d63a1b7190863dc418ee157f0a31ece202c7b8a844357663a35fb4f))
(br 171
(k 7 12 0x1410e5638c716f63c4c2728b28ede9ba9de4396f23943958f39b7dc4a98df11363d4dfb8d05c5f30986838b1cdf0a098653dbd1a5c6d2bb7edd416b1d3d476bdc2e48d76b96720769c58e8b18e51863a2ca34fb3464b7e13650e31fd360ed9ca6c8644dbe2f25c54f90b94136e546ce490b3467bdc27d3950b7d163d4f729e61a7ce514a5c98657ccf4dce546226e51130f546dbee2fd16fb8c857745)
(br 183
(k 7 11 0x5fb1c44cfe474e940642668ed1dacf9c8a8c743e4f550ce5be186df136cf7ba2ca88e99087ea9d9e544649518ec8430ebe54ea3396f92130c6f9ddeea31823b5ca40444ddae5a8965534226bf729770fcdf226bfb8d16123b472b3c306e2df9c84f5f27adc47c94d80d443d4c1bea7aa6d7e42bb)
(k 6 8 0xa157d510b2b1d76596a30915357ee257eeaa8c84514a2ce6be27c14339af88c37e8aa3bb827ac311aed9cd7f26f7)))))
(br 140
(br 65
(br 92
(k 7 10 0x4f4b788a22ebf38c748abfc14f4f33e06f309f7296f283638a85dafc8bb7e12ed05d99d7e0a0a7ec70b6f97137c26f1e3b456c3562bfb783b57ebb1454543cb84f3c78b10a97f9ec148769f1fa9ebeeb2227296f0cf68a9f11869512cb3927a59cb3adf71a6d2ddaf7)
(br 83
(k 6 10 0x75852d7f6f729ef1145c44d1a135d6475bed518627cfa1eecd44cb78dfbb87bc46be9b5691d1fb130b2474fa9b5fb1c355d231e96475716f9711715fdbdd6ff)
(k 7 13 0x435176fd8c3fede18e7ba7ec75f0c7a08b7e06234b2ce1aaedaf8df1bf6711576d7cca103a6ac66fb1d2a37c1bef7bb8ed45ebf0d598ed1eecf23a5dd1d2181d4f2bbc2d36df0eb6fb5437d9a0eda5b3d36c70eb1174bbabfd5a3f4eb177279776f95cb3bfc3f5bed51c2386c67f8934db1d7f910bf6f9fe5bd8f13)))
(br 95
(k 7 11 0x819768b0eb7f99c4585749b7c4594b3da063fc9b49b1c40eee46ebe42d11476df130504c658d274b23adf1ca22ae963c0eee3ac5d9bed50c98d9247f8e54d9653956349b1ebe26ca99cac71cb1120640e971d0e1639d6ffb7a9c5463a7f9630e185a230d395d6534596e36345ca0c55dab9)
(br 165
(br 83
(k 7 9 0x9e475bf6b08b426e23fc40e821e48b8eb7ed76f1035c62231c81c363a37d717fddc5c5fe6057188d7c21a913b834a54f62945da7c388da52a2c5052a5456f459ed42474ff5bc8e82b93f71a0d3c2f863bccf62ec8b3bd7d1a1f)
(k 7 10 0x53488c0d852c771282b8d3c88ae35f1ee5062aa8d9c3fc70a7e825ad3d53623a306adc682354426ce58edf73a6827dcb038e83d83bab51d49b3c279417ba7c53d5f37d3e0f6b31ee936791d6a2dcff23acf0be0be931da17de68b2795f7ba7d1ab9))
(k 7 12 0x6793e8d28a28c9f2e8cf27cee28dbead13eb313e33c76ace9f16576963a68b6c28489f0869db4f8da4c4f89f6fa2d4231cff126cf1d61db1b40eee31e9e9f46ae4b1a2e1fb397f8b2b1c88bdccf13988a7c75a36ff46876c6c9f1be4453f63152e522e88ce56a45c31ec6ed1bec9136b51be4551ae92cc9c886b1ec7a31d68dc4c3b6ca394a0d8e7a1767733c76a7d6a19ef746c5053f6346ae48f5f))))
(br 100
(br 165
(k 6 8 0x5c4a7c34af8ef5c6ee3e5717fd34355091aa6f87d84be69b211092136b888638c14f5ff67a0c5481921a78e133d6a3954e0cf56be5bf1d)
(k 7 10 0x1571ca2eb018ec6c4f9bf1516f8e917848df2dec72de2b6aeff8aa0c8ea12284f90a772c7636254bb85edbe925f22e5bea77d1fea4d9e2abf1466f8e3b1a724345d6af3d908b28c2a56eb4d2ca8bc363637c7f9becf1d69f1c645d667f8a9174e44f5f24f62f210eb6a8f33d58e31cad29dff15418bb05dbe67b210931fe9ab2c6c31ceb7fc557f5f))
(br 95
(br 165
(k 7 11 0xaeafd8c57d26093b7d04af853b7dc516ff27a3bede434a6a1b7785c84216edac859d7259e17630795e9c2e5a0c54a09755c70645475dac63bfece1bf4d2e231cb9b3d0475a82ff2a3830a6dc475c873a1cb4dc29035c88d616936bb786397c63d2472ae2a70f93d6d721067d25db151637698e33ea220c5aa6c46b1c7a8ed72c34454ea2f5cab9b7c0eef1d)
(k 7 12 0x1be22f3d1da7a9cb1d8193d0e1b7c75fb57070d4ca490317367bad5e3a40c5e9c36f0eb5d98d3c8ff3aece2b4a70d5538a724d72453d517577287097b610e145ec2570ad5e9c36f0fd5e976d5b1c5411715b1872be515af870c7445c12ae554e04709fb799e9751ca45e3b7922f638aa2cf9ab8f9162ad1f2bb070a4dfee5049b7d6a126e158c76df1b))
(br 165
(k 7 11 0x8596357e374d0e59e9f246c3fd8e2b411662fa923fc33cc194fc6dc4eaed5cc7427d398a87f8cf1ecff568ff72d343dd3e1ee9f72d0636082795ac7f87fdbd8a5f52475a1a5c5fea70a37f8e1292cf76ae63a330df5be1657c356c7418a9571aa27cbd86d3c53ee26a85e8eadf8695c3d4fe2e453dac7adddbe2ee4b139b8ae59f6f2e28abfe3a83)
(k 6 9 0x55c42484dd69a2ea598ec6c3f85cb853f1508ac6ec64555a16654c6dca0f90edc7d8e9b1b4548f5f16f8e97245e122af1d09f708eb6ad8e2a83))))))))
(br 156
(br 145
(br 137
(k 6 9 0xcf090de54e106d167aec8e9ea106677e87eaa21eab99eddc829ea153c6a3431d5385e1dfb5708d2a705748414b2c37adbd16df)
(br 97
(k 6 9 0x85a2cada8ca2aec416c31b2ae4855b4f6b21771b082a951a41bde8b5f046d15471f16611afd13d7ed14418859dd17a34a87e8fd63ba44fb16b627b211575d91f73c7572df)
(br 77
(k 6 8 0x2f5cf6f33c5be3a3b68b1f0e73f8ed67d5c708ed172fba287ea9c3f51aed8eb1c5c4cf7091f33d6f1da52ae5ea47caf91aa4bb4b7bee8af7)
(br 47
(k 7 10 0x1055cd5f1465383e54ec5668ed5c822e97170a74585751b7d4237cafc6d6b452960a76fdc40df9ea9ee3510ed5058f5bb7c74628a77b8df314913357614f1d3ddc61ca5dd2c3b516285515185be3b715db7c5093d2f54af75c83a63b6f31e9f11da88385faa123a3b47ee1e8a8d45b7d8e544f51db5f08d76a421eb61c7a7c1727f5d9210e98edc54edf16e4fbbe3777)
(k 7 10 0x4153d3fc5c7ea0adf0bb3f8df344889fa99143054f8df22ee30f962a754e13ee54643b5ef1114e2ed3f055cd141fc9fab8b9242a747c9f5d854ef2a727c5ebbe363bc4ea9c7794e9108b54c9d0c71b53a94235d2b96fc743bcbb3f8b92cc242775caedbe37c5a93a9917218a9d17c153ef5)))))
(br 142
(br 115
(br 130
(k 6 8 0x58d76b91d6504a8de6eea71d62eceb46d6a9f53c53ade30c274a8c6edea7519d6ff1668984f6b31b10d62d454edf)
(br 139
(k 5 7 0x930bcd8d76176c5146bcd8e36ef47c28d6a28dd2a29512ee9d8685caee36df)
(br 94
(k 6 10 0x11b2074f14edf2ca46c81d3cdfbb9642d5de28c2faee9e8547c9096a0a33b84ea9ca33fc35a213a5c9d448a8ca70b9518cd539fdbf4b2060a7bbd8dbf191be37d728d88dba5c741)
(br 58
(br 184
(k 7 11 0x3bd492ae72965b1ae411f5aae5cb0d2c6e31be1d37977aa31b085ae51a2c67f27cb36885ca35be1fe773948d8a31029f72ae426caa47dca2e636345ff6d0eb8fd256b4b02e546771fd263953618b0d20626dbeb9468e914647d76771d2d1508ff0ce72ae45c9cb4917217681ae5cb6d1512a8ef8d81c69eb9315cb0d5adf4618a8c7cff75a060675cd45bf19)
(k 5 7 0x2e5750eb4fb448f8fe3fc7f4994b4fad4b6967a8b7c46d86689513e5bf65))
(k 5 8 0xdf5d9868d186568d137e36650ef389663fd868507f37e1a5454230ca746b145c9dae5)))))
(br 165
(br 90
(k 7 10 0x10d3fc33dea18245b3d72a50ff7a8a71ddd6d10bb568b72cc86aecd13888db3e921da79a7c3f926cf12679b44468f34f91b67aed72470ff22d9a274f511627aa2a7cdf60ae54a55d4f1d76f14e29dbeff6886f88b678cf7aae42e5be0eab9a78df75853d3cdfbbc357683)
(br 100
(k 4 6 0x2321faa3a7b9472c5c3f58adf)
(k 7 12 0xd11a34909f45dcab90932a8e945917728f31ca7b17127cffb1a2c3ea706fbfc53b1dfa5150d1beff68876d6c3b5beb923886bb427ceed10ff68d24545be18f7127cdf08b5ebfec6a71beb90fa347f95b0ffb1d2432375a8ab767bb87fa9447d723acb986b96e259c2e5da6fdbeca831be6283cd768b5c81f5384fd3c7f94f0fa9c5399e7fc5d421ff4137ca08a737d66fd19e6faed0705)))
(k 7 10 0x778bb34572b519e37c16a9f5dc0d731917646d9e19e1170ba7c6c67aed73050f30bb5cdb4759c2f55a853874ae59ebb1feeb21a54dea58d41305d2df828b3aa7031fe5dca2de5656fd8cb1acaa99635261a2a23891f72c0d737321a0e567c0ea633c2a74f67c0cdfb3863a7cdfb1e1e3283)))
(br 141
(br 115
(k 7 10 0x4f453972e50df3b6163b683191863ad59858a758ccd30e2f0d0bb11a5db0ce35098a0bb1d689b15bf77186899ff6f1be2f986759ff5f538a744c29dd75f0be3b4a7afa7c0fe775198619b6f53bfd7305)
(br 165
(k 7 11 0x3b5412022ed723fc7fa8d4f0528219b59216538c659a947aaee0aa10c727c7fa9cf63d4fec9115a0959121628ed5ca960a50457d4152c15420ff0b37d1764866b44a481fe829f5ca956a3328208b4f976b98294119a3354a3d4b95dc15421262e4eecf2dc59b7c455da57dea20a9f7f9fd6a47)
(k 7 11 0x1150ef85a82c91715c867ddca9d3e171919e216cfb18b91173b572cfbb8cd14263572a5a7c1454e2a2cab922aff8c8516e2ed404bed24a4866c858a07b66aa7015254355828a9c5416b655c9ff1922a45e9277b248a866a86022e25d6c2ed0f5b893a5ee3572066bd542286a701526aa38c80b3480bd43b53eb95dc148f5f)))
(br 143
(k 7 11 0x5cd3cff324a5b9d1910d45e960a361c5c8694fc3d2dcf590759cb712aab8c6422a72a0d4e3fd6ac9176395d6e7888ff1761db4f146ff589cf4b16f038bd7c5bd6a0f5b0c0c1c2a772e14759eb21aa8831feb51c672b262b41)
(br 175
(k 7 10 0x29e678e74ecf416f5abd6db410e19e9413ecc98ac5c2daaab15c24f4c72da5b68a8a85b58b454367b63669454541f76f6693d62b9c9e8e7bc945c0ad573110b7d8d9a0539fdcebd16f1cf7db1b357214eb18f567dbc07eea406faf74e8eb37c3ad4eadd561b05)
(k 7 11 0x66c153d21a53eaa1ca3ae1b0b7382c443696445ef83b6d3df655ccf17a56cf786b7cba90137eab4f82d6420e323acdf7387bd3df6334aaa7ae71ea6fa9efb7c9133ad4f15570a9e9f8889f0df26d4f51a0c335befb1876fd54759bee782d4c639d60c7beedf6d7a9550c5aaaf60a22ead1726faf62b41))))))
(br 158
(br 145
(br 141
(br 167
(k 7 11 0x15928a18771bad940858eaccfe285160b553a2c4628c545215e63a61a9c976f0ad2d301285163fbf4808b4d954e06b6f8bd30ceea7bb8b7090c756a64bbcb49514873aa7b7d5437d7a8b969c382fa9c3f8fd5383fae4a75a8b714e5b8df1667f42d34cf508fc4a9d27a91a2dc618fccf509dedebb)
(k 6 10 0x2a23a54e80dbc22cbfb7b0c17a4520a5f539ce7a9452c2476a3054f82eceec310d5d93e2cc46aee3ab91550cd2fdc68a3a45eb9e3aa76f89f121a285048abd8ea9c28d6e4f97ddf77))
(br 123
(k 5 7 0x394b7bd45c63e2e48b64eb3512e27ad2c6fabe37d46728e53cc72a8ede5c69745)
(k 7 11 0x17130d132ee728c3436e34515fcc93ab797761ee20aaa5586d515570862aed870da8b7c5461a5c68a0f986b7dc2405eb4b03cea31d538a8ae4adbd6821f2a7899865dd99304e516e3f99f51a782f6eeb926caad3c1518e9fedea7b9caf8f50f35c9eb41b78b8d7ca8dbe9ebba58e9176f50c3116f5546df1d1177ab547494f30d820e11f6bdbbe0427e3af545c35bf21)))
(br 144
(br 160
(br 92
(k 6 10 0x3ae3ef303cef35758c8e1fc8eb7c8e9c279a7c6062e33a587ab847491d6fc5cf341ad46a87aaecbbb962e0fa42b54e516a892f63abf0ba448e52a2abc762e3a4a5b957ae7)
(k 7 12 0x29cf70bfb78e7afbac20eaa3d63b03064bdcebc98eb54a060fe5fa0c648f73adca10673c74eb3f97ea7b7a74708e98e8eb44c749df8f45d7e0a174c74e573c6c2d48eb15cee31061067d4442f54ee7758779f279d5e2622a7d1cec51d6a117ee98e9ead5))
(br 142
(k 7 11 0xdf86d4423689abc5c2edde355d611adf21b6f16b16b4ea6d4e40e9e5ddbebd738c08a72ec86b7ee21361edd6a71d65a9c313a98811c3790f771b5dbc758d56fddd7f550df758f329e2e51b6f8b967bd56a2125aaf4539465dd3c5c97a2f6d646c2e58345b8b7dce45c58c819362f48375a9edf6b1175c5722e51275853c34b96fddd7f4b)
(br 139
(k 6 9 0x16b5855711353e07193eca2845c4c80d170e0f589b5439e26176bfc5d16061aac9abd7c8d916a29710ee274fecd29b093d428d7239e365fbb91103971b79a2dac6a8fe46c5c9ab5fccdc69f4b)
(k 7 11 0x28ebec90c5819034cb9c2b606fb037daacd4259239481b15f65dc75a0cb796fa58b929761afc24fb79d345dc84d5484aedde172cd798eb1de709d77106ac4e061513d9870d75d557e2eceb1d6bf0eb4e8cd3aed74b18a334eb6aa1b5f6484f862b35762ab03a9a646a8669d6514f99218ab9355775f73873d7c5b6be27d55a7856a9c70a7ec703053b249f62bddf711))))
(br 165
(k 7 9 0x426d78123aa7d4440e9e7fc5cc39613fede0ffb0c5e8221ac9105b094fa0b96bf990e184aa2a084251da7d06da434ff21a7fc64539aa7fd06d6323192126a8a37fd06bf850f74d88e84fc45ef6b758475d76b0a0a8e36ffb790314582ad6f7af823a7172c651b1458299bb5bde9f71)
(k 7 11 0x514394f782d5c32442503cc903a9a7eae471d6425198191723b530a3a98a0ace12c9072a8ea705ab8848a9c256b4141432682475178ce1ea21675f1ef05a2a0c849534d8f510db7c257657c665066654f552227fdc5d64747c831d442df81a0945aad4e3a9b81833bfe36bf141b7a2e4756f111afae2eba285dae3452aa82d0482882a8dfe61d4e36e7))))
(br 141
(k 6 9 0x1215c6ab1d1be3f53e3bc53b7cb7af63a06faeeaa70c74bf7723a4748b5f90923ab96fb0ca6876dd4b93863222ca6906125543bea76f216b7af480b863b4f)
(br 144
(k 6 10 0x2136f06fe3d773bedef50e9b79ca0bb749cb6fa7d34a8977a59530e15f9bf7dab85fb940c2e91d27ab7d161cebd385463cd777916e5f85d9c614abb84ba54e77d56df1d)
(k 7 12 0x898a3061b1ee2bb062b1ee2df2a61bf7113f01044d4f716fa2d8e5c57757101b78a9b8d2e3afd2de5c429de74f30d765c4314535dab9b8c64b8d55be1ea8b15554d4685171b2a3a3f571aab7eae37c6fb556f1718e85cbccbdb2d3c5863e7ba6e9709))))))))
(br 156
(br 147
(br 175
(br 145
(br 84
(k 7 12 0x2a263474e04b3852c1451bf6a779ad99523379988f5a4d342c4fb1a761b78733943e72ad3add14a98829ca1bedf530ada75fac3ca853b0cada7df6252a8a36a315a9f16346ea6a7768a9bb521072d36f612391a9bf42de9d908e1286a705bcd546189490c20cb319b16a320a3e5ead353850adc52596589f2a73f99e2327aa42b9275be1ea4153b4520a106e952ae53f3d)
(br 172
(k 5 7 0xb396798d342f76f2435bb0d141f76f56e424a55bbdd54c1894bec5cb7ee23ee073d)
(br 183
(k 7 12 0x20a68824542a31ee51a0eb6b72a611aa99f2f5123056998e63c1a761a2dc42ceaa656b7531f2107317693d24355829454659494cf4988cdb0d141247ab354721181ad866bd4edaad4c2ccfbb0be4cea70f532c3b5b971076d4eab630a9d56c69d2ab1b236155b1a76421db55a98ec595454f6e2584252f5aad8e424c47ad56a667539fc769615551a1cb795883d4ed53d5453af6c68a7cad6ea6cf)
(k 6 9 0x1657eb44344599215393d7cbd53219e3facc1454a554caa748ca4749491eb31b2949a68a70618d166bb54f53526ab1b2a62a7053d6ca1f75b52472cc69a414416ce90aa37d0b152e2c48ca67ab9))))
(br 169
(br 105
(k 6 9 0xc30ee5547aca52634486ca56e344496ab050aaab54d7a95586ca54e6f033a4c2e4de33a0c7cacd6a9285c69ef51d3051ea48be54ecf)
(br 130
(br 65
(k 7 12 0x2ab29169c0d6cd2de4748f712a255becf598172cd599d3615554e0f75390cbcaaa85cd99c3b5462cca7aadbc29c9f8c8fd928732df6314ee5aaaa45e71ac78aadf4aa8b93a5db81c98fd53cb796fbed56c693)
(br 55
(k 6 7 0x14627c7628eb6931d21424ab1d266b2b653d5b606522b6a330eaaa71254987ea4d3e4947ab34b9678a7ca47a91b75d554eb3)
(k 7 10 0x32dbe53a4c53a8c7e93213ecb0433facdbe154868b94fbdce553a8433e3229e1a182a31cc9a16653a7c3596667146494f54989327c2cccea73d964518f5495262d528f50cdb0d9652b5037def5b1eecb518f70a95ab3d662e4b0ab69507230d4355161a8971ad97d13a395dacb1db25bca94769ee434ed67ca52647)))
(k 7 9 0x53488a5355494a6892de6aa19a42b443ad0ab50a7768d17ba0e22344c71513ae1aa77fc645a8b5a68b57a8519dc9386a4a0e31eaa3aaa9c5be1a2cdfaf90b319aa77aca4de4355524a678fd28be47aa1a3d4b7c354eff0f77aca506c9)))
(br 141
(k 7 14 0x8d0c365925434618c3a7dc461ded4305092be4a2dc68212627d0b4f03f8ceb3c9d860ab508fc95f2b8a32061a7d8a59d85253030d14616acf59deca0993618b94a69f7182892ab43e58ee31264fb2c3e59e1f27b4facd92472e28c8a4d347aa1b813fd296486b1867c894e4cb1d3ee23acaadbcaaca6f6b3829bc678415eb7153886a9d6621a92a4c86d27062c292be482c342534f82dc716d3)
(br 173
(k 7 11 0x149a8a9c60a1a9f14e608c94a63ea304194e3f172e121a60a4e0ac310d21b0521a94c7d4ed3014b054f9cd8621a5c44ec860a042a45f30d94a3ea769853b4c29d7b8693db883394586a9af704f13a46e2d4ed390c147697130286a3ed3539bf2951bec21a92be45dbfd92544ff4a5f6e3)
(k 7 12 0xcf27cfb0fb94b043ae22e528243470d5622434c8afb55948ed494a782ed6a9f82ae4222c93fb8c49bfc64a0a92905506326f1264f54e06f498f553b1cff35b4de64349eca4338fedf0c1379ee14165bdcfea31057485560b5986a7c0ff2121a2df49c0be47a8434c7c7d56deffa6a825647aa1b5594a9df763)))))
(br 145
(br 173
(k 7 10 0x3d4b1a9cfb0a12d4ed142ac9bcee58cd317a146ed1c77937ddd4eef054d5cde4f5452a27ba8c668c782a9eeedf0736f874b4446aed060677a8953d48e9be8374d5d4660d7b1460d7531ea8edc5a76f53b3c6f8679bf3d17bb3d3572414bfcf6c2604cf1bf77a983998272e7c60ddc1f7591ea7dc860a1cb7ba6dfe8a9f)
(br 169
(br 111
(k 6 8 0xa1bbad34501bd6a67c7d94216a57483157dc39eefdb2d841da67b298219c76ca6c629c65c2eef55)
(k 7 10 0x484aabf44e8ed638a929298a347e8b328b25ef4d1da1d253e16c2aac1429b79988b7282165daa7aadbc32d6a08337bdc379fd4661c34459a6522a0bdd3e0d1988cdaabb4a68e14e8b7d5652f50e1bc96568c754eef1d22e60a19caadbdea1eb611a76718514d98aab6f7ade56a2942dd1afd1ee0b533d351db1bd5a22b4b92d43596aa9067358672dec741a9c14e8d2d44798829a346098e8374a8ddacf))
(br 177
(br 183
(k 6 9 0xcb1eb21aa8831eacb5aadc2a2656f33d586e20e99ed34282b2a75eb5590a9c3b5063b5962aa6927ab0dc54ecf02f996cf5193d27b4d2428dd554eef)
(k 7 12 0x167554df0cdaab3c5366247446505c390576d346fd667ab92a2546aa3d5052fa59eb29d9ed8429cc63d4ef518cf2dc5263a2ca6767b71122efbb8ed476fea720a26505bb8d1086a720a6694d7ab7d420763314a735a83319a4337a7cd620ac7d44414ceacd942b305c38cf3bef21515a8cb82dc5bf3d59c6cb883f562accf476d559f29))
(k 6 8 0x2e4a8a9ca88b0d6582df060b7d065247aae472ded662cc831ea76d24cb518a4905c9d44b08f5c9b4d4ecf23aaa90b0ed46d968a5f4c1546c29f))))
(br 125
(br 177
(k 7 11 0x9495f06df03d6526f07ab4e9a09da6c36de15594bd616ff638b12163b898aab0bc79bc5089eca4ada174dc2a742e447c7894c34aef76fa8c4f541c198f6f830e1b290e590863c35874d7fa9c7f8ff0f3aadf6821a22460a1ee170d18672bfc5297260cf90b93dc2e1a1730d14a55395fe2170dcd944c19057f99e9a495611717687314b8f72b1c20af748848c2efe1478330c42d46415ee91c7c36b29f)
(k 6 8 0x1598696fa6a8c2b29f85dec21a7ce469a1a6b49be520df519bc2d3835190d5954d61a7e1614f290a8b0ce669d35ff5b))
(br 105
(br 103
(br 146
(k 4 6 0x15b2af0b2d260d632e60b5914b53)
(k 7 10 0x4154d2c6adc748c95182d4c7aa2258d5b8e9492ab5ba69051df690f582a943bc77a4dff55a988ed2505222869297ad540ceb3b087aac329b490547472a96321fee521694bd6ab53c3ad413b29056ca6a7557a824d7646cf3a68f39497c56894da4a6d55ea1e6935c9bd6a1c4122691fa0c40848a041c6b2852f82969a86922811b9ac54e0a89848848da5eb53949bd4f4f))
(br 119
(k 6 9 0x9307f87594876930d120cdef7a99292ab77ada8c4a4314d763c7862d8d5bbb88eae499037bd69e58682142f5aaca6a6a7)
(k 7 12 0x226a71422e6b229a8ea82f51297aab56a051c2dea042d35eb0b39a0da215a9110aa30f52e9021ea81469ad4eb72b618a21a835cca5260a69d1d3131d238448ca5ea18eb8bd506ad2de1325a56f4ebd616b30f55051a3d5220f751c34a6a82f5b8b456e2526b1414f529b1e3c9490589e0c3e5a2072f92836f048c75f37194d4d4e6f1eaaba3647555adc7c829ea49986ff)))
(br 65
(br 140
(k 7 10 0x28c3fd86ebbbd6c829de2e50372882acb8f17919f65c9d9c33cb937dbdef53206082df5ef4f2ab650ed3fc29cceef518e53fd8f6fa9d8c0e69fb18aad341cdeea79655550d77c44a78778d167d9433d6e3bc86b3d476fb383dd3eef19f251ee72d3ef31d0a7518cea8bfea787)
(br 130
(k 7 12 0x37adc37b3d67830df18eb7a534fbdc4c32dbe13a37a8d9e0f5a7a8449542b95bd8c5c8b963833e3c1965ce4cfecf172c7b18748c165b3d4616a4a42971f516fb3d660ffc9d842e47fbdb954f5329e566260f775b0d13ad88518e53deea31d244c53d9f295c90ea62e44369e2ab6fbb964adaaa28c194b9be9fe9e851263f93e126cf2f29f4285c88e7f2ca9f63d4ec79b)
(br 160
(k 7 10 0x53ca7c4c5c54253e076314d7a8e1928e5070a8616fd1caf5aad4c5be9e4962630e4fd3c33adea88b90cee160a8cb78a90f5b8c2d6fc39cea653c1eaa1a787fb96ab0b29a5e64a3d4708ed4957b791ea88dbd29aad4ec6b5)
(k 7 9 0x535252174f17b2f2cadbdcb5325221b114a6a62ecdf85d8c7ea06608acd3c71d6d53728bcdbd29077a461b111597e9657ac2ec79b29a42eb22425661b0bb18b7c3486c441c32537dfa2d5eb0b0a77aca6a787))))
(br 195
(br 169
(k 7 13 0x1551ea992f41eaa7a79bf2914d7aac29284f87aacd9f0b066a9deb29aab24a68c31d2d12de71bf63a13e7319e21b5553a8dff190b96783dccf1dd7d24d2a5c94d463145aa54b94f8f50b985ba47ed3c19dea3d64acf04a99d9e09d89b0d26df5996155421bdc7f2fa948532fa9daaa8d4f05)
(k 7 10 0x464b8a0a05cacce651c16f70b0bdc14ff132fa4a6d2416f638c2ce0b7b85c6c3463ab0a4a1eb21aa8f55852510d538f359d55920e53b5e7412cea49a281c76323140fef3629acb78a0be71e79ace0b63))
(k 7 8 0x46cb38b3b7e52556df530a3a78ed3d6ab6316f7f87a8a356d96163d652153a6bd4b1aa7251ea7ed5682c90c728c86a9edea6953125b2955496f363a08bb9ef5b19e72877bf5ef530c74986731d4e3bd5b51d8e3b19)))))))
(br 145
(br 175
(br 97
(br 111
(k 6 9 0x17122c1eaa13a6b21d28b358748ed708e935a2edf5b13e20d723f58a1656328566f70c74191b1065bd2ae92e42c876486b28bb14eebb)
(br 79
(k 7 10 0x3447bacc7e8496a27576cc410346a76c232e36f51ee1fa64d34314d2f99893da291b176535eea714d7bd5deaa91f219cf720a0cda6bdea7577ac044854264850be4ea28a8dbd47b9c6fd28864bf47ba36abbd5322a2fd1ef672b61faf79edc4adc860b59)
(k 7 11 0x3b4b70eda282fa6e4a4f48d334a6ae2f55b89edc4a2d254ef70e34e8e913ab9508414ed24b295cbdd463a45c60a7ea44285ee830fd749061f3053f523591d23f52210548bdd06a9155152fd70863d560b015b882833dc5fac710546848dc5fad30e9829da20ac7808a94a4d31a28d33c6c3d4ed2897a4947d921a6cf420b71acd86520a948854beccf717ebdd4e6f)))
(br 77
(k 7 10 0xf520a7a8a7c3822552a769ad4fb23e3b59e54da656c2e5dae11c27c94d7d8555062b51b6f76cc58ee509f7a89d3842e53ef58fc0c82862ae5ea1eb670b8cc57282a0c63898dc6de8d768f528af90f54c5522fb3dacd9c20a4f9638154d264a3b4aca9431d6f33d94a695992ac5f6f7)
(br 57
(br 122
(k 7 9 0x5554523680955b7d94ada5239437eb69da286f9db555ce36f90628ec6b3f83ddf6472a65bdf277518b93bc415a70119e1fd017bd4c3fbe5660d71b0f7599ec8d859bddf6914fe2ca292940460eab6fb29830bb9ed14aaca56f7c83ee7af70de1a72559c049e8efaadbea763)
(br 112
(k 7 9 0x2c4235421a6cf52ae41ddbe20cef0eedf7b8c52e4629729d152f73f858ab59ea31da24ab17d9de06c7dac59e1ee7b13d556df5324a66be450ac5beb3072ab5522c450be4589f36703fb96a67cc0459aa64a3f62eb7)
(br 102
(br 177
(k 7 10 0xbb0fba9bdc32b71acb7c9ea363b5525462e415010f759c6f3b49101b284a5631754e4a20365a48a4bdcdf9edfc768ad6f82b37b6fa7c4faecd64942aea337bb4a9b7d662ccc77dd54aa892ca6ae544a2cc55528b49488f773)
(k 7 10 0x16f2df552aafd2cb2513d5bdbe37ea21f280d95257b846bb6378b1fa928b7a0c5aacddb770df4e8b32ddee1be9d1665bbdca20bb5ca346fbbcce46d524f48d1fa76ac62f4520215a68bf5620df8dd55f2192fd0ad7eac4599a27dbe71646d1f0dfa28e392d5eef59))
(k 6 8 0x62ab5f32522e15ac77db946385da0dbe92bf4608832355a232832d566ed24a5349eac5ca12319495da1e6b51a68c962e5056e9ac77dc14989664148d48bb68ab9))))
(br 47
(br 187
(k 7 11 0x3147bb3416ad3538a95bd6ef51da3bcb7708a711aed7a85398c29d96a3668ed08d4fb35022caaadccb8b2ccb1b19a494cd8d89299b497bb8c768c538cfe1471b323632923b4e2cb668a720c588f68b121419bdc2c72b6be8a4cc4f5b28addec5971767544b28e1bed264a1a611690a9deea52ee7a49476cc4e932d7320af513d20f0e29d6f8bc868ab9)
(br 177
(k 7 10 0x929dab10ed538a75099265850d343d2a5f6c70f7539255b89e8edaabe6521a34d3b636f518a7b955948a71eca4867aaa041954ecb1f214ea3378ed58dce361da29df7551f67698fb28fb7cdcd8ecd18e8d9312636f24b01b28495f6cd1458b979b7cc562b9)
(k 7 11 0xfd0fd92be47e925589f2cd16f638b7a8ca769a362b719a6919232b09179eae49ea36cd90d144945abb54a19c29ddaa3668ef19ab71f276a9cca3ddc63b446942fd16745e9a1cb7b46f1e3ee4264a942e28b7b8ed8db358e3b43b43f96f45c5e8a92ac40f790d1472a434db7d957331)))
(br 177
(br 37
(br 102
(k 7 9 0x5c480d4c8da2e415010d71bced24a2890cf6521be7bd9501a984699c263450a142c954e6b8ddfc536a206fc7dbcc7d966220365a49292936592dcc32c7da9d8e3b63612976a9ea64a521ac8a9c960218e29dbf531de7dc86df55)
(k 7 10 0xcb29c650b16793e27c3cd4e7f1e8f93f5be9d0547227f53845ab47ea9df665b1cb9a925c56f9e9791013f93ee5494929658cbb662b9166aa9f22436514e6f8d93d4a6b21eea70a6a354f1b809794f49083790aa7a9d56def50f734cc7539de18aa73f8b798f556f925243551fa92d64b8a436f5885393d556dedf0cb518b90dfaadbd01539fea6e1))
(k 7 10 0xfd3bacc63aec5c5faa71162ccc73bb3c3286fa9cc54e9fc76a925bd65b983b67b911919ea4b791255886fb2dce62b9302494b7cf49ea4ab132a4f70f53bc9951fa5f43f6fa8cdbcbeca5638fb98f94854914231eb159820cceed53d4eaae1))
(k 7 12 0x7eb8c5f58a3a49e9d538e3639fcaca7c7eb7c339113948cbb67a3b64a37cb0e1c46bb492d643b6c28fa7a23eed46c5e8ab922e7e84699c32d1a54edf5576a4a61ced37c9e8a714ecb46c5e8a3e45153d6fdc52119246c5eb2cd16516546a76c2243658d81dd6620546df1da275f22e4769fa8105ca359a2ab1b7c99c8aa7b792524b058084851a3160adf496b2f5))))))
(br 171
(br 111
(br 97
(k 7 10 0xb90b94e92a8f8509442848d358230fc238b91fa2506a945825d8c8b11c4e8e74687ca74f74894d466f1162ed176288b28dc23f4c10a1459ac116a17e850a2d8abbbd83dede2e4cb28a8c556de2e4a28b859dc17345859312ca85d86b21fa5322c658c54e9acb18a1274b945a0d529f)
(br 137
(k 6 8 0x4e9dc7a9fc3f93a21a9c7e88e9fd82bb05295d0642cf515cee20b51125a8ac3591ce385292baa54e4155114a8bbf58e8b)
(br 57
(k 6 9 0x15b23a7bc857115b378b314659d44ee56ca377165a9953928f54c4a9c96e620acd166fd0c551525858a9c965363b0d6482a4a7e8b33f5c317)
(k 7 10 0x56c56e8b0b10628ccb378b318e8b3b8fd5454e1fb3156c66a435528dbca290ba984159b0b1eefdb0d643f68b171794c54a13acb18aa71da3f542b37091d07f538b0ad566ed5c8708e1bdca4aaae35b12925353928b8a8a92c2c54e4b29b0d645064a1fb25b0c5c9763))))
(br 103
(k 7 11 0x216b9252c90d18e8d155463cc6de13eed2e4d1a2a34b503bcc54a3b4a71a62748151acdc229c69acd7214e6b2cc5866234d669d16a34d66b9125b095945e8a45d61556525715b538fd38506c72589f16b5b0e13f66245dd2831ea2f28bbf68a3d454d153e6b1259496a26492a2e7f69acce763082aa5a67e8474fdb7a35da1659487ed66c36702155a27566d37ed4e4a9b)
(br 143
(k 6 8 0x494ed63a6ca886b6996124ad35453630c5ca6c62982a89cd3e23af923aed63c0c516c2524386fb2513627d874db3839663110a17ad145e6fa5358ea2c76e2f7)
(br 79
(k 7 10 0x2ec5c54dbcc0ca2aaa071d36b6a9406f6c5292b0883a99615d818b5982d85537bc2c4eb06142e35d871d9c828a198d4deefd1051515c4a263d263a4955524aa90f7b2861ddd634ebd47e97154cc6c22036511d29d8e3d5497bc142c70317946bde634da98236c282c2c859447e872de616504e5adaa68b8f)
(k 6 8 0x5045f572a3117358c134ce6bb2fa34d3634e26a70ee1dab94594e398d3161a2c5e263f4b0aab413b47695d36c7)))))
(br 165
(br 187
(br 111
(k 7 12 0x989312ba9428b3176a4a6163ab907f1bd961fd661ec3b5065753b8428cde2ecb33b8234a66d23a5c99a7b0468306e459dd4e24b5513a669735b0ef3f57a8283eb220aa710b3f662a53d473b344748ecf6e2167195eae4a217b3d8b92c5555b5389eab77116a50a8c22c9129ab6a75c814e4226319b8a9e3620a76a9caa870a0b45ad905262ed262f9b78ad1d3210a598dc4a28ba2d8e5f)
(k 6 10 0x5c47ede48b88ba9f161fa90a9ef33d2420f5c6d4ddb5524224345a0d6c7a83856b3d5c8f53368a073a2d8c9d7e85c9e6f56985c870a74b95388dee0edbca4b3113e5f54e1fd961cd673d55636ef))
(br 183
(br 77
(k 6 9 0xfd2e2a9bd462c5c5df61908f5396f269ad47a8b3bf4a2d84fe2cf1d171ad91db3b963f4123aa293a72872b3c3f59e8d6391f31c63d9c8f8c7b3a35eeed)
(br 177
(br 89
(k 6 8 0x17651b3c54c9d539195cb7c0fe4ecc54a14e37b7c37d3a58476cf6367f7088eb7c5aa0a7f5c8dc8b95320a5aae59e2dc1eb1b1f9fdde73)
(k 7 10 0x3a6e205c97dd371cde04bca9a23ab9119a698ec5b894db3e246f99518f9fb8e14519be1fc63a2c37a8d7216e5398c2b8911434137a8dc20fe46d2153867a3437b1d16630cf1fcae0acdea32fb2c1ead190870de4c71c27ab7ea632c8eb44b9b383f6a78517159f02ed2e20e17ed16fb79988f53dc6389d485ea7f19a28deaef20a3bdea31cbb7eb7d423f55b1da56e3aa50a32ee16b90bb7ebd5d283))
(k 7 11 0x3b572cf03b5968d31b7c0cb7ea84c6344b53dadc3dc4f68b050d363bf43df0a2367111adf9e96998c76e246e42a711d1f28ecc6e233e42196df34c659c2e5638a129468adc8f9bd72a30cf3bd3a2dccf72867d6c3f99eb95d8a6e143be43558d88eb0456ca11c2838fb958e19ea30a677ab6b701fbbcfe67acf1673)))
(k 7 10 0x564708cf59d8c335451454f9cc295eaa2a6ec31f0b313e24a7359d8c9888dee41441df58b2b649716c71ea8ea2e2cc7ae2da6749cc989538e9654c41dea7636987aa357d54ca976a6d9e0e58ea8c8eb1c7285312563a8c3de3a9fc59cc639254758b1258eb1ca25f433c9fc58729ef1dbeae43b63ac754a6e3f67)))
(br 169
(br 183
(br 111
(br 97
(k 6 9 0x544771d270a2c598ee314def70f77e87aa94c53f69a3f5c2294c53f4629fb291421dcf6e19e8b3314fd0c1bdb86aa57)
(k 7 10 0xa2e147ea3ad1852df6f33d1057a9053b59b55062a2d4e51437bd5475b2aaad9051728356d46475850de668b9bccf555599cc516fa2cc3f566731fa6fbf8a7142b323a5aba70a1fc7e9bccb10658a9c5e8e72856219afd37ace7a16677bd4598cb859de3bce6cd0ae2cce63e459bf562146cb63b86ab6307b598c51d27aa9d1713))
(k 7 10 0x26c538e61cca3b1c6c688bd53839adc76883688cd192379ea9ec6f728a3ef0a29c8b196a39e8e1aa88d083769f69134ce6898fb1fa13caa95d06ed34d36cf05aacce639caabf5364041cc76a6dc289d54394fd7d9db316397904bbccf47ad54768e1bc83bce19ede6621def5aad8e367f))
(br 191
(br 111
(k 7 12 0xef538a765c6c29d664f5292c29ebdc3d8cb51c2f0a0bd779c33d1c3290b39ebdc828cb51c2eb36309119ee9b182e4de58a743bbdeb22b4b91ee20ec7852f63ddfa265de14c773436385d653e0defd0fd1fa33965061c35950bdd667344c38459bf5eec3)
(k 7 11 0xa673518bd1fd6353c6c1a377538b31a2b739bdc6193a0cef5275322330558c464cec320a414e70b8d876c145c8a6a9d9b630d1508265a28d1f6a148a82731113d56e3b438ca782a9632050c14e24aa45fac37ba7c359f60d68d7b82970eb369876a066709f7dbdce9012a3f3fc9566d3b1a260e51f8fdc3c9536cf))
(br 187
(br 111
(k 7 12 0x11642e0a55470cc4165c33d4187327470a9c9ebdd6763051d16161fa3f73b639edc422c50a76f75b20a216bd14eb39295b42eaa14ee117a29dc3310fd5ea0ae9113829fa2d5c2b3c299c74ac61c2b0e1c89ac6434e846bbe361d305a88314b3c3cf5ee3f4531423a5722e50665a8e1610550c96b75907095c6f17270a9d0632d663a48b0571ec82a2d4f7b89859bdd86a9)
(k 6 8 0x14ef70fe09ef52f45986f1dd470b1663d501258b9384e67f8d85ea9c730a78e9da371ea76bf45eb45eeef))
(k 6 8 0x151b1a0a58c8ec148ed0586f7016ef5689cdeeef0fb488c3c95a61fafb3a459b4ec68983f84c5d2fd63d8d36cf))))
(br 183
(br 111
(br 83
(k 5 7 0xcf20a2e44e19b4520af525ddc04bbbbbf0a18f4d0e92eec55ccf6e3631515d97739d1713)
(k 7 10 0xf911aed0c552c14285c2152e9314d63b474c1616c31ea22719314ee414f52f8254a5a899c44ea37b4187ec4cb1bd4febb17113a5cddc9604ebda74e612273186e73b865ae2e119a7a83285c83b192c5c8b52e506731293b8c7244a6c3378b930a4f437ae6e363216142275c94519a2563a2c7ca422426f5cbdcbea3))
(k 7 11 0x29da2ef1cd291673f862a9dde9d0ad5b87f0be1ccb93fade82e516e3d4e717790a9c3f5ea173714847ae163b413f874ac68b67aec908a68a17eb851da0839b35f611aed19afb67a3ec70f50a71da3d4bea5b8ae48cb1e3aa282f41189eeea7062d15a251542b7778f508d4dbb48cbed9ef7))
(br 177
(k 7 10 0x13d27aef27adf20a3ddde0e6e11fa63d85aabe5bf4559c5264a5667a2b33d5c8b918a41bdc314d37bbbc3d4d13edf2df0d33f9856f8ec3f8e51f721ac8708fb67d643a5de7dd370a73a280dea9aab7e537f)
(br 189
(k 6 11 0x2b22a492d668b7f0a2de567778b96799c406fe929fc3ed9e8fb1c44c2e430e8b4d5499f18677963450df4dacdd44f986c1bf870cf4c70e12b29d9ed8490a223a60a295c24152560d16eedf)
(k 7 10 0x1710edb889f069ae53d54dc4e634c5197139adcdf28a23b7152a7d877f1be4f4295c375b094109f39bbdc6484779424763f8523e67a2ddc8e9de0ad39a920e6b4d044d8ef39d670b7f23e2dcc523b1f46870a435950dde8b9f))))))))
(br 143
(br 165
(br 105
(br 127
(k 5 8 0x1fc2d5ea1dc45dca0aefb63a0d5a3ece75ca8c3d5f62dea0bed8e2beb5505ce9b)
(k 7 11 0x14ee10e153c5c534f7b7c742be8b9fd6e7307aadc86d661608114a8349682e50e541b862e564295ea819ef718ed3c2f4fe3b82e50a2022f61b6f3bb9d6611dabc5c41d7c5aa3a15750c748d16ab18bc3416b0d888b12cc3fa0e2eb953bac92945af8a0d5ca0a1b5f2b3550a775a82e7888ab89a29c5399eb905f42b1d4a73e0e3a9b))
(br 129
(k 5 7 0x46c639c276d04acaaf1d1ea3d431ece5abb6835f083398835389d1cb1d17231d4b4f3ad4717)
(br 89
(k 7 12 0xb52dce71ee3de1a176e55a85ca24df73a2e236c914a5cb9eb20e7b68e7b78bbb9c2c909715ce0d17a092546c3b553450a9a28b986c4517afd3cababe7b87f16e739bc5b92c378a0a3b6f5ed3adf11d50bdf069b0c5739ee15f37a7ce73987299a76a0c3791753860d5d3eb527a76b9d7229aafa0c4d94e15f60d5d3eb515f72b9e1aeb)
(br 81
(br 193
(k 7 11 0xe71f2bda6c7a87fdbe9a1eb9545c58473db72a8b9febe3d4a0d3cafbff0f2122e989fe474ff8a8afa7dd6c11d67f8e714a73ad63a1eac711db88b6bad4f8bae6820a685dbc27e1757a69113d47dbfcbdaa453bac759ff17afb943e59f3985ad35ff1b)
(k 6 9 0x749cf1d1cb4f16a738e786bacb6872d5e161ceeb23aff8b9612e35723a4cbfc72aae514ffb3c5e820a29ff7127b94768396db21a0bac5857d5c9d63031122b417fc5ebf93))
(k 4 5 0x5baec3dd4a3d4cf5dd3c22eb953885d5d3eeb)))))
(br 173
(br 121
(k 6 9 0x2ec544838c96723b194fbac2df1d0de41d1632f71d64d86755d9e3d494c747ab4411d429bcbe18506b95b872ac4a69728d2429d04d97e9e5368a1ca205eab9a0c754ed3)
(br 125
(k 5 7 0x57d86f7186234c369a9c669933987bbb4cd252f5a782fb1c88bdd86a3)
(k 7 12 0x51b7c1cf4f72955039bd56b6f5bb4c928a0b9dbe232734f8bb4a45c4e18c9ceb9538a8d043ac644654e4453f5f10da8b061fc3babf7b0e531e0c3e11da8a17411413fd7c57e1b73b7b9d4614ee70a7af85194f0d739541dd4657ca0d5d3ec1037b44a78cbdd86504afa8c37886af4ee569251293bc357247525193414db9c2e45a8b546a9b0d8894d4363a1eb1d2bf0d94a9da6eb)))
(br 167
(br 141
(k 6 8 0x13e27dc3414643f8ff8c8a94644f946c923d7c1c2f99285ed463d4ff556495f556326f15f7a82537b7aade162027aa8dfed3)
(k 7 12 0x37cd327c5670e57e8a1becd064b1e52f5b68b8ca4afd1448517b7d3572a30b95194e3963a23b193ec69a9c32519419177d94120c1fe82fb4f8c7141a2a0d4ea50e31db45a0d545c8e37c8b927d198eaeee70328207a9728372dcd761d30d0b9518ff3b957678505ea45d736f5bb95a62e4c328dbf0b))
(k 5 8 0x5b5831a75f0b929dc2474f53ac4a54ec364894a9da7730d3bd973a696134c2e63a90dce830b))))
(br 141
(br 165
(br 167
(br 82
(k 7 10 0x51c1481829c2c7f46566a10e65460613e7307e7f59b24544b6aa2b5b8892c2c5985bc861705ac903217210b5b69ff71a0890d04b1c16be330c5126b98282b51db9a4c8cacd4213e93172a31beb35a91c474ea538e6216b73d8828a78eba4f92b22b3058ebd4fed3)
(k 7 12 0x7ac2c3fe82504b79eb1d5a8475eab723aa769b44a0873050b3e3a5f13e1fd46530feb30776796e6f91d0b3b8a1aed23af53fcfe475a83e59a29deab30f5629de1fd663364867ba486917a0a3ab923af50f53fbfda6bb))
(br 187
(br 89
(k 6 9 0x1254c4fea50fe0df0550824c7b5d9fc6f5aae4202cf0dedf3d9655e5314f4fee11311db6f3f93e33432702e1778929ec37b2408cde3dad48bb4d9e73)
(br 101
(k 6 9 0x9f02b9cd9ea30476e2cfb981dd6affa9a4caa8d1126ed8c851c154223251b3c3e5267f5a91c1eb0d12653cc59258e0a37c7ac350521a1c33d828a0aa7058ca87023fc7cad5a21f27fd347fd4eaa6f)
(br 41
(k 6 9 0xb9172a987391d7a92da6a7042ee2c1aed26df24a29da62d466b9c1eb555a81de62cd73d4c8b9ead351bbc39d76554a6de517518b91723d542a3698e9126192a7b7de43d6f3312f21dea7b7d56a6ff)
(k 7 11 0x11c29dfe67a8c23acf518cf53c0c6785ca2ecf4987a9bc22ecf7497d4ed30d319a69a9c963dc68be498dc4be0f553b4c708b929c962fa8dde294a70e7538c529d265f05a9a6734987c84949ab4b9076ae663712f8b90a998c754ecf0f5538cf1eaa751bbc4773))))
(br 175
(k 7 10 0xb6be4a4c141fc6796e1f2da2f305319a26fb19cc8294d98bfc1dab5415721466f04720b81499fdc25b4b6e4c496f21bedb8719e3f9790f53fb243f9f39acc1c2d3b6859b84ffb08bb20acf0ee59a7cb699a70a625f161b29464c5a6ff908668f5868f91bcd3599452f9ff614c6e38b)
(br 183
(k 7 10 0x126d30cf518f933da7830b0c5ee60a6e7196cfc18f907176b3c2e63a2cec317c59cc2dce61515cb9d461dc7f0feb71ce9345ee619ea3070a4ca3829bc2b8de498679bce7536583d85a95cfee10fe8ec5c648a8a2ecf379cd67631261dc93698a71464c5a78b1d82e5ced30d33b84156ab973a8c10546099208cdbca8ea6a7298678f511b0537a4c5aa6250a8d96ff)
(k 5 6 0x20b71282e1282ff10b166cf39d645e6e633ca0de56763)))))
(br 167
(br 105
(br 63
(br 185
(k 6 8 0x173012161729d82a1a142a78eba45cbbca9a1a2969a2aaa6d4e524a4b75de3a284b30d15097e16f5)
(k 7 12 0xa720214af5688a516e2298ef5539ac949de1df7f39acc072c5ed2a0aeca633c23af568adc3a54a4a5eaa73585b8b74e92945d4e7723a54dea3f59e4c495011ead135874a9447505bb959406bef55387751853a14528b4c76265159deca69619285be2f598e80e6f9a6bd41d272c757242dea2e43be3aa17faec7c9eb29b4842e9a94bd41434d7abfeaa05bd35ea6b21b514a6bf8b))
(br 99
(k 6 9 0xad37a8c2583884e912528b8a52344e85074c7522cf358f51870509d82a3b13105475d32937a9c508539ad4a1bc749ea7f9ae5293)
(br 39
(k 6 9 0xf50f51a2b949a8c5982a4bb68dcca30b92ce166f7aadc94821a857228c61a1408d5bbd50a6b0ad3d5463d50a932f8b930cdea7)
(k 7 10 0x13a264913b8b51666f518ad0ec7cdcc70972770ff569ad26cf1f2b70913587cc744167a9489330ae4eea70611d8770ee2fa4c3d8e137a8d9e1dc599bd6e0d65f053619bc1863d43b4997cee186e93d4dea3538166a337b3c3bd0a3d4be0a6270489ac7eef3b861be425aa6f537a9c3f6f))))
(br 55
(k 7 12 0x85a7c5ca9c5b8dc5c96f6f24a72870c94d18e9fc7f94d0eda6d561719050a4d8e29af5948e52162c35394bd4a68a767be6aac904eb0ccd2e64f6e2b97b9f242d5f0a766a3b737a853bd56642dd2524bca52acdec53a33531ea31f5923353508a9b1dd373898a68a7a9b0c61a4c54e16f50b1c05ea1c6cd1d2639c6c3bd8322a97ade4bdca6a75f0e9a9829e02f96685bc2d5314f217adceab05)
(br 175
(k 7 12 0x1d25358a24c95126cbaac145e55103fb1b01a68b366a952982a84505da24b4124b05a885bbb449c1652b511a0c6c069ac51864058b550cd30cb78082438d80d344fb354a94a860a282ed2824960b510b7a0ca56a1c779050966cd82d4430c7f7aca59247)
(k 7 11 0x11d27c42dbe37c9f5c862db525709642ecb77793e0e185bbcfe851c24044fa4e17190b727c5b964c7629135c82a2b342d8d1319f295a827c59a14c7b1951aca943a59f2907f31dea3d59b5550c141eea31eabb3f93e3dc3e4f6cf1413fa7d0a142e32b58ec9))))
(br 175
(br 89
(k 6 8 0x131105bcb8434e62203611a6a5708c9192cf1ea0f6cd679bec6731261056fa4c1eaa982a9cdec323219234e8b559484f076670a1539fc334de1fec2df192708b0b843b52b1952867aaa7e0aeb)
(k 7 10 0x4043b9cc20a6f24c234fe1fc7649b4d4eeb141414e624dfe2e6aa89370d0449bfc8e0f5aadbc4c4ce19aa7b7d8c9889350491b19cc4a5ee2626708d25a8d4ec3082d55eaff37b2c3ac7a85ac15d6a76983160a73a7ce638419656b859e414e74f9cc13cde3b460c153eeb0a734ce78a94182bfd266b))
(br 183
(k 7 12 0xeb1ea2e64b082ddd8a5056e6b75a9ccf23a4a5d6ef0d6ff0933b905126ef1a221a3b0ff4994d727f518b93bd6e2aa8282b8c53bd4526df1ca8a9155e8771ae0aff09607162bada63fceb519fd4ee71ce0a7aa8cd89c14e72def6435055049890589dcea22e468d245b8f53ff0e525cf558594918616e6b1d6b385d5434498b9e937118782aab3d699131ce0e939ca6a353bfe326f)
(br 191
(k 7 11 0xfe2cd9e73068a4acf49c4c3f86b1c282a4d3eeb1f24a4f977859bac7a9ff87859551d725092c55de85ad6820e70b05ac4ea21554fbae17738284f99f0b0a085e99d6aef8abfc898ff1867fd5463c4f0f058c9bc29dde2ccff67b4c284a60fea1314d6344b951882b0cef20a9f13e7f0a620a3bb1586df4987fa8c759fc324c549b7d4ee7)
(k 7 12 0x1153f8b327d9216f0b8cbbc3b5155a8e16488ea4e26cf058e33059e9191fe14ecf898df85c16c242c8299acf0599470b669eaef2164163242deaffaa8b92aac914d192cf85c643dd0b6f866acd1367c16e66f0ff14f79678539ac1326b5392dded31fe3be1629cef14e7f886a631577dc5321de4641fcdf157fa9c2e5470b5e90b0fe6fa9e0ae7))))))
(br 139
(br 165
(br 142
(br 127
(k 5 7 0x16aa32323f69259c82d26a23967aa115a5454e72c347e88b29e324667ae9)
(br 167
(k 7 11 0x20a9c2ddd2599cc162835096610657062a95fa7f20839d67493aa8c294b714617d26e7728b8cf7163a45b850a8cdee5b7ae439eeeb1921167719e8e50536289d232d359a9c508d31a77159d26df450a324dcf0d10da88a518a74bf6dec7)
(k 7 10 0x5c94dce3ccd317c435a6eb53cf4608b320b0d759891d24156785b190d0a329da6e90eb53a0cb3bbd245155a728b5768a4b4cc727ab974b3c8ca063a67a24c63a8cbe2e52502d572a386adf6d146434b9b7d9ec608ca4d665bc315235151c35d6df)))
(k 7 11 0x2f279888dbec639d3a5845c6df4f72d1457ec25854d8c97da485c6c267851b9e9eb9858a7b9e0305062d6473ab2bdb0c545ecff586e20d35d85ca9c83bba342cd762e48a9cb715354ab129e2cdd6e7afcf473a1654486e0dbe0fb58e1787143776790d085b9cd35ce0d51a7875b7ca8872c05734fa0876c553d105769cf4f16610d64d656273b34a2852ae47eb1e820d352ae4c758b86bf25))
(br 129
(k 5 9 0x708b938c5cb4c89951489bc9e1721d2b9a0b4cfea72327db3c7e88e9fb518c8e37d87ea9da6c7)
(br 177
(k 6 8 0x11d1a6bb10d39d0623273a0d762e41acfee91d2cf0dee769c2c20c304bf6f0dee3119416de7e8fd94a2d8efb)
(k 7 11 0x1c61c76f3792910552dbd16c7040ae70639d762e4cf1461cf1d7e87082dcfe9d8ebf6e76f0b951841a8d9e2e47ea0ae95bdeda70b11d03f60b7b50a0c416f773639050929254e3a4ff4118e31d2953dcc020a9dcb7d14f738edbc63831c9d53dbe3a17631c5c8b974dbd4f1d7291990deda713))))
(br 148
(k 5 8 0xb6d063a474cddb43069db6ae7557ab4c7a8ef649518284e9169b17b45905a8a9dcedf)
(br 142
(k 7 12 0x40c5db7c5ec2860a8bc3951466066f1c21c2df40d6a394c71665becedf1cb038c85cd9c29c8bbda8410d66df82a0ca294e26cbdacc3fe0aa76fb9c81876639052ae13db4aa6f771a28d12b633d52a17f81ea852754f770a17f98f7110a074a6d3a1bd72185c1a9d0b491693f874a6cde2fb5125842b1cbf7bbb8c756cad850ae706a7b8b96ded3)
(k 6 10 0x1f25cb4ca89a66fc140adbd4e7bdc15be81d4cb38c769885e1dbe81d0442eaa1cedf13d7cc0ea65b41a6f985c968321))))))))
(br 152
(br 165
(br 145
(br 77
(br 123
(k 7 9 0x27cb8d9c31ee234efa58545abb3c538a78088ebb59f6f2026784f33cde0e66f2e24f4f85ccf48498592c041f4d576b94536122d3835264b633b8a2d2571abd7c18d8e24b012ae92c75a659caba0209f6f539bcb7cd837b3409a6f39adc5c95ac7419672e35f08d398a67510163a653f1f)
(br 129
(k 7 10 0x1db771daaba9c3fe7c639c20c9a8a7cfe31ca8ddc34cfe31d3f8353d3c424ed1d431d974d5f89d17c6991608c3b51663b18a893c31a2d06bf53901192545cea31625e8f631d32d307e37857638750ea5e9c463a657e833fdbc5f94d4f827925699c4b70a9deeae5457b0fe27e6edea74e8a0b944754e9d23a729c57224af93b58f1f)
(k 7 12 0xd31ea80a9c5c91d7490d778266ee436e223b83b1a9ccf6988eba4f963d3cb784f4e85e8bd73d3e1a13c405de3bc8e953809fca7b7d05250fe5399f4f6982319f67072afe822fddb6f2a6bd8aabb6dea7e746797e8083fc04a719e83b7d5d8efd0fe29c7fa7864a9c5e96e838f8bdc7c1d34d3b6a69d6794d29a29edf6310d7ab242f57e67b944957a24454e9a7f0fe736ac05a709)))
(br 147
(br 158
(k 7 11 0x3b4b12c658eeeb3bbcdf2365ed7159dfa37c50bb61a911418c837d06ed86ae41bf778dac21077737d4fb182e53e3cd4e5dd7721083c9dc6bfab0d53dca0aaa79a74fe2e36957c869216a8ed4e302d5a68f72aa505e69db096305db7eef718dbd4536c62fb63086a379bbcdc69e17d3b5417790d30a61637716fd8cb897177da6ee1da7ec3486dc6bf9d)
(k 7 11 0x1daa760c3c98b710eda88b5b8ab45b8f541aec1ea99b1b062e61615f5c9ab63394f9a8e146f883768eda497da8d545dc53ad233ca109f60afeaeedbc833a836fdde17450bde16be307570bf72d7c2e61367bc8b1d4c77d9cc1d7dee2c69d05f94c5fa0c7e950edb1ae6161cb5f0cf4372f6359ea34d))
(br 57
(br 89
(k 7 11 0x404688a5a7a24991de92a163b901162913fbf486858afccfa6c247c8cf6895919f1da78a139dfa1fd1f16255ea6cf84a8c7c9a21eacf27e9e12a92d150d7e96f5dc16a7f4f8b167d3e12bb2e233f16ab97d1253fde43fe2c678ed3fe5ebe2be5da7cefbb83b59eb91095fc045f96e1423b4b53a8fcfeefb7c6c57cfe5bd9e1a6cf5bc1f8648fd3e1fc6f5fc587f27eeef7)
(br 65
(k 7 11 0xef1555e481e16a7971ee4252254c5e67b991da1767f84a472e2e42fdaabb31c4fbdf075f070afe821fc84a06bf1dacf5c8fd3dddf6f1a21dc15d7e67aec70b1dfa19f670c7b3c7c5c8ed8e85f96f4da0dbe079f10916e15a4f24b574fbdebe3ddde424819d4e15fddc7c8ef7a8b919ebb848770fe67aecc77e96f1e6c727e074f)
(k 7 12 0xcf19ebf046b3d1f172bf6385cace24a5fafa85ee9f11b4c8af8cf60a94ee5b8c70b9b3a36774f85c9fc1fe9e2351f2fd8e9f2062b4ef678649555ab145aae4fea3c58ec0e58fbdca7bcd6e172e7091378fe0b9b7b9e161bd0b1ff062dc7f4cd3c5bc7c39e02ef5195711b3deeeef2a61a2f7b3c7c8fa1625473ae4c7c18c50fd3fc253279d3d3e53)))
(br 167
(br 17
(k 7 10 0xb315f538df0a7279be245764b599dc4f89f192995380c53c97d1aa7638df07e4ca9c9f5d9ec5dd4e2ee9f084b549dbba9dbe06fd7d4ed55d83e4bb66ab47ea9d8e8319e33d7638467c6c77abe9d17ad5538e13f4d31763a59f515bd8e8b)
(br 47
(k 7 10 0xef1cafd2de3bcbb2dcca1ec5bb84ae8314e5d8a71de7e8a768e2d463b28a5c67a8e8a727e06b911d749f229cbba0c799c2234496ef5521a8e977474aa79a8a8e063e441b7c29ccbbc8cf34c8a6fa9430653a8596e17eb1c5d8818d33ba8f161713bddc53dbca614e378573fa8c53a2d971b)
(br 27
(k 7 12 0x2be7f07990d4e7b0df3bd4e16ea73f84cb9ceea30df538c720279a9d1609d678952b9fc771de3bd6a5c98e6f51b2c518b70e12b96ea33f884a44638b7b25bea73d8b7a9c5b9fd165302792cfa32437ca637c96913b8bb1925da646f96e913d879a7434dfa3e47cb24a18da44feb321a7e90315f3f50376903799fcef5396e57c659725d8a5599fc819de2f5faa76f81bd6ecb1be5dae58e83)
(k 7 11 0x16f3fa9caf9a629ceebb0fe2347f5382ba9c7f51e2c23627ca1325be7f5385393edf458df14eab98e6f0e1aba3e7f5194c6f8df5d8994f8a712aa33785393c33c56df122bb3bacc908b93089929d0d278f93f58e1665ebf4779eb216f89f5dc1727f51dbe0683))))
(br 47
(br 187
(k 7 11 0x528f4df3cb1cf6a70c77b95f53a2c566f21be5fb1dfa08cc77b86fa9c405dea327e3653046a946fb858e0992a2c753b7c116df3d8c2d06eb6f8186fb8429cc645c3453983778992e457b78a71927f2e4c7afe143f94e2dc7695f7aa9edf718db2c3bdbe0af6f818bf2066f95c514a0dd70a3b4e5bcdbd72544769c22dcff03125afbdd8e83)
(br 197
(k 7 10 0xf75c85469b25146495ef1f63d9c494ed638fd3dd451eef31da2e64ae5589254343f464a964ac77cd7c2e4cb3d8fd1be4743fc6dda630f719279638fe7b53829e36475727f14a34d72770fe5b8de530ae15cfe24463a34decb5186fd343dd8e2023b63acf5388c56a0272b2d176f)
(k 6 9 0xed3e6361daa763d7c5b91610d3f8ed63a9c3d4c7468b95fa2cc633c159bc4688cdc4cf3495d476f19e7b8ef8687eb3d8e2e43df0a92b1ebe2fcef19ac72067bae6de83)))
(br 37
(br 187
(k 7 12 0x27491278df13ac73da9c0ed56d7c8eaf54e8b0b9518990cd7eaf54e092c6cfe3cd16a70b8b9e36a37788b1fac75f85ca8c5194e630fe3f4c953af5be53026576df1bebf17237d329f3d8a709f4ea8cdf37827450a454edf3bacc3d6aa1bea50d577bd6f20ed8cb7e1207fafae4b31de51525afa9c638cd4ca7dee3ccb7c660683)
(k 6 8 0x13adf09f3d8eef7092d44a98a786bf5be0ff530a7a9ae5ee30aed185a8c943864b7963a0c425765f8d328cde2ec5d8f75cb7cee2cc1fe0613ab96fafca30fd639ee464b8abef72e2fd6fa9d076f))
(br 65
(k 7 12 0x425030b77bbbc6383a6e27095f3e3ddde5443b54f033ddbf7701fa49a089d7695d8e15d765043f612e9057b094eed3f9de0fe5f95535553538fc1c250a9cf6212b92e2a75295c5c9bdbf6f06aa95fa1fcb703b6a6d53f8ed3546ad4dbea77b829aa4b554e51874a9cb95d9fc31afc538bba890d0ff25bcb7e135f)
(k 6 10 0xdf2fcfe1dadf53ddc3254e45876a9c396068b318571726f51dbc3e8cf37c2de636fa44ee12a28522df3d870b242dcc6284ae2df09868a15ca4412280c6c3dbdc33ea3091e8916fa74feb3))))))))
(br 147
(br 160
(br 184
(k 7 9 0xb9b3c2d1f2163bf062179f1ea72e64ab953bbe36f23945bdac7cd5c1a6ffa297d84d9e3f4d302395f2332d53fe3253ca7bf6373d2a65f6c67a853b542b5eac71aaef798b3e7e16354abe34fd2bf3d0d3326be5f27b675f5ff15)
(k 7 12 0x1aaa769bcc1236ba6829abf70a5412b4d70c95ca495e6f92ee1e7691e75fc28bbb1c60ed37d15f7cc6e4b4924a8a875c571a07697a3f4edc6a0e4b79070c96f37757ec607349de4ff125614bd0bf31f2f4db5c7c4954dbcd7dcb532f222b53be8498a69cc70b1d077902b5071f5b839a4d7e6505fa4cbdbca9ed304eb85f2b37282e736495c37d536c61ff1512a5ca7c3be7a27e2abb1ca4fbdde767))
(br 136
(br 105
(k 6 9 0x24c29d1fc58ec3d8eeb322a92a0c11aa7728ad19eef15aa78adc44968a2fc67aced6093b5c54778cfb5abf25be8bcb969b67068bfe170d)
(br 95
(k 6 7 0x3e69b710837589d3f8afc7ce643706b32aa22a5ae8b710ed8fd55821da53a0ceb22a3b5258f9cdcb53)
(br 100
(k 5 8 0xa9a7c8aa9c335aab310d59a9a196df3bc51bfea63317d1977b54cc7928ff8a8f93de1a83)
(k 7 14 0x51447e8a832c65c62a92a8a60c59d7286d8e9a0fe1da7f49868a7470ae5469fa9884d4c23ea31cc5554d848ec6f94653a987d2e567711723987bd4d676314d0e659dc6c6bb2f28fb946613f6b57caf8cf1d69f0a93aed65759decaaac7671ca1db455c9fe304f70bda28ffa68061b71073728ef17aa72dc9f3e87f1c2df49d4d06b5))))
(br 133
(k 7 11 0x2fe4b610ed418cf17f25bed543e507630bf648649ed6624adf07a946233eb3c3e6d61bdbe3e4ed3fafd0777161be820d7eed083d099934f2f7daa8ccdac30a9f6096793b8d9cb885cb561a554fd4841c2bfb1c364a8f94f58c419533852667dde935905faccd3b58d3b085a96b7ab4c33da659f229517959e1ab9b88ed46c499063d636bf34eaa176434b992a0c92972cf1f62fc5fd4cb916b0d41b7ec74d)
(br 166
(br 121
(k 6 8 0x4946a9ff090cf729a23fcd5848f91067cb3cef92b4cb597b486befb0a8b1dda2a2ff6a8c727aa8b573b19)
(k 7 11 0x7ab1c17f517ac342cc3f8e6bfa98122df59e16360b1a8afce11be5fa461a324bb16ab3166af86aace3e9f16623eb38db3f469519217f1f39963109649cb1f7a823e734ab95c32513d5d93d64bbc72ae22af71518ad324a886ab9572931ca3d45f8f5679ee7a3d4e57ca0da639427ecec5c7ea6ff))
(k 6 9 0x167b58e5bc91f21a29cb5d562ac9be9931eb4513270afa324b52f2bf3a88fa7c60a12a32f293b3c56e23fcbf324a89df8551458433efac98fc95f353)))))
(br 143
(br 127
(br 105
(k 6 9 0x10909d2bd9c7283cc568226612490995f95f14cfebb0fb728b5027a0d6af5678729ddcea30d2354739a4fe04f3cb3ce7378b518ee13d8728e784d4c37d073666c84d5c1249e2bafc8ab1d069b)
(k 7 9 0x29ca8a16bf1418ab1c859098c8b3d36a2bb0e1b98fb2ce9f070dbd4e5bdf657c53b862a8363d4c132abdc6821eb4118ee5af8466e341167a8a334db994d29b5fc18e51ea72dbc456e21f32172ad429b6f8d933410e5af901abc26a6a3))
(br 167
(k 6 9 0x1a71b0b9516be2e35f84c44396ea0b5ace36e1c698d2eae5237719e8b8d7e8b412e2ac8386eaa72b2b90f5bab1c6393a385064fdae071d)
(br 77
(br 169
(k 7 11 0xa2dbc5a9be07f41dad6f1ca92d7d8ef90b55c85fbb43ecbf398c91936b17f5541b958e17da0a4a749f7112df1d69c543e53a0cf27b94fa809930e553c45a639d01325bf0929a928e5708b7d348093ac77c92565d71141a695192d9c182dfce941a6dbe3b03)
(k 7 10 0x326e204f31cc6e5a0d7c33df242e422dcb7b9d7242c0c6e5a0c558f832822e42653ed537ed60f7728d51db45b89cc3944fdc4e711af87ca82e516e5fdbc73860a7dd63edeeb901d9bd3ed5c1accaf8396bf670b9738e72f5ab71888aba4b838eb4c3ed8e0b6a75caeda08bf19aa71da62eaeb91ea76b1e3b03))
(br 117
(k 7 13 0x27c2cee20fe4face235f1c259e228594d05fd9e235fa28b303d6168e9bc1d4b51ce9a5e95d06bf0a1a08e12f63aa7b7a745a919729ce39cdf28b718885c6cf4585ae44654e4656b4f9a62d450532e72228ea9c2be838ca7d66d5)
(k 7 10 0x14b5f0f6b7111afa9c53c0cac8f9193410fb2dd1359b79154443b58e5cb96bea3070e668228375476b239473a32a3b784fc7521ab84fc24908c7c9b942de22d3af8f70bfb6ace7f1da31dca5a9cea32061f6f7888f78ea7ea614ca32cc8ea428329a0b35bdbe370b10b9088e98eb78185357f1b59daf3e73)))))
(br 167
(k 7 10 0x2cee60ad2cdfacf69c2c42d9e5adc216e59b8490ddcb7859dbed63d4769eeb985dc56a16ee10a9b88a70be53aa6eecf69c74475c2386d61c2e50b9c2e4a8eb2477901495f2d3c28e10fd85c9470c7692216d30ed7c8e542da7451c242da71d034d679b153a3b5cf6e341)
(br 187
(br 127
(k 7 8 0x1bd6b4d0b5a6a8373171a68e5848bcd3541b9a8c282e72986797d26282775cc84a825351b4c639464f837a4d4e1ea33ce619a8c554a8c756a936585354e84901199a6dbe82a323a808fd5348a9fae14fa4ca753)
(br 47
(k 6 9 0xd30df57f0a37d5fb8d0440dda22dbf1d08e9ed4e498b51a616aad7ce14a691d76dc59f730a6aedbe3bd4614a51bbda6531855c4e116af9a08b8ad45ab7e3acb)
(br 57
(k 7 11 0x51b9c395661796586f59bb6e216ecb07f37acdf35f0bb698a32cea640428c6493eb3b18b380d4c298b1bf5f2166bb385db71a08a6aa6a32ce16ef02e56a69a4cee2a23b56b1d6589923a7c9bc3b41fccaabbe4deb51f28eb4d66cf)
(k 6 9 0x29c216a8e14b8c756acf19e38470922f90b567c74decb12233c3fbe5924741bdbf735aacc475a6045ae5de8ea9d462d4d329ee614e29dded31ce1bc1d5727f77a8ca64b))))
(br 175
(k 6 9 0x171092de6a651515b8bb4385a62f2b783dc069ab32de80945b8880b4e9b8b398b5146459cc1fcde1dc6eb3b1be48a8930fed3a68c940596ff)
(br 183
(br 127
(k 7 9 0x5fd340fe8c97f21a6dcca0a8c3bc761717e8a5a6de4a65258b171a683e6f2bfa08ed263e4b89df4151b4c3969ac685f9d72a29c498bf39b2f560fdc2d3417e75aae544757e29aa3538a32329365eac39ca6a9c3f9c2405334151e8c5e09923ab53ba8c37d5a192b51c34151b2c8eaf23a9795194f3753)
(k 7 10 0x76c741cb4dc291d535534117e768bf3b63a3843e69aa9a08571a633d66bbb5828ca634d667f166cf858bf05fc2576cf2aa77996b717239ddb1d161c28649fcbf2dc64aed5341c59cc0e651ad48e91d53b9cfe2dc739792e57e93b99530735f8bf2de820b537a4c378b6e374e73a9be59630adf23a3b99e475c27f5e46789ec757e7307f3de3a1c27f17f817c8c90b5679bcbf39d4d6763))
(k 6 8 0xbad3541282ef0d3599414757e5e45fdcc535465fd045fc77079f2d62d73d21371a698b1f373a08c682d5c38d8adcea6ff))))))))
(br 167
(br 145
(br 147
(br 162
(br 197
(k 7 9 0x1eccb05ab94fe698ef2b4e539acc666165c6de2e2c733d5a3bde6a32de34ee20ed3d6368d05b9bdead3568afd446287c9bcb77ab4de6a72f24f431e378db885c942916796907e8f3618ddc61618a6b2cb031e7510bee16aa4f565b8c6d4e9f)
(k 7 10 0x5a4e51a7aa9cb6f06fca6ae1bf571761e641aef3f651423cc3d5e66f69835c6d7769bf856a9cb893a56a8c29d6e58aeedf9b2be718151a4df6bef30fe21a7cd7c79d95a657c9f086ad8ddfd4e1a6a72fa90869a9d21a9d5441b96df93))
(br 183
(k 7 11 0x192cb28c2c6ed518fe58cdec7048aec3da8cbe5c4ed13af51ea3f90618a9954c7a8fd61dc6aa9102627506638f56989d51ab4dea70d615a572e5060ae73165ab9967f5983fb2d463d4c71622c64ea0cdea353b3c484e5a69219e87f1a62ee1aa77c90d1aaaaa9c2e2a13fb2dfa1427f0e586a0c106a32ecd210691212bb3fa9c41b2deab7)
(br 177
(br 106
(k 7 11 0x1daa7048ca7275f046aef3a54cbbcd8949af276512963e9b67079d94066799fcd79318f8f5398f5ddf45365248486da67a2523cd76908b584e16cb7f0a4adc5d83b2d4a139a7c798218fe8d5d86f16e5d8eda6a73586f09f2b9ccbb0e54e815a847b2b9611d9fd6783)
(br 62
(br 193
(k 7 9 0xc7213853d430aa7c6ca45c8ed638594fe76d26534d0b8a9e533d056be56a3b5ca16285aec538a32ed3e3b19e284b30992cc72834f9cdea212bfe141e53e3d52953e4c53afe1921929f39dfc5387a9e53f934ce36cb0d)
(k 7 12 0x5c637790f9b2965a99290fd426364f484d961b71a6e14a998da68b8c273b7d094d94296cb7909d0433ccfe9f2b4d610c7f17b0341df54f93129a687ac3494d4c7a9f64367b65b49650bb8dcf6e206f5193ecf0c741aec1ac86a8eca7484190cbb10d2a93a3b9ea9efb8f0535230d4f8525eab72c286a7e1637c2b90d35a7d762e49e8f52eecb0d18586a93292525d95c57c5e93365c2c6d4f7f))
(br 84
(k 5 7 0x4a57f1fb7d050bf6534d0b8bd4b8be65229c19e57c7dc47e9be373d)
(br 40
(k 7 9 0x1ea6767b8d5e42e61614e992aa83948bb2e286e367b7d11a3b5297aace2b44696aa7a89532fb5115a54ddb29aa886dc57d0fd3e71f299e87f0ff7d11b4367b7110d53a538f21a10d589fe537f10d0c7afbb43bca56221a9f85e0e9b85)
(k 7 9 0x18e3f87b419611730d3ca7c29d2a1ad22d30752063fa7506424599bd32164a71329f4aad4639831a46f1967f5b83597c7a9833cebe7f0fe1fc43419bd4e3a45ca44536363d6c23787ea558e9917263bcd3e8d)))))
(br 180
(k 7 10 0x7a9fa94ab441aecb88ed5de140a7568a776ca6a62b461bb6e3551c6778ad254b52a68d8994a9f4c2976d57684a636ad25242593cfa642531b5688da537f64f3e7d086e16525db55eb651292e2a134c27e3686aeefe5c446ee2fd0f52c59e5c54f29c58799fc8192986a9f273d)
(k 6 10 0x5c45e70660ee34d1111e71e29d21bf8f307ac854f7fc98e5103868ed5c833e1ad30c93ccf309539f490b5707652f24f555be9655e4aadf71664c234799e58e7d176d52ca595cb0d2fab3cf70751)))))
(br 141
(br 70
(br 93
(k 6 8 0xe31c61de02b704c9ac7aa8c7eabee325a9c76b3c0d1399dc7612c4c9fc1d9cdc61c421a129904faf95fb98c52c357b19ccd69f)
(br 183
(k 6 9 0xcb19a530de5a8cb5897d9ea32325186b32c314d665bbd160d671a84c52e4cb3fadc22ed33591745834deaad40422d9f1dbc8519bd863d433d92354f54882c7ab441ed463fbf552a7)
(k 7 11 0xaba7c6794ea30ef6784893ea7278cfaba2c2bef907b53bb6a2c7065bd4fe688404f5a694d8ea94157a2dc5c655e02fdbc87a9faa70fd659fe7a3e4555f2cd476a2a902d5326b4f848a7c246e665a8d9e13a711ec17cf6a30f5519fc7cb4d4f03)))
(br 105
(k 6 9 0x67a8c0fefd80adc358b8bf6028ea9c5b9cc518991126f53aa4b7b162c4f9bfc0c5b99e33cb31d22ddea5c5fa6b3f8132f53fa9f26bb)
(br 90
(k 7 11 0xb71165eb3c0a3449165f538a316e8b325de3b428c8b8ebbd9f6f2ee70d5c18a893b805f5daa4f6895387c8fa954fb7c8e8b327dbe81a5240c7c932648a765bd6aa1eac9394548f564d8481c2453ac54a2ef511db5f0b3858f9a89a4314a77aadd767f)
(br 80
(br 180
(k 7 10 0x3bc298def511d77a2c8e9fc5987f5b9cc6881d4c93ebd6524a4d516ee17eaa4708a70f29f7684ca7ddedf23219ea370899385fb030f616e7b1987b5187a97ccf1184889f3993d661fa76c245c44f9cebef535853bf5c6bb)
(br 60
(k 7 9 0x4653e13eb153a2c3f516c71fa3f5da3b6a3030f938d8e1327d27c9e0cca31ac3b8d67192cfebb2a21de70891cfe357521b513eb7c8e8ee2ecb31767f6f86b2cc70a8d9e14a911da7e9fc3d88b11bbd4e24451b047e8f95d9fd6f6f)
(br 0
(br 72
(k 6 10 0x1635da7c76b7c538ed3e6e6b78769fb45b88ed3bc31b63a9dbc5654b711fca44a5ab170a57289f76b3c7187b5b87e9db610f62dce7095983d652b733d461dc5f1595b959a68612c753b89cd3e75)
(k 7 10 0x1f4f54a42ccbb3f839a7ca89feae30c52b3d4e1644f8a52e4fe75384f6951764f87f328cf27eae33d4e1763fa94518e675384f68905d9f433eae6f15a5d975621767707ea70c3809ca30576570bb29cbe31c653b9c64b529570fa52b3d3e2943e57729384f68b))
(k 6 9 0x1be7718e67a8c2ec29a44993b85db7cf6a712242ce6638afa449e1ac7331ec6a8aae9f151818b93994627c6f92c0a6a5629ed4e14adf1cd660389af260e291266e64f096314fd718d5767f))))
(k 6 8 0xef1f46f85f5da7c55cab9f4668ef628cf4aa453e7307cb1cdf3bd4e2c73d1de546be512653e7b1de818c5398f5518a9544294a6ef538ef2a56623af913253bd5767f)))))
(br 129
(br 168
(k 7 11 0x1cb0d137252aa3cc6593355a2be41f6ea18b63d55c2316c779c7421aad18f017e84c89d9eb34b1ade70bf5f22940aaa7b1d143f53a2b47c8f9cc8e13e70a8d63d55da0ccb1eaaa53163b7d11d6387d4f8ed13e638ed86e0d32234c2972a723a524fa19325c2b1de623af33941f51aed67d947e9ca8e872c75721f31d23afd638e54761b59)
(br 162
(k 6 11 0x434f33a4f50e53c8f52fa8faa4a9a436f196c7aab848f814ead73c344f99ee5b293d54a2e116cd1cf0d396df190cb3e8bfdc67a17aa32e2bb2c6beaa6d1a546798ecb14dc285d55b8bb8a9edefd)
(k 7 11 0x9b14d14ebd14e6fdbe1b191ea43632708c723ae1b1873c34528c7aab86df2114e19e53c34d61e67f1bd36434638c1dbe1b4d20263a947a99314f83b78ed63d55c20f92854f6f0183aaa9dc301cc89b041a74d3cca9edec72b2a6c35fb57)))
(br 144
(k 7 11 0x46577650bdb2dd4bb9d24346ad554f5116e2dc45b3d762a21ea84d16bebb3f91d1557cb347495f7c8f941aed8f631167091d56428c678eabbc1d96a3571d2708fb1c2f91f23a54e1c71d80d54396323a467c04e679638778835093273005f3ac3513753ca8c6a9ea31ca756a3a8b6f9172e48ec0474c2c52c65776f)
(br 132
(br 183
(k 7 10 0x52b9414e4da0ec6fd06fb1b340ed67ae5364056e7317103e9dc7e9fd23635985099214a5ebf5076353b7cb8971768bee15710835399e1bea13fd8dfa594b2dccbea2f930a7172753fe0ea2bb14d4da020ff0d17153bf45cb9426dfb01b18770fe0d67f5392d7633c3798e9529ab91725bc04e6d3)
(k 7 10 0xae20cdea733c4d9fc3e6ee436ca2caed5189f405fb571163b8836393e5cc59b3c3b15c5254e069b554e3b3592caf8d34370a5955fa484fb145ca0c4facf06166cf142b7b99ccfebb23e1fa835daa2434b8bf6ae1da2eb65b8c640a1a6e157107ce1542bb94bf43f70a5957d12948867a7d4f8586d46c6df))
(br 171
(k 6 8 0xa9132bb37c669a6565636f929142cd5dc3480867a6cbc8a9c1a7d8e11a770e3349869f191c1857639fd776710d4a6c65bd0d2c7296f92929b011cb83203630a72a6f21c6de8d638c71cc3faeda771)
(k 7 9 0x12927415353beae25c67a14b8554d7194d8c58d771766a6c77dc28b49dee9a9985394264e6d30a75d99529b8b63eac6fb9ee36f05e41473b857cd7c2ec5da370a3561b7db1831cbbaadf4be9cb0d59edf51)))))))
(br 141
(br 105
(br 83
(k 7 10 0x3f6dee50df5515281b3c2edfa49cbb7486f17649893aa9dc5be4e2b454c76d3530c917135ab64e1dc7f5dd7deb292022a4bb0d65d92dde203410be17d531d74c5c8e83f4e2916786a9fa9104b3faed321bcb7177291aa1093faedfa99a086b49c2dc8d3b8a694a4b3faeebef9)
(k 7 13 0x1ff6f0a111aec598a6a7a4a6d21fa629ac7ee2e82ff08d86a83175d9fc509721bc7ea3a5f1df27046ab4dea95187724a1a4bead1651dc7f8e9949bd5a475255c8ec0ed762dead2fdcc508938dcb79dc549226f569ad261f412ac91b9ec1a5767f099399767759b3c122ad378ff8f927142629ad26c71017291d4944889172acdf23451f17693a026925249e17451558081f301358bea15d9fdeab7))
(br 175
(k 6 8 0x72872dd4bad8df34d16584ad212729a2bb43f5fe5c43b465ab6a6b8a865319146254936393e3147ca02e31611ea595aaccfe2cc732a3551eb29166146a78b87ad4652cd0b37a9517cc9cdec9)
(k 7 11 0x1da295f2bb2066fb848e85993f1d7089f2a5511bf0baab243fd5a3dc59b7c949fec74a8ff29aed5cc64708f94755224c29a7ca3939270f585a4e1537ac9cff556486589e931523dd868b094da5451caf754a4e17f949ff53b7a8e32474a923a54a06e123a708f9253510f53fc2eaac91ee948e93dd528183de1b0b19272853ba6ab53b7c66e66f)))
(br 147
(br 125
(k 6 9 0x7aa8cafa16b3065e3c24652af9fcbfb1e2ba16a3b1b7c5bc8695537b8ec6c7183bd8568b33fe0ec65ec1ad8f6379816535b1c7c9ff0763a0886dfc39dec54547831ea5c96586d8e169f)
(br 105
(k 7 10 0x678494becf0dec7499854654e24ca71aa638d531e9a3545c54ef5949aec6f30b7d34de0cfb2d8ebe4343d55a6361b710435eb6909d7ad55225a40b753d163ef556e16535321a2ccbb7a8f5aa8f902faeed25ad7faabd56f0b)
(k 7 12 0x3cc930a77aa8c4f84993e7f28ea614e7f1eaa364d0412729a9862e535351c64b1842652f5a9828ea6f53cf360f585d8c29dca252c77ad4cb18f524b63a9e6c31b0bb183fa4c1fd6f67a98c6d8c31b4d494fe3b54753cdad68205f572b71caa721877c443dcdf2951d4e32830a093e83399695459227b7107f718dec9b19452536916528b1f8897194c641f393beaf223ef929b29bd929b4b26a75f)))
(k 7 11 0x1a618f838e85d4f627d077334e83030e134d1981d441715cbec0c74fb868303b98fb18da6b4cdf069dbe9af740ea7451f60fb9e8dfaadeea60fbb7d4dfe1f3251456fdbe17211a606a8a71aa6ba29fda6bbb19190b7d358efb909193ec4180ecbeb969a9c8c8569ac933a5a6515f6c714e18ae337b9e0717))))
(br 169
(br 147
(br 160
(br 170
(k 7 11 0xb3dac42c769a725b3df4cb997c5dc42f6fabbe3412917ecb76e16ce17edfb591f2548fa52cb25234e2aa7b8e4c0ed27dc38f0e35ec56fb632c6b382fddb678a8f516eed107678fe045a92338d4e1fea77287a8f53be9b951fe779dd06246bd1fae1ac98505fb84c310709be909c2d36cf6f)
(br 114
(k 7 12 0x18d049b86f25e6c7252de3d42fdfb797091f5e57b4501fd7e3fdc7570edafe06f203b70b675c57e7963423681925c6841c94f2bfbcd5cb8ad617f6b13a69a0c7c9a69128e063e16f850b7418def702fcff99bc87fc2d9edf4d)
(k 7 12 0x2f4b4c943e494bd7034d0e124aeb8ae345a87346d7e2fcd317e3d5a7855697d6482670b1f034dab498fb1797302b3af3570c0bd5936fa69230ed5fc54bc8b3c550b5fbf48a90b7e85fc55798d84abd5a6ada2dc42ddfa15abf76870a7efa6348adf4698ed5f97aafde64a057cfe65d7f296a8b7e8cf97ae041fb6fbed9cbe98fc6d869b63)))
(br 166
(br 145
(k 7 12 0x3d6f228ddacf37c3b6f221381cbace9f21a7e9715ec8c943852ca1aaa72cc53a0dee9f848a31ec488a112a3fad53e6b2e2c0ace0f2bf142911be42dd21c47f53a7f0a8376d8c94afa1ea76d970219f630edb183d53ea784d9476a535fbd88dbd4c31ea3d54f090a71d451d9d06edb7d547b833d962deb8b354f097ab2427448a7dda1967f07fb7adc1966767a7e12e5)
(k 7 10 0x61484be43e52ae517b5e47c9297ae07360e78129d2514f097298b585511be1978b84e052ac90e54a484bfd0642429dfe7faf95f10bca89d76e044e98629c72c86d676dbc1fc8385d8d7e4a43fe138121242d1174dbda755064dbc3f6df557f87697f635565319))
(br 162
(k 7 11 0x1113d55f17e1bc5bef357678f746dbe2fcafc6c3b6f3574fc8c8c857ccf4fbb646e52de94ad6394cedbd6b1ca3b444ddb6f4ec44889da75a370b0e918d4ebd6d618db7a744edaddb295f8949df6b495a6394b7bf44e91b518b8971afa9d0b14f6fc9bb64755)
(k 6 10 0x43515b8bfc3e6c63e5ca21a8a9f379495935f212ce892875a75dabf24ad3858ed94d54bc89f8481ea792b54e5ee4dda2b48487aafdda94d961a4242169d42529c9bb6ab23))))
(br 141
(br 160
(br 183
(k 7 12 0x1531523a8a9fa16efd91af45fa2ae111d9487eaf6fa39418b0b5fc7516e929a4748eb7e461923956b4d37bdc143195396e050b956e234b777850acdbf631c2c3918b31d650a9c75a3eb7698539ace51154c8a750b25ce3bc94ae4b6b8422ce629966eb070a3a72de526ff1165bb0d7f3d)
(br 171
(k 7 11 0x935fbf4534a6a7a9f2b51d7ea842fe9af9049bf57e3863f031294f4395c34d7ea3a4f45fbf470a460df975fc75161fe29cfdbcd35f24a480de64aa9045738759ac3acd6126e1bc8bcbf97fb1899386f2455f8bf1ca64b9e4b15)
(br 177
(k 6 9 0x54bbc3bce11c2a159b7ce709f548c68e150acdbe7388b31a3f6c21f2dfb68fd1967cdb7032907f59a160aedf49b857f7f28a5fc73aa525bc81ce91b6dfc5f8fd3269b81948bf0eb5f9ae2b5f)
(k 7 10 0x14d63c768699cf6b8a92917e73b7c7e9666fdc7263f4bd17f29c0dfcb58e717b8db68599bf931a74db8ddc129599296fdb41db1f59dc7261db2913e44cdf56c57035f0df5e8ff34c6fc8dc22f2e55152507fab70a3250189c56bf69))))
(br 162
(k 7 10 0x7c96314f7b2b6537f2535f2c6594e1555fe3a5632c6ad94c64949017c88aafc6b0eea37fb4c3946f9cabdb285fb552137ee20a35e85cbb6e377858afb95f258c37e26ad94b9cb887e95397bc8494a935dec63efabd859b7e5385af87793e819ac4f894aa45a8f750b7d6673bf87697ea72be7ba7d8637d5f2bef90929cd5b7d0df3bd7f28837d7b3d1466fc2cfa1fb7954dc6ef23)
(br 166
(k 7 9 0x30cff1fee5146679fe42652212f50e6f93fcfec91feaf8606ca94d7ec60fd61afc4a4e61ff0935b4c7cabe39435586f95fc86df552a2b18bf5545f8ff90ab47fb26df190ed0ed59e5f02067538e66bbdaae302ed1da848ed427020e6b31d71b551da166ed37a1385b78b32fc768c97bd7c3d57e3dc8b6fdbd8723)
(br 158
(k 7 11 0xc9192bd0d3bf867a537fb18c934c64bbd651a661dc4698ed67c7431ac2b261329b7d5414e386f2ad14ec9b7839ddb6f94c641cf0d07ea8702ed07b7099f79b1848c742d4e56785c9edc37906f519510df37a8566ed05ba9cdebc89122dbec3b796f064bd6df711dee119a29c2cce67fb7bb42856629cb35e8b370b7eef23)
(k 7 10 0x1031d725b1dfd5f0f9728ef8e88919e737edbc0eb92d8efe242bfb78f922a435f3791f325afb24b7a525fd6f8e9864246b0eea37fb4c15b6f2df157585bee2fd2de42cab8bf899d6e3157f82fca3af9d440d5a997c868c552594b9c9290313e3bce1599cefe4343d59b09496be1a77f06f66d7c8ebdd8723)))))
(br 143
(br 162
(br 114
(k 5 9 0x8cbdc5ed367b94d0754d8fb90b1cf739dbca924a2f4386ee730735b8f5b8a6e4703)
(k 7 11 0x1a75740c3b5235193e1db5740c88bdeee7311169a4281a6c0931569bfc55d8e48e063ec53647037b8639bf151f614ef5818c9bfe2ad32463ec769eb2339bdd5b712122fd21b789492953bd47a8a0ab62b6f69838441937118ab04355f662c25be49476853a65eb230f5494ad4dca607552aa425111c3550569ccb35b84eb86aa615031eb153cd05a60b339c5456b7dcf01))
(br 168
(k 6 8 0x2071d24639467b25f28ecf45ce461cac712372b4ede232356fb6f90837d46c324648cfb466de737b8e50c8b25eb2946420385b3901475861cb671cb6f4dc8e074d)
(k 7 10 0x11d0fb69a3a2b4bf7fcf46fa0631ca3063bfece5bb4efe2f232f0a9b1c2818a5555a73dc9d047f86fd54fb9e83edc23ed322125fd5472bee9af9039b969affb7c84a684f5ff155184f5f2c37b94d14239c25a61cb952072524a2fe9b7096f09bc0d7e134d919254a472c74a693d1cb1dc6b846055fa6c243797e0ff64a8ebe31c649be20e06c170c568357)))
(br 162
(br 114
(k 6 10 0xc73dc2f28b1076344c486f29b638638e73defe950feb939dbca917e2fc2fd367f3defe1722f536bfb785f9cd9f03)
(br 170
(k 7 9 0xef106df1bf3d067bf5be94d7cb8903768b89a13438d1c220cfe245bf91b1c0e537f1a61fadf8484ea9cb8bf476c443b54ee98189b32c6fc4d2119653c0d5a3f5211fa26612df212614679bf7db1c0d076f)
(br 177
(br 79
(k 6 8 0x4f42a437ddabdb3ef35719a3bce61dedf1193cc0eca4247eac49b67dfc15737bddda548c50b35099efd1420e6fd418fd7dbddbf5f)
(k 7 12 0xfd0f5c299af70e17e839bd606bf1793a5063ec6998efd4db3c3d5ee0de837e84aacc31dfa8339b7c698ed2f3410dea16f86296f1861437f59a0c50b2dfadf848a6e14cf3bc1068d679de7308d419660fea77db340fefd59820dfab37db7dee0bd4199767de42a27ede5bf770c883fa874329a68bfb28678869e53365bcdfcc683f48d3a6e39334214f51c7d370abc8d0d9579bfdbe0691))
(k 6 7 0xdf067c0ecab7b4caf97739bdc4858e6f8fd19f03698afafeb79cdee37c4f5bf772f65ee0630c737bdfc3149bb2886b1433d96fdbcd5d3f71))))
(br 144
(k 7 11 0x103b1dfc5497f81965b1d5469a070d17e58d5767c743def62fede15aa90e61aa4d29552f71361fc7bad6c615b1db7c0ef23d4a70a756c0df63042e586f70e1608c37bdbc8ed45bf3d1be699034d8f73eec60df26ef63dcfbb19febe42571544d093765ab872d5440efeaabec29cc77da6c5f8f76fb0edf4d)
(br 168
(br 166
(k 7 14 0x1db571d263dbc3b58ecd17bb1b7cb1aae18701b784070a4ab1d9a1574a8b7e1597636fbf42aeafa7cdf618166914fd9c212b508c07937b34df538edc0e3c5998e3b5be07e6f61def0b5f2ce33c18ecd539bc37c76a8d2218ecd212df53e3f0b6fb1bdcb9820385c5b3ece4047283b70a396f3a73fa6c06f1ed9626d4f8fc2d8edf03)
(k 6 9 0x202cd0cf8ebdc8690d1db2594892d5d9f031be15f4f97953e3cb1d84b19be1bedf9d7b8cf1634e8df70901136a519ee5cedbe073d))
(k 7 11 0x37cbf9a606a9daf7b2b36bf49103678672323f71af719a81b3c94b7efe3dc3fb4c07fbfb0aa77bb34dfaf8d337c122b337c3354e6fc2bdcc28f55b89b136d367d9edf4d16f7e8df0bf72bf5c22fcdf0136bf5ede5fb03929791838d20725a4886a4b7f1060f74f9ad865bd377b129c6b84bc8c74d8b79fc8187a9cb6f4db3da7092e658d7350884c04bfdbee21ef1d2de81c0481903b3ade9bbcbf69b57)))))))
(br 171
(br 145
(br 162
(br 177
(k 7 11 0x236365189120d8e54a9cba8b1b897ba8909b29fc5969a2826ad94bbd471e11a84d96be9f0b8bf6522e26b1514694d08669d96fea78183ea9c539a48b9ccaf95fa88e941ae576bf1715353e5d445eeb4d25371588ed14f79b2b3c28476e46f63a58a20c4f9ac4fb3c48a9e06314e10fa731aa384aeb57b850652bf252434e624a539f4d53ba85fadf)
(br 185
(k 6 8 0x486ff4d2935f18a255fa2531b5491f5fdc437ee25bc90aeebf1309fa6abe29290d7eaa2a51f1bebb0fd7ba7ee2c30e10e1b8b7ef21c3718faa377)
(br 189
(br 187
(k 5 9 0x23f7111fc8d545f98e2e4994f8538768edc7d953e8fa35e62df71496ab61)
(k 7 11 0xd309b72ad4a11cb7925240cc3bcdd4236a2728f70adc0ca6fe3b41caedc8e551f32b6f32329aad7c1da84a35e633c89b96f21cc93a26e50559389f4d9135087abb493de51aad067dbcce14e7f33c93a7cfa14ef52070911393bb57e79bfd9413eb97683d54eed5e636172ed728f71faa7063bdd4e2cd72ed07581c253637c2fd4f6f2ec3b47bd36f21da79b2a7d862de639fc7e85caeddabf1fa74b7e2771))
(br 201
(k 7 10 0x5e4bcdbcbfd7cbc927bf879de42f5a61cebe3943953e2f57f7993dfe43652a209f79d4481c7ec258432dcb79b7879879c9ef321b2ddc69827cbf48c364e14f6f21289afdfa14e93adf0d07ea35a68493e737a88487aafef365070de61b6f908fd4a4c10c77ec25bf71)
(k 7 10 0x334fd13e6faec386065bee3550a313f03ba8a313f03b88a0dd4819033f6537120669d96fe0fd12172ae6e37f0d338ee355b7a6c6f853afc534aa264de40de69fb28c7dc44857f7fb7c9c17176c9eca206e18f8386aac0d86df77)))))
(br 166
(br 177
(br 148
(k 7 10 0x3d4f712558b3c63493a0deabf31a52449daa9dc0bb43f5275f8a504895cd63cd163f4e141ac59f0307ab24df6a83d5422eaf5282fd5fa44768d517eb135aec6a40ca11d2bf324f34e821af5848f792ac43de127eb547a9fa6fd05067f)
(k 6 9 0x2e5069f049e935fc0bb5510cf234837baa2c7093d7f023f581a8863f02f53b6cb0d2be708c6acdee20709202a5206f50cfbdbb6aa5c4afe043b4fd67e343b702c6d46e71b))
(br 147
(k 7 11 0xc09092070dbfd9427451d9d9e634539bd7f6f0f35395f0f3afa9cfe3d47aa347a85bee36784965bcac59e2ce106e5bcac4a4d7cb89ca6f5f9672ce28475b8bb40d184bd450bb61b654fe0cb7acabc8b7d57325545f89fc6bd4aabf63621af50912e53eed729674a42fefe18ea7aadbcb8ace5bc86872afede79bfd94142edb2853c35ea19c50972bf72de6137b)
(br 77
(br 189
(k 6 9 0x179b79793b58efd1a6638e50bf7a9ccb38b939b1ede0fe76b1d9b0902e59e2e53ecd4687f1c69f5abdc43464ca57e13aa710d0ce9d3788d1da712bafedf03)
(k 7 10 0x5bc33d9ab7d9c67a8cb3952d30b3bf57e2ea2caa7bfade6f16f538c95f95e525be1b03080ae6120cfb3dbdee484af99b09518bf47cf31670c9b39ce136f2a5a62fe19ecebf23a5c53e594a09db55b7b1c4943d5c3418f8c95fca42a2cb5f8fd4fc360783))
(k 7 10 0x70dc470925698fd4872f552427edfc1eab8ac6367ea0779067a8e062c46fb1e4223b51384a8867c75c2b18d8c8d9c2fe37717edcc1eabf6997111b7add5c25bd710d3b793f677e85fd9d210de5fca4e3b98648fd5d85c9066f18a77b7b7c3560220cae0a935b4d0353afc1ee836382a4a6f78d97171a7ef6c3))))
(br 160
(k 7 11 0x5ec2440d3631e3e252575f8bf23a3d51d26d7e3d456c94b7c763f03d2b4cb78c70f553c7cdf0f52eab929edf1d81b845bdda424f5186b1963b3853dbf26edaac9c2c729ba8e1aa826e4abd4a4df0809caa1ba850a76ab6f14e4f85bcc74daf5295fe3e0626ce72aa9f080dbe3a2c383183c0dbeaa0c3cddbc2eec729baafece1beb7de51b25238cf5c196146c30d7f29b1dd48d9c6c18e360d93b7d56e2fd)
(k 6 9 0xa89d5790ed86a361871bcac748ea123d419ae1bad64ced7e360fe4dafc476a3771a75981c9424f096a925718cd187718d8b8c0c76c9e5355))))
(br 141
(br 160
(br 164
(k 7 10 0xef0fd77b9c3be2e09d7ea571ebf092c5581aa8fda6d7c709fa1cf155497553417efdba91d5d69b97bc8395fb7507eb957e1cda74dc0daca687cc954d64847d6aa72263f5f292bbda611d3f94e2653e451a677b25ce3f472981aac7424e70b969a2eb297ebe47c88e9bdfa3f62a186f98fc957f8306f5f8e53e5fe0d31ff034daf8f94944f97f1d708b1b9c24ebe3862617650a4dfe4a4e139afdfb73)
(br 184
(k 7 10 0x57c456bec90ef8a9fae72e65f8ef57c77b9c5e63abfb197316376d7c44ef222f79b9870c55031de709cec6bf17a2c34e9a12a2b49570d35ca1865139dda34cc1a52bf7ebe41a693be69a093235a74d1270ad2ab869af9728630efa2ca5da1daef1de535cae18e9752f3450cb5e5015fd34534d5516f214d728ffa2de6e6344e1b18bc27acdfaa1)
(k 7 10 0x2ca9f0bc83bb0f069f5ad7c1fa994fb9c7ea261cc5aa4f065fec6bf0e7bb9791a63f57f4db591f0f99387386f7ca45fabf228e70cb61a26bfc7c0c80a4a1febf70864c54b19c6a2a4abd2de5e6034daf892b4c73b8c4963a4f51d64e0c17ebb8091d8ad8ddf17)))
(br 170
(k 7 10 0x77deed6bd0b7b4c2f45f9d6d383b5d24698bf1a65fdaef62fc548732b57e33591afdec656d67adc68a60c3bdf2afc945a8e63e59f6ba4ca449cef379293e5491fe0de4f7c9febe1df1d3fc94c25250ff618b3166cf39be5a62f6a4bd42e3752438bb5c744256b819092135f0ea67dace627d0361be427d86254c1a4f0949bfd7f4d)
(k 7 11 0x2da3f6e31d0fd8a87ec94c9c1ca45b4df595141ab178e875849c75cb175091d17f290e65457e77c5dce11586dc434e2e2a21fec1d45a795b5c7693692b294822e718aa12e7b682ecbfb1ca494b4e8a24d17061a9dea235aaf90777f849d4e917cb94306bdc26ca2f70945f020eb668e77bb9872dad17a48ff0790e363de6f6a4be413deb173fb269b5f)))
(k 7 12 0x18e7196b2d6c78e8186a76997f8317b33d7f6b9485d652418419ccc90c350a9ee6e1a0c0c2cf299e93d27b6317f132c689b26be0ff16765848b2dada6f32d62debf31b6b58e9b110a60bdcf6d79b41abe62da6187030edafc4d7f29aa95f27aaf9490edb2dc57f8303e69ae55557e51555b88d32fecf6b2be3bda62c2bf81d8e8327)))
(br 147
(br 175
(br 145
(br 162
(k 7 12 0xfb39472c34b29be0a765a8df7210fb5bec23dc1a2edb2e06ff7105e9fb5561965545be13e7315153a8df62ca7aa7c5fdbc51955a88b2dc636a776e4c554de5c437e55be1ee9529df60f5b8dfdda2ed710d576d56521823b4fb798fb72e2d610ed468a77d96b7f0ed469ca14e8d0e63dad6fed511b2ecceb89cabfb2860d54418b37db96df7b)
(br 166
(br 177
(k 7 11 0x29218ea786951486321ab4916f72c842e58e3d49d0eee558c34fefb183b2835702c7dbeaa30329596fe4349105aa9ca10b5538b1509df064a42874365bd9fca4a570b090c0dfc3069f3f879186a14885ab0c72ac50785869091aa94e0692ed)
(k 7 10 0x3b4235ab212f2e507f1f676d95ca90e041f6b372dbc2e70a4640fea76ac84142b984b96a21ea6ad245caf29087fa4b9703831291478b243617b853bec94aee12122e93f4ed46c3d4edb2c26aa3dc18e837684f94f656ac25e65bcfb058dbce3848355429f7d9fc418914fbb5cb7b))
(k 7 10 0x94dc41aa9f8d83edab69be8b1c241e612f50949fdaa1cc7f5fbee1a64c2ed3ec9dfc2a2bf3cc35db650668bf29ddb09bda5204a58ea776e4ea35510d0d546bf6c62c6d5b4961053bee439358c38cd57e85854efb356437baa90d18a6abe465479aab7d9089f0f3c297daaa9f1f931c61e6a76a8e586e76a33d)))
(br 141
(k 6 8 0x7ab4ee2a4ca47f96f0b34ab25f34d28a64812ad3a6b970a0fd7ce4c1fb2519dc0d35f363a48bd1455fbf4c0ac630d635abb6e341)
(br 137
(k 6 8 0x2756527a2d7711db55a2ca43b64aa49651a73db888ae142edc7832ca1fc5db7ece1db65b8e2f0215b292ca2f4ed94e2e8b41)
(br 177
(k 7 12 0x4194631a9c2cb0d2754e950b316691162a4b0aa73b9fc29c5da48b2a7b097cd04162772fc245967f5982e4dedf10d649fd460277030da6a5486a1299028dc26f4aab42f61263915058c358ef537858b24fe832aa2aac2e4e7a1626ae043561b85a6a454f290d307f53bec3eea2c70954e91990df43ecfee3a693d18317a7f71d2682f3)
(k 6 12 0x2cc538324ff2959dec9489f8f832526bf2829f619cc0f5b8a4d7e18c534dee517186ca54ed30396438123207da3383b0919646ffab90d447d8b0c267b7ba6834ece1a78592a9b8151682f3)))))
(br 166
(br 145
(br 125
(k 6 9 0x16653828ceb97b8b7c122a737afc1d6e20eaa30e66b106a71721cdaaf7c7885d843d6160990b13d9d70a79b2c36fe9f)
(br 118
(k 6 10 0x13a15e1a646369f2361429dc091bb8929436fe2d71ea71861fd3e5196a2fe9f5fb2c5f909c2985b396716784e1412309c2acf6f5c8f730e522fc4f9d4c31de5f93eb104fe16feb3c261a2fd8e83)
(k 7 10 0xfdbde3c2926ae05ea3076163d712c2b88bb3069fbed9dfb410e55f89f4a886d96924345bdd2d52067bbd54e434a716ab91be3dd731904fdfc5bdbcee7f25566292cf0f7b0a53970f553dbc5c861afc7ad961a21af594dfd0659d510a7678a7bfd94244fe7adbd9709)))
(k 7 12 0x1c694a0c8497720e06d306f8fefd3d463bb616bf1c61866b1dee35a866ede5bd711db8d85ad50669863ddc4e9876f3063e72f1b0f5bf8b7b78835bee2b3c2d7f412525f848afe063bcd379c645383f9f2b31f24357185a8dbe091618339bd3aa75f97710db8c2c29ca8dac6aa1a1d4c363e0df24848cd85e6484639736101cc833c9ec91c8c36177f18e6a84aa8c398ad639ac63a9df231ca779e3d3efb))
(br 164
(k 7 13 0x21a9f0fb3b5c3551ea2fc9f7d8f52deedaad94b2965aaca48da523cced5b8ef718f317efd17eed0c1afe3671e364a0f55fab43be2abd18dbfbb6ca31f81094c56cac7dfd77aad040cd84c6ced2f23bf263bc109c18cfbcafd3b9763f3a3ec750ea94afeff0db28b2a52f50b2bcdaa94bb6ab23)
(k 7 11 0x6f97efb07aa136581d543ec5ee36edb285be42fb3b6fa2f3610e16f85de642b726cee16de086a0d3eed1f2dfc7df6a25ec3961a235fb7906ac35be43571b7beeb3230f91f2fbc785fe0d154f6ce03fadc64dfab0a9e476f63c5ff220e348f1ebdc09234948aa5248f1f7fbed9eab41))))
(br 162
(br 177
(br 183
(k 6 9 0x17daae4c5f6aa2437d14e486fba9b9e3c29f265dc2b54ec77d8fb90830cd5334df53bedee4357118ee51dabb1becb0418b13e496df4887cb7c7c8967f5da9e1385)
(br 93
(k 6 8 0x4a43e4fd94c944685c4fea718e837ebb4615da39490dce9a2e43a6427ca9efa1faf5186ed0bfafdfaf9948ed1d2769077f1be293973f87f6a8ed3148d5fdcecb09)
(k 7 10 0xf953d45210ed67876a354e1daa763c6c538bfa35225264a245f6f71f68d88bc6e529eaa419658a470aa88b8bee7a21aed3e42fd2329596360a17ea4474a3365053e153e5cc3f519a6e1523518497d5ec7cb5413a399ed3e3ec1bce6a148e15eedf)))
(br 189
(k 7 12 0x594fd2cb1b37cf71be618df39aec23e46e4f161db1b3deca2deed1fadf5887bcf4212df1db1b3ed953e1daf50e7210c394adefd5ddc4655be1bf95a8869dc46f98f95b781de736fcf46fdbe420a75bdeabb2a22ecbf1da89a9ededf848e93b41be9153be458877bb523298dd548b8d31a765848ed7bbcc5c94d6392546cc70b969dbce6548fd24259ddc5fc4d76e5)
(br 201
(k 7 9 0x177212e263d7184866a9c4254ebb90d54226bf5d92163b9453883107131cd761177530430e52fd16f7ec26e25c56f14f512de3f6e3090cdb78d59ec86aadf1d2769217c837d76731be5db0e521bea72ec5db9411aed7a9be5fdc6cb1b)
(k 6 10 0x1192e2cd07348e7c37e12544226a75dc271e1ab7d908b944dcb6f24a614b8d96ef1b24231c50a7daa5c59a11758ab4c0d9490d4636109c2884dc6c3550b9398b10a258e142e64365a6b96df8b))))
(br 166
(br 141
(k 7 11 0x15108b6a8e558dbc22f755bee6aa9511ca426036fc59cc406f6c3212596f61ea7b9ff02212c0d24b29650cd538ff8335deeaa29c13acdb29aa31e951aa7f598335db83659bc16af53b8a330d9709c28fd1da3b4de14ef51ea7b84d945d99a31cde17f09125424fe7b39b542cab79fdea7b97b76ac6e763)
(k 7 13 0xc72ec9484194e61841ae4a76ae16df1718e03fb970ac7b78ed252fd6fc346a85550d58876ad5ab83c0acb49073728e30e6f3069e04bb39b96f621b8f5f421a6a9fef7810ed30c728769be835cb562e3b476b7e1b85b1810946dbce6e50628a76ab7e1b637e82560240553677bd4486822d76e96a96f0d3bdade37f3e732f6b78f77da6c39463ba5aa0b163dbd0d1764d8b939b56125bccd7dd8cff21))
(k 7 11 0x39446be5aabb37c30df2405723f43b51a29d92f96abdc37daa05d9be696abe43dcdf1bfab6adf6a3210cd9290d1da5d8ed4959a4053ac724af71aa5961b638482c6d5aa965869fe4259517494b297d256a2bdb0c0f566c26caaa8f72547f92d8e3749))))))))
(br 158
(br 147
(br 175
(br 145
(br 144
(br 166
(k 5 7 0x1c30d0d55d8d55c82ecfe0ed3ed552ba416ad552972e5)
(k 7 13 0xa57de4414ee9151aac347db970a0fe3d54efbc8df47c9f621aa7c2945aadc4868bf7a90d3ee92435727301928303337a8d4efbaadbc6590d3a53e10c469a6ad3cc631ea65a8d4f8b21a615795a971555be21b7921a6445d98d644fea794d3ec61ca94dc47bb7c3d72229ee34fa2dfc17729186d5748b335430d7694b15f2176d31f6196fb79a75eb61))
(br 148
(k 7 9 0x585592b61935bbddc4c8ae2ac850a1b91a6d8cc8976386aa1be7bdec6fe4ee3451ea7c9617b85edf4c9162ad608f50def7186244e25cb06e2564a7886e1c284e77ba6e443e4b1708f92cc53c37237fb1da45ed920c6a748853b24bbb08b75246aab41cd42bb7c858d4e9114ebf37d863ec50aec32a442cf0e671f2d312237d5a3e4555ea56a6722b0a75638d)
(br 140
(k 7 10 0xd5434672e2f70bf708bf0fb52d947d9ec9fb8b945f4be86ad8c51e4ecb91cc8bfafb91a28bb3ccbc84fb0d4f389bf7fb4b043b57e33d46147551c6c2dc54953886bb4408731021674929ca285beb573a4369b51)
(k 7 10 0xb917371169b8d64245aab8d44ad9021caa8dbc61b1a1fcfb79d853a3044ada5511ea29c9f2ed87616abe4648ed3957202ed8cfea714edf48851458b95c3592fe584e14e8c360be5fa29d5904881bdc2a353bec2459610d4eedc9d46ab0d))))
(br 130
(br 137
(k 6 9 0x177190bc98aa7bd813aa759b95a62045fb5576f902054ef50f92054e9514a50b06521dac10a153b95722a472a84b58bf1ca4283597d226f69a9dab71)
(br 165
(k 7 10 0x2d21666abe6c37b04f9ccbcac3a316ed3728bb1265da7c496c2a8b3de7670c92a2e5b5c341a78b6a8d37f90d1aa35566e5173638c90d3cc282a716e5054f8dc585a94ebbc3b4ec2196a30de6facc389aaa70ed5057214f417fa948cbf7262ec3facc35632a0ae41fdaaa0b2c465516a8245ab8d326ffa0a9ed771)
(br 173
(k 6 9 0xbf0de214d6a70b94f971539675fa0d863f1da27c836f8bd394356a37153a4c5949f13e27d46c334eaa09f3e726a309f3989f51b0cb48c3122d5b8b4d9234dcafb)
(k 7 11 0x619a6a70d353a0c499660d353acdf22f60916adc5a6a761b2424d7e17b3facc5fb4d4ee501caa112632b7f40d46e2a76a87a8a8b556771a08b3161bda9c244245935153b54b4c95f2f3048accbf21a9f3f82ce525aea30d7b8f91fe5cdc5e763))))
(br 148
(br 177
(k 6 9 0x126cf0a1418a18c88369adc7a81dc25765f4489ad26282e92835541afc505661967f0cb3b8feb36f97e5545c6925270a34ce10d220cff21aae4caa921c284e9223e448a86d30d0ff21c8d354efb)
(k 7 11 0x8331a61c64fb1ee435a630c53b4eaa37c39afc5edee69a9d92196b720c122835f8835bab42b50634d9e1fc58876835faee076b1194246298b7ab4d76212ed0a08bb1766990c257e2e2915ada6f5aa81aaa769bd593130bf34ee25a4d35d869dc57d1823d6137b05fd479b8690d34ee369648b8c847d829ce3588bf61bee137b0f590d16ab5b))
(br 160
(br 165
(k 7 12 0x5c45385aa7d76f3095728b8a9c5da7c9d79d8458d254982c38d52c95f25c4bb79b5424ec6394749a6bb1fa20d762ed0969a4d7e5c4536eebc851bec72a841766f95632336a5b5de6e2a4d8cc9ad65dbcd4eff)
(k 7 11 0xf31922cde7612061fd76e31715c8759bde61a6a71aabf7ce2c40cc2af321b7884c0d6f04f9ccd3c5890a9edef35c8a8c6444e42f91711195cc854e12639ad439bed3ef36a8a882eeff5190bcdff6b2f21ccf96a9c60fe55546a77f8d50fb6a9c6f98185e54e5542f2a790a74ff6f38c6294618aa37dbfde763))
(br 166
(br 121
(k 7 11 0x6f1fd4e3ed3e71909485fe1517dc2414efb3fc853a34d6f6324a1f6127d8399ee67d9c84866becff21528546ce908ec6496ab35dd2c9084fc24649f681c86c24645f6329f151419a6b15c9fe2f60c9379fe42a71518c8737da7dab6b)
(k 7 9 0x384e6e510dc8d8c868a172976d30bb5392542696c90e55f8b7af660d6fb1a9d921cb613540a7c8da551b1c36d6fb08c89555546314fea7b1884e35211094871b612425d8fb1f30972d46b60fb69c847d849afda6e52a21f7659087c8fbc8c8551c2d8e96ff))
(k 0 0 0x0))))))
(br 165
(br 145
(br 167
(k 7 9 0x17d59cb8890b2d9e20a86dc52153e2cb38b3c76fa4646794560f2721b28a919e828cf54c6cc3d16e2a52820cf8cc6ee2fd09f868b968ece1216a92186d942e61b79c19671e6d5517122fa466e2b2e1e36bb)
(br 111
(k 7 10 0x48429e1b692fa24365aad6c1db19b282c63365c2d8c5d91b2a6e248446cfb71b29655e561354b2e1403bc9954538cb7e9795d9f61a0f55dace3771b1e1c30571b4971ad853b8414f7165e2f2617953c34c13dd2118b5f9216ad073a14e3b6a30d2a2b18ed14f193e8cb54dc63777)
(k 7 10 0x34eeea70fca09a638565a2859bdc66a9e363147089f29f0eb51636ad06425c427cfe69df46497227c27f02b0a9f0eb5236aa9975544f8a38ce06c6ed86bbc829462cb2159c419de1f5eb875a8515518ea32b907db8c6ddacf)))
(br 142
(br 127
(k 7 12 0xa1c99e6c195bc0c2643655ac1763cd4e83908cb2fc2e6439314e34f0a484fa34cb5499061258c53bcd49316646c771a0ddc658a5172bb0a38cb3de65c43cefa32da3c0d054d2e2050a4f02cba0e4ec7672926285957265e4d4624284d945956b41afda65c54d17a2ce5572293c98bf0fa29c7e59d26412a69a8312653b2ec787)
(br 187
(k 6 10 0xd3a490990876dc484c8716167253b68a8db3c5c90524a0fea57a8837bad4bf5988d8b386d9406337c3722c5da7060a0bd56a5facc19149b0a5786a0ec6df)
(k 7 11 0x1715f545171c58a4976b9504cedc7374f121a6afa28397b482ecd554d3ee21bf0d21a630df8689c5d85cc35be24d1b67906cb8320a544eb6a8a8e5e1a119c2c344350665a4c3856a17ab52b85aae4deb36f82d4aef70fe27d263dd662ccb769b841511668ddc5a6a7378831061fcdeb314ed35bc14b3ae229c5aa7daa5a571a2bce9f6b)))
(br 160
(br 127
(k 7 11 0x193710c38e5b3c7c935fb4c20cc5146fbc882fd072105dc171a0cb4994ea5c9dc6f25c45e6e37d14eb0890a9cb0de5425c45dafdd2830fe4154262b2f0e212318419969f52a4c3956a132935f8748b5a6c24bf41aeecf6317624c2d50529aed3e33b491925dc84486d65dde54ef3)
(k 6 8 0x2fd672c684971c58b8c7e0a46484dac29efaef79ae4b88b3d36c614ab314b257c88fac7670b5ace3f718296b1a6ef79b5428c65d8ee25acbbb7c72d3e0b1b))
(br 121
(k 6 9 0xd35844e9a6d50fa59c545ee7d2c290ae2935cb3cc5ad62129fb385aa7c4f841c854e24ca77d8a8d9c5ee161241119b3867aa319b8de6eeff)
(br 127
(k 7 11 0x37cbcb944870e199b2e1ef3712d213f1bb8a8c1f477906a32aa15a5ce1cbe93678848992aa8d5aa0d7ed313e2b4cb3e97e3ed55c3987b386661229df7212426661229df7851766443fe064205a9fe439104f9fe42a8e070b8730ebbd9c82090e16ef6b1718cb7d5363)
(k 6 9 0x161b8e0c1c22cd1ba8ddec62a28d9ab71c1b7c29ccb8d83de33715cb3cb19a619b21c18bb334916a82ff067b9a771032522bb2fdbe2fcd377d8e1af9))))))
(br 173
(br 145
(br 167
(k 7 10 0xc5d445c6525245db4eff69090e16e2be894df69a1aa1df9990d957112121b7d20e77065a4b2c8427e1a94d26ff630832c64ea8c2b652d35387f0fea329d9e275511c2a8c34c4c84518e534ce95491d61dc56f6f)
(k 7 11 0xf9182e90a8ba47e29da6bf0f75381faed7e11d42aeca728d9e264a8a1a42b3c183694c8b1c360b7f4fbb45fbecb48c2da6aa595830428df59868277030da6e16c658c7a9d23b4e941ae44fc36e22a30d28a86b845561a18751b8c145c4b1c36b209af790e745c50db1d86ee5c4519bc5c5214c88ca84f982a7efedf))
(k 7 10 0x1836b147090eb8ec64678cf949297f91d4a6323fc2e6e31382a0c414a29ff1da88932fe55c41baed72989afc2420f5b4d3ee36b948b7d557728a82a52a73bc30d7eff75b4c30daa2dea78690d069dbed77d04fad4a76a8b586c144f841a9c1cec69f2089f34d86ffa682fda637f066f056b4d7e32f6353bfe52fb))
(br 177
(br 145
(br 65
(br 134
(k 7 11 0xbf177bca9c2e53e2f2855390c6f8fd4f97eb78a89bcbf1d29f679cc6fade2de6f538aadbc288fa4132d9ea313ea682fbd56a7d858a9c1335176afc1da7c4fa9e7d89f263a43ed62b31d29f2086facca7105a88c9416b3810e5acbf490922545c355bc9fc2b23f0a74695dbe0a7bbde57e1d2f52e59ebb)
(br 148
(k 7 11 0x7cb7c1eb4f58b3ca099e3d4a3172504f9509fcc1a7adc0e951b3cdf2b851b3c554de7fb7a9cac8a4d04c35f9be292f50fef928355a7dfc525ea1be851fa29dda6f618b39da525ea85155769ea6fa08fd07aafe826758d347d9f237d863f68361)
(k 6 9 0xb3d05512a3051de5359e608bf818e53a432b41596aaf53fc847a8c32b2f982d84396b2396a28282eeceed3de3239472d364250472d450517f1914172a9a3d69f21b7ac2b9)))
(br 89
(br 59
(k 6 9 0x28c192632dd4ea79fc2ee9a29cb91774dc185729c5096abb30c2d572f7c7839a64f316a7cc16fe9f0a78d9721d2b513efb5443d57253a861a29df2df)
(k 7 10 0x474ce1aa172bb1d99c2687d779720af0d489cd3e1762ec69bfa7cbf0de3d572214a153b7cf62307b1acde19c58a3a6f678245a66b0b11767b2bb7c35b3c10b1d519bd4e28c2d4d6bb19e731055a99c7494ec303995cfa2d4cef74fe3c27c8da1aa76f82d59e675181d9f6a8b2418ca77986f95df6a10ae3dad4fecb))
(br 101
(k 6 10 0x8db3c354d65f82fd4e6b8da7c6787ac6c3d47aa14870d53b7c4f89f16ab73d890a9c5bca5e614e9f0a77aadc48a845bafc5b83b539ec861faa11e65ba9cc67f13eb78916785733d4ea3)
(br 53
(br 83
(k 7 10 0xf90a8c0e9a40c7f90dbca48cd526321766913e2154b1929e2d5d227cf37a9fe42d518a314c9b4e9e16af5678bf1f4952155a37c3fadc6f95d760de67b4cbf1864ea85232907f4f86fafd220fe9f2ec2b53ae10ad162995f98a91bc8bb61c3427cfe2ec461fc6faeca1319492a291232cd1764e96ea11d27aafc871b)
(k 7 11 0x952fc0d692cf0fe2fc5f9fe92b70958285090d610bf77919be9445696a5f84d4ea644851a5a93af312b056a8b50335a9fc30dd2489cc5a97e82aee1a1fca487f778cc37ca1bb8bf14ab52c8bf589cc469422ee927790e369f))
(k 5 8 0x37c86a7c1aaa54fd241296f99c4f9fcf617e671fcc60772bb7d46a7)))))
(br 125
(br 148
(k 6 8 0x18f6583fb2d46df2fc40d8a06761dbd7e082576f85a992629fcb2afa5961a426c2314c3a6a8dfea7)
(k 7 13 0x9f048acdbe3dd8f4f97f0d1925997e16a6b0b1659fd3e0feff2cc6f8486ca7ca8c4858a7f7fa9c828c516705868599f2df6a92114eb507f51b15fe9f208f932434d4ebf0ff518e69f618b50fe63d3eb37bd343e9be1eb254157e1fc29cdebfb788a86fbe53aa71f27993a1667f07c7382a7daa29dc60e60b165e5cfe9f083314fe19cf52aac551a9dff41))
(br 121
(k 5 8 0x28c24c6b3f82351871a9d934129e339471905a9fe930629bcaab3e5240cef4ea9cd6d3)
(k 7 12 0x7a9aa29c67bde1b1d1095ad9f290712154e5f85aa9c61afe535510d4f8bf5444fd3dca94c64418aaa0ede31e830ded3a78bcdc4b793f835fd04050e363a8adc471b26820a35b9ff414a6320bcc7515b8a9245459d259341179292ffa08a7554b394c645c8e13d56705c3839a074113e49c146187f3991d16e4f9cc5386e39a4cd63bd414a41bd270559dac212a09869339bfd7f1b))))
(br 171
(k 7 10 0x29d1b20640e374109096329b5813f7d5be076ba08a712953c4e0a83060ca46aa524fd06d6105bddac1865e5264fd2683838d8a4d043960a506436b18362e837789afc394a0bbca4aff060bbd463b0d1255fc5fa071db4949125a4afcefa0e0e3611d81da4679e767129538ef19ea779a2640c79bbcbfa0c86d6d3)
(br 145
(br 183
(k 7 12 0xf6a305151c6cbe3345112279e4cfd0bd4ea0c4ea367f2364e89d81a8c2e2f394870c750d31771aab4cdea703b52257418bb1fd660ae3fb2d4611a435626b03337a8d4ecf0e186ae25564238c5db9506162799f479ca5722751b04f358435d27a8e93d717711e648ca4ded353850b9472c6d96b7)
(br 180
(k 7 10 0x2aa325895db0467b4c29da61eabbb392934e9a15a64bf4a487aba6e2bb8de1c292b886f51c6c2dee2d35391b182b70a135a369f5ddfc3cc7eb2cfe2748ee1d9e252699418ddfd4f9314e475528c8a12b453b25fa1fc598cb51b3c3cd42518ad2a6360def518af969a9e538b)
(k 6 10 0x3132912132393bf8cd92917b79c9dfc48529509490ff212524a69234c9f90dfc4a55b8bc3dc4fb6511b38f566751b196245d3ab53b0623a2cc43573795de0c1e71d21abbc1e246a9c6aae4ecf51)))
(k 7 14 0x5a5071d3ec1778f9482f68337cd3acc1541c1c4c20a8eda6f628f3624cb4e2da71b093798f33f9053ccbb418708489720c2935ac76e21518ea829d1c30d819052d32907adc6536f89985252394912a2f582dc636a7029e53718d96f29de60b7dc54ef30a7b8c6cdeb72365648cdc41f305b8da69a5c4c2ae36f0f91f2f5b8da652cf69837d67291666f9414fb2df76b)))))))
(br 145
(br 141
(br 167
(br 183
(k 7 12 0x91325667f0a528566244a8aecfedf1515c8d617224596370ed5c9dd6651b3c22d961fc52dc41ea8b65d54518f5122a93fa86020d68b18a56ad5deb72a25d95148467a0b79529511da22c97792b50115b2922e116a51ec7ebb5c8e32a2ed0f623516ef6682eda6e91ec3a546699bd862c65d99329177210fe2ecb8bf5426656948571aac05eaa7)
(br 63
(k 7 11 0x1513bcbb0d374876d443a566ef42874b3d62a50a58fd4e3a5054fa0272a521d2d32a238d1a695dae44f84f9ad7655414e96ef17664971b1bf4a5976d35389f2dd030b1e4cd659aece62dc35aec2ed7f169a5ddf122e329405faa72fbd48099e37d662a56ee1)
(k 7 11 0x1225aaec6f17620aed8c8a7415fa9f1da7e9c2cf13e29cb5458a751bbc2ed6e29666bbd4e2ec81a9c37a8c1228d77a2d9e370b8aa3054f830cb74ca7d7645cb73bc5d94a66890921aae4d8b7a9ac22eef46a2cc5829a444b5187ab0da66f5393c4645cba53e0b35cc6428572e93d576334f52322e5d27a9ec668bd2996a64bbd4edf)))
(br 165
(k 7 12 0x17e3b470d05011465ba022a4ed3dd4e5f8e83d54e630ef7a86ea32a21eca08f6245967f7082834d2f250703537090137e5c679df8739acec76f282769215f4bc9965f7a9c2404405eaa727c1fdc21fcbecb0e6b3778708b58eacc4858a05eb548aa72992c18b1d0c6cb20a535397dbf77)
(k 7 12 0x6686690d3e6b077b3ccd4f850bdc3864a66b3d66731015b94e22c14e7f25a8d963bc588916fb845a9be0b71bb3c1fd425a8fd0a2e5624046fae4de7359dbc475662840e6a17eacd3e19c2791933a7d4e4748b2024a87b53afedec31c20d37aa9c961c2b73980b3b1a471f054f81ad0a1ac3fa8c96bd0d62dce6e17785ea9ca8a7c29916cb04fa95555a8e150acdbf77)))
(br 144
(br 167
(br 111
(k 7 11 0xf9aad7c5c8e986dc42e54a4f90daaa3a550995993ec1041dfeea27c434b9b8d4473aaab2dd71631b5115588dd48e9aa356eb65c9844d1aad2cb1dc388eaab771761f61b71a58ef0a746c7453ab43faeede8b)
(k 7 12 0x5c477ae30d09dcedbc64af25ca8aa50ef539513bedee710d7a883304fe1d2b93d43a70751b18a7074ad6b660850bd5cab71ca74c64334a73f99f51b7aec588e940453b241935f5393f0e2ecb293c19e9b10dc18ec3d54f8bb2e4cb2965a2e2696d31c2434b9748d3385ea1a6475c2f5678f91321f6e23d4bbaf93cb283e53af5af84cbe6a27f4f89f17aa723a21aa7b893c8edbdcf03))
(br 175
(br 137
(k 5 7 0x2355122ccf2fc29d923d4ce62f0e14a7f5db4c889eadf)
(k 7 13 0x39416e73d5a946fd5472a029487b9bf61ad8df34eaa0f780d86de3cce5a58699be1a6d55d9dc13ea5bd8bda7dbe69869b557623bbbd4949921736f728fb8686716f4a5911d371cbe1c4f8ce7bbec13e35576a7bcdfcbca525e6ab757a96f0b581e1cfb66d8c528e5698e57b814e8d2f6e2b913e5d8bb3d9cdbe394f31aab88f388dde2e29c5693f0308339b7df63a4aa8add54a77ca7c20cb96faed8745))
(br 165
(k 7 10 0xcf51853516b91cb452f8f54743d4a7419fc3f8ad394f5bc873c7682a34d8a31fc3d477b873a5f4675177153de4387363872f41b1dbc2edea2f28bd143cdead377866a9c56e2e2e317ce860d1480941adaa29dc49fc7aab647582504995faeede304a8c744758af51762f54e56d72a897dbf77)
(br 173
(k 6 9 0x28b770f5b891345efe1763850db8aaadfbbdec6a8bb4a6fe7dd8c2154d8e9f62dcc533c312b77a97f415d853c3470976f5177569775dd14538d5116bb7ac4dbf6f)
(k 7 12 0x29d52bf053c343ddc2b9b8b7c0bd5fc0d3633c7a99ea93dc09f7a9fd361c2f53dec7031ea898f53dd3f875a85494d7bd8e8223a5c8f7709ccc3c4dbf7f23a5151d2023e47ca9e3a7f4d8504ae9b2a26703f19d4e8b33ca891d709fec63edee0bd62a9c29572c311d45c4dbf6f)))))
(br 129
(br 165
(br 77
(k 6 9 0x30e2a25b9ef1db3c7ca299713ecbbdec75f0fe0d3379fdc25848cde68a245017a8a89c2ed0739fece2e542274a88f7baae63f418edbc2653e0cb7eb854f4f)
(k 7 9 0xdf444494c61ef6f6fae4b788e9ef6f6fd144753e3cc8f99ea31d9cc2dcfe3d8c387c1eabf31dbd1623229c50a2dc36f1b8b92fc679752a779cbd7c5c876c747ebd57e37c8eafd4f6f41d8c2b9ce0cbc5d159e33d831978b4f83f8f63b13acb037b7a0d4f4f))
(br 162
(br 167
(k 7 11 0x17d5c6be5da7c59553bf971c5a9cba9111c349b19651510af85be870d26a7631764fd7f2609da8a7c3d6e2a7c59fc15a8332c9f6785e83d4edf0bcd4e322762208dc2e4ea22c7512aaa89a7b1c46e36f)
(br 175
(k 7 11 0xa309e9f0fb5193e928a31ca4f88d72731117697e2fd254e827d6a5fbec94ac3257aa6c5bd965c53e5db0c20ccb2e53e27c70c65860a1c8ca44da22e919eb7872afc9f3fc35da22250dd448e4d7b20cc9d2430ea217f6f37b2df6252a15447d8b55cc464b63)
(k 7 10 0x3d4df5cdc42337925217b798ce0511b283dd877b32676bd4618837bb7ee24650d21a678ed3f652a11bf111bee1b1dfc5c8b9a896e1da911071d5384354ebf19613a6b53d54bcc758616b7923269aa2a70914754e7f0a73d5221db110ed889457a1f69194afd376f)))
(k 7 10 0x30edf010e26fdc45f9aa394e1268e533d4b1d19e2fc6f87f4c99ecd0a567c744db86df6313e43452ae35330b6f48892adc9f0a14fb7cf626cb77082e5014690d50b342fc7ea7e1a2e42fd32d580b0eb35f0e7628a71fe0208d62a9e3a2ecdf19a33532475e69f6a8e515f6ad244a98aa78684da9c8ea344da845387d286c683106bb39d734f)))
(br 126
(br 165
(k 6 9 0x5c4f71aa5c5be2bed5a8d3c92919a28f954d676a87cacb710b37cb7e1b63076acebe0aeb367a8a0f67cacd014e95529e5fb9412abf6fbe61ae122e54e820bfa0a742ecbf4ab5602f5)
(br 162
(br 111
(k 7 10 0x5deb6586bf751294892954f021432970ab43bc95398e18688b5be9e54494ab6a7712b2a79752b29d2eab8d46be5dd530bf6193aba8c3676a35fbd8b899dafd46df5509921aa74f95a17150ca5222e3297a89f0c53d9d2bb12a11933acc54afd0665a45861f35954cad0c35997e948c30a8a355abf86a45c363)
(k 6 9 0x394f55ec7ad6cb8d3c6287f458ce4a5ea5bc9f61d8c496b630ede54cbca9f6f053afd87632b50a22661d7ca8963b8d3d76d3061dfea65c459b3cef2b467b96de5c42853e48d8d9af7))
(k 6 11 0x16f21a436de12b05a9b7c8686a92b6921b71c9adf5f0b729ede58d6f5d90d6fd3c619017b9be39cb321adfa78d5436c6cd2a65f8a0d6d01b781cd9eb30cdafb8dee2ccaac35bee107cdbda6555bf13)))
(br 165
(br 82
(k 6 10 0x8b16623b67929cc1eaef23a9f11ddc77adeb383bcb3c94e6b706fa846ea7418d30406a67f708df8e8dc57cfe678ef19eed2cf25c39cd67630ed6793e202f50b9b7c74ee514282b9b3c763e9b)
(br 49
(k 6 10 0xb9b8a9c538b78a09be9d708771414747e7f5c8dc678c38fcfe7359d8c23aed678733b8b3c763e9b)
(k 7 10 0xcd16f033ce76f59d4ec608eeee10bbadf4524a9d59c748c9662dca2acdf25dc1c2b792d7e923d46696347573511ea494b7d063b75b38a714e59d7c475da730735b94e1be7b1fc7a9da7359d8ea65846793620c39acc232a6cfb1d9c3b6e229c678a8d4dbeb3b18cf47d376f02cddea723a9f11ddf024d)))
(br 162
(br 175
(k 6 10 0x88923633947a98cb0a32a52c7292e216b1122319b1846c44c652888a4aad94b348cae24643b888b154e14a4151942a0c52a8566911f2a990552a7ec6df)
(k 7 11 0x52dec2b37bc5a84929bec50c54171e77852d8dbf7706319e6fa96f76f08ea9ede474445195e91934e0a4dc083f94e4fc154a0b9a8b7c38566cd1be334dfbb91942a9459ca4295660ef8ea1453841b8566dfb78dec61de9f0e150acc47d6f59bec5c9114f83860a831c2a159b7ce61c2b30a7b7870ae5bf1d11982a7d8753))
(k 7 8 0x33c929258e8b96fddc2e5bf6f14a29c61dbcd5b18b3b546a98c80a0aa5acd7c6690110305708a71938f99ea18e8a720ab313229d86d50e5a68e570ae48eade4151d6f905564399871d8fe049a20b591c639a02e108547ca238e0a67c754b53)))))))
(br 143
(br 165
(br 169
(k 7 10 0x709fc728cf8ea8c849ce314a64760614dee9f0e58a87f23a510f972a3a7d848f547488c845562233e3b09698c123b096f9091555fbe462ece60472a9ede425415e84d2335570c76069b15550473941b786f1fece3955f908e784a6da65b434ca952e2c39f175f03f9f61367172395a35391b192e7a0dbd46ff)
(br 129
(k 6 8 0x2c484afc4f9091824257ef972d046a9195c85ba8c55c4193b6fa0a9dcb1729e106a7758d32e355050d06df57c185ea0c9f0a721abf41baed71d)
(br 105
(k 7 11 0xf553c475661ff678a828dcb6153e43171ea88a3a0a5b7bae2e177871ed1d0469aa8e92506bf7fd342daa7b951d4845b6c371c18bb29c84d3c1dd6655d4eeb8b853172a326c59c5d9578e899c092506bf7fd048a8d59085fc568288888bfc7f9eb211d27aa2b715d87b9cf0d07f75b5426dceff6484545850721b88b729daa73c5d0516d53921b88ff1ff094ad05cb5f)
(br 89
(k 7 11 0x21b1d2bbdca29ef5f1ca8e85bd36120e78ec25bf8316f8b8bb282f7af8df0f63baec37df223a7f1928e9edee372367b9ced62da7bd7c1dc88c85be435ee3b6376bc990911d84b7f074f16f1aa86c44a49aa2a3493de1b1db586a8b5a2c46be1761bd6aa718ae78b97105f9cdc21936d5ec442af4986c74324bf0735ad16235f16a1fd4f17c98324e7b6c84b090aaa90d8ec2706eb)
(k 7 9 0x82864a6567b8d04b09fe59ee3171823ad3a48451582835d82edff8b1d6c1b897d20b6d13e5393dcb5f29e8e96f55c848c3c26db61a096f171c4971b6d8557a683e5fe75a74526da282f553c3e6da34bfe425345b6c34184b96bf83)))))
(br 169
(br 141
(k 5 7 0x16f410f7619ff191057a8737fafc7a854592f5829fed320a618628bf82a7c29a8dfee7)
(br 129
(k 6 8 0x1ea15b217dbe4b7870a6c2dcbf7aa0e8a1194dd155b2928a34c29ccbdbda75716e3d57e3d5c351a096f17a34dc379546331d)
(br 123
(k 7 11 0x16fa28a31ea4ca0b93a8847453c150ad3c09342154610553c75a6a50d35b8fb4f89f1c305151a096ed31094fbeeee732be384629c36f649ca23b29a2d3c0d57ac16a2a28a31a6828b7c26bf5708640848a9dab51649450a55c88cd454553b4e3ac3)
(k 7 11 0x9941472a0a2a5935f23a4768a4a4a7606ae2cc8e873a2adc4750aa7b792955ca78fb88aaea99088295a8ed144a97e1ac64a3a9b5385d554a71fe2e57e23a9b53df4921361ca835fbfece109505064b23ac35bdbe2ad32aa386823ed4160860b84386824a5f6ad0e160b2642192e70c5aabee12df))))
(k 7 9 0x29c5454e5d6331d03facdee45e06132df19a7dbdc7dc0ea36b1925eeaa30c7fcd9554a4ff69c6c4d85fca6aa324f720c38d3eaf95123b555fc0ed62432905dd661a30cffa4c1420a9f166bf0eb53b4e92424ff90d063757)))
(br 141
(br 148
(br 167
(k 7 9 0x82946cf2c63fa9c74919325678f232516e22cec620afd466df530a3568e1051b3e32ad5a870866bf47aaa54ea30599f5fa70854bbeaa7f64e6c53877da4fe0649666f53bd5523d4ef1faad0e1678f553b2414f717a971505d25a54177c76de4845bda467ba45bd692a736282c50913facf460feb1c9bbd76d3)
(br 171
(k 7 10 0x29dfa44c7377829d9aefaab2433d53050bdd547a8cc8e94159c95de3fd9ed30c3484ef37850ae489a9cc92c6505febb3fb9c628d38290958d6baa905554385268b0e6a0a42698f570c741267350839a86dec9618fd2aaf51ea5d925899fc9286b0d66f1867b50a9c3f6824760a2436baaa2d52bf)
(k 7 11 0x14119f19113678b377e1c44d5ae712659838526df0c31ad4e0fd48b0d264f122549fd421fa74d8c628e144d5b190c57ad5516bf0a9b88fd03de74fd50e050a5c450e070e050bb626ad326324743bc1fafc6f8ebac1d66faccde3a46072ea11fab75fd8e8212309089afd8b212c68ed045491dbadc6ab6f)))
(br 144
(br 165
(br 139
(k 6 9 0x53467d5c8e94624c5f89350d5da6ff1a60e7b7aaea30c577b4ca63bd67772da2de69db6825bee223ab3324538e959b4ed74f)
(k 7 10 0x728e9395322fcc570839612a3070b2edf6314214eeed3a68678e549e1c4f84fa4d4f770e1658c9394a76fa9bfc1a76b1176d7f87aacc62bfc3d462bfd6a739041d341398629d23b7faa6de5042fb7ca0a8c11b0967b4c7a9ce6f8f5314d37f94c202cf39aceee3a42ceeecf0b77ab869f1d))
(br 169
(k 6 8 0x2f469870b14698bf70b968229d6f17e4fba4e18c8c9394315cabd73bfc5f90119ea72cda614262b943a57e69af45fb86831d)
(k 7 10 0x7f33ddf1d152b7955c38e164d04a6c6417a3a59f1daa9170e553e4c5b94e17a7faecff6b1d351a0b4c1de5fc762e212ef0e97382fef234eeeef67a9b1daa8b33bc5c96677e1c7b870c752577b2445dd22a52577b4c2eec63bcbd386d68b8c31ca697fafc62cbd8e9ca34cef84b9e8357)))
(br 165
(k 6 7 0x5048bd5c2a2cf147838b8731be531be20acf39acea77720a70859d263a2d3770a72991d1db5159dae2f4f)
(k 7 11 0x62dd57a2fdc3410e13f57e3d4625135faa4899cedfa8c14829cf771262c45e9df6ba48eb8b877c5dce39c8e87d2cd926988ec4dceef0eb8e9171d62a5c31dbc8eb39d86bfa09531cf8f1c269b3c070a86931dbc9495d8a13ac324fa58d426f54afe0b570b18c9b4aa6824145396713c382f6d7690e5b4c5c202a77ac15a74f))))
(br 139
(br 165
(br 144
(br 127
(k 6 11 0x41b7c3faec33ee2b087f1067dd46ee506ae0fea52eebe5b458d7c23b9d11d1067dddf276da8dc706a305dd7c18d465ddbd4ef318a3157667829aec830ad72a4d7ed3)
(br 106
(k 5 8 0x15756c3d57e0b3afb4d1dbb9cc1cab5ae2b969d3c5b86f9fc3fa75660699febeb79754eeb)
(br 92
(k 7 10 0x1031a6a7039e8b5f69a4c3a59e3a480a3b035f9cc37d6617a6f1fd4623b573164468b5f698516d6afb4caf9de545bea32f8b33cc2d5dea31c22fdca33e3ad339ddc779be0fea73bda6395ceeb2beb582b5a76bb881a6a727dc7162ec8e9262d477b9d478314e73c0edf4f)
(k 6 9 0x3d41febeeb18a33dea19f1d398e75069e106659ce06166e775dbc236be728ef88846b86e239cb8d3e3a2b71d2228ed3c396be73bad3a15aeb15acd17e59b845f94259c74e745))))
(k 5 9 0x3ac6999e5f873d3c14f4f37e838b81ae41fe06d50cf0a781d3ed65257d0b9b0c46bf45))
(k 6 7 0x6f39c899ce56ce7abaec7d8ab8ef5dc8626d30b96999e232c52d74514f57739191f6cf11d37b9e4303))
(k 7 10 0x145223092828e8d323ae762c0c34eaf2915277a828cabe4644754ee7818ef1517fd05191929483f8f541917937fd7c3fc8b4250153b9dbe474abca453894a826fab8afca576145aac76061f19e5dbfda721))))))
(br 160
(br 147
(br 167
(br 79
(br 168
(k 6 9 0x1251a2f9123a2a4a82c8457dd2799ea2474546525c6ab43ccf521371aa9234668b7d1091658cdc424d7263829ae5776779865b1c8ddc60aed05cc2d4b7085cc8c91d9ca58c72f2b991dc5e71d)
(br 178
(k 7 10 0x11b20c85bec1727f216c19ccfa485096ac8c3d642888bea9ae5292fd027483236abd6129907f8d9f611b31d27197683e6372585b842e4b58889d3d450972234c77a9676ad345096aed848538775dae481b1c639635ca4cb38e60e6792ed72d58cbccb18a2b05a22e48dac74d0b946d45b8bb4f22976718a2c6c350dc5fb05)
(k 7 12 0x1190c78cb848c8b1977238ebcc58e3620c659455ca4ca7a9c14a58bb79a4aa694bc5891c75056387dd8c8ea4af36ae0c3987aadc8ea86467d9871ca1caa17e9eb233eca21457ac95321f6b914b92c6dc20d15cac6932e2a31662e56e7320cb1bec8da8b4b82c2c5c43fae25c6bf53a28ed1257cace971f)))
(br 91
(br 55
(br 105
(k 6 8 0x358869d12209d70bd55a7b17259a8c7a87aa8c829ea7368879c14e517aa35c96b132f556a0c28ae55f53a2448db944687d7cbce9a1c27a9ad5a2362e5e68d08fae5e62e5ea9116ba5a763aa7)
(k 7 12 0xf54245bdd2bd1515be3af31fa728215fa729ea8339841bf546172359063f3fa8415ac70ed6895a7348876a15461471d0e55694e51bcd1a1cc9489176944e118a768b2ae5ca3b4e5b88e5a4bcd431914e1c67294958de66b20cfe0a67f0f35093283398f314e548f53ccfb1d51ad42e6c6227832c658d7144d2272c2f0e39513073b5ac6f3af88ddc479c94858f3a28d151485c76e290ae69705))
(br 63
(k 7 9 0x28cb322672871a26bb5ad7c7a8d10a13ebd652475257194b0e72907d1476f2e8b0d8d1ab9089a968d50b1e0a830b90f335906a73b8993cd963cc72ba444d8a2649d65bd56a13af51ea20d76fd29b211657e87a9f69b0905cdbd021edc238d4979c754323)
(br 47
(br 65
(k 7 12 0xa539b2cb5a42d10a9295a20d5255cd9c4c8bb1a6919cd4a6b11342ed6908d119673079a329156b1c5ab8c69a0ab9bc859652d12522928ca458ead12239a167bae6ce7d2d6172d3a5c7c5d8a35c858d2394aec6896a5ca8cae52c3d533230f591882d8cf92e2f585ca43ce3a3e9dab93989920a3cdca7e8d37a9f58ea1)
(k 6 8 0xe32c6a344c1dd474b02b902a135873142bb3d947231ea3d52228a415aa8d358f3518f5122b90517aab4f6d3))
(k 5 7 0x1468314b518bb0eda5a8d061eb532bf4b699dc52da634cd61a75338cafd2d063f))))
(br 55
(br 83
(br 105
(k 7 9 0x1cb211f30520a7cc941e7254edf472824913a88b8d16fb297a8f592ab4554f784a521ea7d2ccc57c858de76547e4b4d17231cb92f83cae5c21728146e52928f515af3252b5c84315ee58de6173797adc6a31d)
(br 81
(k 6 9 0x4743d51d59d2462ee31b2e24192130ec5a8b71af88e85341716b90533cb1f074b2322d471af63a244b7a4b1d8285ab8ca6891768b7d363aa194d4c2863a31470c74a63b41f58f7d1db512850723)
(k 7 12 0x7b061aa4d641a148daa705043a985ca4cc38da9616a17af3919ac6487d5ea0e064f0f31fa5bce3aac74f6555061fb1d20d4244caf9ac5be3a728e9a9a841f55a838c9530e5a9a375f1217295179d2e0a0994989d3d89113d067d28592c7172384963145e98a2f56ae179852de681b859208624542c51e70518a3ca067284a84de6b53589d394409254157af307d4ab25661f4508c7469255ea1463a65067f)))
(k 7 9 0x798b98eb8c6494c831423cc216c6c94988da4c3cc62c756a7f51bbc4a63a7e83d706fb19241d4c76c8ede3edc638c4a952c512a58952a12c67682cf6b79a0da61e76744c53079a76ce3cd428382ae526c7))
(br 43
(br 83
(k 6 8 0x7b0535d8f6f30df498cc2a6a340c9e778bb11dc1d2c64d4dbe830bb10aa31026b08d28c6a7b2f97159454aa2e1169288856a85da8428a0e8a20c7b54ca5bf23)
(br 99
(k 6 9 0xd3230ad286461db23948ad5ea0c4a506178f50ed1fb8391dc5536f8477074b0c1dbec6fb0e17e874dbddb232fa8c30450b7d0693)
(k 7 10 0x52d06bb15a0a59494542106a11f650a4444b55662ec5ed6458ea648d0b3dd85b8945462522788683196fb49b7c418bd1965ac747eb25461f69116a5297a8359894a0c2e50644c215428394c8d760fdc1894942cb91acc3ce96bb7783cd6a7d172a13ec649f6a3216536a617db38b9a4c74c9a581637ab25fb297dacdee7f)))
(br 175
(k 7 10 0x3ec64a8c828e53245ca4b055e9257e96b54cc1aff63a6acc325ee1425191ca5a0d763eca9a0d26192a3020d270548acc44c7cc6d6abb3fb7c2f36352cbe1cae33f85c63e4f171a58c97187ab25765f518830a1419dc1cab9418e3649fd26c707f2ecf60967b598b8bb4a9c14358b344d6abb126e51995328b4b171a5850ae3295e6a6df20a2f4e331c960bab53247e7f418a5dc43d6524951ba697da6a7)
(k 5 8 0x1eb8358cef1a654cfb6fa4c3dcdfa9894a3f5369838d765f1061ac35942835d8a121b7e46a7))))))
(br 169
(br 170
(br 183
(br 201
(k 6 10 0x1bc1ccde930fe47d46830ed8f8feb70e18eafc419463b4919fd6e45470bf57ecb2e2c28e541472af4396223ae2aadc688a97e88a2523246bd03ba0dfee1be8bf1225320ddaa7)
(k 7 10 0x539de3bd2ab365c2fdde3854e1c28334c598419e4d3538ccee3bcbe9da3a5218ea9d421ec5fb2d6f6b1065b87aadc4557f67488708e649a0c34c3dad4deb73b88328c48cfeb71eab3afd9616651a0c519dc1cd26bf77861c2491c843ace9908cc449ca41870e04246378d828e939642a11d6205ea90837a8c729fcf6b707f5aa466a87f40cda2d523338ff37b8d4f4d))
(br 177
(k 7 12 0x2fc4f9bf87070e3f1b7d32ea494d1bf231bebf65e04928df49482d870e38d931a6093b3bfd7f891fe2d5c78dbb83696e71ddc14ebf6f8ef71e5c399dace85fb2f2767c08528f5c38dfd5d9c77af4585192fddee1bec54c3ca4c992538f2224adf3bd7a8292510537a843d4fe0a18297a8376b7c8290550bfc23ae37085ab8d7aefcb892b7c3a5be77ad46f97e3fd421fee377b8450a4b05c3870bb6bf79)
(br 192
(k 7 10 0x142df20a6997f1547cce8e52b444722ced34888a182bb63e3362fddb05bcd7c3fd9616ebf024e4dbf8720b5f0a72fdbe3d6fa71e5e2a0a182dde3f7114913e5fb2f2e1a6bd44413ee139abe3bda79d2be2fd97938a8ed23a8308aab51d7f88317ee176d24769035fb2e3f67)
(br 195
(k 6 10 0xa17adc423b711bf29418b386fafee31506fafee3796597957c3b4f58adc54f9310bb3abf25070bbc20d4eff8aa536b)
(k 7 10 0x42d295fdad8f57ccb834dc397be865d7e69b864a0d38a8ef94e14928d38adf6d76722a82b3a1db25af877c546f9a644482a85255fe5ed78d0bfb5b1e1156fd641971d8fdc6ee0ed5fc14182bf65dc41db29418475c2bf65e16ce32c445971f0829ca76e4469c571b7723e1beed94dc6bf93)))))
(br 164
(br 142
(k 7 11 0x8c91f3bd6ae32168f8e9b7a840f2bf06f5fdbf0e07f5f8a30febfb7e1ee2014f0ebf3cda6f367187b4ac62fc5fdc4cc861d7e79b4de6ce2d45b9868316ed30b139873488c3d9cb72eafede3f16a1d67f5f8a5bde3e0b93fafd2538ddebd13a728bf16377869d36dea713a9f1eb81268b7afdfae10cbb3abfb38287474d074b4cbf5b94385b791f0d359bbc247022d5425bafee329)
(k 7 11 0x1ea3d4ed5b9c6ad179c9b942c6bf7688f96aed5b9c78d31a17a3855a3b5de0a1c6bb6bf79b185e9e470bf5cb252521c715c688fc24719890bf7fe1ecf15b89211f21927f2fc5f87fd1dbe52b32424fba47f96907f5fe26ee05fbff1315b887ea2ba52320735f9bc1cd7e918ae26df67b185c9e4c08b734edf090b76987f9e57f150bfb78a13fc85cb4d))
(br 176
(k 7 11 0x12530e3f418d82b7f0f4d4fdc42eef50835f894bf542df1678abfe9a1bf290bf85c959210562d341c2fd92c2c3fdc218a5fd9c5fbd416a5fe5eceefa68b3c15fb154fd8c5f97d05fb162b4d7f81c2fd636f3251fa2f62b7dab8294bca9e2b5f053b84b3d362aff0e61a652df50613e73c58535ee9fcbc7e96e5)
(br 179
(br 146
(k 7 11 0x545262fe16126df08385926bf569051db5107ad36d2177a6bb6a210576e76f397070bf5bf0b4fd8c5f85696a3460a62b7c20ed26fafe168f8bf2f2f516627d7e75c142b57e54b86a31d0fe2a269ade3e26439a0d1f2f27ed7d3e1ac8aa4c5e5275f29a5f441bb5720f6950e69f70c7d7ee5)
(k 7 13 0x21264ca8d360a1a2cb8adc429b1113f05749152e5eae509d5f8d16597d2a25f6979104f9967320d7f795cc74326e31305cbfd8e0f78ec7d6e11d688a2c7d7e4d1fead02971f4fdc69a2f427e2ae1bea55132de1cd261934d4fbbc6217a3fd26c71ca0e541ae63eb732841c7c4aafc528bf3985c69b054a847e3af75ca7c4fbbd6719))
(br 146
(k 7 9 0x6345f87697ab917e284c741b86d608324dc2ed3f6bee50fd828728a6bd6a31fb587eb7ed31d20613a7d418e13c90b0de937e85f876a8506e11ea3b53f056f871af48a8a371b85de0bf7e8931fc9f52e34454fdca850bf470a0aedc6e6c52e1ebf63)
(k 7 11 0x2cc76afc2fca5729716063ae911d23a4d5fbd482a3a14db88f78ea244fa8e32cb05de9b051da7ac56e2294a2c642fe2af572819357bb83fa8ede5bf36832ee394f581afcab8ccddc59dbe9ad38ea9c2854d8291529b057282860a8303f9e506414e139afc59b4e3ab9))))))
(br 165
(br 164
(k 7 10 0x19d1fefd484798d576859b947fd8dfb09163768a717ab3798586befb47cbe46cb347d6e3cc7fde593586cf1511f2654a15b1b708afb9563768e159c41d8c396cf1f859e72513a8aa16384709d31bd79678f91f3cdff1d)
(br 179
(br 146
(k 6 9 0x63b4c42d5f4f8bb23e735f91f2bebf69b941ab510c0a7e8a27d7db5c7d671d2f22a389a6979be8830beae506df85d8c54572419ee31c3dc3baed66b94f9def3)
(br 176
(k 7 10 0xb18ef79c54728ef79d1402fd22b360c56e219691dc6cafd0f38489f0bf132ff69b9413ee113e5fe1dff630bb7fbce2b7d24617e5baeda62fc4a91f5cb4dca61c34c83c3c2ec609f2f319a29871aa59e16136516e4f8ff1667fb3e9f49c55e74d)
(k 7 11 0x4747a91d6a90ba2acc22abf4a8b35cb4c568f3a28ad474fd7f9653f4489674d07fdc69ba34a827e2aff3ddde05d89369bfd8e47d6f4d0bd51b7c28dbe65077bce8a8e84faed8b0f7b2a3b45a6acd7319)))
(k 7 11 0xaf95f72c848d8828ff8ae4c456fb83ababf710a6b85ca7991b7781ff1b5f0e55e9e77d1e6b195a5e8c6d7f1647cbfbeb1cb5d1643251f20f5a6c94166bd8abbde62547ac95ca3fc3fdfb4d23e30f4d0fa7a98afdb2c24af91f5b87d18353d95fa60c60d3e7fa3f87a6c1427dfa14f5f5b90b29aff1fef5bec56e361)))
(br 177
(br 164
(br 166
(br 95
(k 7 11 0x35a4d1b0a733859bd5222375f3fd760e6ff22b1b4fb448483a3b4e51bc40cd6a710a7f5085cbb64a1aa910fb25425f29d2deaf9299182e476dbcde7fd9e1683216818919ace6246cb07298d9641c0cfeb7)
(br 119
(k 5 8 0xaa96787192166d5166e3c1851b8f3669bcc76acf23)
(k 7 11 0x92b8c50a4c465c6465662cb1950adc7e9877c8c75bc45546e37983ce12352743f5071914663bb5f6a71c61054e29d9247494c2d06192a77d85d8e341adc72c6c71bcc718a7508831c6f759b240c6d50c641b1c49596b3122b953beebe7f1063f4f5518d3498a1464af8d561bed4eff03b542d5586462ce3648cfb1f7151f70bbf88cbccc71671baf9651065191561bedfe9f)))
(br 170
(k 7 11 0x29cde2bf0341b252317a4a43fde63a2f484d943d63b2917b811ea9287f8ede41f9522a4a6ce2cc4948ab8cdf5f20d923d4f33be4615fbcb1c3b5eb293fc7f9871b5f90c8e870bfe164947fddcc690b7edfeca948474ff935fede772327a894afcbd8a90b7e87aca47e9297ab863a91)
(br 178
(k 7 9 0xfd4947e8ed5adfc768bb8cdfb9d08a9ea67568afbcc70c957a0e15fd7dfab3071ddc355eb83af8e31da7edde4a13f8f60c4f97e7fddf3a27c1fa6f5397e4f99efefb07e95ae38a877b8c1c2bf7ec6e4b79)
(k 7 11 0x2f4ed14a76ab48d9f457de6b30b93f97e4f8d52e4be2f47f71bec8a96f2dcfa2fce35987d17e7f0932757ed57485d2de7f88dbf5c23a5e6e523624479798bf94b554202757185ca5eabf2361c2b5355c6ef0f5948d379bff2b1d02ff03831de5fa07798e85dd7ec717eafc6c384fdafb8f3a1fafb2fca53ccbf97e2f31b77b843547f71d7f1b25))))
(br 170
(br 144
(k 7 12 0x1512535f1d27a97d94afc3945f95a6f85bfc4f8bf7f9299187fa7df77f0bfbe8f36a9c7250e520d5f5b8937f85e6be5fefac70a8e5df6ff4f8f51ea435fb2c52a3a0e13fdbc5fca5ea1fe831ea2faf53b9a47a8e52fef54e8c557e9a7f7d8c701969dbfbd72b6f0fa6385372a6fb7d7c5a872b24c77dbfde65f5651297aafc64deb6f81a9ca68b7b54cdb8de6ef)
(k 7 13 0x64d97094afd6e1120f54199e466f0f59188edad23379fd4f6f0958483fafc9f65d7c5b870df4bed953f8f3024147fe06fe494e31c2ffcb80fb4f97f7fa68bb798bf17f8917f916072eff8a98f1bec7b1ce33fea2254c7b2c6263a2561208385afe2b7f948fb1f6bf0e32fc5fc8cffcaa0c7d83f4f591adcfe0913fadd7ecb3bedf67))
(br 176
(k 7 11 0xbf02f57359b3df41a76785860f1efd3062e62b7dacc942cd2a07aa9df76f63e062e4bf1be286df0b0f78296f20a917ec647a874b55863d4fb7bc24629fe7d8c554c56e220cfb1f77f37cef07ac944e97f4fc16d25fdfb0b0957a89504ac8d7ef5848bf9fc9117e9520dfb2910514a2fd23197e84a8a55cb54254e63cd72e5082166b937bd6136f0ff3d57e34de63069f1ca7f7dc56cf4d)
(k 7 10 0x769aa23ab5356de5bd037e8bf3069f13ef38a9514541dab9a8b0c71bdee23541064fa554afd0bb2dde715bed343bdc62cc9f8d8d342ca6bece3908bb85fae485d5efa71c86f2030f074d4fbecf320a37d8f1be5fddea25dc14a60e5616dfbcb1c5c91555ef23ccfb0fb6f97eb9c1df6cf25))))
(br 171
(br 145
(k 7 10 0x6fbb652b38992377f37c3d64250acebfb28426e2a70a737afedf55029e52fdb0894afc5f57f1da4e0c2e23d643555382a6e3556f87f0275eb5590a3a6f02def590d54dea75f87a9fa1fac7b8d54a481cdab55b2bcd3f93)
(br 181
(k 7 11 0x637ac7606bf0099359569a9f1ca31e3b1f5fa43251064a6be6990917b1d0a77aca57e19dc58f553723770d38ede47790310356b25063d5135f85fbfc3cecaef69df642206475a6476a39723a899a79317e23abfa88ed1fb051fb1d50e24778c9538f52846fad506212ef699094744753f0344d7f7db8d547793e1e6ff20b291e68192564df5066997f67)
(k 6 9 0x539555f849c0c92c86be494929bf5f2e211559e3692bfc1c4c7793eb08d32aa94d7c4fe3e06494b0c0c64d2492882a9e3e1431d495ded31cab0961b891524a4953ef916a1c2534993f1da4aff071b)))
(br 181
(br 179
(k 6 9 0x35431d26bd3b5250495aa44c89ca6feed19637ddb71aa8ffa6d447689f79976041b1d26f3d588c9db81a883278549d550344e5345)
(k 7 12 0xc6905c0a074d047de74dc083cdef450b91a67dd15e751c689f31ef21ca1ef1781183b4915a2dff0b2505bb2edea292514e5be8b4d28a3545bd2af30e6e5a6c0f0a6343f62b45b8d848c8ed646525bf0a1974d20a4141cd5ad38a8bfd14c7354949fe2fca7c598b3fef204379eaefe9da8881b2edf8d9097f4a4c29e61213fade061c2f33b48dbf54f6f0e6226df0b584bd444dbe2b5ea5576d46e355))
(k 7 11 0x1695842fe4ab3aa37f0e33f96138d4ef31c62ecfe090d55d62b5a66f5386f6f849a4235529b8d557f8b14db089f6164a494e5818a683eda64af9a48ad0b34fe3c24a2cdfaf97284f992fdb8d84c29133248a872bf60ab3b8d540c93eda64a1d71594d27261cb61303252c2495cb850ad3b64a3f4e5b08edaac0c16f052ca4568afdb082dcdf82af407d5face0afd1beedaadc7171b)))))))
(br 145
(br 167
(br 129
(k 7 11 0x146619bc1c2570e12b9fd46df0e17e88ebb465bf6de4663e0bd2e4ff771523f5c2574d81d9fc5ca0d76c71d2173451ab637991d265fa2ecfd4248491f2ed72f3a8a7c76884972ed468f30b979c76320809bd86bd1eb177e8fd09ca881e63ae118efd138f53f62e5f3f817a9d79c743cea2ed0bd4e8bd3858efd4d88b0de79a6c534fd1e71d40856ad4c34e9ada6a7)
(br 141
(k 7 10 0x72a4abd2034d24a1be52ed29a3e64a4049f38c94be5fa29c2154f192ec5c5638ca7ddac3119768e5a29fa16f01192e3101519bf0b92b84aa880a9c62d2dfa14e4fbf7264a5551da404a77ed348246494d54a6a7ce51f2948d222efd1d2ed538ed5caee8b091017e90177854ef2fd2de1fd6f77c047e3a4ef0ef5bc2c28ca7748efaa8b73be036f5e8395432540492bf5c31d)
(br 144
(k 6 9 0x74ab44a4bd74e3416e69aedd34d2aa38431dc345c682e576e9a6b9427eae6fbd40812dd52d318a639a614abb1df6f50945d239d7a0b74ebd5c31d)
(br 132
(br 111
(k 5 6 0x3f4f5070dbeaa5fc70dbec753095315fa7a87098b851761fd66554e753dbe8b71)
(k 7 12 0x3841bd4e29c9ed30b33783fae56e1636a9041367fb191d598fd7aa154e07937d14c91453f6c2116539fb19404df630b94d8509fc72ae56e7363dbc2f51d5c8bba3f17a2879c7453882d50de5bd1f5b8f30f540dc54f4569d2c514775388bd16de16f1da58e32f4799ea7ec5ca8857b1b1c0e7457a86a9ac4198a73b1adcfe1e6b30b931cfa544b76ad8d3ebb))
(k 7 11 0x29c20dc27f08e9fec6d30fe538adadce623a7363dbc24b2927d86bb0e14a6e2df17622ea70de3faa42f31db89298baeec612a1fdde1fd8f530e9073bfd563b71b79292b65e48ea76df531a27396394dc5bf4515237dc231ece2ec70b1e2e14ead31c8b98e7f0e93d6e2df948708de4fb1c40445af480b858f718ed5c31dc20df8eb1ee22b6a102ee8aa1adbd62f4b)))))
(br 171
(br 111
(br 137
(k 5 8 0x76d545fe4a0e946a12c7b888ba9bf447494b85eb21)
(br 97
(k 6 9 0x11d3d5791d22edeb5b0c51c309a28c927c32ec7297ed8432c708b17e98b09b887e9eacb8187ad6c7ab2e4355153177177e8ed3f60725)
(br 57
(k 6 8 0xaa91792b84908bf709257ebd49097292c744251da8827d2b097e8c517262a8c8bacc255257eafdc37728a4242fd0703aa884d557102857f097ec5eb6059b86a6176f58bbf47ec0e4b63)
(k 7 10 0x242f547492ab623b71296ab510b8d563a55464d6e12fd22292864c95c22a7795563a28b610bf81d56120b38b8b3a9bf4386a68bde4b8820d7e5dbf62f5b1ea3de122b709a28ed3d4e192d84385fa1ad9981d549763))))
(br 95
(br 126
(k 6 10 0xb88735dbd56112a94826ecea58d5aa5bd558d8b0a6c509cd8f090c75c6b623431d1b670a6a358e8ddc6ab1d2a6638f98984593e53c0d861329d12b297a8731633fc6c54962264c950b1dc325)
(k 7 11 0x1722f2c58eba40bba2df470c75a6f51eb491d25d95b2a4bb69d544d8ed3987a89b72d3480a3a7311d748ada3f4d7aa15a7091c28e9510f93fb86c61a6a761c6c0c392a028b29cd62028ebd42e57ae54d8e547461a3b250e5142ed848ed8ed56a303))
(br 143
(k 7 10 0x9b06b698b0bd47aaa31d49536a7039bce3a9f062a8c7ab4d862024e9eb7d5453627439a07514f83bc0cb08ed81a6c6a9da7363c242e31da888ea9da609929b1469acc476a29f3981e43cc74dea723a4688d5358a9f6195149492d8415c9f5994d475eb710e18e91d378a523b514fd9c849018e91d70d2536f7)
(k 7 10 0x5c462643451fb610f58e91d90d548e976639cc47642b087ac845ac0eaa485610a790d54aa95d8e1a70912140eab1d73a6c8e9215d8aac247191d2eeb721cb91b8582a6f592a65fa17992b0c50a069b142c523afd11b8ea8a1d2315ef5ba89017e944aaa4a7e881bf5217a826dcb55314fd84a671e9f))))
(br 165
(br 187
(k 6 9 0x1def517aa98192fd3fd4ec6e111d819763dddf6723263903a9925474c723a5ddf73e24af777d245c6de07779c84426fa7ec5e8a3f46ab16f54744262e1e656bbe4345ce88bb7e4b5b)
(br 179
(k 7 11 0x152509df250fd3f9eef5050c949b6385fc06de5bc31d463d4e617ee53d5371f8180fe3796eb9ba9064fc7def1d074d36c206fb7a2c2fb4d209fd7e17f6f202728a38e8b70e513b01a6a22bfb7e2ce61fc69864d84ff6f0e97291928cf78ec7d3709)
(k 7 10 0x11d084c0717611fa6f94909f84903171a6c2537618fe1ca282dd8f7122e0f5bcdf51d90d148498e0c58eba64223b7111d74c856e1d3638bd36b65151116e5f90329b014d8204ed16f87b8d146262e6247aacee34db1c26c36f)))
(br 173
(br 177
(k 7 12 0xdf5bc5c63a18f6f0e163a14bb5f8e16fbf47e9c29485faec508c362b7e2f4528a2f25dd148e8bf5de76ee23aa905bdf5eabbbf97d0d53171a1c21ea70976fa3863b79a2e24476ab4db7c848c8f331d7631c8b8fd9492145e8a5dc7341aed7e16773a6c0e97ea0dcebb28ac728a38490d14e618430a6c379cda626418c96a706e835dafede3f4f507ab168b170f5a6dc5bf09)
(k 7 11 0x23ef311f799ceef450e1a891f31c1795bc86fe8f9ccdfa2e7c7b971809012fc8ca02f71ca26e32176c72fe0309a681ca3858b8d079629e61d2c7b8e17131d1ca18a5dba5558ed364245c3969a6f8bfa6c4d9cda75322e29ca6b1cdfa9c2418aefc2aa6f719f399361cb791ea72df479c771211d629766fba43a61319a6c868b6f))
(br 162
(k 7 13 0x3de3a11d1dd865bce6f70832e4e62325cc758703b9c7c2077907eb7ec6e1bb8b1b7c94c6eff2531e30c4a5bf630c394c6efe0a9b1b84e30bd11d5396ee181c7eee42d2904b1fa9b638576fb847aa423b48384a9c5e85397e7787e1429b1363fd6e3c529035b94f9304db1cdf2b9035b86191d4dc0d4f9b70dd4778e18483f4e159c24709fac36fdfedf55)
(br 168
(k 6 9 0x7eb7c3863a101b79c31d81c7c23af724a30ce18ec0e3f7306a9cac7a681c2c742afd6f7e9630a6b0e3b1f7b88eafc3969a394e18ec7e0767)
(k 7 10 0x1361670139b4c538cb5bc0ca4a7c5fdeea68535fa1fa9570dbeaadf1a6475ee42453c76de27cdf13e23af7599cc338df7bb0c0efc0af63a3f4df84dbec620214e77c76debd16392b86ef1b08ed8e920e68d89f2167fb1dfc1c2e53d5963d47a9c31d53dbeab21)))))))
(br 146
(br 143
(br 165
(k 7 11 0x6abac445d664e347b9532cef7709153ddea2da08334e9b0ba2d9dd70115f2ce51c5ce6534bd4d873af517a78bf0b559bdc80b4c51473a98bd69b1dc22dcb931c8ba745fa2e2e4c7276fb6d19f3986d4dd35ea16db5881a8abf27ece09b81db485a2f45b0e1c35702a2d5dd6e505f94659c2ece59dee54d6d09ba9d9c699cabd039ae5ca2ceb77ac5e071d)
(br 171
(k 7 12 0x2ab212024069e70c6c1536fd454640c81b0c70bad3e1031dd869f136708cebe28c8195adf1034d9d6a70e5a68f9569038ea7cde515511ee2e5d6e12e690c2d06b522a384eb8d87a8bca536b0e554dce3b5181b2446c76d1481bd6be1371d0bca6e06f52d6b3baea259c3983995dbf531671b70afc8182e7538ec0dea45cbf759eed3)
(k 7 11 0x40c56a07531777085da035f17a82ae480b869f1b03955229da77381a361aaeb3deb646c1cad3695770f55fd9cbaca63b03a9d4434e068d92122e1a721c78d331ebf39eceeb0d3798f33ece66fbdeb615b211db1b05eb95da8ec0ea745)))
(br 141
(br 167
(br 105
(k 5 7 0x1c285b9430c1bd875f5384caed6ef9094a9d4aef)
(k 7 10 0x949c22a2a982a843e576294b9384b21c2f73e50ab517a898df70b24808bb3b480c1542534ad0b794aece55a86fc0429b0182a844a5763e53e72ad43e58670b248f5f22e2d5055c89f32c4f91c27d26b1a8c324feb370d2c8e9ca4060a1f2c3648a914f03121afb0eaa216730e17c89f829927f598ad18ec9064bf4a994831d52a73debec310520b1d7b9dab9085d2d0a1932954b85426f))
(br 171
(br 95
(k 6 10 0xfe49b842cc2a7153f92114317142cb39a4dc363077b9c1fb0356be4fa24cc91531d70c4c54d263f5ce0c97ec0c1bd4ea97cb0c3bc1de850d614d426f54d4d4eeb)
(k 7 10 0xc30d33262661a9c72a0231dc2899fc166e17587ea42e10b9858d12e5530537875c15ce2f30b2c6e10fd2d5c39b39f1e14438c37acce6e10e1a69922435982b0ebe9f14645ec60ba3ba14e62bebb0c91db1d539215d9f6260e69f073598734fb25c21bd01455d6ef))
(br 165
(k 6 7 0x17722eb6d7c6f8a9b16ef1d073808e52db01b0849afcb3b18931661ff16730c93f83fa4d6763af849acd73166404c9779cc3bd735197eeee1)
(k 7 11 0xe10e1bca2aef17a414fe315cedf20a73873b0c2ce16eb5f894acca710537a7c30d4e2ce16bf54977564636e627ed7451295fd8e2a27c3bd7a152b3829bc0c90e6ad49b84ae284b337afc27e164158ae76fdfc738edb190161832ec67f101618ef166332fec6937085fa4cc68a5bad54498f953b26275f))))
(k 7 13 0x28b5115218f0541837b1da7571beabc848e84cd46ab031a615b63c4eae2177558e4258ca2acf518187eb7c405fa2fc1ce9a1cce55fac68a16f036a87ea9ec92fc29b51818e50e6bf7ea841febefb63bd47787da4d7e1f51504292aa329e5fb9542fd63b847d97653c34df6bf729e637d4f1ce53cfa4754301818519a6a71fc395f6bf8aae46a8a124c5c95b2169da2a8cb36fbae9717)))
(br 143
(br 171
(k 6 10 0x3ce8a7ca134d17eed0bfce8bf1039095a830e181a9eaa2ab090f3b9aab03a6bd41ff1baa955a2c1417e53dce0674884dc43856b53c0eaa0a75ab86931d)
(k 7 10 0x10b20a69c6c5396bb696d82a3b51121b79ee177718dd148e94d7a8b7bae8a16d7aa8aeb03ad3b451f6c4db5ea82dbe435b192424d3a7aea5b4829eb55026edaf556dd6421ee2076db8bd4b3ada34d190d342bd5ef1da88ed13a76dbc285db1b1ea76c0c3d47a8a176c26de0b776bd6068309b46dda20d6f137037aab481881a0d6f7bc768b53))
(br 141
(br 167
(k 7 10 0xb532456adc64b1c778b55b9febb0ed2e2b9d8d422d55a0ed5bad5760ed5aaecc923d7c58d22568f76483fd4620aa37e859bf4fea71722d6a6414f7b9adede3b505050ae60a911da5aab47eb25526f1fa0c57eaedf20c36363a5da9dd23e47f862bfd76fd077498bb0eea70c5215765be2e7f50c75ded3)
(br 171
(k 6 11 0x22b750efc79febb3243fdfa8282fd6330f1ad54163a3f51516a50c75661fb050bf45afb1d74d242b5f20cb3fd7dda5acc923b0bb894d414779d31d908ff0ef131898ac769355)
(k 7 11 0x54955a2a84b0aaa29dcedf28a20af93acfdb19923846fc4d5a54450d2445d563abf0c97583857f6330a2fcc6905c2a8566116bf74c769231a9114309062952eb538e93bce71daadbc1155face923b43aeeab1a8a73aa8e10df32c8aafd265554f13569490ebaad8d935f)))
(k 6 8 0xbb37c34eda3d63a1ea73b7e8a3d434ca13d6e31dabc843a63a7a94d18b1d1635d992f58482a36f7ab1c73c2dfb17))))))
(br 147
(br 165
(br 121
(br 178
(k 6 12 0x8eaccc8d345e632b8d3c27c3456bbda7409fc3a5449b156a03ff0e8d3ec15a34d888b353430e953ee9b678c853d7c13acf828bb1ea7f5aacc29cb8a4ebefb90d8406aad5672191a3b49)
(k 7 11 0x29b61196a7b144143fad6c227c9d526bea7acc29b1953def790a782961474b38ef2ce62bfec34d0d5598cf5c5075f5a8539fdf63bc24c7f07faadad6a3fdf7215e5821aaa73fc4969aef12a5ca4a2d54e146399f4e941b3da715))
(br 105
(br 142
(k 5 6 0xeb14ee92ee5970f4924b5b2b61c37db2ae2106b7121b29bed74f)
(br 114
(k 6 10 0x2d4570e91117fab4be931f24a8f59289d24a5741acca79fe1ec9941b1c8f8f913b1149506465113ec88d6d26bf23e0bf46d6d253d8b53d4a6be506b72322349d9088fbae22a7)
(k 7 10 0x85d242d6930d21642e9f2121b11111132d590a1a5242360b217a9252350d7c85caef113fdde4448891547e9a2169186ba42461af90f98696b90bd6e2bb24285875c848fc14c399f0bac885867c2d5ab31fe8f8e93d61683a98bcd6e4755)))
(br 145
(k 7 10 0x11d5845c45fd5e927bde446dbe55571b090d3b6920fa79222bba7c2c3d4f92bebfb89190ed67c7465cb88c6bf76c3692121bc83d4f9b0e1cb0e2ee27da7d941df772f2be8edbbb06aa30476b3cbed3e3a0b7678ed5fa0c39886d25da52579a7a7dcb5b)
(br 169
(k 7 13 0x12123ee501cd7e16af737c4197f0b4fc362223e9283b5961cc7f41c35255fc445ca3f198e827d6a47d7f112cabcc65cb6711f8e860bb485c547fb944e97a47e4a0e69d76c757e4344959ee53e40f2edb8856bb449bdd9f1d5ad2430f211678fc743fd821ff678fc4441a4aa4c2d6a0fe23acf3984859e7323a7f6091d8dc54446cf1f166275070b5f85191549b04b323637c835e91f59a9e0b55)
(k 7 10 0x5850b55485c744163a9d161908fb85aaa2d45ac842d4a70b8eb04aa8b2a3f6123ee5af955304396c31f2c23adcb658881274fb2dae3a47c2d4e63fb3e164451d19f1517b5c62220b718a9674463f5f23ea78acae361c384e8bb72d36ce0bb92b3c1f3696356b4fb5c2f46b3)))))
(br 175
(br 170
(br 145
(k 7 9 0x485715dc37d111f721be827d4f0d19a7dc86e3930a71d2bf618416a2a77d84ec45db6f08ddc5ea355f629c5389dbdb0c5188da9f275376ca417edf76b3a1cb2121a90d2476e04768889bf810c374e458272deeff5b)
(br 130
(k 7 11 0x5c4d514f30e523b6df7b1514a47689f1d6c3599514a5bf93b891f4a6f71b1215c6de5c5212fa66d44c6ca5aa12634c9153bec6fc4d876b04eb0ce5bd8fb17e4eb0c74c4ece29cc30c31c982fb90d6c94859c34ed889194a73a3b57111f59c64ad8a77a9ca1ea4741c841069dc88edb8ca72753)
(k 7 11 0x909218ce54598b372872c344718254cb372a0f022cead2b70da88a8c0c769d7131da605aa5bcedb8d4d7e2a787494b8839c850d588b529dab6b69c44a785eba5666f82b5eb132df5315a15af56adac0fe499f62661aa6ed5f86abd475af47494f355eaad698ed355f729)))
(br 121
(k 7 10 0x414a685956e17b6153c16277b1214454e494a7a9cd61618ad9d0622a13f5192d35f61eea8d363246551119a8d3c1eb51538a77cd860b6b0b966a3217279908cd16674c85a20f53f8f553c85f62cab31d2595f721a486adf4be985c5c445397f2338b3ed969f23)
(br 114
(k 7 11 0x3d40e1a6b4eb72515b7d95390bfca985396a29edf6117e2fd4f5bb58e192853c4ca7d4c4954fa9ace33111f63ee423b476d961a0c74fbeeb61aaadc657123217b195c43793f7f3ed969f230d37d96113b6b0b33fd3dd22274f2c2595fab30a55ec86322cb1b1618d8b92dca7adb4c0b939a7eb7230edb39713cd4e1b05)
(br 93
(k 7 10 0x29323092ddeb61d303b5d4481a931b04cb564240e9a2349194f94ab5ea235f2d30a8d34df9496b8891b0a8b7ecf13828f529af969894d24a4a52c12422fda75b91dfc8891bb58608dfc5a376182860d864771)
(k 7 10 0x11559e4ec2544c3d3ea70514ea4829d1b3ed96c3232a644529b5869ca5110d394dae9e1eb290b17aa1b23a4869d6c3de9a0b7b392590d6da7110d18195b0e681b55f7291aa146a794886d94538bfbdca69214f852323b61b490a727df721adc8efead)))))
(br 169
(br 170
(br 105
(k 7 12 0x19ea70f594bbc53d4e778949bed23bd25b38ec5f868bbd46125278e637afc8e8bf68bbd265dc6799c67929779bc7786767a4d4f5b2221dc4d30e92928953fc48b3c4955abf04eafe3aef4991d129b4842e56de4a5ea53d6b222286536f19db792d3a2d094a053a95539ac33cd1a4a4a111728eb8e8b54e23a94b3c67a9ddeb316a3fdca14ecf7485abfd050509d55b297a91d444474f568ca5de83)
(br 95
(k 7 14 0x831aa430c342bac3589f49876ab59e73092c8475a0ac0c46ee4a6d605ee563a88e06ce60447643792548ebf6de252494c590dac49476e069294d9f3237c27c7eeb20a416de2dd895ae5273c3a743f8df093709227f219d62426fa4c37d228315a90859c55fa3fd154aa7ce6c12de416f23fc58ad7115aa4a5242f6229d76b9494905474a4dc50b11db891db5ca70f1b)
(k 7 11 0x475291798e8b39492944c6684fba58659a9e0b871ca4a41df276f2de4a51d679cf0e13e2f54e43182a382a0c53c33d1da4a437929f29b88a4c6c3b474c7519c9de47a850b3c8da9ddb29b48679bec109f609bf77ad9815e42ccfe3bc95398ef1798cbf546c114f5bb96df23)))
(br 114
(k 7 10 0x16a2feb6a7c4429d3a59dda274a73b49a29cb3aff3653f0f0d13ea790d2f5664954f0813857e244bd3848b7924a69ace3a4845f8e94fad41d2a1a78205d379ada9e0b1903e963656781fd6f6fad886d25da1fc166cf398fd3fadc39891b2850e641bce787b8a7e9f23)
(br 142
(br 145
(k 6 9 0x3cde444579c3dc490d94748a3778ef2f29d34d9d53dbc5a57a4841c2d31f351b7de73a0779d2d1c0951bcdbe9b5b166a78bcab4e95e8ef29e3bee24d708e12b4f713abcbb4858d3adba59f49)
(br 140
(k 7 12 0x205079d2fc494e9498e948b4c7b925c382ca9f39e1d064344a6d34f698a761c5087799ea34970e832a2bf1eec59de50b4ef2452f2678b921b913788d5f8eb0a35a86fa7bdc3a4b2a8cf7a7841da44f97e85151398b93bd466fb39170e5bc4a70f6956c92881345de50de5a74d1d2779d60de7792950a14688ef53a45a6b3)
(k 6 11 0x1265ad254e816e53e061b6b0c3b5de6df5b0c11c2ad5a9862f4cf3cd243a486be4f294d3c7e95b29f7113abc8d134eb7597485c87341d9c5c5f34f0a769d6e1b05)))
(k 6 9 0x3454953c768ed166ef868d314669dbc698e63d4d35b87ab4d4e0de7751e1e9f230d15f8bf1725fc36cea78608f2ed05e4fa7910b484f34dc3d3e469f))))
(br 173
(br 145
(br 114
(k 6 7 0x3b42c59e33c67d3cfebb21a5de426797e0e65f242526fa1f6ca7fa7adc486feac951a685dd3cb129ec7b28fb5feee9f)
(k 7 10 0x69c34518c186dec28cd386d244a4f5b28a727df6384f5bcc8410d82b7eee17ea76984fd252108d4fb7c5b97ed3bfaec34e1a3eede436f22437f14e3d437bee436fbe837dc30d5241a7057a905abc84868c15fe42fb0faa8a22edbbd5434e9a416ee5341d3495fb0f2a525772cacf768a4df4a4d969e5f470ddc7c8cf74c84a49897cd445358a2f4cfa4bdc33c2f5de77519771ee386437f53b4ef31d))
(k 7 12 0x7bc7486a9a94a3a7f8215d6c319f1382a0ca884153e25506eb129475d751aa85a844d56436b89afc4a47cafd062ab2153837a0c49bbcaa82b5c37929b198ea0b7711d2645aab57eff7581472186c745c8cf50a936923a3a6b2566f2928b724ed75585b4c69a52484d317f0b1a62cead0ad39dacde5f5ff29aa87fa9c3fd7e17f0553b4dcafb))
(br 167
(br 145
(br 197
(k 7 12 0x4761b69111c2df453876ca7324341723e9e53f0bb08556160b93ec345cb446554f55c4d44688a71a6a9c8ca6d21cc5c9de69acc0913d4de1ea6f279ada6a716a7a99681a8edf7109114f058696122228ca782c347628c7aa3aa7908bfe3c1eaadbfc85aa29c68c34659724a43e61a7953dc4c78489a246c36e3ad0de3bd463d51d5387b0f2a74fc84fb65)
(k 7 11 0x8dca437c37c37b3d4653e3e5357171a69491825c54f29bfda41eb211f749bf88ca9290a9b8703ccbebb5b8bb4f88ddc54f7f3ed942ef0e0fee528e420833fb0463863c84fee52f24857960a8c86a52d3b8dbc948a49fb1dbc8c2ca6fe1eaa8ca511b789f18aa7072c86f218f7ca924764379c389f38c9094979a9efe7d23a72dbecb93))
(k 7 12 0x20acd849d94828a89771d4a6d38b1465bc2da71b10646e9a2265994d4a5730b051dbe16838290b7ddec798aa87ab1de6434650601f616f53cd0614c8e91a6b53adc254b3a0d8e2d23a6ab0b5b8f30f34e8aabd55b29074dc60a2b606314b4e14a6dc5e71d539bc484b8da519a68bd0f34e95556bd652cf6986facc666ca85a7df76b))
(k 7 13 0x4ad448dc7419f0344ed7291210cf858bf24acfa8c4429d6a70ca6d6d32d644d7e16186c6c6782fd9ea7aadada7052f25ec28c82a9ef321be872e55791db291be37d8ebf82461a94b2c21a9dda1c2a7474729ea3d61a8ec86f3932de949db9bb882b4e92cef23b6160fab50cf284fa3d57eed868ed94dc69259427e1a69dc40c1b8d561b7905f94f0dbcdeec323))))))
(br 145
(br 121
(k 5 6 0x7a99f6f05aaeedf211d25c6aa3de3e1eab167d5c69ade34d774f)
(br 93
(k 7 11 0x1635ec40e4b730edb1a361eacf90d2433cc381a42334edb8d547ea06142df167638b85fbf503bd8f51ea74d8d031d321a48ed44c6fb0c84dec3e4a976d8eaa1037a9f3251fb0917e7c986edb9d7c7c850b0c37cbf8b9d3637e88b96366bd4e990d6c7a866be4f52e2e95a829d6e0a7b1d7dbef5152ed508ed8481fec7170a90bb8550853b4c0be7d4aa85d3717e85287f4cba4af8b766bd6434f)
(br 86
(k 7 12 0x3d42d5eb49069bd5fa33453bd6374f29217e3dd43255890346c49536f76a829e3e9b44ea62fc40dda57e4a9b44eae0e63d4c190b7eb63d4458c190b7c6794e33d431ba7dfcb7ae27d829e9ef58d89b0f5399375f02ddc31f4dd4e07551da2fced74852555a9bb47d8a950bf5c23dc8cbf59a2e2a112a53ee2b105fd4d6e37ca158b8456e2e2fd5b7d869a9ccfa7c85eb63)
(k 7 12 0x45dfb5b0df34dea1851ceded3191a98f5b8b7dfa19e2954ea18dd3c4157a3dd9b490a1768d12f47786f28552ed1be61aaeaf9735c69ecd8d8ed0cb19a951a79db7876c242ddea5e99a76d8eff530bd7d9db5f81874b1c5459adf1ea0e150b7ddb090f9af83d5718f8ed1db09b7d4c2fcfe3d41429d768bf7ad4e3f5f4d87f37c5d55970dbc67d5c5e99a26cbf7687f7c85e8bf768f5669fdab5fb1c0d0755))))
(br 143
(k 7 11 0x46c5d87aaee361d63990370dcc7a8957f9d77baab4c1cc7aaee37051ee5bd4620b71858f546453d542a5ea3b60b718dd3c4e830df7551763eda6f3908cd39c45e331d29af32435575d6c51809efb81d7d363d41dab57ad7ee23d434dea8307db7d3a76c242b5eb1b1f61d5ea18adf0fb6fa74ed848ed0b6964a141bd6069b1da8d8ed8186f9a76f41b0eaa14f8cbde3b53)
(br 141
(br 167
(k 7 9 0x3a4568b1ab4bb0e15691ebe17d66952ad37a8459474dc4336275550866853b46a62dd0bb8d54de17274a14346aa748a9b99be3b050f5568938e8244a156d547cc755214a62c7462bf4af99ee91321fd6ef50ad344ee24c8ec5cfe3f4a553bbd76d3)
(br 171
(k 7 9 0xbb0b9c75cf2507e9cd7623abe8b1c54bbc3ba5ce5ac5c461e063a344619a3630bf39dad76e982d2433e1621651b34c3aedfe42c68a12ff2161870b7fdeee23bc3fd6a2fcd339b3ed63fc53c4ccb1663d53a669da731a62d5cead2c634ce715abf398bd39c2855abf5aaeebf55)
(k 6 10 0x59d242cd91073bb6e2a7898bf658ed30ce755037d42b5aa892d247ad56c6ad29217ecb17e619ceaa1d6ef17e1beab058e82fd8b550e15fc6445877afce749c4d5b7f)))
(k 4 6 0xafaec8eb9d09066b9c63bedfa3cc68b9e1317)))))))))))

set_option maxHeartbeats 75000000 in
private theorem closed4 : ClosedState 218 (0x2000000000000000000000800003000000000000000000000000000, 0xa000008000000000000008880000000000000000) :=
(br 149
block4_0
(br 150
block4_1
(br 151
block4_2
block4_3)))

private theorem redBits4 : ∀ x : Fin 218, Bit 0x2000000000000000000000800003000000000000000000000000000 x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blueBits4 : ∀ x : Fin 218, Bit 0xa000008000000000000008880000000000000000 x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159, 71, 157, 75, 135, 67] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

end OMA.Endpoint109H4

open OMA.Endpoint109H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro r h108 h109 hmid h131 h159 h71 h157 h75 h135 h67 h3 h15
  exact closed_to 109 (by decide) [131] [159, 71, 157, 75, 135, 67] (by decide) redBits4 blueBits4
    closed4 r h108 h109 hmid
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl
      · exact h131)
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h159
      · exact h71
      · exact h157
      · exact h75
      · exact h135
      · exact h67) h3 h15
