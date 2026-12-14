import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-! The bit-parallel propagation and branch-cover lemmas are adapted from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R1.H4.lean. The endpoint lemma comes from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H1.lean. Both sources are open-math-agents, Apache-2.0.
The certificate records the splitting points for the gap between 108 and 123. -/

namespace GapCertificate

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
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let last := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land last.1 last.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private lemma reject_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : reject N g rounds height code s = true) :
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
  let last := advance M0 rounds init0
  have hs : StateOk N g j0 c last := advance_sound hN hj0g hn rounds _ hs0_init
  let clashes := Nat.land (Nat.land last.1 last.2) M0
  let active := Nat.land (tiles g 1) (low (512 * z.size))
  have ha : Bit active (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g
      (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active = active := Nat.beq_eq.mp hchk
  rw [← heq] at ha
  rcases (diffuse_bit 9 clashes (512 * j0)).mp (bit_and.mp ha).1 with ⟨x, hx, hc⟩
  have hxpow : x < 512 := by simpa using hx
  obtain ⟨hboth, hm⟩ := bit_and.mp hc
  have hin := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hm)
  exact Bool.noConfusion ((hs.1 x hin (bit_and.mp hboth).1).symm.trans
    (hs.2.1 x hin (bit_and.mp hboth).2))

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

private lemma chk (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject 218 g rounds height code s = true) : ClosedState 218 s :=
  reject_sound (by decide) ok

private lemma br {s : Nat × Nat} (p : Nat)
    (hl : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (hr : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedState 218 s :=
  branch p hl hr

private structure Certificate (s : Nat × Nat) : Type where
  proof : ClosedState 218 s

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_0 : Certificate (0x10018001800002000000000000000000000, 0x2000000000000000000000007ffe000000000000000000000000000) :=
  ⟨(br 137 (br 86 (chk 7 7 11 0x11d104ea791317e8399963a7127f2527f0923e1bc518970e28533a2e6618b3d27a98cd6122731f0c59e95f9ac26aac92aa62854ea2c59e89fb164b231fa6291f1557ece527148161c0873b4c7e6b2708fbf673574c8596bf1d1859caa30d1fa3f6d6166fd116c5afcf66616f9fd546288fd8eab531fa11a44c7c8fa7e1648945d7d8b3d08fb6aa2604b78b7d7ec731aacd61337 (by decide +kernel))
    (br 98 (br 95 (chk 6 7 8 0x54c4aa1a46a8c0aea39f93742d162b12a23d5e0e68d0c239a24348694c839a24c2955190b2a6132279b9bc1ed1a1ece61959b5f45df4212892128d518a0d5c3885741a8c184de234cda0a2d32c7 (by decide +kernel))
    (br 158 (chk 7 7 11 0x2ae26f6f0f606542cccde2ae25c44a15936b8fd7efa8b109be91648ec64dd1e484255966f4255e0df5112a5445fec6979bc24152895aea2226af418fd4c26a8561897151b9cce6e42484cdea617d42ccebe14e852a6473f27e28b6b2ae9fd4e6e28c0cd39d4557a9c7c5ae662d73babbfe821331f0898fa8e46c7 (by decide +kernel))
    (chk 7 8 11 0x47ccd2311640d0447953379558f845d042a68222c51bea644ca82a598bf406f98ccda65144e551beb0c9caa231e8b339bc3454847e6f532a33f09991e5c564e5790a2d7e6f332a22a7395166e99bec7464854e136d9baaa5b47f8de2aeff39cc6824dd6f0ff99d663a23f331322b31f5191f37868c9187231462a76d4c5fb41cb854545998c92fa559bc34849393254afd1395166e47d8628b3799c770a89 (by decide +kernel))))
    (br 134 (chk 7 7 10 0x2567ec31524fd2b250916693f49d2a514bd146959989c95295aab2427f2514542a4b5f5eb4c428cd4767a2f4af9398fcf4b4a724e6ae49e8a99b5893dac9aaa228c51afefa956189ed9424e95126cd4f6cab59851129e8853350679afd166737 (by decide +kernel))
    (chk 8 8 12 0x545339eb248d0ee32aa464851b0d5229d1a8907b5388554853cfd332949d8a79fd560223c48e8a23c85a0c2c516462fcafcfeaa7192af454e129b9274fc54d1ebfa095f24e8589942c613b8995fd068a1ec99d042a2cba0aa421265d7c9891f3530a367a17f3f27699d444288f255533d0bfaf8af82152a46d7ed7414ce4f4580b343250a16b63827a9d9737528c72349b8610c2a9a089f92654d058ea5988aa9895e51b370cf0a965a24bf9b827f6355c57d4d9a9326a46aa4848b0d4d5b9aaaabfa0cc52afd (by decide +kernel)))))
    (br 145 (br 146 (chk 6 8 11 0x32aa4a2a16194e20714fb4c4254597c2cae8556f73f0a28593f186f72f27945504389453e9b42af4ae87b63a16ad11d9f909ac93f27aa2acf594b93d13db19698ecfd52c5 (by decide +kernel))
    (chk 8 8 11 0x1372baa8a9c5458684b1429d0a146a952826ea2a75682d751b1a559a28c99ab24cec77f0cd2a6c69514197831a64c3505473719a52854cf697139b5a148225cad07316ed65ae7e85aca9d8b3d18614ec7af863a6463a9d5a29c4c92753d9450565a995f9e90b4ce8a95668abd04bf141979453d9394cca2dfc264f69529f0b3d05f552accce731d62cc40f3632548d5382d72f4fc1958f5f53a6d0a49c11b3d53b365a214468c9151aaa9d0abd2a210a5b539862143249a32aa4ac91fa9e1666a526610aa75567e0aaa154f3f1465f6b733a8b163b01 (by decide +kernel)))
    (br 133 (br 146 (chk 7 8 9 0x1552aa6268b2d26e4ee5aa914f28823d3398cdc2fe6f6986b14998539b9410c5a08b7d166e4f978952824b65eb327697b4cf60a91c6c2d32fe5a69f3347af415fa6cce5a0679385faab9396accac8b3b2822f034f1675fa6cce6ead (by decide +kernel))
    (chk 8 9 12 0xa7a83630d347a832715b21295a084ad064e26e2da24d73b1a56832fa284ccdea51539d857d4d378486f1374199a565acd099b2d4a1bcc32825d4afd3666a94a8a9d5533568c318aa294d84cdc5f84fa3c732fe26466a153e2fa5154a0d8a18a8f2c3094ad064e15a4c9c5090b34a8c70e6c528a62a56e74197bf42db559c899a289aacc1334559cde9e2bf4553e661bc61b4c4cd3e314a7afcce0c5a2a9a14dbdd3ea73347cde4e1d4137374ab0c576765966232cb888fb9a544bd96cda2cce5b0d (by decide +kernel)))
    (br 153 (br 105 (chk 7 7 11 0x2942363a58422d1e42d6d37a289b2d73d8085f4c35f0a9b48ae93daddfe5e8f92af4214a294d51537378e80de8b4c959302555491a1ff5b15b4dcdc4dd1a28efb5f42c76622be26d2e8d0ff14e4f4c35f46a14b48b4d6d3d1faa428c29efa6fafc9ca28cb9e91d604136a99cda6b72f8689909bafa1454da64ac5 (by decide +kernel))
    (br 101 (chk 8 9 14 0x911364953154cdc2a6afcc5532d15f9884d861195532d80a948f896c344b8c739d7d3643d2d9aab42cc6f52896c349d8df3d4a8a2c049ecdc9d86f0f22a4dea580cb6a25854113bb3c366a0b34acf4528137853c86f4888d53cb52b311655481958e6f136a796c343786f2349b52c06becd0a9a94afc3c5e6a654eb258d2b379e859952244a756a94afa6e57c37d4c57d5337aa65a95989370954c55a4c5532d86bf42a4ca538afcc41be7611a67afc7e1e4fc5785499e3e23c7e873669614f4c34bc7d0e53c418b5bf4e71f37d4c4d91d4f41d98e6f32837a5c31cde7353d7e6e4c454d6b9ec7e82c5 (by decide +kernel))
    (chk 7 9 11 0x14a2a58a9909eb163e0835ad3e54d6b37b166e8525a131969dc449faa504f6828354b153213d62c7c27f5313e6362cdc3168221b2721ab0839a7d7b9eb166f6b428fc0a29961a855e937529310830bec767e857fcdca7c3d8a6709eaa52d13196bf52a21c9f13e27d12ff5058aa3 (by decide +kernel))))
    (chk 8 9 13 0x25a9925a9343c242c5a08282a94cd4d06334568ad4de1a2547fa6f0d66a649bc95277b19a7e91f3153719b414c86299b1f09bcf50d97a4d4e15aa2cde4b6315a2549eb14c2112a512ea0b1532a312d5288ec0428241296c227c479bc2a430a14ca09e37d6ce32f4dc957a4744f537309278091d49c4365e9711d0ca12c5226cc51a85bca9c2254a9ed04a0a7a50490a7e4866f2f4dc958ad318a5e8a0b143daf64a3244acb61a1527e98b3187851aa22a22fe733519615d46a9aa8cb7ea5454951808a9cf5faa508b3daf4505464fcfd54c4b89765c3c28d3f37b1b163ec3 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_1 : Certificate (0x14008001880002000000000000000000000, 0x2000000000000000000000017ffe000000000000000000000000000) :=
  ⟨(br 90 (br 133 (chk 8 7 14 0xb9cbc4195b3b2528c95b3711ba791b12d4ac9e8a22d1324e89d544798689cb67655ccb2bea2a9f19196516ce4eeaf2d998ad26625d964f17d4798c2a51e8b9b9bc145969dd3212e6347813d3e8324e8f388772663bd3d2ab1125157adacea7c867697898d74a7aa37d24a18cd34d9994d08b47d642cd5aa78fe6e8529a2c781aa84666781a78aaa541c69a2ce9e2c74d0b4a649a1673742d14822a89916389ab59b8519b2d06323caa26586a91f88b204cd4c65335 (by decide +kernel))
    (chk 8 7 11 0x44c98bec9b8fb998b12544493e2697102cd02c626414b89bac59a08ec4d2e3f809c45896644c519873b9b8254de2c51f374170630c2249f2ceb71b28ea2875aa8a2dae5b133dc9c1664fc9e36041589d449d1e4b99c9a847b3498d74eb2d99c6423cca08b32cdd862cc22547374640d2654088e9951ecb998478b33388f5184c559bdcbd166509ba3ca61631aa3cc6116775991d27c6951d5e36103350950c68f3292d04b36994eeb12bb1d8988f02e4a68ba793e1c43b8e33104f3b9a5633310a0ee971729aa14da2543389e774cb0df6a9 (by decide +kernel)))
    (br 74 (br 125 (chk 7 7 11 0xb107b45b24499c46185d25f554287525ecd9abf41323dcb5624dc7b09338cbd9a9b2660e61ce9f3325ecd64861cec4291f335f95b4dc2cb6d516669dd9c4ee675796c2c9689b3a99232457994389933326e1333b9bd92214169c43132d94d20ca9d93bab84599473a7cccb3aab13858329c41cd0a1d4ef3158837a141dcba349b419432a624f3ba6586a9 (by decide +kernel))
    (br 97 (chk 6 7 9 0x2763da368528c10a17e85588f6aa18c4c6da1bc98a14d2a932cdd05036ced6217434a8c3ba644596d3bcbd532d (by decide +kernel))
    (br 76 (chk 7 8 9 0x2a51329e1e68a5148b5f839d3d530b089d952626ca32cc58c4c429170b5f81bd7ec9058cece20b1baacb579899553371460b198aa666152b30e64c553338d93f13d1bcd2a92c62628a516aeb315b4dce7132da25e61a293babcce172d (by decide +kernel))
    (chk 7 9 11 0x12d1622c65b1326e5153b96c2c3a9699286596275a284289b66afc1d4caa9b28834d4989520e70b23d9a752164d9a40c68f4b93154ac65b332161cc9dcb6261dc152cb9b93c968a9669a4548a99b89b2a65ab12ae6584798cb2a8b679b95f59ccd0cbaf9452cb6db3d449dd5e5b0b999bc598a91a4173abdb54f54cbe662ba8f14597a6e19267a7acc11f4f06347afe6e1068f96cce168b (by decide +kernel)))))
    (chk 7 8 10 0x9a9941c4d3551167d84bdf64f51b459a6aab90ea9290b7da0a2168b081a2bed054292d44c1e65b331364d4216667747bed6226a750368b132bee4a8f5488b26c3c962fb0eac94cb3446df61cd2624c3a834a4cca9707392a16664ccfb12d0d333b2bf4968429968b0b8987d9eca30fb4293521439c2eaf334f813f3792a1566ad (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_2 : Certificate (0x14008001800002000000000000000000000, 0x2000000000000000000000017ffe080000000000000000000000000) :=
  ⟨(br 89 (br 133 (chk 8 7 10 0x53cac8994a69f3712224a915e93524a9b5a88b53caba9e6b24a60d7345d552b69042a2e7213373a3899a7d6c5a80f667a7899d3d2eb56692d2aaad2f74f928fc969459b8ad669320a285618aecb55f0ad9ba5b571a61cd3617a699855b5b928ad23256cd45687b27a6c1c57a855aa7c226bd42848b344583f42af4ca5949922c22e671328ea78afcdc73255683ca648b2662648bb899c4281948f47459ed2abf (by decide +kernel))
    (br 141 (chk 7 8 12 0x15b4dc489374288b4aafc10b1926b05a885495d171f2fe2d64e13e93bf442845b0d2aa95f8548a7335458c8a7aa69b3d1165464e4159a18538c1453c66d7350bd13ecd26b6d5170b338fd4c9b98649c668855864e63bf839a6c42aa57f4729e2334f9b8b5152192734c9275a9d4255520a94ab248c9fabd27a2ed249c54c74264c9a9c9e1fcdc7ea9e266bdb68b50ea6d93cb49396d16a245332796c16b72f (by decide +kernel))
    (chk 7 9 11 0x1fc7c30a7c12e3f3384287e614fd7c92a7e0feb72f056cbc9e04891667a9c7c514e32f3a94516a4d48cd163e4fc96d165e4f65b2432c9f99626c38a2e5f2d4a83f13597cb49784ba1e3ecb5a8670a7b592f45c650ac312d1fa9ae2d0e4d68e4dc5ad161fb3d24f6b163a89fa3f9bd4c25ed6ad93d5153328a3f64d7e3e042ac6bf331528b0a94aa6411755428429167b4ab0d7f13 (by decide +kernel))))
    (br 75 (br 133 (br 173 (chk 6 7 9 0x131a3abe7b1168f1f63eccba99cc7f86f494ff3d8ff47c4c0c2bd2be1175597ab64ad319613162d3d9713626d8a2668e632da136c59dbf44e422ccb7336d565ec3 (by decide +kernel))
    (chk 8 8 11 0x57cbaace32ebf2d2ce4bec65cd37093b9cbc3bccebf4525e8994525afb25ec3b99193eec61dcaf0b0dcdfe8f99d1c06b99db66e3ec7da7f1e277331ec0e7334ecdecbafd4c1dc1e68a8bb9919b182e8deb91195c97b9b94d1f4f133a982335111f33b9cddfe1373718a6f28e7b32ebe116b916d24a53bdcde9f4d1fe26f7316a26e4109bdccc67362a665e24b5f227472c72f3d826f333ab144591311699208890ff899056a24453c828b4ab246989b14f97c94a794731a5666bd4784a9355a9dc92b0d9769 (by decide +kernel)))
    (br 137 (chk 8 8 12 0x14728e5aabc5a87b145a98eecb37d7ca393bafbfc2b6663d869266af08b1167b37d7e8e0cb37d7c5ae6aa2c7ea64dc9bd4d860ea4dd515aa2dff691475782b56233825aa2dad92ad3d9bebe2d71f2427dd1c2b4de4ec47593337f91d5652d12d24b219de4cf75f458af57c57bec5797f8f8a35e6bec9a9d6c13ee64dc618537d93ea630c618a947bee8eaf8a3155587273b58c19946057334792d1a6b19ddccaf91d57cf6116d347d6dff3f (by decide +kernel))
    (br 125 (chk 7 8 11 0x9dd8c19b2d9a86327d8a4fc62c845691f2d5ed4c0bd29a253ec311a27e7e27c4fcc62c73f58a3e8e27cb0cfc670ca5fcc62e41694d1a8fa9ccc6293916d31b14668b6cb58b692773fa986284deea639689531537516d218cb0b167f5328ab49212da21a1eb7335e93f56c314fd13ea3ad8b9939ade5c196e6fd9fced872f (by decide +kernel))
    (br 153 (chk 7 8 11 0xc516a5b45a9a4ea770ee9503b8a68d45820a7c98a7a616288b1a40e28b208875487144b15921728d28a5c87506f14e8a7992ab44050e9b829dfe9a14c9ba02619fa142a6106b72f458adcbcde8f5eb4c4b67e18c7f9dd462149f98a3fd0a674d877045a15fe519274f6d73729e4c53b9f93b29f6d97cb6b64ec496d32f0871dc7e24a7712a8727cfd96c3 (by decide +kernel))
    (chk 7 8 11 0x2d49514647d5ba9c140a68d415722e41851ac515ac95388f88f94e7e23c37966b6bd92b4c448710e26528e9b08929a7e7e18c4485b18ee69f163c7b2c416c76b14fa898793863b1d6c4492a65829a7c49eb36b82cfe3e12a32eab3f2722d66e26d391fa5642355291369278e996aa5554f15db99739fc9c5d52a1bd8afd96d6e5ec3 (by decide +kernel))))))
    (br 68 (br 159 (chk 8 8 12 0x2328525b2f0a997319428911231f54a8c4a8a393a5e09f93c7cbf828a32f72f17e28d3f2796cec2e55a12faebfcad93649c4b6b72faea3d6a27cb96188f47caf84789f2d36cbd4e404a71925684f11b015ad742356a23ea3618b95eaa666d307b6488b2157a474af8a3a9c9d6a0c746cb6ba18e2d552ff26f1d9983fda60af8b459eca3aa60af53458c521e76a361c4cacabe17aa911623d532da98b511e232534f82ff35a994cb954af66654c4688ba9af4c38985eaa45aa9cac8c9ae952751595e935515928b09fad959325fa272c9afcee5efb (by decide +kernel))
    (br 173 (br 97 (chk 6 7 9 0x1dc15335978519dd0e21c632a2771fc7c2672f1eceeff0b622c4dd534f8d8a91528b9786998a8b3d9bc1049bb141057b554150a3146b0c931a440c67162b4d469f (by decide +kernel))
    (chk 8 8 10 0x6f4bc4687b2a6baff022e5e5753347ad5a653c97b4e0ab905a53ea9152b569845c6c5ac9c7da5e34e4f2d82b143ed464f88fa6b39458fb27d8a28d6a49c1a67793ad6024bc25498ad6770b13e31451a56761b442e5e952b51739216154f62554e1a6775ac9e5ac91278d9f61936b09154bee7a15e3795353c6c54e6e15f538d9214b41c58b5997bece623c47a35a64b48ea4e3d90ab514747847aa55efb899452732f28a62a5aad1f68e8914fa147e8a9cde722d64e4d46f22cb554a3e66bd (by decide +kernel)))
    (br 152 (chk 7 7 10 0xb5276aeccc9aa3b132765ce9e2bb2d5a92d22c96845d3e6e8f99c2c53939458713a85549e6a46d270e6489164b4db0b4a84fa8c4c8bf459cd8a25ed342c85a264ac9d6ac915217f0b2a66e29f3729f2d9d94d1a64cd7e4cdfe4dca99798c22c45d4d7f136287b0ee22cdf2f12f4592f44d333bbfd6ac3 (by decide +kernel))
    (chk 8 8 12 0x3fc2d5471f26e1ad465f88b214438954fa8c4585ece6aa7b8fb0c1fe6b518a317f4fc9c0a74fa14a9ab87727d471f69ccc54e66fb2329a9219d8fb99827efed39389a8c32f50a9f037a2e9e16b8109f29a2e6653e33571a69994f16b3321a3e6f0b1339ba9e7d854adb378e8bcc1499a7c54b0228e6f1d9d85acce160f6a7c6453d0afb16a80b24085156d641a64fb5fc16a6254b51528512a9f020f0f55b1865eab3b31e83a98c7a767b18e9bb5c7c5189122cf62aa9542afd871b (by decide +kernel)))))
    (br 61 (br 159 (chk 7 8 11 0xad5ab244a82ba557e5ad352b35d49d2f8296109eb3c9e5ac318a2f449ccab547842af427b0c1c49e0e3014fad53613eb525b2556b4c4ed9256cb0ab73b618bfa2ea6fb0b5ae81dd6b5d2febe2f43fd1eb524aad23e9a8ad93b249288d147278ae9561afeaa59d35058d75ff5f2f222d9a34ebb3b54e5a2be57d4662c90b175f45afc7e98b32614f173b25a546ff534593df713 (by decide +kernel))
    (br 152 (chk 7 7 10 0x4bc1964a49d6a0835fc2c26ab593c4d935f14fa395714f5330c54d0622d5353d3e371915da9a8e08d5ab4c196be576a70b9d8c31275aab630d0bbf8629274ab269f538d8afd6c7e8b593abb530ffababe19b5f45cee272d12a9689525e4be36cd05a8a766d4e37192ba6684bcce959cc2d924bc97ced86fb (by decide +kernel))
    (chk 7 8 10 0x8c8479354f8ad5ab4e4f0b0fd0fb4ab16a623b5308cd3ea68b4298f1f7579a9532fc30d7f052b6b38bf29f19a9d164e47d1918a13f6329f537d8cc61987a9a2e731b0c38d885d3cb19a617e9561c7e722b4d3153c09532369fb1c7c61afe4e139a7c6c5a987136d3aec7c4f93630d7f278294f495f73b (by decide +kernel))))
    (br 159 (br 125 (chk 6 7 9 0xc54bc98898a2c919c919106478b14acc49154847cd43373547c642329acc5272f66b24438ee4f856d2554ab29dcbc9ec3 (by decide +kernel))
    (chk 8 8 12 0x15d14e5a95ac912a11a672b28582865a0c31491b084d90e4fb9cbe5ac308b53854b151e21c438b14289ea71059788ead6e68f3282a50e8532c13d055aa3d3623c6490a8b56b4c1dc4f0d28f548b917242a4aad116478852b68f7fad44c4c227c64a3c0cd1e1372e6fa8f7f93d6aa9698a899c96d741fe9b9b8670ce43a6c7f8cb989de5aa961ccc5888f12a47c9d6a4ec9da3caf91ecd998cb067bf848a1d964f6188b12a66de4264a8abe2d6ae6716a9da3d524dd9b33019677afad662162b515a2a465ad5635f96d75ff13 (by decide +kernel)))
    (chk 8 8 12 0xca32c9f96c94928f21e5f64d632cd2ea4e5f654e5a950ca659a6b50a9d9c46d2529dfd3e4dc5aa72fb97b0c5a92f4a8b506f1c4ee954c90b1e4499163ed13ab87965d7c459272f0f24cc5aa2d4e96a7d5a1f685a4cd311949e8e51e173324e3ee1642c1be1665418c5057aa6166531854b1493952b569d6c54e6651e1616b0b16a8d9f753c784aa3a4fccc34e662a5398dd4c4e66e2d422d2a5acce8f0bbf8d39790d1ec91863068b9c89cd1e264e411ab5549130b142e2622c8f235a6b5aecb67642c27757afb4c2a4ea3f44ace5173728e113baceeae4ed4faecb666ff (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_3 : Certificate (0x1010008001800002000000000000000000000, 0x2000000000000000000004017ffe000000000000000000000000000) :=
  ⟨(br 146 (br 86 (chk 7 8 12 0xc70f2d312a971328786daa8639cc9796acc4993f14b5f18a5867f2f998b31ecc589814737d6d2f5f27e25c9faf896d6e5f3301865aa5ae87b0c2752be794bceda611f131164b44781d88e8b979b52ed314a516beb310a368a2173553888534c9d8fb99db4f34d85af49989b7d816335aa9c62644c44ce6778587dd8c7dccd3e42c9510f85a1566cf (by decide +kernel))
    (br 94 (chk 7 8 10 0x30c255872f08242cc33ba948985065e672fe16b302a6c2d3978d385889ac40cb6169cbc69c2d2e8f02fcc713af85f9e482226a528282a058a2bf45389ec57e660f669d04fb9d8bf21ea7d5c1c4b959dfc4a97225b474ba3c1045facd2a1f696d14e27b85d344d4a7d06764ec4cec32f7d8afd5e262831322669a0b3b1f62fed3b0cbd1e1029b1c45fb14d32c6fb2be4b6c25fc4cf73f (by decide +kernel))
    (chk 8 7 13 0x4bc9f93506d61c9e9a24e4db2c4b536c31a6b952cec4ee0a26c1dc412e84d34a5c9ea4e25b3b4d9ec5869a969b58624e414f425a4185d159e10f85887b0e9e43c59b4cfbb090b30c858afccec30936d342a43da5d872d3884b8a795fb08855257c87c2c938a923da76126643e174fa693b57cd39e9744287dccd13a8a4e53e161524f4bc4a94f85d5c2049ecb619b572b513ba08105330506d0da30a552e54a965a14a4ee0b2d9f85864f3b14f8588294fa0974aaa0a6db1825edf3b7db0e9ac5 (by decide +kernel))))
    (br 137 (br 98 (chk 8 9 11 0x14757c7dd4c3fe3a1028b9e9942aa413083d9bc5bc828f45ab48e8459649c8fba9823cde61459067a08f2666f3083d9bcb28b56a949da5a2157a474a0a167f93ece2fd2d2a42bdf61bce6bda9851e833d4b45f81bede5f9ed7afb25a0fbaa90592ad45a2454cf60f73d578c70f6732a663a8d7f230a0b1e3a1fe9796884ab44266b2d14e56abe2b66a5058f1daa8afc742d52d179aacd6a6afa2c30ee291abe1f6c9a9d467b3f (by decide +kernel))
    (chk 7 9 10 0x3242dac7a0aa46991d54ad41f753478476ab6fad8969eda60a31d23a9fa3d52bd045d4cf60bf449eeb654a544b95254d0b4fd7a11285a1430d5248ca0aa4dea52464fd0ab50a5a096aa88b52be37a95a73d8eae4af8a53eeaa1f7615567e2babd17e7f8ab0b15f8495f3febad39695d045d76ab0b09ea5e6628f55aeb4e3aad (by decide +kernel)))
    (br 143 (chk 6 7 10 0x3da9446c85a6a544cda6ad1375068a224af856984db615041526d61d554a05edb6835305fea76da0ccc1966361889a0cecb1cfe7ac51962f5a64ed3f0979dd358b05 (by decide +kernel))
    (chk 8 9 13 0x2b2564b927d749aa169727653d515caa44a8a95c858a5c48e8b0b56830a94214adc24a9a9a2458912554e24ceb654e7ead9aaf5050a39f8aa90a54cfd7a16da9b2425d4b55a693948c1029797a7e91af60a17a8902b6db5397a94accfc28c3bb0d2e0eec354852e2461953539fd3c1852e2255248c26a9f986a6919ed7b55968b1cdd3307b52cec07b30a2ca9528a5a6819c7b45904a59fd4ca2c8c449532469f4287329c254e75b2bf233daf44fa7e2da852a35b8d8851062a419e1285abcfe1e29a6321ea59d8bf28b3f91b0e7ac5 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_4 : Certificate (0x400010008001800002000000000000000000000, 0x2000000000000000001004017ffe000000000000000000000000000) :=
  ⟨(br 89 (br 133 (chk 7 7 10 0xce8b266adb3c53e1e29f0f5a8a57e86783f5fd6d530ea05945afd92cd4a893d744f99e2668b3743d5b310a543d7a19e7329f334d87b0f6cd5f8cd123552d4e216aa7c9d5126614a670679be0eae2f69f0f06d0ae71069ae9852a19456c52850726d58d555b2519e49467c4d9a11238a2c9ba4a30c8dafc9b95355edb0fc2a157a1975521ea794f97994aba9e979c56a2da60e9f4d14faecc55b19 (by decide +kernel))
    (br 137 (chk 7 9 12 0x2aaad06695ac933d4cc2ab63f4a72d36b031cf48965ad7370cd8d8b53355341a99852b67b08b9984bd442b6d6cd1fb26bf1f1010e6ad7e8ad07b45a559a255861ec3d926850e611cf69128e1c4afa8e473da2d7abf11219d522455a1cc448c34aaa480880a64f661a15fa23207399a455a5052a6166885152990e24a99d6acf (by decide +kernel))
    (chk 8 10 12 0xbd2fccd82a54a1525ea26db53a0865d4c13f633f59385afcf44756a295fa25e96a1ea5047ebb41adad586324505875b13e855ec041236956865d7cb48b0ded8b9fcbe1f250a52f5862fc5b6af1fb5880af42963a1c57ac39f95a2a4ad3344487530d2eb565c64a08cd2a6a62a42aa632a6a60c630d5353c2a56c6266554e3535694114154d6c33683630fd1fa95a0d4e620c329eab6329a2f4cd19b6353dac548539c59b5318630ce253d9c5ae8a43c5e8cd52cbc9fb1cde331b (by decide +kernel))))
    (br 94 (br 159 (chk 8 9 13 0x254ae90e7b82c9412fbec954124a584a71c6ff1942ccc2d60213c8f47e4a1615763223aa94785156c942251db588c92f1d47c0666d309bdac92cbef6119b5c3ec64a40c6a727b01b1c642b67a2f74f96cdc5e54ea2cbea649407142c64ae584a7c04a75313b24b4727d5c8089f929014968e15da7c053d15d303638095d0e25f6c761bfc66a68f2f292a8b2f99bec2fc14d0e5f9ed161528925cbf12a448fb298ad3b89107d98c9e3ec8e8b5f9ee8e25b6711d5bc9e8712e5a96256e3aff01b4a64591d69e2eba0c6b5cd8b53ec7da342d438a2e3b5daa8ad975b1d86834723218c712ba5745d4d1f13 (by decide +kernel))
    (br 166 (chk 8 8 12 0x1f69516a19c5aa3e4a15a4a99caf23df70b10ac316a848fb202d34f91b0aea3e02fb2369f1f63ee375ba98bf94f9bc661647c4e617192aa9561a2429901618a792d9bd4df619c8fccc14d3ed3096d4e6efbb584cea66312599ac4d32322df4792c2d1e9711b7d829c94fb85849c0a78553c66d71b31e5b50f8dbeea621e2db558f8a78cc6c5548b2027da457e8f88fa550187ced86087a455b2511f808ad92ceda67b (by decide +kernel))
    (br 173 (br 68 (chk 7 7 10 0x4cca2c4c5747dc2e272d1a64b457e5aa7899f755145459a60c7371ec549c5867d8b79095f9eca0a3c3d95396909a0db4474835589b1423d528d8b7d44b7c6e273d1f6428fb978c33ec4891651d5e57e3e47539056afa5b6f18727b5c4cf625f330a0ccd22d32a62d64e8ec4d1f01 (by decide +kernel))
    (chk 8 9 12 0x9b266478e423e6f0912f7da2619e673d030933259dc19d869b31a262130b47cfb44cf634d1347b142a48b16f47c4d2f8e83190437a3c1ed869b48c047d9534be664cc9b91e09136906ab256987b3fcaaa3c9287b3ecb2510f61bd1f2d89ab44788991b44e7a413d853a5c458d314e654ba0429d16494fb44d2e611a689a3d8a12f99a3c2df1d4785ad447d964f71311f4bcf6c3808fb07d964429165164848a3e5b1310a214de091b49864a1ec5e4826f45b4d5aa5 (by decide +kernel)))
    (chk 6 8 8 0x2b454d546998634d5b1f18622c8153c649d92f7d8a924e19552438593b11e9db4cf603dcecdad356c942ab1f9d89dc95a60914cd1f2585887ced2f25f1927697c9447862d4c9356cddf697 (by decide +kernel)))))
    (br 84 (br 98 (chk 7 8 10 0x42cadac658e2644c9ed8d3341236336c6225a689ad4698978089ecfe27330718e84cc74227338ccb54a46427a6147a94a99139ecc4dac907110b1d2e89f887ad69a5d097995320944d408890e2b52ec752e3ec324e29ecc4da12a36a0c8909a36a04224448fceea3026995061319ed052d3ba654ac3 (by decide +kernel))
    (br 102 (chk 6 7 8 0xb525ca9913b7a3c116bf23c58c64b567c944c913324649a43ed92599e8a0c4c89c2c5063610fa79dd4185b266295 (by decide +kernel))
    (br 126 (chk 7 8 11 0xa51a45054a890b1b3c5f9970b11b3a91713a08a57d9410b1c4e822831385b3c27f3b7d885a6c85a2e8242c22c2ff064fabc6cab89b65cee1ec34acc458df64749bd062633c7da7623e1ea5648a68a30ca4b59e5d488a398a54a092da694143cc932a958701 (by decide +kernel))
    (chk 8 9 11 0x4fc36b2451ed20dac947c2c4dd8627a36951465412686d0db7532b266627f191dc4fe32116c93b9649f86d649962701080ccd8e32d3108537cdd86890d20c3015289519e1954b3d2e830e7a6504a89938d758731368226260890c586651865c5419f971506b64d80a965a49d132263694ac90da9b93385c64679361626d8c86daa89bb0e4a711139b8658ea2d8c8c398828d0256d1912b0eaa27f379ea263ab5 (by decide +kernel)))))
    (br 79 (br 105 (chk 6 7 10 0x80bf498ad4469319394d047946636f42881264f6202994b88d44b143d8b516b377f85acc444a9c2140833b29a2cda39cdd92ad (by decide +kernel))
    (chk 8 8 12 0x20b4d15a29d9a2d4a7232ff6294412741dbe825864a2d5258cc2c4b85691b62b24a2fb2f2828a0b1462c151223ea78c8855e541988bf12f4b9812db2f3db147e95a28a98c6cf6404dac97d92d0b5a6c645fcf6334a223a6695ac9b7893a368519a8b5fcc6175323214515b5767c66160c544b242556a10b6d1cd5acf7dccc04898c9a892026d4a898a6480827a33576792e712621dd9e0c6a307e4cd46774ba556a00966b30a34989c41ac7a0d68d4b4c295518694ec6488327a45d04babf42a24494a6104409dc469c476073299c497897beca6774c87d9dc319fe7151a5d8ac3 (by decide +kernel)))
    (br 82 (chk 8 9 12 0x11308b53a26d30d389bfc46d338f8cd89b14ae99b251021966295a6d9c83fe271d24a7b226ad3088b184ad66c6462a3214e6b08931bec2326b23677628774ac16a685826e7295225874d10f61a2626f0f858672168986761986ba2367ea2444cfb518a7495a6ad42887a559b31089a8ccba990534e761ad8b0c37d99ccb186979962f878a744cfb1f7050309dd2a44b0c7e4ccb188b30ede23261e2e7219aa765c4dff3f (by decide +kernel))
    (chk 7 9 11 0x31423363858699871f496761fea728e2db0fa9bec8294e9cc7e367b18a4164a187637d87da2623b137fab489b151241469ab5391f6cd26633626ff0fb4a9fa4b55a3ec53919b1c4e723ec7fc4d9a3f36cfc42ca2d4c33d8c3ed7e29d253da14648c22175344d7f5d0a7495a64bd5324abfa6ed38591d27e6d89dbd5a2828527689dbd8a2b442885a2699569132a70b1067b4ab259b31 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_5 : Certificate (0x10008001800002000000000000000000000, 0x2000000000000000401004017ffe000000000000000000000000000) :=
  ⟨(br 159 (br 94 (br 125 (chk 8 9 13 0x25e7142c942567a8d0f68092f14e4aa032382848cf69504f9189799d164a07b4acf49192380c151b5113317359968a5186b92268f92aa44bc8d226894b889a2c4bd1a58f2e48d2f40a5cf64dca71872f4950ac5133a98187253350b7b2e6a994104324a534395d10a9f38d1d53bfcce8a49492abe2033da9ccc54c8ec6224429ec194894389198685ab8a9a2cf64f12e2c66392aa68f89c642b6a60aad4c899ef269713b2960214c7162aa65a4b428b7361945a9d565e5cd530e2a9dfc54c66d166763057561bfd155f99c4e32fd (by decide +kernel))
    (br 137 (chk 8 8 12 0x279b40b543a349e8923a18a6d6182548d3b90e790d32991927a2c47517395683b857e7b3735d64930ff11a4f36845c7512530a70b35f93d1608e34c93329b427acd0e24b471255888cd1d5f8ee2cee2b42d5c34c7e51c234b669a144648cc968e8b14148d2a56a5c496324641c6335da98c354e4649462d4eb622492ab6768727861a14929225b12524b554668e1254291ebe8b5f9ec589791176713342dc63a0bf42963250d32fe4a24f25b0d043d8c61ec475a6b5015c56d38ea2f1719a382b68b551a656e83250574f761699fb2d9d84255d2ba2ea68f (by decide +kernel))
    (br 145 (br 61 (chk 7 8 9 0x53cf49eb145a94508d1f99d4f1912e11a6296c4d98a434288cc741a76b42cf51f27a1c4db615ac042198b10130cb37ba8901136716995d10b8b27c13f174509bc58b48aedfed64fa2c763240480a158b25 (by decide +kernel))
    (chk 8 8 13 0x1090794ba9c254f228b2f09b33ac4a2c751f4bc945c95762823b959edaea22e4a9bd82a6fe710ca3893d4757201ac7e658e926fec323aa298a24c6709f2dc9efea78c88d16a14cb198e672f13eb584bc833d5ac14ae9599b9759e8544a6af8932ddac1376b9eaab2f538aacbd6b1d808d30c23ba6c4989330cd62a49724c10e6b54b0c1c50159a7ed63f0770bf8c843a6c97bddfd8613cbf5888098b7b10111daea8b6b8c8ad4048ea8a71bddfd3e532ba136b3b5838a6ebe08729c65620e3192c623a658cdfd866719126799b1961bd975514afd548c8bec670254d84af89b256d751c5cbe4a85 (by decide +kernel)))
    (chk 8 9 13 0x23a8f91d5ac044791f29836cbd1f5684bcc225ca6850a68f0e247ca61229f2023893cc27b4dc944158a58462d04950bf62a4e7b92b0c28ab91c63218c8718a3f1519797b9bc9428ab38e91d25e5fd764a514a72e4439722a73d5166e514e31d0ce52c96fe2a2aec75457ec650a22c3c9168f07111e5ad67018e880d84a391997dfe4a85145116a2ae6321948ead60224c8e94a4bd2e8f09b308071c5dfe331d80a164b5d1192025ccf4a58e92f15d8cc764a2d436c744dd538ec644de3b2547aa5a733 (by decide +kernel)))))
    (br 84 (br 126 (chk 7 8 10 0xb5aaa0bac510638994438439a4a54aa6e62c311e8c88f6288ec659e4f432895aea820bb613165b310b1b2c32ac6b9528b1a958b1961ccc8c975314b298f0110a8ba0819682a547c649659b916859995323e2634116719428ac51b1d8713262898950d2a515597a157213e52a271912f52b15921720ca6d98a1441972a527a1368798a54438b927b5997b1586fb (by decide +kernel))
    (br 102 (chk 5 8 9 0x45afcb519e928691867a953149789e98b4dd6392ccd9e13cb0a8e7f8ac8b24b6389a3c58e26cb (by decide +kernel))
    (br 98 (chk 7 7 12 0x2d5694ec2323bd8ed3232a2b49b444e6610247d124950a5112eb506144889658899728942c658621c690eea56487fccc19d8664994db3d14198a262e73118f139989990c1a51e458774ca959221c891123f0d221c7e1f67721c6d16d8414a834ca6d872d2620b333898b52649711647d32a5648890ee9703097512a310647ce2990773293744a15871d (by decide +kernel))
    (br 90 (chk 8 9 12 0x11e23d0ab90b19996391d34246b9408a5246b942cf40ba7198843194715c891a542c7234ccbab9a689526e4292347c1dc42852eae67ac3075328774a88f1943292a671314a847984ca54e324f10e4bd1ed336898a2492c8c22586fb1323ec7dccc13e6664b4d1e10eb910e9525e712ed848634c4049f330834cb0d3646410e434a87d9347d9b4e33158cb43295311eff278a99ff3317244c8c8632c8f0d6b91661635d369c5a632c42c0465a241acda09e771a66b22d66b9136aa869dcd559884cebb735563224719929c65e13757d973104099f25428cb10ea38fae6fb1d (by decide +kernel))
    (chk 6 8 8 0x32d3d1931917564c05251724f49ba14c989a2ca08919dd92246c932a640ce816588fa34a30d68c8b33ba157219607e85599dd12c3 (by decide +kernel))))))
    (br 89 (chk 8 9 14 0x1124752eb53f44294a0b598cb432d6b01aeb4ccf0854d8408712ec656a097ae63285096d4e62957eb0c20a8ec04b384adac23b5d12b2f4296f1625461964cdbdc96a209b5a96b9bc74aec164e4040b942cf6025764b05698d330c368c342c741c6ba2164a10142c15273689b10b018ead45a867b185ac744f5259793f6324a649650acd24aad8cc8c5288b668a3aa64f3685fcb52a24eb512afd6192516ccb25a57e4a19a918c856c2461a82857e99d9f13 (by decide +kernel))
    (chk 8 8 12 0xc52828ecc52524afb2a65f8fd475ff130c924a325a63252344e32a58e8a50a752c660a0c93a92aad226448cb116ad3687dcf489987314aa95fb5d2264ee62065d7707138c836ab489a54898fb8c88992d98a558612d988539b633137fa95fa3f5010fb52c660a48c254a51b646fb62ce426c61880c8d138ca2489844d16d36489b0c9aeb4cdaad8e8a0c4d8a30c61cc4619317fc4c98bedfa2c5011fa95122465626d09ea6e46a582a142a70f7d91925a29e3236bfe26404c505894cfbb1c6418d0a419f653b2646cd (by decide +kernel)))))
    (br 169 (br 94 (br 145 (br 61 (chk 7 8 9 0x1f75525aa29418f84b6aa7389b149392fad88f88d2157f418e8c32d4aed5513122aea832796c0440453ce545828a8a15131796291340492c3202b50de0a2854fa9e3b1915e4765e10b2f47d0e58c952bc73af84f89187c05a657c4695f47f0aa715d9c8bf4bd5fa8c0632102a7039a1497539258b3d (by decide +kernel))
    (chk 8 8 11 0x1bccf5f24e2ab2780951514aa9b633051458f853c4d8a4dc9391fa8d045f8612be5fcdc2a682aec7f0b3380897d4545139b5a8ac52ba2fe7247e8b8525e2ff41a2d56331d2aa166a229c8fa5eafa5d7214ab92668954837ae443ccf0169901514809b42d6c60a28da2b34b884fdfece9ca8a516a31d8c90f2b2153518fdac438a8c7ed62a35997994a29597dc6d8b3d0514eb5517f139693d465092be466a287a9e3aad (by decide +kernel)))
    (br 166 (chk 7 9 10 0x4758a4deae854ec45844aa6ae3db4c9e9332a33d8781ed8b3da0c6c448894587b6188b4f437b148fb0e664cc9ca9e7b18a29f3b4e6aa29047a95522b76f7e82169f1d2958b418dc04a796a2db3d17d616cf451458fd045785cb167a2d65b4f8dc6453e36466525143f4c58090faacec1ed2e8cd3e5afb (by decide +kernel))
    (br 173 (br 128 (chk 7 7 10 0x2547d92a8912a1f72f1dd2e30c8f9dd4a672667d837a5cfb3386f27afb8d8a7c155511afb97a1425ea97d837a2e264cc8b0a95a93d458ccc61bc96c4c17b9e98e5efb4b88b1bc5aaa45a9c4a0941458a949d6a3f47ecedf66311d45c4c2d46f9da4ed344a3c5051227296cbd8623e96a2e2622c93ad49698b4f18b418d87e98a38cb5f67b (by decide +kernel))
    (chk 7 8 11 0x7b25f3325e1fb336293325e4be671d56b4c49e8b1b0a7a1e7a30c892a452aa29987364a6ec5978ad314cd172a90951ed8a23d7231411dfa4698a7356a5c1c58a172a99b8a907b629fa6faa862a5447cde7a8996bec8fa4e9691f49d2d3d86f47d2d16f378aedbe5a8f4593924e9ca832d087b7cf63713 (by decide +kernel)))
    (chk 8 8 10 0x23a851fb1b0b53d91b57d0a1d41c586855f81fa85b3ccc3f50b3787c644888da1517131377e88c880a1452a2da71d20251632fd9988cbf53d283278dc7caa92d2a40f69515b3796a5d8a42449c979d9ec848aacde3aad8f83a89e8b096a95458d96d5151d99a9c8ea5b378c94f152fb1f697127a092729f1b9c94125f3b8e94f34ca7c6c628e2fb969ec25c95618b3506364b43155537cbc4ee5aa57dbf60369 (by decide +kernel)))))
    (chk 8 9 13 0x5545768a5755acd069a2c993293344d0a20245a14216024e48ce655a6d2335d132a95285f93e46cbf97e7b237454acc49eaa4368912168a29c852b54b196688911614580a1532b31698988980a95fac911a2a60211f5191342c643787751aa512152852946166247d310ee505461ed673d52a55fac3053d8a171cbd3e33398d93b8f91f25b0123e97c642031b3b82034f9cc6e334d52828291668a725f0152c65664040dafbac93766b149e91fae9017d95da2c664705 (by decide +kernel)))
    (br 145 (chk 7 7 11 0x14e92c6469a2626425a733da564aad04fab64a25f452a44294b1964b344be7a29c99c063a232ac9198ea6ca5928aaa551323289c740c31d4286152c955a47c44cf48fa7b5f4643349b9ea54ac9478ec0415a854f85fbed2a04f399348090c42984206b21ce8a714dc94f6bd23e25f4792a02405a62bd2f173abd163305 (by decide +kernel))
    (chk 7 9 10 0x53b4d33266fb44c858cb89821e9f2d28e43a171d99c6426687a28a907b61a6c69ab67725232465868985294522d9b1910f57cafd1666a3c9616b323e19b3380896c2e3215b0b07b4b6173b19a30c65c2cad52cce4b4d22644ccb27699cb465aa5123fd3b2670b2771314d9987b9dc955a28a929c44cab44cc2565f4585b259a084d06e72f14a14ad356889d04a092f29552c34acedfb31 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_6 : Certificate (0x58001800002000000000000000000000, 0x2000000000000000000010007ffe000000000000000000000000000) :=
  ⟨(br 137 (br 160 (br 80 (chk 8 8 13 0x31c638f69d0c737902c518e4f447c95024c5fe0c6c531cde8518a15d32a966210a204ee5526265019a2ccaa5b095f49e7a1fec5958ff4ac186859a81867a8552d744fd861028527a6f62c9f366710f2959243ca5bfd2563a4c3244a90b3d495220dec70a5aea7562bfc5198625437a1414ec27565cd662a912bb5909648338a99a9d52a1d45514639a4d1a11a551cc929d44258ac9127328914e94511f313a9bc525553a849d2275116510ea22ca2a34e85525428ebe5d4bfd7ca3312575546cd70252c459399b9634e54bbbcadfebf (by decide +kernel))
    (br 98 (chk 7 8 11 0x2a70917e2feda181b6c3cc984cac9588f11e5f52a2748f289bd7f2512752d7e27b532af372e64dd7f7d3784b94419d0ac7112a92664cd4bbf88325431d3252d2a792272a451122fd320a3baaa4a22a44acac4c92abf309d5fe0f26f11219437a24f3590caa927e478cb28c8f1ad5255d5d54d2b0de22d8e65339854b31 (by decide +kernel))
    (chk 8 8 11 0x58e6e3feee5fd6b93cd427e99d64b0cd50a0a35fd1435aea2fd23354e86124c37aa44285193d6598465d2d2654b1d4b312ea02bd0293958479857ecd9a8cd49c46dacb1963878917f81676bbcd7cb5d864f359e8a517e612ae9adf43494a5e8a540d864a0cf555f4ab8795fa64668cea50329bd4a0ce851a458ef24feaa659aaa45286f186655487b2aea5bfc3488328c8b355fa44338676793d5858652d3511e54cde2a68f9ab3433c9a99d9b555f9866295 (by decide +kernel))))
    (br 152 (br 135 (chk 7 7 10 0x155133bb8c30cb448772955b7daf822d5b3f045ddd5faed2c62ccdff1d2de1877f9f95fb1a5630c61bfc30d975f0bf61abe0c79957e9917ec37fdfe973514255c2854a9ae567a15a14ac3b0cfc65b1c316ae8bae8bb91f32761bacfe673b (by decide +kernel))
    (br 155 (chk 7 7 11 0x65d7c32ebe18cc79d8ad2a69da941e55acd050a94ce2af1f13b8f8de65acb151642c63eaf3b0ca0ca2a6aea562d4c25c8b56cd5335d1965151d529fe166890c9d7d5b552167fb16b3333262aa93a984695faa96faeab452e16afafe6b09 (by decide +kernel))
    (chk 7 8 11 0x5091a915fe6b090f623eef2526a4d6a67f9533fca9a66ae54cb7c2d1e3718a091bfcd6121175f13a57c1162b37c2d5b590af9ed5956cd64a512be9a827d2dfe1428b2a652e6a54c4fd4735caa55861271d085ab6975912a2ef6fa5cd64a066cfefa31c952977fb7cd613552969d89a955accee7e25445a7ac5af8c54cc3b877cd95906f19d163bd7e6610a2158a51a5b0dfed3 (by decide +kernel))))
    (br 80 (br 142 (chk 7 7 10 0x24a2a69dd543798f456290421e97390929450a10b453fc266d692cd4ea15a61a14834927e2b53b4fc618ff24d174baa95d52c59e97259c81d6baad12b42d5422d5a3fc64ce57ec50935fc9693912f2272ff17f450bfb59fec5a4842dac31d1a930c599bfeab71 (by decide +kernel))
    (chk 7 7 12 0x32c42ac2c90856491b1f9ed4c9589bd255599852d4b6d554aa9495b55587cae7606f5fcaea7390206df394ceaa2fe964cebe23e772509d5fd7e4cd2516f9293317f259c95421f5395c26aa1093a90a4688564cac4958e64ab422d3216354d6b959dc84ad6732a851b0d253aafe9226692d249ca4a24e675526e4dd2b4515e4dc2b4b75f4288b498999a69b865d761e8515a43e728b33a96c335 (by decide +kernel)))
    (br 168 (chk 7 8 11 0x2fc4a8c5868ad295233d086aaa8d18a5deaac99dce43254a30c5fb352a4de1a116265675f2aa33516554539176b6395da98b357453b36be7156cd48696f08d9cc3e764e4b793d87c26a629cad2fc84a6ecd14a43d5ac99acac9aaaa22c44d24aa88b257692975337933ac92b7f8ad30c95af333649c58b1d (by decide +kernel))
    (chk 8 8 13 0x13356d241173525693390ada489ace452d7f276196b2ce9dd542b66b4999c345242b48265a584aafc52e6aadaac949e9095689507fcae8a71133aa94b93d261b71047ccd9a0ab352951242492a944993d84b352a4d479049b3559b28aca9c9dab333aa812b696589391592a719a6795927f5f187ac89366d5593339aab44e4669592b2a9095256a90a666cdaacd61e4d45668a54af49c92733424d9b339aab5930d14b13f56cd6aa1bcbd69c94e361 (by decide +kernel))))))
    (br 133 (br 146 (br 160 (chk 7 7 10 0x4bc9bd8461a561ed7e390cf9dd5c2544e946d21d49dac94a15f612c2516567313ec340b14b18c34ac19d2739afb45408bf2752618e8525691187270bf93cc66a4ad2708f498499bc618f426d8e61b7ca54aa1 (by decide +kernel))
    (chk 8 8 13 0x2745e99ead24e4092f26ea5afd26256afa77390ad9791f4b529372561cd7d25eb382a0426e1de96bf56a4c525369596917f4b0b19560b494e8aa8b3a5afd5b352d24ac7711e6511e619c937a2856cbc8fa5a9702a11050c261a952a5649dc158a33c59c145b6ca9d89ba976517b3bc7a4c52d3319e65aa8651836166e9dc153a12667cdc9bd555b5917e2b4abc16b335388a5afcaa830ceeaf3527693a1231d279ba043151e1966f57a9543610ee2feaa11ea52be7717fac8aedf66abfa593329461a675919f3b968bf18e5fd2c328c73153660d7e612b260d7f2729699b3e6f31 (by decide +kernel)))
    (br 149 (chk 7 9 14 0xcb0cb579633fee22f692951165992616342d25920e6af65a845b4de2d26f0a53385292aaa9beded316f5b51f5387b142c6959889ad449ad5433992325a75b13526b4969d5c2b59607742b1424d9a1bc658ce9318a379cede95a08b2a6a8517e15acb3bdbe936325a316822544a98b8fa49499ad4e1e2ca9ad245248f57d4e4f0912dab826b49bbace8f0c39dc526ef29b1b2e1e4ddff33 (by decide +kernel))
    (chk 8 8 12 0x1873b0a4df6ce53559555533311a2bb4b2bb379a93732d4a32c2137fa58a9d766f355681869adfe96535359bc244bc3d91f4bba8b3a2d044790f0dea512659cdf7d65ccd2b2926a24c58eff358498614ac396862d4ca994d499539ac24668479bc47d658b339b82766abf13e4d57ea10bf498c35296717dbfd8cb1d866a95089b689526e65be841d754ac5a0c9c6181866e38af4a5a5a9525b35999310479949aa8a71b092fa48c908f62927319bccc18b4b4f89133b0e4f0d (by decide +kernel))))
    (br 149 (br 101 (chk 7 10 9 0x629be1ed329221412a6f42b15a74116186c9447e660896292aaf14296821692a1408489bc56a5d931f84d4c6288799c1a4e69353840a849aa8295085509444893508b414a99c8e94b58e6a93067b187742a8e12ff (by decide +kernel))
    (chk 8 9 11 0x7119c0ee6730a4c5065f25048a54ce26739388912667149c345270203cd04cf0f528a8c74556830f23a0814cda487d04de51149515518ea1a2de84d04b08de42ce61e67b5b1431542282611228511e4dc48d250aa1109428a12145147b161e1228f161629c61ac912d99899b26121dc24d35ab99e1e09122ed649a657e077122712a6851fa4c1352934187a554e13538ab4a09419aa5612cd0a124d4e28b0d84b265eb3 (by decide +kernel)))
    (br 153 (chk 8 10 14 0xc512e1450a4f84c93a2650b5b3b9550ee1deb6c561cc44742167ac5098bfd2b2d09559abe0a125503850915698b592b21cd2b2d15a62b26a6cb8f848abf370a59bebe2865ed392c242fe777f883116ff6185355f4adf4294afb1453ab6fb1d2ce4ed262beb3a54afab54b2965895061a5e7e0ad98832a5ca7b0d7d66cb8fc3c3b8773890a29d0f0a948cb44b4ee13a54cb494c3ccb7f3385cdff2d518325229b8b0d4c2455ab3c283286566d85531f13119b61548910ee6f24d5a262a92544892aad9bca44a849cc44988fd4cde9156cb5961461c438922955eca44ee624ec19cdf5fb0c95a70d (by decide +kernel))
    (chk 7 9 12 0x11d05097b09928316632586cbc18f0f5393f20b639280ae99d4b5b5098b0f04e98a42abb0f53862cc64b0d6984184e996be96c34152816283d935a4a445b413b2792d66c27113d09f21e7f61b7a860b1f13d968284959ed4c1427b3084bb1442a84a615c6f4ddac25e7ecb8fc3d873b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_7 : Certificate (0x48001800002000000000000000000000, 0x2000000000000000000010017ffe000000000000000000000000000) :=
  ⟨(br 127 (br 149 (br 137 (chk 7 8 10 0x1ed0b216bd11642e6610b47a5c2e6728ca957b6514a2246d4697a544638a5a657f31ae8a4dde67350a15381cd12b5a86925c53f23211a64a9d42c7a88a5d7496993aeb1e631d142235122248f52c4788f4ba640e68965897479bd8a47442902a1232c51359895baa8852b628eef35a4856e373126b3d4c8295966f62a258e28c42afc4c67a8925c5de7a07719c8b3d4c95d2972d62a952b41 (by decide +kernel))
    (chk 7 10 12 0x4ca54a0a9c29d099a8828549bd8acb17e54c6e8229c54d069a8913184a82504a0a96c623aa511a08d36a840cb19b1858cc24337a958ea711d9fc2596932a2226924c4549315f8a6d8d8a95a094147596a3149094d45733712da89559882e52f55b9aef474791d2925f8c92f45354121a8ebf428a6cb462d0552892a24c498e1e9a9681855295a0a963733 (by decide +kernel)))
    (br 134 (chk 7 9 12 0x1d4b93244484c66e9f0bd8ca2e5e4bc97d6c97d363f090f626d2d97b0c2e4c969cec4bc524c94d65e97044862b24e29fc2d363e2e44dc33a557a23572979484bdfc116712a69b1f0e25866a12d979c433e5aa34aca5873315a08b98a352a131b9d2d864dc5f8af9b51b3115f4dd16cf99c2c4e6b29a8326d68b4b83a8975ed845ed465a27e0ee5f92f7fa5b0e6313 (by decide +kernel))
    (br 99 (br 152 (chk 8 7 11 0x89cd5129d2b453b14568671867b4a9130a1316274110ac38e9d4212d3568652549a87194a84da23620e26a744a341cd4b214ad9a823676576970b5346190b6994b89cd52a30c2b6964ed3615b1dadb4cf647c8ec2c51c6c8d8a5d763a5cc46d0b5b14b5758b1da0c4d129927656c1ae9626553418985488999d42c314b89d066a13d3b01ee96774ac2ca58a3328ad0bfa4e97778e885085a5a4c52cde1dd32a9a0c4c49a762962837397a561628c10f839f885dde971d13d4492a32ca354811695c7ceccf4189986baa5 (by decide +kernel))
    (chk 7 8 8 0x2b35d04d9ec8b69cec58d5b61853d8cc3a4c6c295865754997a37190c3968a72b4bca863a4744f4a9a0cd4476ba18b2d2331da0cfd1223a9aa845763b1908d9ea321873550d4452e5a089a5cd67a8cd054b13 (by decide +kernel)))
    (chk 7 9 11 0x30cb99371d46425ac36485c9dc215871901470ab95288f28c61a675762cc63a4644a8a58cb0c1851e2052e448838cb16831326211b50cc58608fa0848d053d67c4c2827522e273112a504a19e8279171b11ba591b0f077ada2741252a198b0d53352c24cc27d2f84b4c4cc4d95b2f69a5e920899c8892c2ad9ad6cb082ab3342d463a47444902a747cfe261873f46c2a31d9fc4e32bd (by decide +kernel)))))
    (br 130 (br 149 (br 160 (chk 7 7 10 0xb39799c5e9673f17e2fc2694f3f5ea244b8cb5290f4c897122b309963843cc2c79ea964a19709166912da21f71488699676f2d2add4e12bda4a540a3d8612954b8bd32c0ba69b6865c3e1295448bd13f0ce31e6769c3ec2955286f0cb4b9cc23d2e32c8f52b4c3990f34d2e5bc8cb4d4a6740b1444843eeec524d4a43c58c7733cbccb11629d4a40926cd07b4580f63f5de6a854cafd66a1 (by decide +kernel))
    (br 80 (chk 7 8 10 0x2c30b9c926a507b51cfc9c8bfa28b9a490f2fc31c734aa7210b1fa4a642936b3387b32d921927b878c94fc26a626466899279ec29853b248e73102525099a8a75281fa0421516a55c88b294816699c53a4e5eb3 (by decide +kernel))
    (br 72 (chk 7 7 10 0xa4ae519149a6beca4895529492972f59c94324bd0c984acce21661668b5ed252a19b4904a90a8184acd737104bae4192712e53e536a7197d8a3a553f17217264c7c64c3ea6b3848bd12aa52c669cfca4ace4b61 (by decide +kernel))
    (chk 8 8 10 0x46492acc59ae4526124268e0e67b25d8a4245e9a64a9d26a4657a06945a149cb15928915342e1228f091a64a29c34c957a1a434e135317f4762a54514a998e0c30f5ec269223b496291d14f3d1f65ad4584d24a505e96b4292b09a4acd724fcb5a9ca48a55cbec32d3a2cd7231c38aa659ae693098c89525c648a55ca8c52a12d309f698fb34e8e16709167258589f10b84b4c776f10f69863e93090b984c3ea621258e4b0f8599c0b384c3ea624a526130f11eaf85a4ec281 (by decide +kernel)))))
    (br 99 (chk 7 7 9 0x494928a8c651fa5b4cfb2325763e47d2a18b1f25f1938887a324ee3ed33ee7e7b12a1874542440c642970b4ec94e22db1f17e8514ea9b3433a5e5f8934bcef0b50acc24abd6289fc952a54c465a6c5085c96c2954093713f8fcf40ee97c2d6622c1dcda8561c948dc6542a5 (by decide +kernel))
    (br 94 (chk 7 9 11 0xc50c53dd8496a7e26c5a6935197889584314f6c39db4c4a53505d4a8b938d25871b08b4fc84dbe5e4bc59a83538dc642c641409510ce5fd852224f5942ce211d97847cc29b9db4c408c3adc2c0a65d5c84da5f0b40885d2d2f38ace922332f2c33b9fc9412fa9c6ce61194d65ec3233534b9412335352861c9494a8e5b452b0c3891e9397c667efb (by decide +kernel))
    (chk 7 9 12 0x11b039c6d7e95284618898dc7c2fd2256446c244bb6367afce210ac350c94848c949432693199782a2a16181227350b0ea73d13a47c38b3c284cfa5ddec7250acd2e3e4dd9e5bc5f84ae145f93a730a19aa15871fa996d4665f498d9592830f4bc8496148893d84cd3893752c4f97f2750cd616b3 (by decide +kernel)))))
    (br 133 (br 94 (br 160 (chk 6 7 9 0xb4cd421f699aa061212d89cd54d4894914b5792a5425617e7b1168f89d6d125a4b4b249288788b47d263a814b913227534ad4ac5 (by decide +kernel))
    (br 168 (chk 7 7 10 0x44c9ac9492a94648459f6ad0fb96a566b5b14795846cd45ca4e1b4d04ad1b358492f1f64ac2552f4984a3d728688f1f630d61b48fb14984da66a9510f598a547ae64a8110d26a8ed748695d9abed12266978bf19eca932d33525e648ad4957e8b0859ab0d6671 (by decide +kernel))
    (chk 8 9 11 0x10d15595895a6b4d86ccc5566b250b326f3586a4b290bf43e665564aad824e1b552c735a6d2444c59a8f2b5c84d612ad10f5984d5672d84cac26a4da5d2afba48619497da5c96822e932f252a4afe66b3868998b394c348785c92b2f7d895a14898fb43e569584d2503710ce24a6799856c954a09533892accf6bf2122769ac4df68fad830e1a9511e95ae69a26afb1f6a6a24969924d4338671dd16ad1559ac957eb3388a91f6a50a4cad25849f76f26e1edf61ec44c5298d528f45abd0361 (by decide +kernel))))
    (br 100 (chk 7 8 12 0x15b2932909911622cf622d5a1ecada4afd66112bf14b2d166ad63c4c5048e90f99a82b3428978f62fd2f42aceaa12f69a135b04590f27ce67712e5f93f613883ba14878854f9cc8b50acd5a1cc4088f52aa58b2b19a4e8959135b4893927456e4e2b727a4b1444a44488896289f12ecf569c6c30d (by decide +kernel))
    (br 103 (chk 7 8 13 0x12523a8514192a04205222124cacd5a0cba08a6a913a52acc26566ad041986614688d5053230c46e14478a5b0ceea908b46837aa430e368b4cafc72959883a8b332a744e8a940d54163c2b3502aa951556c216665020aa532bf988a52a430afcb0d5e82950512455559ab64b3510a204a893b4cd3740c965215a11aad9bd4415b517dcc42a4cd25ec37da066b0d (by decide +kernel))
    (chk 7 10 12 0xa584bccea152c944a84acbd4b310de2e40874dc3e4a8159d2440a6212e55566654e92f44c978a0a4e91599615054b2525e09f4b1332f54813d534b2cd7f314a83aa35292641853392f52ed30f23633847636854cafe4a4bc5fd2c2b7412374b42a6662b3042a6e1e4be62a550cd42566240838a744f88d4965e81948b317f6108da3846c6e973125a2065e0bf99697315fa766b0d (by decide +kernel)))))
    (br 142 (br 97 (br 140 (chk 7 8 11 0x7b17b2f10214a40a142e47142af4528a50a15299219d028559d740ca97aa9550c5a985132867aba966213acb0a532efa85a0aa67f33085b58712157a639471522a6ff531739c881152c9af8bf2a68e8531e7f13 (by decide +kernel))
    (chk 8 7 12 0x11312f010a52a2b90a1a086751e62a989cfc9982834742d24bd899130b38fa842cd72296373119644cf61473346d3e46d9e22c9aa676b18a11a529ed16314a550d4e3f01c29dc2067e27f3327f3b5088dcd463a94c59880f74940af44e8b35e9c43a87b2cd022cd4aa1928a291b4eeaa09d409ed8b4911f9d897d6e673580a6c5c83250ab3508992f44293559a864a9884597ab3808b314150cd43791a28f5531459c9e9301135a9cc63646c51c6798cfc3887746b3c3daf44c93a13541a76021531debe8550ace26bf (by decide +kernel)))
    (br 103 (chk 6 9 10 0x56c9410b319987511f4b2824ca16260bf89832ea60eb1b89d05133105fd0627019aaa415331429314e8c9099296a62b64b358d81533f33a4c1353ba160214180a151256a6626b3 (by decide +kernel))
    (br 128 (chk 7 8 9 0x5067f3302863e4f42acc576a69d81dc8f4baf42648b1428742ace66d310a4cd6608f5ea2437afeb62cca0a26931b26e15fbbaf6822cd413169257c99dac45afc4cd665fddc5666657c5ecccafd051217a1cd0a895fd6e6a23226a8531ca950d04a2cce7f13 (by decide +kernel))
    (chk 8 10 11 0x4ac29e57490a7267135ec644d6264fc4fd0abd2ce562d72b13559c4e9252444d162268b44af58a0499dc24d0b5345acc3368a1459fccd0abd8c9c4528add4c4487b30cfd7a27d3f16fa4a06560caa52a42aa59af4ca4ac29d7a54cfd8a818cd0415a282bf42d2626232d31a72b085a0953139f94a44c4aea2712264247b959949a91f84ab43b85fc4e824ae12851165059a061aad0426a650b4912f14e89b34ca528898bf10ea68b0da6142c6566a1 (by decide +kernel)))))
    (chk 7 8 10 0x4aa6c102cb2e54b19061a945697d32c961e204459064da9632504958dacc4ce4a2a62449dcc586952ce1e54c152a5ad6c387c945692a28ea9a5552fb8dcd411a195030f618812928d13296a542053a4686526a8d4ab2e662a6584e29d0e24bab43295b25081a886199454c54d8e6a8d98a55f70d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_8 : Certificate (0x8001820002000000000000000000000, 0x2000000000000000000010047ffe000000000000000000000000000) :=
  ⟨(br 124 (br 98 (br 137 (chk 7 9 11 0x2a2a09412835915ac918650532ff989532a6426ca852a6afab6433d04ccf487caea2234ff15ac998c34af95f37837895e050285538a91370cb3d5091285618be9bc9bbfc1c502a94cc7434e1e0df539b8a92570f47ed634d5321e8fdad4e06f87b1c57c2e664ac80b36820a98ea24a9cf587392421b5219ea8325 (by decide +kernel))
    (br 149 (chk 8 9 15 0x2bc568869bd5e50415299b0cd61e5b42066acd26a283092830fc7cf4849555b53d87944a0925868772826384d6466866d061e4961aa9978132a9348a766c3d210510da31a867a1dca08ce9566c24538a94cc35fe29ca0d549098c9b828cbd4f0d29f0b23e4350b3c8226b31f20b2f31c26a67323e47ce647e1a21a7326f4f0ef0f85ccc4960a4de1a0ee85434ad84a8c56492a6b0b1614c66b0fa6897c24a08a9073a0847b26136f97c3e7a48497c263a06f42c3c18eb254cbe1ad3 (by decide +kernel))
    (chk 8 8 13 0x4fc2a6622844c63a869864b2f14654e422a451c063a0c6a7cf44350a2153f61c761e2b431a6463882a1a9b4f64a18c1cc954763087c367ec315db08a594d9bd761a4f54f06d28d2f4d101ae95d9094130e976182d4e3f3b2aa5a4a094f69cbc30cde4b0b27a054d7efb3927e87864cc70a1c464cc5530d2aaac99210e429dc0a64f42d3e5f018e8bed4cc90db59474aea825363b010679f84753533d7d8f0f2be4fc6fb58b0cfe6a2056b9b856a5c9564c363e4fc86d7c53cc30b01dcdf5d85a7e26c35b1c54885288973c9debe10ea197b4e4b33 (by decide +kernel))))
    (br 102 (chk 8 8 12 0xa0c2c4d53215f3bd052b99c3c1be62132a0d866a0c28d06f30aa67b13038cac488e3135384be1f3584acc23d0b4984992a2549a9c553571533287163a44de254254b1959c424e6612b49865999b5629b5384b66a711362633538a561226b2d1394d552288953c887cae0a2669b2a67f9272b969c5330d113549135391f2948d091388810d21c5226f3293952aa6670127e8984ad861e44c27f5344d0aa704ce266f3bc3eaa5465a23e97ccc498b8cb6670d12b498b10e637a44398ee37d7e670f4d8ff09394d4c4aeab0f0ee4c6124bc4ae630f99cb616ad (by decide +kernel))
    (br 86 (chk 7 8 11 0x3fc98cfd1322644d2e53a349595518e085afa9e630f99a6c53893a8819e8595a4c3c92b398cf49ccd360969935f26242b3cdf33858732a29712696a4487887a14b18e2739589c9c626a710fb086d11a855886f10a511c48d4b523330b1998a8d2ce3099ac3433d264d66610a930851cebf3384899cbc9596696b3e1725 (by decide +kernel))
    (br 82 (chk 7 8 10 0x8d16f9789911b538fcf490a3f01080a433b368909b66a6985055995a5f2d85c942a6a21391eaa64226c57e728d2724e586a998846a4c24d329b25646abc959130c687cd487b4eb21fe9b1139b93d87cd49994ed333a15422645490b33496031d (by decide +kernel))
    (chk 8 8 11 0x1392562127124ad332a1426b0932a4c07338cce6a4889586f30a46732d1619c84bd84e22573930e164bd3925a9709ca467a1b656a712b25b4b38c25a6c91625857d988389a43993930a7a9117b57d9331378b104899498cb5626f928389636d12596cc5324c432a5c272919e8e213d489950a6f037d7e66325139f9dd86a9092c2562212a19e8a990985cac50cf424e1669c965a4acc320429e8ab186886869a1656b121a1425513a651b05 (by decide +kernel))))))
    (br 130 (br 89 (chk 8 9 12 0x27e3c7303f35d348c9498f9251630d96cbc6696a21a7711fa999d0a2c32f14353132256c30d3885710186cbc4953acf9382756a21c66dbc3249f7753d4c26a4f53843ad4536a6a780cbc19d3acf8cc6c5a8990b12859e674290943c14e738f99ea110f5396b0d38809ce78f16a4a85092b6b3390949b3e4e19e424e29d09793d0acd0a13d99e6709d4b99e938c8671329743c4bcbda72b063ad9264945ccdcada4b2d278774dd4f2122c64a25572494d33bcae1e12a6712b25727256674aad44192b46cee4ad1b3390d21214d032539a759f0b (by decide +kernel))
    (br 99 (chk 7 8 10 0x13b12a265367323e8c91fb590147c66c666b5309d388879dd2a1bc1dd3a39a658ad3046e3ea74688fb148fc053240480d35260c53ba6425e872358a6151840a9c3c89923e19e56a74091911d2c846966bb41484c2c50ce1b4de0ce792663e2166192a55a6a5 (by decide +kernel))
    (br 134 (chk 8 8 11 0xaf125959ccd31512962c397aecee3e1ce5f5321e9392fa998649da6772564ae1e4ae3e951462ee92c7da62561a669b0c7ea628a71047e8b61388c990d6e5a28e3eea6af43c808486f76d4aea72f3b824cee3d89342c4ccbe576309311eb59588f9cd4f5315106fa6cee3e97b4d02970c35881c68afb4e895a344791b5d25d6a1721c53afb0ee1c55e154414790b49d064ad46b54095716b271472b14526e42495632d12f7da4d2acf (by decide +kernel))
    (chk 8 9 13 0x4943ee16586a6a52a69d0a54c9538f8a0a9e9da964b2d1364bd2753c31d8e164950b7db3c226762df4fa99492aa8924e42e774f7d8a534c9381be165d5cd9c4bcaf9d91b67a6c33e3643c30e5f610c34b89330d4b4f28e93935a7d9e167792d346994606d37b4d2e28d9e19e23ec54ba8c29b0b3781b4df0b52b4f0a29446d675ab3ca986f06f62d4d2e73292234a562a8c0c3412058a242075308de971e682c552b4cce0f2a524eb5037abd120c9b09e52e7324e8491f062d04c2a524ecf2b852d051aa30ee1b4613792147c3786f5ca3d2e52b4e5a484b90de51a9492b3d272b (by decide +kernel)))))
    (br 134 (br 127 (br 103 (chk 6 7 8 0x15294c4c51cac1de8a4b464aa52b5d42425626c3216b084de9b0b2789521695a3c4ed2b46c3d0a11eb1c4c8e8afced2b33a8d52b5 (by decide +kernel))
    (chk 8 9 12 0x13b12a58b4c698d35ad2c42d6a498a68632191ab569a3c2c4a5b252a153594d56a57c588778ead6ae216959cc4c0cd0e3b85ac86761dc5894d4a94b58ebaa725f09958469dc34d624c861a54548ac9dd620a93bac66ab5b091d14b96cd67379139ac8b54e63b5d89cfc29612dabd9e76b56992b16595cb430c34eaeb5a59de2630c4692fa5b4ca5866d848e8779ace6f24e4d32731daec4e7e12b2a280a36964ad0908d87a650a13d53cace7630775693b1028503b93ce21dd034b5ab4e9a7b (by decide +kernel)))
    (br 133 (br 103 (chk 8 8 11 0x15b1d08547854d352ab1058676fb26f259488cae6fa810e6968b192865619253ecb35689726444d1ea925e4a42dcae6e815ad644dca22349554846d458730c54c6446ab226552fb3883ed192aac29d0aa4aea2b54087da74267253b856d666e851333eeaf3929a928b596c9c23d6a4663a4dd1998aa5633526620d350813b87741bed3a4ac730e6a92649c93154bed2a49c3b898a65672f069388a4a3c9954d5d6ac9 (by decide +kernel))
    (chk 7 8 9 0x898c79d8648d33bc4cdb312661029b2c2b4b24761131db0c4a4762549cb4d93333ba5c5a84c96a7798a3c4d96a12a969de26314b5649131f75909964cb449d6b4d3d81bd52c52d52eaf0ad6992724e931a68f1a67b98919098cd49a949dc8ca56186999d4eec94b8b53342b47758c9461a4a66826ac66a25c956493d672f (by decide +kernel)))
    (br 142 (br 103 (chk 6 8 9 0x214849dc2a5321327710aa9589949a92b43d3213c8cacd86711264284962610a24ea26599c3c4981952e9399c64eead13225c8d193193b87728c8d11938932133abac4de264464827164a3d52b5 (by decide +kernel))
    (chk 8 9 11 0x11a5486514f332a7130a78792f27cfd02970838792e1943ac6566039a5c9e99d4f0f03da6e7e8c93d029d23e8783bcbc4cd2f0f258750ee973785989fcbd2e650ca8c9ed02b512e4c4989544c84caa44393cda654e84ed029d13a43c28cc5014c81dcba9954837a6499c0502976285693c9915280a3c698d32648fa5821a3d533113a0e2af4c8992964ee4f4d409ec87acc54a1e1c438aa6760f48f18b21a6a5d6ac9 (by decide +kernel)))
    (chk 7 8 11 0x24a0e269329dc389095888d08d3b90932ac484ac22a4aa7107de04aa819a881102a992a7449d3223c8d0693891a973b88d11a2e4ac9a4e297099d84cb2740895899ac6ae7108f2a8975c8ca810ee8d54ad45a8b51355aa361e204328719aa35f63249d49846ae65a26f2b0ca8d11a9292b44cb5abf33879dd5295 (by decide +kernel)))))
    (br 128 (chk 7 9 12 0x25ea523e2944f97cd45487b13d6a2d5198facc3b86547820cccbe823cba26a069ac54b93529b5306da6a0c3b8b2855289912f3baa415221d1938d465eb559b2427f2f44c53e5b1b548a5a6413e5e25b218daa56acf04c56ac9044c6d86a5968a38a5a7c6e3a2268eb144ed1396a3ab59f830c27a654ac511352a5eb59a9131525054acd136898a58db158eff (by decide +kernel))
    (chk 7 9 11 0x1311139a93164cb4a6a6b2509d0d362a1f2d64cac19a28d8b414a449cbe56ff26a4bcf6126264a125e719acc59a4c40e6a36299b2b7fb1c0e33556812e8521e3e27f1997ab438a32c30899a92612671429350e2995ab3e3a5253510acf0429267787819d62852459f2525e2659e2751d4092f64ad4928a19a89306749cac1c4ce1c499a4cef3587b3616b3 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_9 : Certificate (0x200008001800002000000000000000000000, 0x2000000000000000000010047ffe020000000000000000000000000) :=
  ⟨(br 130 (br 66 (br 128 (chk 7 9 11 0x292bd27633ca5b184ccbca5598cf16ab30fb6696b9e85acbe3b230b58e8fb5ec84a699e51d670da8a6c5063a2d4bd1474facc5c85b6e64498d6acf86c9ca6a4629f395e8cd16da0acc04d9ed8efbb1c8e9224abd1672f17b23153458296e68b97852d4c5ccbdf692d364319 (by decide +kernel))
    (br 95 (chk 8 7 12 0x27c2832b9ea54506aa1c586bd127a984da66564d41dc7f0b2169381fa649b4792acc09e2aac52a1c43252238a55122324ca829d2169e8c92664e9559d3451e6a51d0b050b0f061c4408e273b18b6d6cb5d8d673502ce830b4ec864a22cb39590b18411a85d253a5ca0458e4a30d1ab186b3c599555e94928e90c6430349b3cf4508e212b5529290b024db191918e284a8a570349abcd49ec9df613e812f53d1431d27b1928f0b13907166d46c655551ac8a8cdc5887126d3f57c0cd64b23 (by decide +kernel))
    (br 172 (chk 8 9 11 0x1355ea445992329d7a9b2164f86d13b216183b84d4d88f934c6a56389f33c0c735a98336a7351373dbbc7d66a117a85ae4486161232cd2b66cd40a6b3668b3a7c2c02793586a56386d1356193440a74cd59a6d420bd9ac3c2766a27642cf28e85a9249e565452b10b668c327d7a639aacce3250ee18cde4f972544a987118d87715e82447161a269a1c57726abbd4c9a8619c6a70f1862f4e29f5987122c5fce2c32420b3a7d453549d2b38ad490ae59f0d (by decide +kernel))
    (chk 8 9 12 0x10b119649735330c509129f0c35c83b98c216b931a26b6bd066a5725388a989f92cd46793592ce64e51d3528f4f858928b5cbd4e4f8cacc2e5062174f26a2e6332f59893a54a510da9a164d438963a0871a7cbe32b3a689ec34a7c859e1722e506618c35ea94959864ac734ab3c9a93d5041c63287a693d0a0db66a20e7b19bb895d4d0b8784ad8c506c72b0528a12ea9c9f199782568335149a78bbcd6572567acede67 (by decide +kernel)))))
    (br 81 (chk 8 8 11 0x27e824b54ac504fc7404d45dde5aa562c8462a7a4685058a95529414652d67cd42fd2a544634489f6792b18a324c54a98c4d52acfc09cc33e1a0bf4ad2433d432b0bf7d88b97c340a695b3d3b259a8529428d276321c44f9253ed8f2325a286562751d90856eb3514861a8911d908954ad35484c2a562ce4ad86109962afcf654cad94162bed1231462a2492b3c928c5534cfa0a565618a77102bf09f4c85ad444c89548afe9a890956191d224955ab3e1b27 (by decide +kernel))
    (br 76 (br 89 (chk 6 7 8 0x6d27a94b513a27492ca44890f63a6e962552528a4ec36733509b1dd3e4843bd2d8e2757e25f2d28a4ece61b0b23e07bb5a761a6484e9233516ac94f89a8ee4d50633a757f27 (by decide +kernel))
    (chk 8 9 12 0x3bc349f1259a93b0fb40b159ac7062a7ce24a9cc808bf10da2b252a0cd458e671080c363ac90674e84d18f6b8e92b66a058b5306d4a91f2fc49e3e6338871314a2a5592243017fb0c2036b4e83698cbf0e6c311e399870b09e3191ec545839aa64364ec90834589539b143987345b0e9a8918a256c5116c309aa2d864749d62ce64223ec5404858509b536c363a949e89dc08508a14db341c55794afe4a31462c064214a66a845fb14668958598a5640a8d9ce27b66afe6b2514a1ff2d0774e4f69d62c058f23 (by decide +kernel)))
    (chk 7 8 10 0x22c22d2a5ab2480b345a85057b3945a242e495a325d080a334d45ce64229c80ad446602cd1164854f395ea9412a66cd5f64644d4e2939274a99d6a2945c92a61067958719ab3516cf0b54f85fc3486b245a9f735a981926d15a2d4a83 (by decide +kernel)))))
    (br 134 (br 133 (chk 8 10 12 0x4954f273530a9a2d9220d6a06f9ba15862d42066f331355e932c3a6a24254ad24a7b5889b8c35a8c392ac6b22d44494b4cb0e6a15a2ca794aa64a988ba78950952d6a6a999a3c5f813ce28f329228916a3352753ea67b64cc449c852334fa983251e630de9aa6c9b88f2b562233579a8569c44c6cb376494e6608ba7822cdf5b9ba1586cf02da714f9555faf4619254f97eb1a384f97f4b4642f4c34947f379a861a7ccf07ebf40858c945e87722d7f4719e5deab3512a45b255a25b353242553e6317e0739bd659e16b4b649e532b3 (by decide +kernel))
    (chk 8 8 12 0x121a6a14a79012034f97845a74a694f98a157f4b05f9945f93e9918a2d66285448a7194b50a3dfd6b4f858dad7e8559cdc2a24ddae9a113a5cd66215126ed74d1359dcc50b0f021a3cb35a8b50635a967019384ad6a0831c552b53353256cc66a080e5d17311599b85fa2e628962b2426e8e4966a26c4850aa937933101938404e28f54ad5922b29b22613d4e6a64f6af5942aa42aa71a98a8d4e2735878555474289f2428b1628f1166f5a89921447b24555698096590d1ef6a909f30f0727018f075798cd66ecf (by decide +kernel)))
    (chk 8 12 12 0x4842fc9f8c899262c50cda4c9e5ac92465358a2157a0a5628c54c84ca94a888352ad453666bd54cb642ff14a22586628c52a448d8a5064e4f53327b41a8a157a16791b1464864a7c54932cf5aacca6a2649ca0d34b325ea096b2342af6921feb52947324667a144c464cb44ca96de4c41fe9bd655599c8d0ac50aaccd0a6288f1124589eb2464cb51e5d192851062a21deda4d968c533ca8b24ca995285920496a3c48d027114f48dfe324cf32a640ca67dee6e4f551294a8d5646855aaa6431d (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_10 : Certificate (0x4000008001800002000000000000000000000, 0x2000000000000000000210047ffe020000000000000000000000000) :=
  ⟨(br 130 (br 81 (chk 7 8 11 0xe2970c6528b0dbcbf9fcd44a97e25d3f2709523cca3e4a6d30953082e52a38b152e18e4a90a61062a2c9530a3d4b2b0c597862a7e4e3144d58a9f1220aa1c4d29526a9962afe7e232b912a2644c9753ec54b818b2b9d88cae430b165f2152bec5dd7e698bf628bf34c4fcf6c518a204c59e8419c4629ed3b354f88c8d34aa744a8bf4cb14309394aa958e2c3392bb3f34cae89d5089fce51d80b15f323 (by decide +kernel))
    (br 71 (chk 7 9 12 0x19e27c4fcfd479382fe4f4d24f0d17e33e1a6319e9f17a9385d8c2e845c854a077349ec349b4424da06134be4de7912d1725d20a5c4587722df209af94ba645c93d1b457482953087c8b0cb6426145a958a4748692f0c24dcee7e7b2956a2e434a544b8b51f26f939e41f2859dc043691d5a81e961429bdf271029c2e965c87c9be4e29437be50a0df2b1730b4ba457ad3 (by decide +kernel))
    (br 145 (chk 8 10 12 0x21295142a5cfc0a1279b54a057369c59ac727a25f3d5089e8d2855f85fb1d9a28450d444bd0a43eb3010c7529422c52a6d03d9b4614fb35361615ad345993e4e4948ef4b639395fa74588c4afcf6cd38cd425ec725258e72bf4e8a89b43dafd9a10ac717e9585fbed8ecd50830b1d4d1265f8589b69a2976196c252b0b18e5996a0963bb1c4dad4e247c3dcfc2952680d8c948b1a696196c252ad309d2fe974f89504ad84e2c79697e5645763a2754ac714a8ebe602c5 (by decide +kernel))
    (chk 8 8 14 0x9093c3e54ac52c3350f647d4a2fd2a4fc9c1272f4d8459ed7f2b17e0bf86c9c4fceec617e4fc9c4d61a4fcbd86fb10d12a7cb1c3d83ba56970e27bb78254de7b0c63ba5ccec517e3b8bf4f94a13abf7ca0c5f80c26d4aa958e93b184bcd43387726c96c865ea56183d8ef4b4aca59264d8a53b92bc9cbc4f8732b2859a8ce03bcb542a597b0ca3a4e091bfa52714eafd670b23e2d67627cc7122b315913f4759ad4e229425709368859854ac7026e4f213d87b2166759ad52a12d30a2c0e29d45be44bcde05db09c516971f231d3f968f92432d11f808c79da6c9a1dc1a4ee714e9ed8ad3 (by decide +kernel)))))
    (br 124 (br 86 (chk 7 8 11 0x8567cd467a4e21448afe6a244c72ba5fcd425eaa3ca62114bf50b16470927e4fcb0ce422eba2548b9cd54398679ee634b5f848d7e4e11e45d2c19d175f0c798c8d8b1314a4cd8e0a62c57a9f18e31d3a0e6a118eb112761a5cbe4631c4991634ce57e4acbd12624cb348afe4e0b348d2c39cdc1dc96cae66898915f9bd9f0b (by decide +kernel))
    (br 71 (chk 7 8 11 0x4b42a485d2e26bf29452cde5a5318694f436765a5412df3d28206d459bd3515afe260ded30a13789ba850226c34d521dcc23d03090516a152d7469834cf26f0df3798c3616c5054da4de255222461224c96c367617ec52833d8989116229a4e16bd (by decide +kernel))
    (chk 7 8 12 0x34ca5987012562ce5a4b5862265a66aa95f854867aa452d7f0b49a6a6525630e5a714ec3448d8127a22d7e48e631326e53caf9bda60795fd7647018e9230f2418793894a6047940c2c1071fa0a5622c3885140a0d7f1317e698a511d27afe47014e840b0d1313598cde1ac50990bf8992b2fd0991a8491c045f9a6294bf9183c90b23848a14ac4a916bf89a758a2fc7134c44d7e9517e959699ab161aa3 (by decide +kernel))))
    (br 133 (br 134 (br 71 (chk 6 7 9 0x2544b52abf0589694894c1a50a1f685488a7cce8e3914b298586eefb97a26814baf45c8a9065428434b8e5622267709accd6285568a8ac42c66e6f2569ba056acf (by decide +kernel))
    (chk 8 9 11 0x6f42c746992127d2e1a44f9c49117e07291b0a426159af42ce6212a5d24cce12f330855566ad30f610a3f3b9554b4a6b34f8670ceb3033a45667b5f9130f63ed0a25427c8255ce685aacd59e0f32f0c7af8bf89877699ec1ecee5ca5c959133bb3cdeb10b55989acc4c5338a5cd49892db098d29978369ec49acc2b32998cdc1cd5a2b57e23a546b331669e4a68deb505794b5fc4e620ca5d17ead59cb56206526eb59489d95b2d89d64546664c489d46d29bcd59e99 (by decide +kernel)))
    (br 86 (chk 8 8 12 0x2ab6355e6b3348c26692122999aacc5569a17f29958d333c1eeb255e532328e33eb32124625c91a1476214a112e3b67891a157f354f9472b68992fb1cd43999b231f628e6169827ce6fb12261919ed8e17f490f2a4d643b8cf19e5395867a7693230ee5fa4c19c5bccecf89843aaea19485f83729239b79540a4ee438ac8a4393d96f0f6bf1334e922cf33dfc4f84899d9f57aacd566b11356993509aac53f4d4b858a333510a4892d30a4d662569aa443c8910ce855f8794fac646bd (by decide +kernel))
    (chk 7 8 10 0x26c67cac978abca53e1672967cd493c8436a5a950711234f8bf67a866a1c49595b349ab141574d52b99a7d9e628968b9a68b12466a24416a634aac495a5aa6d1cba5a44bed3631729592b31ddd1340a5d7a8f (by decide +kernel))))
    (br 103 (chk 8 8 11 0x13219a2d50aa98e8b3054a967a20e3ab59ac8c26a7113356bec5691d8c8a59c4cd162ad9ac8d3e12b27a4e711621813889158cd42c458cd50a285271d958852448ec6424532215633591ab5670902c51e595a8cd12eb14a8195329d162ad2d4e219a99099bed62ad4d89504d502b57da3c2628b3299a277312561566a715a9310e230ceeb501e9c6da4ec3b8f662654aa655224f37097a6a655896b3326f2b15226b5126b3f87c4e3b0d (by decide +kernel))
    (chk 6 9 11 0x2ccc50a5cc454c8c4cd2f3194b9889f91ad4998a8a972397a966b01045afcca1c4408ee3d9458a2964a4cb3306725a6d6b0d0c7918998c727e47358089f8811de674f2fe1aa3 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_11 : Certificate (0x8001800002000000000000000000000, 0x2000000000000000004210047ffe020000000000000000000000000) :=
  ⟨(br 151 (br 86 (br 134 (chk 8 9 12 0x9367c64498e62e632fb0999440daa728cc51626230a2c185169712ea73c89309762a2ce22d43d92e589d4565925e8960a6bd48849c74acb26628b131648755c8564c2c9ad95b4c498ca56b3b2c232422cde9119321449210d73f0769f0c92e6428b4bccdfed30cfa794d4a47d8ff90d54e24c4aaca57213112355949c419e7cccce60c945a5da619ec959a54ce2d42c6bab315767819b71aabfdf3339689888d0c2c945b4c33c3a9c53206938b256ab3ac811f314abec7c8f94e8b94b9dc3b8973383ee62c937a2c99acd270b (by decide +kernel))
    (chk 7 9 12 0x2b698b1c4854ec50cd31d4e4d43354f6b95c3c48d3722c9bd3e630b0fb1f2c59e84c5fe42cf6679377ce047dcfc2f5a62333313e2457ad385a3e6a13e970bda994d8cb240c7a298a79a48cf2f633230f24d63226ecf26a5459319388c9d74a8a5cb8a6b4926a4d6329391845acc629161c6a29769cae3a2c2a496117ac53cc8c7f94d08b4ba3e171924267bee5b09 (by decide +kernel)))
    (br 76 (br 134 (br 133 (chk 7 7 12 0x9894b2d69eb31632b1216292119e9b26290a258613567a2c6484198ad5664d19213f31618b55989f1f2772ccf224d1e16298ad4cd31866a4d370cd3166e24e0b39958b516b2d25a49c164214f82a743fcd20ff61d2e62b5949c43e60a192fb99881116c9598fb33422d662cc3bb0cdb3154864acc94a767cac467ab72196859ca498b2426d2b7cb352695 (by decide +kernel))
    (chk 7 9 10 0xb50b54dd9e0e28b25592a914b988c73512d4a8a9297018e901025653739fcb49f9370f7f90125a80c144fc4058b7d8ea0413cf65481ee031d62b2676c316d27e4c4b1b6aa52a186669354b9c44fcc564c844858a4d5872d0b0cfe4e07f6125d9a9318a584648648fd3e5ed875b93c060afb (by decide +kernel)))
    (br 128 (chk 8 8 10 0x14a29642c50a93164225b2114f968a5a5cd6b71d14f528a54d845a960b3b08929a9561845a958afb15226a9716727848a91862a256e673d63a6c1924f9e8cab58e826e42224b3166910cea59ab0c4f4ada7a6d528a5036a6d4b791519edae6ac7828f91532d1f31d139528a0c265a54ca4a7eff8e9dcc6852be49c87752c153a2a4771930996d847c82a6c2ff968a9243051214291f5258e54bfca4aa2f98ea6d8b23 (by decide +kernel))
    (br 130 (chk 7 8 10 0x48c4fcdac70c791b34858aec24da0f6c7468849b52629723242fb96a54618c9408c3018d0a4d4db1c2466d63a354218ea51268124e30d1aa14acf414ac769844d35f63353d13538d84448d387d04474e7219592114a25ca54ebec529f21a70fb08295a70fa08ff1391435dbc89db0a96432b3382858f232462470912ea590bee5ac5 (by decide +kernel))
    (chk 7 10 11 0x3395d91cc4958105274185b3431e9e4f531918ff0ee4f6b72314a48d4e16d4c51a4eb4e6b2b87923045d3da63355d91891d06573585b1449d2a2169ecd48589ecadfe4b4a4a63357ca559a1ec42895c8cf69f08d9aa46f9064cae3a4ac48e57490c385a47319a848e6335048ea34995c75f271135448d37c895bfc3366a9ebe4ce3ec3fe828996a558b09 (by decide +kernel)))))
    (br 130 (chk 7 9 10 0x2952102f3d856ebb21448895ac344053f8684a8bc4aa5c4592d4053e896492152b0c12a616284748547a2d4a27c93448b912ac54bcac2e6024052a2b6770ff80a7c4ab1d8618b2d17212b4949cac49c661323064a24212c5ad9ee4631519958b52e493a54528ce80b1448c45a958b2d09f93a324258a0d3014494a9d90893b246490134b145c8b949831c9e028918662a5e1afb (by decide +kernel))
    (chk 8 9 12 0x12a971272a6470125a4b6120779ac8c2153a4ad2a4ac4ae473546c25fe12346c25f2c5266242b912e12395a7c1433795be50a2257229264846a5df32b38b16122b62a58a9724263a942ccec7c82e9dcc761884cfc7c99431e1261c658a1733bbfc6499e7faa56b2380c740ce152628eceeff3a838b2480c75122559e1020e244b15931d9d8ac9c4b907911654cc58ac929a0c93893f4a9d52e1164b94e76ff049e1295648ff13e95b2484cc58af9699f70d (by decide +kernel)))))
    (br 81 (br 130 (chk 7 11 10 0x314c31121f29f61c3418a8b18a86ced3f2b1a62d6bf6289113ec51064a862cfcffb5b1e0211b3f122bf31c1ed7e3b98e1dc46d553f0161c8c062d461b27a39490b995c9c628bf2563145cd3e899f94e4f0d9d92b09dcb6aec7135958254d2c563afc06b4ea26761133b95818c9abf18e9d202226b2c53da7e46fb (by decide +kernel))
    (chk 8 8 11 0x14a9d9193707b5f98723133aa8bf91880d4e82187232025b543414e95b3589be4618a8a9531999511533d2b45ae6e0f6bf30e46c589c743895a2643db0d2a3148b0d356844a2d8b1333c1c51207169a7c44d921c4ca892267b62b0e3a1ec6493b4bccc12b3b4c8649ed171304b99e95c589fd9c67dae26c37f87f88d5f8bf47d8b131fe254c5b5a6456893dae6e071afa7c25592ff69ccc2fcca27c38a259227c325231f1021c48164cec3283bafd931312d4c9024b43da26bf648f52a09540844a7ce327192c50891c53ed34eb0df30d (by decide +kernel)))
    (br 134 (br 133 (chk 8 9 11 0x63a362647cdc3352b2d25a4683fe6e717c8710e26164a2c4a91e2fc56da634cdf5726e9a86999c7c9bcbf4aca4488a2225928f45d3c555374f937555fe498669dc144da8b5f9772a67fcdcaa8c54a493d566f5f1f214c59afd177f33851243552cc94be41beaa214cecfab92b09bbe6565ccee9713e5cdf227cc28518a6485e86164c4cb9c2864cc57e8b47ccc6684a9ee9a23c9598889c8444d1611f714acc59211f5726b2b0f67344d9efb (by decide +kernel))
    (chk 7 9 12 0x9d2ac4c4ce262c458a5df6950f64588b3893526a2628b62b26271d0b1ac51a3248ea774f2769a9264ec6488d5ca2d2f3369bfc4d5321169317e215623fc31c5670a2a769cad861f6b38cd5271326491f2630f38b1626f9 (by decide +kernel)))
    (chk 7 11 12 0x52452cc5351364c466aa226695d266a62a64958476a2bd469350854f6a2bd021d7e62c74d98aa791c3c5b6aa43e66196630b12114f236284c95426495b08cf2676164864a2ca7aa9c4336aa508a9d5642c59a871294624e33510f459421176f54d3748eba998c911a4c6a67109d3786721ca99bd16a1cbb163b13 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_12 : Certificate (0x4008001020022000000000000000000000, 0x2000000000000000000000007ffe800000000000000000000000000) :=
  ⟨(br 97 (br 59 (chk 5 8 6 0x42cbc32552214b67f09e0a92593d9e222c90c9afc7423a8527cbd8a99 (by decide +kernel))
    (br 140 (chk 8 7 12 0x41a5419cf641a74215424a84f978cd1069507e9110a4a9114893e3e8711111d889959a4748ed1c47d3f38cd4628514bb3f47ccb1123b0f16215d1f129a39299a91ce2754e9fc2395223e87a44e62444893cea23a7512ac910a64843c7c4e9527f3adb44459a444c94aa44e24743391148b348ec3c1527f3881763acd489614a45ac742a63a7f409d4ca97087a84388714284767f1132a459a1a488a44246221463a07335879c447502a14e9112058a4fc87c5d2aa7 (by decide +kernel))
    (br 158 (chk 8 9 11 0x14b3fc3c2656a21d2ac910e3f87f12ac9adcbc7ca3a12af94766a264b5255935f09d4192e254a14383061e9d3f99499813540905429d338c919a42a850e4b51d11d89c3cfe7b0348a9409959a204712e6734a8329a413ce2950c98fbf50e2744281044342c751132b34fe910c9a995b15327a1e5e4be1e0814e84d61e857ea8411740c3dfa9521e1030f4ab145e2451d09d628c926a9127cbc438c91929127c7c4e89d335227f1639783163b332c313afc3ccaa7 (by decide +kernel))
    (chk 8 8 13 0x33a144292a9107110b4a98a73122628b52393e5e2444893e3e8701937f9ad4e3e244938c9629ce5ea713a4a8f6cf0ba4bd0a0cd889932f43833a0d9e1031d05d58892ac6229d11d4453a4a51d25f1166a44fe4a44fd5f8790b2a65e971924451797a1c82a6a4fe522a65e7f07597862a148ba061e24496c2c62cbd0e0a94e99d9e1d44be6a88a744a59a33622913fdfc222cd48866a44326aa4f4384893b0b088b3522245532f3f99e47106488911f848891888b564d549e2664cebf0f222914b8914b432622a93fc7c4082c6ab11488956492f2971787a9ec265 (by decide +kernel)))))
    (br 102 (br 124 (chk 7 8 12 0x5ac4c9692d9593345d0e16b3789a3ca28a7b188f15b2d9983cab453a548b92b53a44e60814458ab09d430c048ba7a912121a56aad43cbc54e2e539530b78eccd0e4ac26b2baccb6ee424a718a9a91156ad6c625c8e8a7488b556cde271f097b19639984ac244aab2a73984bad4aca9ebe4cc4a933959ce2f0f (by decide +kernel))
    (chk 7 9 11 0x4bd1f122a711d4996a127557d8488730ca911224f43ac65e2bf372d4898489cc2735fb9c9eb244c739abecff0b1399395224e65538791c43da056a256444814790117739a4f2b53d4c95c5e3e314a494eb111e49c8f26a56e4f397d91112b4b51e715a9d4408a74e9732db5b3b93951657019792b28eb0a56731013b92b5ad8e1f05 (by decide +kernel)))
    (br 92 (chk 7 8 11 0x119628910fb27810cc69147a55630b16211511121208771773394c853ac74859113aa3d6a19c4acce58ca5114ab3c2564d4091e19c7519e92925418a93ac9d2a2028511943a3c305263a88ca3c8740c749e8959a64a33c534aa24b2b80a228f3ac9d6b05 (by decide +kernel))
    (br 72 (chk 7 7 9 0x2c4478a19e85ba8612f90993883f87f97c9c92a331d32897adc7f85a744bd0e12532c9d1e21c8b84f4391e750e70f648afa9c47c5c87cac43da64be6a11e4bb4d93097ca548b893996664c84b48e328657d9fe164948bc3c43d33130b7264978a9ccdfa454b92f3f497a1c25f35229fc1c48a44e1eb7a5c25f2ad (by decide +kernel))
    (chk 8 9 12 0x4ba540f297568974acbc0974abf5025b92b878990649c52e950992156e4b66aad97be405342c3c9390f4966a65099045104ea92ac66a5bab53acf0f94a820984b53a84fe6a23cea7cad592069b251eb53b880be44a9115ab267a2d48584f2a6b588cfc1d43292af95ac7d5a25c8f11764864d2c12b3d64862b2450add5b538f84a8c15accc2de5aad97be6121028f0c57c810a4133a3c8f8ea710d37c99502b50852782156a691c4fe1925a9c4888f9389952e23e731fc8f96e8550ab63a87 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_13 : Certificate (0x4018001060002000000000000000000000, 0x2000000000000000000000007ffe800020000000000000000000000) :=
  ⟨(br 153 (br 135 (chk 8 8 12 0x629fb1718b2f0ee4f58a54895114774dd7c478734d830e7e9b258a4b14a48c39fa6ed244cef6b0952784f3b86509712e65aaa0a715493927761628aaac29ecec9dc5dfa810c73889dc5dfa932aa54837945362b49592c27355af9dd621c42c8954095f25f6314e9ecece355b0cd4575558996122680ab42b5aa9115544d2235b4848d244c842a6d224ac54d84e33f2594b56cadcbc89936538bfcc51348d7e7ab7 (by decide +kernel))
    (chk 8 9 12 0x8f186476221bcf695a5c3791e5b8654ad365b23a4449b80935102b795abcafaa64a55244c98d4d2623aa92623144caa63a6f15198c2c56ac6102c58ed4efa23a6f1fa3163a0978f9bec75306ad7555474df5fb59512a631ebe6f151b193f98ab4b4854b1454922d5bece4244de13254b16a64f4b2a7aa9afc76233708fa6457ce445e7223c9b8e88f45c47ed71d4c9c6a24ac49c2c4789323ce2a926a8f87797a6d6216e85312a895d55497d8e72a980c1419562488b8a45aa16b3aaa43a8a90ea9b5ac46024fd1f102389519aabe564d4254e62cb119fcc488aaa5558e5567e04fb8c450b97ced5b2d (by decide +kernel)))
    (br 137 (br 155 (chk 7 7 13 0x6295a2b4f35715f316e218b39516236b23a316a654d263f5fe24c6295787a6495a54389fa2229b288fd44439a3a8d9bcca91bc85b057ce2855886d48e346385f88cb628a26c65165224f21ec7399bed6a713617da8ce417e7f48d2ea644454cff4b9f9532ab291119ac74eec317da9969153b1cc66a4c4c52a77dab894a6ab1b5c24152530d554a1693ab95f8d951296a2c7622b5 (by decide +kernel))
    (chk 7 9 11 0x2b440a547e8a4a6ad5bc83f96d3f61a44568950fe9fa458623c568a92dcca910917ea562e0fead4c9534d4a9a6a59136329512cc74103114b8d50b7514793b2bf114dc040369445b889bd2e264451dcfead5ad2c2de622d6c59c92b0a93bd2e5258c586c73f0afad6775895f98d2e6a1fa9ad854927eabde49a9322554e7125257c38d8692612be2c38fab8c7a5cf6770f (by decide +kernel)))
    (br 97 (chk 6 6 10 0x13926e17f3996cfc4a6c23f502101b0c7ea623a48c7c7ea04107618fd552d9e85ac7c8ecdd2d88cec256c218c2d9dd0f10f1f4d8812642061e206aa951522ab6715353278fd8ba457f1b (by decide +kernel))
    (br 169 (chk 7 7 10 0x4f2530b0a93f861204af4a91b4ad1eb50a5cd4b795c248f91e23c4796e5620b2bb18a9102b5109418b595a544d4ea9957881152712448292b5aa133516a45d0b96c46766323617f2bb193725f1b4389bcbc26491858febf9da4c3c8e21dd5a4dc96c7ed647c2660b1b105978b75f896ab44dcda91135aaa0b79accad4e25f1f09acbe6f2b84832a449da5485898b56722bca8c7e572d0e285c162e73 (by decide +kernel))
    (br 177 (chk 8 8 13 0x3fd113ccec33895aa5324d457c6caec4536b51324a45fcac3f6c31f12a4ac99abac33d9dc24828c70eead3c838b1c2a4ff2bb58770512649a96b445359b8714f6aa9163cec9795143d557f9510589226daacd6b32b53818b0f4cb1c1559aa557e3f4aacd61e1593ccd65e0fd5fa55ff2b849ccb9854a5c514e215b35848368ee9b5a9fc568713f54e4d4ba9519abf612ff9592f3fcbf12f82819cdaa787cac82abb67109a892f88cde762d61693 (by decide +kernel))
    (chk 7 9 10 0x7fcb4e252d515ae6f3b135ac89a9fc9aac25865f09a592f2776b0a748935152655893ba8de66e544544da3f67e26c73b5a9c4deaaa892f1fe7e2c24d65e7fa5c24e32b1378592926f0b0c647c6c5b9297fcad6a14b252fd7fcae122aea5c5c1c6ee07147cbd363f4711fb377fcac2666e9f8479c4b59792b2568292b4162e71549fb3b15a2b49da6eff5a93b8bc2d2773 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_14 : Certificate (0x4018001020002000000000000000000000, 0x2000000000000000000000007ffe840020000000000000000000000) :=
  ⟨(br 97 (br 74 (chk 8 10 11 0x1110bfa5abc8511157aa48b95217e591025510bb69fe615784ed6217f3b57db43565b313688125a082b128aa15fcd452d5589bfceb3926a03daa9bcaf548a11fe4dd2425d369ece65a0d44de16831cc3787b1bd422852d9ccec7e8614d8691626f548549ec548397e9bd43555fa4425eee25e9633e760e33504f9a92ea9328a912f4b0812a6fa9accc5ee6b3b9e89702b89e7b4baa5360c6830aa8e4ffa584f4da440f7132c267cee6aa95fc3c5f931584e225c5192f17628810de9103893e7e97858586da989c43489a910914c69a54c14b279ee3f6b9c8489944c6966988afd52c9 (by decide +kernel))
    (chk 8 8 12 0x27b3d36a9102a107f0fd5f9b4ca4b4808bf18d22654c88315e9126e27e8dc3e6a855081ed923aa5c9b0c9b1a444d8670df0f42a845089b244fe43c88a4450b3c6491134864905227f9d84e5367f0ea87a5c3a8413fa46b26554b543f885025c4cfe23a6554a5ca893515244cff4b80a64ee0ee9904b4286f438144ee8511d9b8571a5063aaa4fe65052dfe774296536b523a2044dc3d0a47443e7e46c1a45f4b27a6c3d8ea23a654080f6818ecccee5b4648ea7b26aac9118e994e2975490f0a709e65408ee97113878a598ca98e88d883a593d36204ee7f4c82067b0f21c2a73b418155fa839eabd42c5 (by decide +kernel)))
    (br 87 (br 90 (chk 7 8 10 0x23d8a77099a0cee4ec7fc4cc69b11e1334ee02794d93c4a85518420cf28f1020a6593791741a5656264319324acd44ab144ca22223137f9028d3b8630ee590633ca0c3184ad7d0640480d7e22534af90188c4dfe614dd2c256560ee8d254a626cafc944ac462697 (by decide +kernel))
    (br 74 (chk 7 8 11 0x444912233b223312224ae8a446632d15f9a89123e87923634467604e912c71198aa45f88117f45089aa57e91aa95f10b5fa04146bf9dcd67202feab399dcd6572512b52dfe60489c3cab92e244a124b55a5cae6b0913b469534ecff96945828a6a8b0517352e5aff958814ae1f17 (by decide +kernel))
    (chk 7 8 11 0x226a12ab1113b12247c2d424ac48c5d52c913125664c5d5207938cd5326d2223fc4ae8a5b9ab334c889a22d50abcae76286b212b8eccd6f058ba34648ea185024ed334d9052722034b36a0b171924750241ccd1e354475064f11d41aa44188f1b592610a39d851cae6f250750dac9acc2423ec943d060ab3928a790c930a3e5620420592115066d9ec5d424444aeb22de3a87c5d1ac5 (by decide +kernel))))
    (br 77 (br 137 (br 155 (chk 7 7 10 0x1731ff5916384cd49d93b2133595e2447533af85ade6771b0da2d63a5450b11da2d7e67112e642e6739023d1b4915588ce6ce52d8e266a5a444ceab399489ca8a3fe971131e3a273592c6a2a7299d56576b (by decide +kernel))
    (chk 8 8 11 0x31d2b08daea121529592cfc26aafa65aa15f92a452a2ce0f656a1e7f3b256a893588bfc16c3ba1e3a21c7f9dc6380d7d6b4b02d6228716a6fb9935bb91d11d88c96962cf4b1738ecfdfe4cc8083dad666770b5808a70ee27952b58e86f22254c764b3fafb4c1bc4993e6605ba8b276716b4b7f862c745acd4b38999ccac30f519592b15156d9e528ecced610994d2c3b89fe066b332671baf863a3426ab5b08b08814c6bb772c22b6aa556576b57f1e4513faf84d6c263cceee0a7aaa54cf2b28db59c6770f (by decide +kernel)))
    (br 153 (chk 8 8 11 0x4dd3b256223839bb3c49a770f0912793d39929699675b88d2d434cde7926e034ebab596dce033f88d7c2b69a2b61e33c95c3c4999e204ef814290f056d7eaa23f6b4b61f3f2a29acad2e5549796f0f25e879dd2ba5c2467a5e47d2fb596e2342648d639cc404c2972be8796e40502852f2446d2508a89560a2646f9baa58a0df5f0ee29c9fc7d6e59d270f569674bc27837984c4aa24faecfc2da5613e7f012be7711e32aa56b1d (by decide +kernel))
    (br 105 (chk 6 10 10 0x11d2222cad42d52616b1d31cea4750948cbc31d2221459047ad6e73f26ec78e8b57f8a731c63cde1f3b0b53f8c52d4de29c42c261e0b2b50c5538a95ac74aca8a08fac89a9b71f69a5c265f2b (by decide +kernel))
    (br 177 (chk 7 7 11 0x494af87f97ad411a5ade467c963737095cbc46ced4e4ac95a76935ac3c2aa5564b37af8b59781fd8a296c5378cf0852a56a7f49cbe5617e26e41656733fdac4290f3298a46a9c8291156c94548a9888549bcb3a567f49ad6771d0c79b863cde1e18e7318f3d8f8b5cdc4f53f10afd87892b3e6f3b2b2515599b8c783c9ccef35a5cbe5709 (by decide +kernel))
    (chk 7 8 11 0xaea732d2d63fe97372cf1b20a0feff496964b4b390a9cd541de7e1cc7f1de5f4b228a7424e233d3f07f9799f2527f6b01fe974d5abfc556d64be97099bcac24b393fe6e0cf9bc96364dccf4fc438de6791d9b813d6b1d47cbc09e875a8ad94bfe7610a4741850a5947ad45b89bd2e5e56c942c297d2e7e2775125f4b9bc265611b27cdd3f09592a12bf04290e56cf0b518e426ab299d8a5a6f0995bfd0773 (by decide +kernel))))))
    (br 72 (br 86 (chk 8 7 12 0x99a4b132661fe264f266899352aa26692d2e6b131ece45b91a4ed0b2124dc99d543fa4b4b89cd47a52e5a73089cd54e44ca3379332dc53a361e8513110ea7228a70ca22a5d3249425b5384832a9dff5507142a4a45dff6524a0e31353822a5c228bccdd0e44d7f4b84cd5fa2fcff8585548a6521e2fc879ce5624c87a5c240e72b09f4b49bfc5f82996b39c3d4f135b9b410f26e6fa8a5e120f22d35422cb54e4b4391315f9a41fe719691310cca457e8bf3fe1695 (by decide +kernel))
    (chk 8 8 12 0x12b7fc5c32a9c27b0950962850e22969d88f989b4656488726e4967e6f2524967e8f099a5952193172ca4d58f33508a714b64c5c9ab1c88aa4cb3d055d4f0f5b91f2b07f3288ba8616073498739c994dabf89b542a6273fda62a51e2aa96a9e5625e9cc5c4e4a937a3c4266244c21e724e4a7398534bc5da61114c4df1754cf44e4a937917029cbda7094b87106f4b8dad353cad9245ca988b9d5420e64d64b13426aafd13b51a2658d5592aa57e95 (by decide +kernel)))
    (br 67 (br 137 (chk 8 8 14 0x142809fe852d434d92950d52545ac05a611f99d2c4ace592254474dc508c94a84ab4c4a90a5191d3737cfc4a62eff1179c91d044502b58ed467e8fb99948b87f984a1142818ea0222e9564cf410aa3af8b52521613db4d6b4b7f917474c10b0b4e02b512a45d6a25672c99f9dc4a8ee4fc84bf44badc8b9fe3f63f4b14e2d6962546f4bd7d9254c519269887e9dd4f5d13fafccca997faf8bf895cb9319fd4cac877398519bebb5fabc266ead (by decide +kernel))
    (chk 8 8 12 0xb713310a4ce7e819e842a34eec508fa58612050a12f23ca5847b4ebb3f88a042058a1dc8f69a14cab511a1dcd228c6d6493f25e9fcd48d86f99d7e6ead0b523ab0b265e5cc5091764811e2ec969cbc0daadac84f28d931f9d8950fd38ab42049a942c58e8651dd9247c7e87eb26bf3756e041619eb263e4f462cbd7fbbd2e670915a1921cd3d28d5b0915a2b4314d3b9cfebab545e7623f6316a45d8b7323a3b89522223ec33f0a6775a91d1014767e778bb4e96ff (by decide +kernel)))
    (br 57 (br 132 (chk 8 8 12 0x1472b0ff95a1ea135413d87b1d2b031cf44bea64c67b2b28a154220c95c3c9ab5532c506a0ffb1cdd0f4297e1c443c9ab56567910f38b252e950958b98e4dc9aa5b2f16f1f16e45cdf0fc589799e9331ec64bd1f12d4ac5c3a8c54cb1e76064d5e626f33c55cdf1f13164c5cc71177e937132264ca0fe4b53d7e6a778990f25c5f935aa9530714995bba838a4ef3357ed2c58843e6a9738a540ff359790f899550ff4b7f9de56ad (by decide +kernel))
    (chk 6 7 8 0x878f243d1d89b144b52a4bd2b1533762dac25487b1ec618a4a87ecdd0b639596743d5f2ce5ac9cd9e1f2b0fdae895256c5b5cde26a725643d0a2155a4ac5465a52e57732971334d2b17 (by decide +kernel)))
    (chk 7 9 10 0x3149c8ada593d628bfa2c4c2a489c3d8b5d15d9ba5615a4ace495a6e8589a9c5690f27ead42849d8c7ecde561fc4ab4c2142c7359b9fd5a93a5c242574bb985692a255934b8993111d94d2d3b69c5c5496e3b843e633f14e43cc932cec3f836a4cef4bb089322644d3f5766e42d828505e66a933fd2d5a126c154411b35b1c3c14da8d8e1ea91062343b85920c9aab6f2933fd2e56b5 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_15 : Certificate (0x40080010a0002000000000000000000000, 0x2000000000000000000000017ffe800020000000000000000000000) :=
  ⟨(br 74 (br 92 (chk 7 8 11 0x26ca110f9b8c329ab57f85aa349bc2d1995a0428f294b66243c56d7d2725b0b27661ca6421bc85a1442875252899be56a950b544662e87854a326f0d541875548674ad0ba1508d52568528f2543e43050771fe83298ff0ff41ce4de1bc299dc929292e9aa8ba0cc224b39267470eed5077a3c5ce617e7f95b0b272fd42ac45883549f332d5061e4b55687924a9b25a1ab5d9caa4eb11 (by decide +kernel))
    (br 97 (chk 8 9 12 0x11303f48e730c6775892d267199ac5c0e351b6896c5e62d505f91ce6378613b825931549dc9e1bc234c250b5420cd6da143353d92713f9ac2c96c4dff390aa4ec5160b3303aafe669d9c8414bf1cac4464725f9029d3993b0812ad54262b139ce4d513b299333bc5d5e83073468852d50217f3b11727f299d9ff813488d14238a645483feff61464e269129898a8b549fca67641b681ecde4f4468f7294bd1c2c50a3552e1cc89a767b13f27a1553353fe630f (by decide +kernel))
    (br 87 (chk 7 7 10 0x409bc9d87d9dd520d54ae53319993509bb3963958d516db3ce47b2989c3c50a2258a8a28f11988ff227110e628e533bcc5521bca3c94278df336a851d0fb08319526f95d9c4b6262c4c6778b9d42851a4e44ae76b1209114968a163119890b0694dc949289bc2cc3316a8fd13b298639593c999de2e83 (by decide +kernel))
    (chk 7 9 11 0x64aa50315246a1677059e2632531b9cb6771711a11abfa2a1e2c74d44c43cc954854d9ccf3b5a847a8d3b44e2e691314b44d6270f54851e0a88a0c82895cdcae4bd8c3991196cc40b132d1e1e4465b139280f62c6ab675f8935693c9a84bce463e432582cac56a226a86f25ca61bd1115a7739c4c549622a44e88556a4c1bd7e2a5626ad1e5227e7528f3b88cc6669b (by decide +kernel)))))
    (br 59 (br 97 (chk 7 9 10 0x1d45ca0a8510509b9b63a06f8e9c4eaa96a8510fe851030108525902755aa5c1d4e254501328389d4548a9444cb1d26a2a5357dc056a9911d2e8ac9399892f80b547228efd7f94d2024d49a9312cce4724749cc4ca3c0dfe33b384dd0aff0e63389ab54851c9c422f358090665202588ff5a966a245d352329b9398993f81bfcea8d (by decide +kernel))
    (br 77 (chk 6 8 9 0x8311d3ac4d2d12d1d6baad11d8d92b23b1bb9882c6c2755e49caec60589968f1d2232d89c94c184f4993789c2446857eab0f1271d4e837ca437c744bc4437a3b0f1294452f2d04f39a4d5b33 (by decide +kernel))
    (chk 8 8 12 0x54ad42bab5425267fb1cac8b9294dd6a09ba4d52b5b1c4c4fe1208cdae56755ac0c26a996a90344c930712e953499326556894a1489a6735058d566b254e887c4d1726a4288585a13377f9cc5496a3183ac75fe256d512b85ad62640c7322247657134b8611aa184eaad12e8c89b9d552b54983fe0a85081206377fad51ab916a19432832d1d0b3ac4c42c38a5e26b54c8c942420e8a2a4999ac441fc993989954ac42d40966539ac45a91d998b1aacd61e21254d54ea71192889fe26a8184885b25119889ac24378b952594e85922e5b0752caa4299cc8b9014c4a9c4df61641c4eb452a22c6331d99cd51aaf (by decide +kernel))))
    (br 84 (br 90 (chk 6 6 9 0x3fa644f63a26a7f9fd321448106f879a52ec310a10a93ab9118c8c316421a04e22345140519019c96716a86d19d1a24b0540cad1eb9 (by decide +kernel))
    (chk 8 9 14 0x187292c45c8ca11d298feaf1427dae41ff3993a6e40572328670ff8e9ed42c382a345882eac50a2b30f24b1d444fe05326b0f7d8654cabc9d93b8e87b1fc0ca2f3389da662f278fe8587823a7f58c64533ab0ce214c7f10a2bcea47440904cec350885204579d4408328ea973d81956246e1e4f3fb0d369d07599832c3d325647f5087f11d3a8753da5c3d8174826708ecfc0725320d9cce6f42a858621407342c7667570538991a071298df334985d11d416c66f47cad7211e6f12b0e649cccde565860e230cb2329fc61a166f1d2ce24c37ccc50b0e0a24c7f9b9d536d5 (by decide +kernel)))
    (br 64 (br 90 (chk 7 8 10 0x2342134d4e89599d1a71055234ce232ff041234ce830979ac044292902f279ed2f0f38b0c2132b9391a16e9d0ca13d4d9584f9b895a746523c9c8498609f290eb1189a5ce2af0854688f10a8d7f88d2221ff11479d50f8c91912f0b2322c90a8d21629a752172593c1656b9 (by decide +kernel))
    (chk 7 7 11 0x2c49aa1e21562136855c92715e1cd273fc20c97939fe535cc5c2328357bee0a8d15e2324f24a67618af1199ab0e12127050eac30b2c3c22cae53094d88ca0b1722643e127312b26b0f27a6c2be6a3aa6420e76252236b2858783fa6c556125c66b193ab0ce20c64f0852792922c24958f6518470ba4f41abc3fd061ec4ce728327885d6442ca492a7242cd44e48cbfe6a5533b0d429d (by decide +kernel)))
    (chk 6 7 8 0x2d44cab42644bca220d7e9d849cc4e9424bc5888550c74ca274850653fa357ec30a12363a445f62d632b9 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_16 : Certificate (0x4008001021002000000000000000000000, 0x2000000000000000000000017ffe880020000000000000000000000) :=
  ⟨(br 64 (br 98 (chk 7 7 9 0x9b913a2cd445e6b0f0e64c951469032a32b5a9032d5178cc7426e4e535fe047a0e767fc5cd243c8c84bcee731706f4793916b1f4699d7204d90e97b5ccc5c90e256ff318b51551e6727a09ab91733d9c9518cc5e3b05 (by decide +kernel))
    (br 90 (chk 7 7 11 0x93cac24f214e9dc0c6474ab1747abc25ceec322e1272a93d1ec740f5933b4387fc3c84b242d89e23c9721c5d5e21f1721eff08d7f8559e897c5e331d619c4526fa88858613292289db244b847a4ec98babc5786987bfc4c92ec39a99446823c14d0a8d87ca4468671b4614787f2a28f958d34647f1099587fa5a4cef1d7f887ccc4a63b2711d69cf493a8a2bc85a4e8f21f71a693b42e532b4660ab9 (by decide +kernel))
    (chk 7 9 11 0x26a1844893587b0cca106a2abc388419855e2fc21e779c9157317172fb82a3442489a9c4db0e6a26c424ee30ca6c266affaa935424849099a9871d28833c744750aff8c88cb0c539862fc4acbf93a9e7611953b0c5393b8ec266a55648a714eff1a6465252982fd5b93ce51953c760a0d24750312b46466732a89b82a9c464e6338673f8339fc9a88ccd61e4d49b4663aa742b0ce29d (by decide +kernel))))
    (br 59 (br 127 (chk 8 9 14 0x4dc478b5428c346c0c1951a2350a242326624463b3f04753646d7e629ad2d6b1314b1a73f949930fd94d2e6e40e4e243550c54cd348ed165626ca5a642d59256ac4428c54c88d2bc49a6d6b1d10a4051ac3ae92b25230b0123a34ab66a26b1395d2e2e136850698184dcfc88a3a94a6b4b8986917234a3b4d95ad429773958d32569487315a699ad2e271711ac319d9c8e852e02995a8b111d80a650a2fc4c92b5ad741350b171864ad6a6725630cb523a315326191d5a8f6970146d44534a684f9ae4e966989a90aa723a4d4546536ba5ad6270f (by decide +kernel))
    (chk 7 8 10 0x1941ee8e4048d888990e27b8ead4438874e84cabcd30fe111476029957d9c4bc3d6ac90bf469864d44d4e68d57825d1aafa88bf0995a89ac5c8b94780d451aaf04cc056a428b4d2e4b2f938c51622e4de85049cbd369d12f43c26d7293b584d95f2ba3a363b05 (by decide +kernel)))
    (chk 8 9 13 0x30c48c4464842c760b1f0c980cbc0cf3f2850a2b522ff11a2b6a242c1953a56c4497a3b0592a1c5a86747433bfe0a8f1221bc9b3261621335162857f91d11aff82afc2bce224b3710a2fe2691568388a3122d3569a44e887037ceda69156ac44289ccd4ca07333cc491389394a4949c488994c28d13a568819948190332ab563091194889d2150f3487f21562a71353161e997f83031741917a2a344688d5092f45e321068d57846a4d371d11a509034d842c0d4e2733b09ca35472b8bbfe0ac7 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_17 : Certificate (0x4008001020002008000000000000000000, 0x2000000000000000000000017ffe881020000000000000000000000) :=
  ⟨(br 59 (br 97 (chk 8 8 12 0x324bf97fa6a271d0ca1327516ac92dc2c6485a8629ed533344e3a2544f040c9432d1c2a63a4c593333a8ee166f1118084b4a8952788119a0e4ea7132854d4bafc4c9286f2788d32477333dabc468690b21339a9a49e75388b4a02753093120b5b324988c5adc749884cb144cad6032522223aa980b343256a408469535508d3dd349389ac9d1d99d6e024d4c9989d49a19ab53244c866d56c27519290d348e87564cc6532f04b0a96a9bc7b09616c545316a8ecdf473a8810de750ba2586537cdc18a519894d2d5022a25aa0419a3623198e83b0cc2547b22e424824f3887b989d5933f (by decide +kernel))
    (chk 8 8 11 0xacc3c2c8ea0792985354ccd8a1c438c4d6aaf25e49899cbe4e4bce649c879ceb643c24e572f18a4ad0fa59cc2356a1665f275c89996981cbd3651c31f2b92cbc648b3c5e5753216444c9223350a9808cd47462b24e26f29892cac1ca22649459a8a9314de53a6ccd5f0521224b2f9599a13f348e2ad0a23490322e8f33849b4c498d3a58b55ab993884c9c2b495ae64a4ac3fab59b2f2570f398d306f4be120ff5f0479d4972f5ac0d3619224b2fb1cad5ed5 (by decide +kernel)))
    (br 64 (br 130 (chk 7 8 10 0x95d4caaccc9792b12534ccd5f2724a26da71d10b54e560a665276aacd11a3148d9c842d5399ce40bd1f0195ae44bcd312f2a63b334d89b132a9cac37a5733668979bc9c8aca66c51468f92cad735b011a6113a4d8eb153623c9b2432b0e2203331c495959cd5e23480a149b1198fc5c30321b18c5465018b90f24f2123b01998a35acad734d (by decide +kernel))
    (br 100 (chk 6 7 9 0x164020ccc86af21ce2b515e61823e56af85847c863ac50c3488424ded309acf4a490930e9a53b88c521f35b0cee2e95 (by decide +kernel))
    (chk 8 9 13 0x267191a62774db9ab72f0872e49b278b91229bb38c5264b547cfc334ca2672f92848994c5379321c48088710f198e9956b1101948566a6c9aa552205ad861e7110f9689f95efb2770f328545f7012669dc3e7a2c33f8ccd4226951739f95efb9c93387ca62e2323286537b145aa7a4d8c5538cd18a66bf466da4cb0119a0deb94aa462226b0f46438a3221e7111726c658aa724e8c93b8885a8f4f627b3f2264b53994878c5147998496675f27c3ece47e062223d99414cca910f69d1110ca3d944b2c59fa6e3ac3 (by decide +kernel))))
    (br 74 (br 100 (chk 7 7 10 0x11722e3acbc8bc3c1a44c67a27f139a9c676870e227a719d887cec43e76710209a55226243c4f9acece33d07554c64f6c32260df1706f69c241161261c64ea08897586a90bad30c32e8c326904848db2b2c230d17a691722ea9878d322f274ac8b9524b9794e7691 (by decide +kernel))
    (br 106 (chk 8 7 12 0x11796cc4127959299fc857218421d5a7184834e5b0911f2717196a932f0e249ed3294884dca41ce5a244695c65e4ac56a56d32569b94c24df6b09b94895abc1d4c28f9391726645c9687d34172a347cfe762529105794cc33892b30a34186e32d98d1c0af99898cf5870f2621559fa1f518481cccd9aad38823e7b9db0c3696134b348f8722a23cb346d34893d8466d544fe4e84cb652ad48cd45c898a6cea1bc5311f1ee76c30cacd0f22eae52225f6913729cfc8f896cce7f3b2d229c6d9fc9c4684da17339fcc55b11 (by decide +kernel))
    (chk 6 9 9 0x45c09137cd5173aca44655258c8cae4bb11186444ea43d1725623d52af15e15e75548cf27348af222752d68a24b2b23219e574d4457305 (by decide +kernel))))
    (br 84 (br 71 (chk 6 9 10 0xcd2d49996ac908d578b52357266c14488b9245179d95e2445a8af13364a44ba712087b15e34c9990ec671958af0de3fa44ca34c38ad536d5 (by decide +kernel))
    (br 56 (chk 8 8 14 0x3a81a4991f99410cc243d1f299743384a5866537867239554ac37b0c9e756aa44175922671f938d54d864d4c075309fad5218c52520f41ec74ded529ccc4ad8b13579172647e89b9fccc88c4d9a1446a9746496a17452e3ec96a8ca0d2b53553611db3abc99cbc3f5931f9ecec1943f67a5d3083493d6a475054ec3c0a73f4c91d07a65379192e9134bc48cfe22cd27e2391d2789b6a9d5867b0d520b2b668cd21e48b55f60958f4d2b92069b5a8414827b03292d324bad521cfc5a8916aaa20d521974eb0309e8be963248eb54978d52d6773d2185a9aa694d93d867f (by decide +kernel))
    (chk 6 7 8 0x44d5e0b58c9fc5a8a68d5c9ac1bcce0de756a86aad4195aa0ead598a22c33f91113a444eb050823a87532b54f69b (by decide +kernel))))
    (chk 8 9 12 0x12289d1c44e22187138e9111371d2233737d7c6487182c7c0de0d7093c89b47b5522056a466a4e6e7270a5d56e71d8885ac441c5362b5f6d515ac980cbc1c5360ad348f20eab547a6c54497ab5aa91938ad23e1220a9d24a16b19388712d5362229b0d534a455b551368f8ed345a826ceb111368f97cc48485bc243249e47c9d221f727496021358ccc45a98727858d51862d5933113669993018e86aab45aae47d8569ed6a35465122ad9ba1c23ab56aa6c329374db0e233f (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_18 : Certificate (0x4008001020002000002000000000000000, 0x2000000000000000000000017ffe881020008000000000000000000) :=
  ⟨(br 152 (br 59 (chk 8 7 11 0x851ca1c4bd6a96a6c1656a3aabc2fe4e26b2b578af2562be1f634188f26da651d5f03aa3d6a8710a28e37a3d6acd25651e1e26437a5abe26d509d3a8a92d4858da1c56a9918a9d57b240c94a93e7e3ee5e10a955f87106e2da355ec3043cfc2c56b4b698a394795c64a38a3a9b2bb38b5424c3bfd2e06206c9d9c30ebe2d5a6a3e2c4a89d1929526a446fab5bc9512af711575ad64ab85aab6235faed2e26ff (by decide +kernel))
    (br 74 (chk 8 7 13 0x2728ca44232a95fa6c538a911c9dcd57e29d2f2fe22c317e1539cc4e2e19b331130861ca457efb0e64288d44e1e49df72921e2451e4ecc35fc5e8e0d6912348789143e7a9589112261a157ea19a85f8a946bec4786faf84daa454936919fcb622d512217efb25e5f93f2962fce75f89cee2217efb85b2416b4b117b3ceda61874728f2b11f4b818a7256bf165958b2d5e772d0ad9f8539ce775f2225492b5fd2e26ff (by decide +kernel))
    (br 99 (chk 7 7 11 0x6f99d9c9685fc64969474cdf6cd5693f2671934d6f0b1f6071b4cd4378e215b699aa448d87852d3b56a449b69911136512228d0cd4893226d5108a21caa1ea455a17eaf46ca43785fced22439373f99b548b895c6453d2e06ff (by decide +kernel))
    (chk 8 8 14 0x2172716a26d865a4fb2ff190cd56965466ff53888bfc66173f2124452ba59f72f14728f2b8c856a9c1d536b50c96288ead4a68239d56b2b03f9d56b674d843ad4a75694696ff1221aa9138843c6f6aa4542192412647da841d5860bc7fcad323ec75489c4288b230e3244c6ac9489ad48e8ff96a1ec3b3a6cfe21699c652b1332e8509767a95b5444d3ac518a175aa4ce5606ec50c3488754cb552d18651d176ac3ca635537675783ec8b91799a85225d2d42eb142658a1c4911173ed225d6a90481887b543698ac9b1cac3258a5ac6462837b54da07a71162595aa6d1e30c42ceb290aa3ab357ea9 (by decide +kernel)))))
    (br 166 (br 97 (chk 7 10 11 0x9f917adc9c45eb64bea6730774164f6320a0e2a747e1e4fd36033aa51a5911a54951445178fa557e0c98ed7c808c93acbc64dfcef3312259c9f9058fa6e4a09f1f1367f3ac0c45c738f887a754e3255e13a5a9c497864c7e96c512f6490609d2093c489054eabce2a906493e3e45cc953a567a0598e9fd0f07fb3c1536154d510f828c948816469aac445ae67055491f1528b8c9494c73539a557f3b (by decide +kernel))
    (br 127 (chk 7 8 11 0x18ac710e11a6157ad48fc242fe122fd4e10f56ced8e080a74a93f9c49518a3153a2fd2aa7959cc1dd3b5689510b3ba1c0773a9c63a43e769b5a8c3cf56723e4f52a31d5b3b8bb4c51ca3dac2d4eb639384a6c3632c34b9782bf6b94cfc82905538ad26d6b27b3884c644263275232122b718b519edac9c8246d6b75467a5b65f4b8f90518a2d7210674ea056ea8a9c3aa421fc274e35934ad65703 (by decide +kernel))
    (br 132 (chk 6 7 10 0xe256ad426e66122ad5b93b2b59249c586c6193610b7326c2ad81cfc16f7f5695515b7f4acce521354ab4c122794acce2ed5 (by decide +kernel))
    (br 142 (chk 7 8 10 0x6aad45f90195c946496a2062f530c9628815a845d6a714c840b142983aac4ee714e882cad1110595add1b3315a464ad6392f0af38847b4c88ccceb7f3ba1c388bf0da716a8b710a4648d5b869945aac756a449982de571985813d6a7112234cef2516ab76a86d0479c56a2c4daa92dc29d3a4ec4ce032f62a060a9b (by decide +kernel))
    (chk 8 9 13 0x97c14958fb9cc2c8b97e9592f20a8bcacef531923590b080cad3b056390522e45c6e833bccc23f11929f620b2b3ec4690592a6ce6257172fc257058baa6a643c5f98efb0c9cb9874162e0b19c60a88a6d8f1f99cec81933859034cd0b6a9334bc4ee571f82895c947d9c4829f60a6775aa0c648325aa775a92b8bd4c8b97e234649068f192991928294d522c555132c91174e88ba749e833bccd5e274ad135998ad6993f4cdf70b12ac90649c5522fc22e24a4322e4e5552794e6b335f8e4c94ab552327 (by decide +kernel))))))
    (br 97 (chk 7 9 11 0x9b035523111aa2329188ce48cb249e9504199295279dc25592204ce3fc5886740c74194ce3552b0f42a9c10c2229b9d93d2a06f50a54468ee26a5b1021f6a19ac3c9f1716219d031d4289125466864c452a4f2c6236226754afc234ca2231d4d896a6b1313a48c441790f26eb246417a9cce2457f1d408289926b1221b440c86674d9644e8434d9944d8b5132cd9e89109e9b6a9c5527f (by decide +kernel))
    (br 127 (chk 7 9 10 0x6910eb524e4a4fd95c249d84ac8529348772544450b3ba1c97a3a4d5119da6eb68bb4c2ab5916b6b9394b0695a834ad551a5dae522449caa34b0b594c6657031350d24d99d3a136813f92126a325354cd843365a58e3b115a939139ac8cd88cb49cc76ba03bd7d0ed30bcc466a23a8fbbd2e2f13 (by decide +kernel))
    (br 106 (chk 8 8 10 0x1dc42a5450c745692a0753251eb53bc4c4d69681863ab4569533b15a878e847a2ed31f63ed5b039385bab43f87f388592924147aa45f83199d629589a444252a4ac4463b030afd264a28e13ebeb588c4e961522776757e23139687f1bc5aceda69b0a626cce26c8658c3ee769398ea626c26d7e530b79daa43788726ca6c708f08f88bee7612bb0a232d4d90e661368f10e4a5114d9fcfb8182fcc76316e43d2a8193c9289b8e8889949b549fe26cd (by decide +kernel))
    (chk 7 8 12 0x12518e872069b122245a681c9c52e0623a9b102a3cee66cd23a699522749b24503131362459a056a46c32d4662e4848119a4dc456a1dc8c8b588c7407d9be6a6d569550b0ce65b3517e17f357dc9d2a9111d4bc8cc456a2231d99a6c898a3c466626c2d66a4ce22878c96344444e66466c7357db35630b0a74e83a9dc955a8778e846489afdf684a5522c9 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_19 : Certificate (0x4008001020002000000000000000000000, 0x2000000000000000000000017ffe881020008002000000000000000) :=
  ⟨(br 159 (br 127 (br 97 (chk 6 7 8 0x888889ad1a6510640c818ac5aac4ce9b222444444d68d3290f16b1d2065aac53737081ad496192b54c86b1622c92d1a7724e9b8c54d44e65b770ee336c35f11d4e53783122475174290f3fd2e26a7 (by decide +kernel))
    (br 90 (chk 8 9 11 0x1534d11f3b093c45628ed2c85846aa4fe334a6cac9590f90ceccf6308d888b1b3a165844c6971d2422a37934d365693087649621fece3248d4783a993190fead8590125e254889dcd2c9262a68c181d51f2fb9d76231da5b4cac89b3244c50a23d531d69840cd453890d64c2243590cd87cd4eeb1b08a5a346499b7905cc065a15b5f8ed762313058c66c24bd352ba466af1d26e5869759988c94749895a23ccd8e944979678edac9892f4c4b995b1d28d762303 (by decide +kernel))
    (chk 7 8 12 0x64aa52d4ad7419ab129a952b2a68715369621458b36c75d958c92c5614444a858cb66b3923acd2b22628d888858ed76262aa0ce7f568c962adc44632cd2c625731475364451d564d24751166d74536336b81a9c3b82c31196dce7647452d0e4754b3bb4c26b779ccb627171622b36195897a3b2b499192a31d25f2b4de0709 (by decide +kernel))))
    (br 133 (br 97 (chk 7 7 10 0x41a549e7708e90e6e06546d8c469acee13a6513277b09fc9c8a11fc2349d2c8774a8e6da4846aa6a4d7073947420d3a1dd2ac9279511025886ac9d936113b58837a15422bf1dc1ce4ca11d99a0c1c89cd8cb3c9d066728e2d8b98e9bd22bf (by decide +kernel))
    (chk 8 9 12 0x2b440cde44e5a9b0ad93895a3d722dcb1c9cb1aa5034d82b63b11088a6d631966888ab43886f56c74263118cb34988b19fc4c8ee6f5891d25a8e996229baead4819525c99a08893d6b190ad49b344c488b363b374391925b3b12b6a94788cc48c9314466f1d4d9372da4ae624463a2b488c750f5d09e17e53338aac7495b4d720ce8f17e4793c34c76444a66f48aa42231d9bb36273308fb0827449ad6331d23d27bf86f05b5fd7c16d921591ab534896e732d89c5c1fc1bd7ed55c92744449cfe24d0f3522e93b559a2b498a72cd1929a864c86aa17d6aa468f330bf4884894cce0ea633fd8e26fb (by decide +kernel)))
    (br 136 (br 97 (chk 6 8 9 0x1034e9944a85b32a444d9226f13d26e96324ee4f10e26c64a1c9e2046f10343838a1c9e18cde650de9b48a9c14e8d3b8590de8e93c8ea9d361376694481063324518ea748ea34ca7f (by decide +kernel))
    (chk 8 8 12 0x1d4ee29c62ad55a6913a4ed6b1d1351bca74aa442b54e2d4a74d9196688709b9897393a3c6620c29e273d0c52d64f1916a9b1a620e06ad3489b2e499a451a15a6489d2077932a9c1935f054d6ed3199accc1d55b25132027a4cca8143936b58eadc20c95106714891d061438614788744cde40ca90879288753c9ec291152476a23ee72152fbb0b34ca1a68f1f63ed1d9bb348e99a53838ad49e11eb5235a6873b838b3421d9a9510629d0e2dc53a1c9e10eb737a455a23a4760607769d7e2651c69d76666f0fe48a9c0b60ecfe14ead27d7e260fe1fce35d5491d0ea8f24a1c63b4b81ad536d5 (by decide +kernel)))
    (br 106 (br 142 (chk 7 10 11 0x61162650ee1f8fe710ee56a1c388714386f2d5724c4184b595ae5528f0515686f29d620a2589bcc3548d30cd216bf1312616cdf4b125a596303021498988e34b3faa56a9b0fe1032b4fe4b3887f618650e21c4feb515d4cebf374da64568b10e3511524cda47a0c237a3c37a6c548bf12c6f4d96443ab4a249cd30c329c993890f5117e2a49b4190eb1328439959291 (by decide +kernel))
    (chk 7 9 10 0x4d9bc648246e72781a1c0c9b9c9e067f19a4d88709b2b50e4f12b429bd2aa70c90c993a44cdb093b9589124e42657034da3c26e566193509b3fac458e4a669255fe4f01819dc66843d4c3b97ec328e30ec3339885fbee4e13cbf1928710e0cf47086c9b997e8f9d8c9087649dc16d0abf0c928e64cc52a51ca58fd9c8d398df4b4cd5226f0c9b98c95fa022d4184ca91b0a3e2717 (by decide +kernel)))
    (chk 8 8 11 0x58853a1e6a9d0e240d5ab510229c2a64a655893229c328654dafd2206740afd42136810ca4da1c1c53626cca7f24e99936194fe1063f9024f2724c64a67afafd3a23437a6c26c096994daa49e0de9b544ca7f5ab0c0b13b8dc5ba9d3a233330e2d30b647869c751327d2c4055a388899c51f275a80d41aac66a9548819265a58c93b84e98a314ca8110264a1c775393c0c94a85866b2d1359db253a8327864a545491a853bafd8717 (by decide +kernel))))))
    (br 71 (chk 7 8 13 0x8ccac388eb1d2644d8c50eab58cc444681d53335173114a84b62f116285cc741c5369923252e1e0c31340c938e8991c49594b81c765e1a6499dc9ba689b10626e021375d8ed2e228d5abfc5492f2bd6a2a4870752fcd22a45fbee16914ab24648910419855e10c2d86f219063948c2d7e3250b24c69cbc85a2e5a904264b597a6d5245c5ad1c9589bc9a4c85b4ceed5 (by decide +kernel))
    (br 126 (chk 6 8 11 0x51d7efb12b4a80ee6f122bf56c96b224a58e4efb9aac44992d37947619270752452abf7db542970f61852d864ae133558bfc6a8d5538911aa95378911aa9530c4abed5e0ada5c4ca3b0dff11 (by decide +kernel))
    (br 137 (br 127 (chk 6 8 11 0x30c9da8ea5ac45a94b4ab2442d2b3912ab28b2c5c64ad56245c52ca8a8eafdccee4dca3d2d3657d5ab58ed5c4e676a385a9dc10ead5ac745aac44d6fac30b15386f1fc9aabe775a96761e4e9711 (by decide +kernel))
    (chk 8 9 11 0x7726ebf43c5f8ee1de4b5f15a15a875ab2454c4dd1c87ad41dd52c9b694b2a6a3da66a5a42af53bca8e77afb543b9922572d0d5326be775788d1222db546a92ac95fc5c47469ab4fe1479ba6c4e91a11a333a992775789ad44b1d4c938a1245f747127b18911ab33a3c942452d4764a123474a8bbac74911737ac7530c94a86712a429bd23476ace57f0b13729d2a34cee51ca3852d6a9b235aa773f8912bf3d1339b8afd2c99891a5d1ece9b133a387511ad5256da279dd5f11 (by decide +kernel)))
    (chk 7 9 10 0x2bc4397e57c9c40ece4cc81cbd5a16aaf64c442dd5e6482b64a4ad6a649de4e24a26f27107519aac59a2bb3713624532bf81c2c2d5620994da552616b3b698446e6b528f2b938b112b8484a93d6a9316215a255924f5ab4e9604be5735a5a9c2569a97c24a5aae888750eb2b10ec9acad606ff (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_20 : Certificate (0x118001020002000000000000000000000, 0x2000000000000000000004007ffe800000000000000000000000000) :=
  ⟨(br 102 (br 98 (chk 7 7 9 0x6330c44a692b256819c88d0ca81898a51e423d4a30d03398d897a341dd1a6912f5a86529e4d9851a8188d044bdfe0ca874095a1028d88c7411e47ed6812369a099d66368d0b72568146d363a29e23e57170c3528a746c6e7305 (by decide +kernel))
    (br 84 (chk 6 8 10 0x48dac55411eb388d067a186b396a94b5102554a79872d1364ad27053a9c4b0888c748e96123739aa888c763e2fb18416831f5848fce48a11f0509123cde12e8161d54e265 (by decide +kernel))
    (br 91 (chk 7 8 12 0x2562367aa0a144cd45a0899c465a4e49c9aaa70d53093940cceaa6513d4b52259ab4268ca08ed55452ca15364f4415989ea0420d2240d3d40994aa92d27b412684325cca2458f3337823eb3332563289990a812ce7b41167058b81ccca911224150ab353a944791d1353612f2ca6cf25545144cd0f2d8899502b5 (by decide +kernel))
    (chk 8 8 11 0x89a3e214898c665538898d58f99586912264b622089a3e226540ad4898d5538815a8a517e6129c259aab5afa344c69e40e3e46d132228d91d95d3c89a3b3f23a2677b82c7e7615b3310a144ca2154a56a9c4451f99ad65e44ca7c6c81c7c8fa7e47cb5958a52d4c73b06529496ab54e46d035acbeda474428615296b1b23a2fc409226f8d99446e5a22699daca58e9648d8750eead0f2b5378ad04f8d9854a2448d0ad379d41654e30a943cad6233105ad2e3a18f3396c7ebe9b (by decide +kernel)))))
    (br 86 (chk 7 9 10 0x46e3a730538c55acd6261b4a7112b58ea1c44d4ea52622d62623e8dcc457e624c66b136a82675f1dd3731928730da9118a07743a162ec909e6291a26421499629dd36b58ed2c8983bcad133992b4cd134d88311aa70f29952836cd444d6e226c71b66aa56ac3c7f8889d41e536b52be5ba966216b330b599a6c228873f8b50a136a4c63ccd374b053d2335b5899529cc598879f89952a5e3b2d (by decide +kernel))
    (br 98 (chk 8 9 11 0x135277252a44cd3b5ad6426d526908b9de4b3100829b61c140c29baa9933154d342de620c2a510a9b14a579de8a1fc7f9dc89899c7c889539cc4e8212e4c50a9b226a587a9c4ca222bc42a6c5ab59a84ccc34d12b8b9a4a582a341fd32106304ee8d578851fe8d07f37d8d362347f91a612050e25d1108247942710e604d29d3c7743a159244c27eafcccee234af94b8bc969e8709fc4c0b67712f4537ccebe4fdfe9b6988bc6c1534f8dcec205515a91f2a74f18e5f69f25aeccc234872a2a51e81d537515acbe0b1d (by decide +kernel))
    (br 106 (chk 7 8 10 0xaf2633509b42a84578994293626689c3d6ea5043d066a4ee4a18647d36791864da4a89ac86180849f114da266224b314c8619225066299a69b44c96a1229916b4787743ad6260a3318ee990c2227353b8612cad55e4f4a70f2309212c816d04899aad54a8d (by decide +kernel))
    (br 90 (br 142 (chk 8 8 11 0x23451446d550aa5103608ff42a6c608a514a9b8188f2dc9b42c6c2bd021b54b252061269a9d416cb3a589689b9896cb38da66da0c25ba1c4da148d82062d3f9b5922a49b0c63097da79ec97a6affa5c46aa0a55493147c36c45374b92a24146893f8aaa5c8fa65522aaa95c4a5864a3d526d5282969fc463e8924a88adc06f9fd5502d343888a243ba141dd1e990c2294b212f819bcff4463e14a59479b53665 (by decide +kernel))
    (chk 7 7 11 0xc98fcec9d9334eeb24ec8fd2e632514a8d1352d7259d88fa65fe2cf110997f8b3af88d88d2e8a5b42beff2dc9a54a645ed5f8da772515e4d8d32bc0ee8726a6ebf1198887a3e11ea98d9344b8c225c9d984da5b898a764d54c941534f4ecca2244696e61166a926c454b2d (by decide +kernel)))
    (chk 7 9 11 0x23c9ca84319526926a45d4345126548932de5e26759152b78dc744b56e46925064aa69f2d6191713659c328da8f54cb4b694e8d9d8a711e3290aa92664ad5e2a7332a33ba78aaccc4ecb72a6d34f9291b52c9eaa49e94fa2adc15285998b5a154e2cc54d3d3d4cd465f050a8cceb60caa9a78a8847d3ef25449aa98d9551862a69f1b032aa6b62eb4b2a69f3388cb63aa5 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_21 : Certificate (0x4000018001020002000000000000000000000, 0x2000000000000000000004107ffe800000000000000000000000000) :=
  ⟨(br 86 (br 150 (chk 5 7 8 0x48485c44889fa123558591103b9bebe0e67767c2d37310fd2de664ec88cde161cc50cee5709 (by decide +kernel))
    (br 155 (chk 8 10 12 0x42c0c7b19be971122257dfa055aaa8e1640d0b07785b3c488f20f2a75a80da739dd2f1b114dcc4678b32b285af8c706d4b89762cce231d2561552c4a1c0caec6067b1d7e065556357c14f638fcedfa0e64bd8d0312e1435939844a96072f0e663ced8a24c1d4e6c729e564939789310a5904549a859f2b15915942c745659f55afccc315aa44409137c46aa47afc0d3619e9dd5c2066f5187367821d46a1ae83bd7c1deb2cf99d561709 (by decide +kernel))
    (chk 6 9 12 0xa7c4d2b1133b12b8492b8d8952166d9c90b262b781a444ad264a913073b18cf89bf444c8a98add2212f81aaa4ec98d7e2624e3b11113279131a58257c8e82088720689cd4a24f989b4c188a6d6b4b (by decide +kernel))))
    (br 142 (chk 8 8 12 0x4c488854c46aa82a9467867ddd5f89a6e5657d0aad2d45bd8a999cde22b510e5b8959bc81518892dc5b84f63a6c4d989a7b4c4d847cce49cedfa04993cdb2f2764dcda8f69da419cda1b6b219c85103339b4a7adc23d22d3c8cf54aa1042cf6fa2966e146891a6856393d408a528c204a92697d1ecb7294c29b0566133797caf0226c265a76914f63a6e4de6a44d3309bc0cdebe6720a10287a4c5c1dcb542840ad6924f41845a7550d65821dc0519aa6d0a25e9b22f4fbeb4d37988751520ee7515299af854a6e5ed32f65154b2a6761594b9535f99cde22c5 (by decide +kernel))
    (br 149 (chk 7 7 12 0x4148ba2615f1744d428286089b20d43092264844eccf6184b14db3d05bc5c5196fa2c2d5e0508a1a4dbeb30b2de5bda73b84cb42df4185a2e3145fa845f965169a4cd6df0b84831417f39b7cd6ab0b16fa5c5c8b97e9fd062618ad3067528a551c2c62a133f0735088f0a64dc8b93704739904eb6937a852a163b0aa45a4e6255476f62abe76fd (by decide +kernel))
    (br 156 (chk 7 7 11 0x113085ceca0d3d4a2173b13b8bd049d93785cc5ab2d050d3caeced4a25b312169127622f0b98a55aa285310a1618a14ed4b0520b3d629b423e43cee2e57c2bd8e069dbd1f6933ee73b0a518b5998cde1612224697352760b0da6de87123179fb4cabace11e50e3ec219f6124696122a1315619fd0626fd (by decide +kernel))
    (chk 8 9 13 0x14122452ca0c4e7a2cc2be82a94481be82a9030adcfe5245b9b4dea1428227355fd2c9a93b84cdc2ce3617f4b1533f89d052afd13154854d9d37888a92847a46c9b95914b5da7c2c316225844fd8b115483f89b2555e633489b52cec2bb3b889214b4c6c0c57e6e9dd7617310a6cee961119dc2eba0536f74f9bc2c26b5d5b66f5f81c24da2a460d64af862d6677091315484db16b22a43bb0ebf1b15f1876799844d7c33d87679d90915e811361bd5f339bc2dfa13785c445fa840c4cee17119693105ee770b88cb52a6d089aa5125042fe62a0df48111f152cf4d91b424afc4d7f354abf52355 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_22 : Certificate (0x20018001020002000000000000000000000, 0x2000000000000000004004107ffe800000000000000000000000000) :=
  ⟨(br 126 (br 86 (chk 8 9 13 0x44a46b2532d69311f4c6fa4ec8fcd6aa9515f989dc9f8b1931afcfc63cee1e58c989dc2df313bd7c0de7363cee6e43c988773982166277acd7e6612238d541a58ec51399b90f4dd8f1fb5a9c4f66611f43b14284dea51398fafe971707728464b142a71faa914314a195832b04892863ea59e90f292a121e2fedf559a9112223b893246a77d0e61b549489772bf6f3486d10e48a544a9c5633515f2ff6f9a81d6ab1129457ec621c4ba46df359b93f4ec16f3ad5622528a8abb7f9acdcce1224acd57e79038d566a26f353a86d52a866309 (by decide +kernel))
    (br 98 (chk 7 8 10 0x2769bcc51f1412831744837ccd414d9d44eede4cc4f54b099b85b93b52cfcaabfe82555172de52c241beaa2961258cb3bfe63413acacaf95f538854ae2e47c449bc284cea79bc7438a564ae6221295e3e7a18f6a94b7fcf44de7659dff2ba098527e2154e2148161a6e3b0f0a54795f11ed52224254211f112854b1f9e838a5c5794a8f9584fc88c7d0e2bcac9b4df3313d9988525e964e52ba0c5d12c9 (by decide +kernel))
    (br 80 (br 152 (chk 7 8 11 0x186ff14e61cd4539aaa5043a352a0c68d1417f89b5bd548790f2c74195cd50a26c87b0daa234aea56790c2959410d61676120c3e7a855299cbe8bec266a2a4a74688d186216826326a956a853837d8cc32b1262824133cf54a9112b2fc2467ea3c688f1466f9985be57352961226c4aafd8675 (by decide +kernel))
    (chk 8 9 13 0x9ca6a650ce2df3526ea0d965622f39474649224ae1222f918ed942370232509b7cd4ca850656492b489170ca639cb542be56a284cca5c5e57459c90f139a9afc5f8849d55e2fca0d4d232b9aa54b08914cc4d95e4cc36947630de9548d065610ac3099814ceaa99bec72ba0a466a15f2b054d63c0cdd6f39cd42a76f95a161224ca709b4aee2858ed5435436a959226b0f0a535722b8a444885c4ca916a8538a731d8d4ac98f8a5c5c3249b8ffbba46822829153cd42dc33a04c942847d2ca5a76a994b4eec36f52c26573d (by decide +kernel)))
    (br 74 (chk 8 8 10 0xea555032b1553a91a40923390ea0c322da6c243d092be95d050230d233522e13538d554114ab39581a59a555022136fa8cd47fd061e2225466b5502cec73595d05233d1099a9353a8a74ad0f5289c93b57e1ea74681155f37a440f621563959ac3c9dccca9a225bcb79d425685b1848a563db7ac66b09aa8529e4690bfbb9d4529fe612c21a4499e54a5843d548ff126cd097ba8ff0da1ed867aa530c3c2293d6a92b0aa9bceabf3ca468331 (by decide +kernel))
    (chk 6 8 8 0x1410a0995aa910a7a8a820a7599e49590f59d0522a51419a8856a8a718c8f87353c4457d1f889854ac91222450a214d5998734ac9ac3c53a344f656354bbafe246eb3d87d054b31 (by decide +kernel))))))
    (br 142 (br 98 (br 136 (chk 7 7 10 0xa8a2531047aa4e225c18eaab52bf8544b24b99fe06f99cf45aa677f13f4ba9ebed314e478ad0a29914a549368f1321fd4e8d1321fc3f9943f9523d61a26e22734f14e63aa7850b3af8a72d6a7594394b0fe51533afacc2a69e32637ccebf3f27219586272cd53d4e7b37 (by decide +kernel))
    (chk 8 8 13 0x2b47fb4c58e7f0f11a11aadae99a4c45aebb492433d42cdc11ea514aa72658251443a14c710ac9137afd56421fe63a34c998e1481859a1d0a1339ed7da64cc56cc69629c608379cd5b5d1fe182b5a9d2c1675f14f5343986859bd6421ca34293310f3d6993d25749a5c5c1951e2d4c342843ef3514f49ba629ebfd32a92b216687a895198887224a92b4988b547a159253c59d7e6e2775153caa986234599fe8553e146694f13590d55495450a6713ba8898bfca54d95144aa61f1b27e4fc4f50e10e6fa7c5c9d9862a7518bb269647cb314e12f633794f29e6f42d4e6e02a5136d3098f6b14f63cee1f39 (by decide +kernel)))
    (br 86 (chk 8 8 10 0x8914a9a9b42a9354282956f3936a84122554cacc4eea22dc8b96b87d467252c5f61f6b9a846d5c9b5ad245291a2888514a2af0f42a354e10a326770f0b71bd0a2dc8d52d7e668b87f2a6af9dc336a3330ff46852d26415bd5cae826ca35dafc456b3126ab5877af8122655f9fc7fa6c9f873237357f8972143f8514d9cebe770ca228bf3f888cdd36085229c4915b9b54e11b5f13188cd4cd0d64491a0d6895ba1c2223bcc4d22ca6d6b55 (by decide +kernel))
    (chk 7 9 9 0x2645ba1487d4421eb39090fa8ce42a6aa46993112226488b911af9851b312fa1531baf89fa3f5f888b1d2c24eae99b6ad4a9a96ab96d9c89b1351375faca16aa2bcb72964c50ad316e3fc52dff1769ce67aa1 (by decide +kernel))))
    (br 102 (br 86 (chk 7 8 13 0x2deab612441aa62df66f1116e09b5296f5f87cc49ea622c4a88b3b08998f9c44c94999a449e946d2222990c52884a936533796b0bfc7d31b0d753244613372360aab113223e9938da6c30f3c8912c2af97e162489bcb62c35d9b88dd45310d24a8296ad84e2a7426aa26f531441fe3e4fd4b98c456b35 (by decide +kernel))
    (chk 8 8 12 0x15124454ea2446be0ee506226f256af12688afe1731132264b1dd68208f3b91fb4c3ec2236724dc5deab39029e3f0fb4d84e21e5510796ad0522504aa9c4a495fa0ac230d6138c3c2aabf61911a0a4663352125acb0c266e546820e3379c8ff2633b2522a6620eea9b0d7c07b694081eda4bbd54e335878229c4338e2652d627f1f88a6c88cd5233d16b4f622a09412833d1fe2156a9ccd6562634127298cd61ec5 (by decide +kernel)))
    (br 106 (chk 8 9 13 0x44a42c51122258a6117e4d8eaa1057965422bca5986632b0c21842fcc36d98a441130f6287f1423d0389b58a85122992d51a213110b5cdd23491224cc3994aacdac53ce642575090dab588d542654a2645296451937a9c7c824dd552bb1f8896d3889950d842df558494b21e0e25a9b6ab61aecc55b350a511769a673950807aa10fea99ab0c548a0cc5121cc31a1418d0a6750a961e0a54288554a84295a654a55922941858a45c30a95433926229d4b0f1333095229cc6914684da444d4236bb5f989dc04c9e642c5c492921f31b68554e6a7137aed4c52e6f6b9ab1d5b3d (by decide +kernel))
    (chk 8 10 11 0x5042de9b52d543987f1cc3056a1334ba0bfe5609b33941aca9e728d14e305212961e2cc87cce360e244cdc44ad453ca7a9709b6852c86aa6d88ab44782854b539c829e573b4e61e23c508a9989c44388747890c2531b2a1498a2f391174391e23d5230c872a52a25c4c52f1744c459226f39256a0a730f4684bc2499137ac8a519252c461214a978b8294419ba6c4d94a97539b4424a514e21e131f10f2af6f39a3f3b9bb1d5b3d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_23 : Certificate (0x18001020002000000000000000000000, 0x2000000000000000004024107ffe800000000000000000000000000) :=
  ⟨(br 98 (br 142 (chk 8 9 10 0x155b588388d8ca58426f6631118494ec7b1cdcb4839c4488aa4a5c5e5e13d82d4511a6d4c4be9619a4b949abc1445d5f4ba9cac26d822dca6bfe6222444cc44ba944b87f44b0d92151abaa6424546ae4bb5cf4b8aa214b4f8bcbe0b031825ae2255cb89714dd1e859c8c75c440b06d214e692cc4ca0440a24829c6a22954b08756cdc145321ed124e50b7d073a595f9b844c448515fa59eefaa904d94b5f87b1e6257d690a163dc4a69fb3126e6065e224817ed647e8fdb8871a88fd98aa6ab33 (by decide +kernel))
    (br 158 (br 129 (chk 4 7 5 0x1fe54e12831fe4be12ad097d865705 (by decide +kernel))
    (chk 8 8 13 0x43ca588531b2444509a590956857d41bbd4431d74a09411418ba8d4a2bc214db5d84decb0ade1867b2e242517bdd86bb4b64d4c87863c3d4e1fca88bb98ec2295551126388b250f6186d0a1106893f98c228cd5691187b1e1363021f6f9d905acc26c6282a5c5cb7a96a08a0dbc64d2e0b09a9cac8b83db26b22b41b4328c2a9889418bb24224e70f528222c93da94578a6c15935921e106a564882b26b2fd619412ba10e419b54a32683172820e6a59d911036a96eb410f25283c8ed36a7afc3e6215b112be9d89dd05530f66854ce2ad21e95059d4dfa8bd2cac8715691187b361333 (by decide +kernel)))
    (chk 8 9 12 0x15928225733192c387cc433464b0c9899b41186569632b56b9bcec2a593338881614bd7e9e1c47f44b0c58dfe3fc1fd87531aa19b53b0d8ebb378196315266b0d2b27e153612234f66ccc2bd6a292b0cac4acdea73985a6c2a52c2cd9983f9ab3f61cee1f351619a95599a124bc6a861b1814b7b90b26a7619d933193530549bc90b26762c244b26b2c3a68566826914130a951a133612c27113318fa6ac33b87881264266a76195d059b050999873b8787fa259222e88b34999868b837cfd3387cee72163aac245549e56837ab6a733099c46be187119dc3e62fd (by decide +kernel))))
    (br 86 (br 89 (chk 6 7 9 0x5a9fc2961229454eaa2454b0912e14b2d39a663ab723a25c2956e730a5398734b94b12aaa9550b74bcb48b5343cce12fd (by decide +kernel))
    (br 74 (chk 6 8 10 0x3fc8192b40cce26333213036a92f96a6c0e6a714f316a8791333cc443ca44968878182fc86993c9c59b3521e8b91706f39d4c5a67a1d6ab3b84802f52cee1f312ab0945c528a598cb666fd (by decide +kernel))
    (br 54 (chk 8 9 11 0x554c719b2b0cd33ad47e8a54c82feaa7f53811d224ed1d84d5407ec26c33d9dc3e567314a2442949e87a589166896b55350225ab0996adc9692d84bf4e75319a4b463a1c3552295909153aac765a735b89110aa713748a5c25e5a8b9cc8b8450d6a541a1dfa1ec670cf5f212244e66f17b12b37d2e124f4535619e95d96d7e1e16b59356224f4dccc98825ea707153d86c627e1febb5398cde6a555612ab096a8529315ad2c848b52882dd22a75fd563b03 (by decide +kernel))
    (chk 6 12 9 0x12d16e10e7966866ccd030e681adc1fe73aabf48b0913617e912385fd54fe2aa7fa988d0889cc9e9b998ff26b3781a9c25ab7398651ec819fc730514b50640d2d3fb366a21ecd295aa99 (by decide +kernel)))))
    (br 80 (chk 8 8 13 0x12d296aba14b6ce42de962bf339ccf44acce9789b60d540549b6dac39a84bd6f1d27619d3615742c756f3d529350c2a514a4cc5ae07295bc751b0510f5294116e07bafccd5f0f98854c3c54b2586122a9153591864ce2f3196843e7aa513514ea5b193313396a962f3146b548e91b9b84f486a58791d59852e3b538b89e827a7382a16936b2c6a5ca41034915f2d52ce7532ba256a527ac9a984f592851750cf619ea96c73b84848cd42fe6aa9cc4648913267a26a9521e295933d5789e93c9543ced8621f61117b0ce45854b3d2aa2c2852c2a59ec24548a9e04bedc50b1d161a99535b93b25b5352cc666fd (by decide +kernel))
    (br 74 (br 158 (chk 7 8 11 0x71151326da1376152ced0904baa49a2236d13622488a0d52a522252a367625aa525ac927614b5f9995f4ed870f44662d51fe6191119461bfd224ce6245cb192da9c2431691a595398ccc958c387ced4afd0a74b421273a9a074195815f30d557f03445060bf399fb2b0710c3b1cdc6ad066a5066303179b1c45222833512e29d675f0a6909b0caec699cee1ecd (by decide +kernel))
    (chk 7 10 12 0x1054d47f884ccd372d14d82a3426c7fd465a17ec30f20e2bfaa87fd065703063586c618c1953ca6671b4d86770f9ab344d45a66b613890913b99c3d0222f290f33548bf443d526488d141123558195f4aca788db1cee1ecd9a857e670f1539593657c9cdf5aaa50bf61b2441a56ff9690f4ac446aa4b4ff95c240f3119d92d4d888d54aad4d7ec32a64ed4a29b0f88ccdfb31 (by decide +kernel)))
    (chk 8 9 12 0x2a4c94b4446aa3d1392fb7530a3446e1e8b8ff2bf0f4c8c915299d544d90f4ac9b51a69032976d2ea5b69a2a623558ead4326222668f15284d569a2951a266c316f090a595c5e5ad510a6a8b325b090c259ccd4afd13113154a15fa10f54b0daa4cc9aaa2b0a041850a20d521851ad5030abc912a8612450a45c7a29c18f339c9851a1228511b392671154c748b882c26a632484d8e762cc82a1f3b0b34ee1f3199bf54b3d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_24 : Certificate (0x508001020002000000000000000000000, 0x2000000000000000000004017ffe800000000000000000000000000) :=
  ⟨(br 89 (br 102 (chk 7 8 11 0x40b15274ec7ca4cbc4bc23e3643e6697d8d5210e99a3d0f10eb1cbd8a4964e772369388bcce3e0adccd1f175265f1914e1fe3225c52a9c979178fc64418b71e52e0752058a51632b54792eee2972f0a2cbd1eb5b18a99fc56404136d068f6128f255aa3e4f2b (by decide +kernel))
    (chk 8 9 14 0x8f88f97ad44c8b513247d3ac5a5853cbc97881486662056395add0a2249e8959664a8f0ee9954843a9c5a92154d4f2f04099c1b481226a65b3182ea644099c3ec0dcef252c9b55211377125959122dd4f1d42a3c4788ea4c24a5933a3e56cf93a9423a29935024792d5288c815d3347c5e4e5d0a3a3ccf15e4f2d0a0c94ba21495c950210c6791e6711e23d2593caceb1d5aae425d3207144a5d6a26454a254a3140bce6890e2314f29722228b2f2431b2e9fd3ac3 (by decide +kernel)))
    (br 99 (chk 7 7 11 0x19a266cd36b148e88ea6d8a991a6174698e8811a59a0d28708141abc9b26869266af0832ab3329b34e29d23a26690c7532314d326c4391746c62cacd2ff4eb048c94224c4d94da0ccca725e073bbcad1999c5c97897a1d8a24d53536687725e930774c946285272b7f81dd52a3037965529309b14262a66c6518a149cac4c8a11526f14d54d4e9e45d538f9774f42058a29e7754d4c5469f2197cce3aa5 (by decide +kernel))
    (br 84 (br 82 (br 149 (chk 7 7 10 0x49441d34469124956a25cdf6312729aff67a4c4f59211d30ae69a276a3978a793ba9b2407a6903d34985734d4993919a8ed04cecf4668997f88ed0525b3d36c68f2825065e4cc5d1b4991024b5124c8d69b1f26a0c236a3e9a14639d4e5e29a970cd1b64a8f29a3fcda6f266c6c5 (by decide +kernel))
    (chk 8 7 12 0x9d4b51f49c419124b8eea997d93ccc2a68f3fc92d36225f56d54499953a8d363f3b14711db1aa74f8d9332a2546ea5550a17423677a8995332f25b251f739ad9250617fd3c1371f618993169e2e64b3b03bdce5e8f8978ef1b0db53a7cce9b2109e27551276276835bb982a28fb68858ecce324d466ce4a0aa22767222351ad9254e6d33b1219d89d9c8b4dd6831ba786d2a29902932969209f69d9e83fcef730ffb3cf4b3967b698b4f1862746d41830a3e7a5b4b495347cf5133b1128f93b9ecce9b17 (by decide +kernel)))
    (chk 7 8 11 0x11e6d095bfc95a6cda5544acfec54e9a4275921332b7fc742fea69995395b345ac3fe569b11a4ecfec38e88f16e484fe8d5c829a04578ff6188f9cd728da6a244e86d2e51d153a7d36422bc12b259756a46ae4beb351e971122429e97447c75722bcc3186329a4619f608f8ec6e2e24c24d1eb595ae51acf (by decide +kernel)))
    (chk 7 9 10 0x62abc15f3362b3411e875a8874e81cd1f7f84d57a769a890c56688d14fa6b1572474cd24e37ae4a347a5c34850a355e07341a3572cf13b478af7d8535fe1bd5f1d234a8a762bdf6a3b984851e67890a3d1b2729a7dc649ca7641b16a613d97c9d1d29a53493d6e5e49c8f9cc938e68513da8d363ab713a47495b3486c505b88889111329468f309212774d53a3666a5 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_25 : Certificate (0x100408001020002000000000000000000000, 0x2000000000000000000004117ffe800000000000000000000000000) :=
  ⟨(br 100 (br 89 (chk 6 6 11 0x3144491738ad45a90a038a3d2b4d052d0a4f47cbcda10b1f7e867bf48b9b4e70914d368b588942a51520fe529765e5341fd521fcc652974508978bbf63ec3 (by decide +kernel))
    (chk 8 8 11 0x28453434a8e56ff1518e8d34b91d23a8f60a1c4e8a318c4487160a3d6aaf212528bf33d3a21252cbe9a0ea534e6ff142a595856cc6bf25661bfc61a5ccf14d2e8d336a962e952560e22752ac34b92b07f50abd9e2724e4c25753a5469b211273fe2f1152aa434860cd6121833549c51cf6ff52840bfc9a935aac24608697fb3c8888760a953a47c52caca891f2fd82142a567ccc33c42a954262ce63a0ea952565463a2743aa54b1a24d2ff1f68f884a56aa8710a1d5120e297548589d52ac30c13a9274dcc1a8a969b03 (by decide +kernel)))
    (br 65 (br 89 (chk 7 9 9 0x2562964f5314705d2bad64e19a692946e670ba2755249a9649c529b4cd0a952832ac59a3709e528a510ab92e94766ad51f4f047bec47cac2951e444fea911d4391193866bec43ad4aa67a98fd16e39c24bbc762f1f0c31862c32b9394f21ae46d5a8409145a902a524e272678bb0d3acf (by decide +kernel))
    (br 103 (chk 7 7 9 0x49cfb15e2bc735c8af4e8368ad0b52ce45c8af295432b2162a75d2a727999273ec5ce9e2e527999f7398b857a841b4c22bb395084ec9e4b5595a54206aa24f7316a697f8951f65aa357251ca7cac6708eb04de3ed1d5ac5d4b03 (by decide +kernel))
    (br 96 (chk 6 7 10 0x99d145785c9851f2728a529733914a1e55e24ec55ccac3986123e5d5cc7445d4a4243799d178f85ca344686714793a3b17529b51e26cb95fc0c5089d0afa3a344691740b163a10e81a7612c7 (by decide +kernel))
    (chk 8 8 11 0xcd36a342bc81a3e2eb511757a7423d9a30d3aa915226ca9abd020a9959859ac51867f875a293584a544ae3e2fcff4ac8e8ff7ea062e2346187fa6e571d07f0ff1f46ae5521344e98afd095c7d7e42c2e4eb39040b155f2b8ba54213557f8878b97f0311a0758fa35722aaa8a042dc7ebfd03418eaa69a890de0da53d2754a3e8e2d5fe54d4d11e7dd1e2e1f73908fa3c0ca99417f93a45d0347cfba6c8482272955085782bc93174ea243684333815672af041579b4578a2abea6fd04f57853e16afbec762e4ac5c6571d0ca6d549bd02a5 (by decide +kernel)))))
    (br 58 (br 149 (chk 8 7 12 0x2946795352a844488ed4d5e5c91d52c7c8e8c15c89711e6152b144b8c1528a5668a51c452b06aa3fd8a16a9d17f1d408c1182c5136141b7d754aa136c0ca688d052c7e2eafa286d14afd09daa8af0da2fdfa61a3c94528af62c5e4e0db4d14afd0c533ca551c5dfe505250495294361274ad83feb74123f458b88f28aafa9bf6129523a23acf5884994a9514a2963a59a087fcbc26ce2329131d2c4ad8a9a977524f5da6d063e2548ea5c4482e9fb1d4ba058a0df1d11d4cd5e23572cf50aa44b99e12e3f9cc58b36120935c93ccf298cd33c24d9e04f10a675cc74cd4792c1fc8f5c88f52c9d6ab3 (by decide +kernel))
    (br 129 (chk 8 7 13 0xcf15229460a354d4788f14b4f67c9c49cb33f92706d30a945896ab347b349b8a6b156a5cca6aff358bbfcb48fba699e2bb417f969182b95351a3eca79557f94ac34ece493893d5452a247fa3493a3d9e0ff19e47d4e2f390a6c5e8f2710b4785091f5767ccefe0ff11a8f13a21cffcbdacb4ae25c42a24d37a06faa58bce44e6faa98a98b4df62f39516d617d47c5e8f272ee5fe8e11e23d8b5d182bf08152aa6fb33a7941304a89833316ba0d363f1d (by decide +kernel))
    (chk 7 8 12 0x11b0e2cd14a7f84b9c59b3918654c49cbcb16684cd2f7db368e4bc23e9f0b8e852d3d090585f67f16a8f38b366ab3069d166a3ee4e151b9c9e6649d2f42c8fab62846288752a06faa08296fe81a2cce3a0b38ed3c43947a78cf2cc8f29a5beba206faa5169a794fbe8545037730b47a9c76e70b19e19f1d0cda895114254462b0503578edf6e733028e8f739392729ab783071b57bedcd53a7bee7317 (by decide +kernel))))
    (br 51 (br 149 (chk 8 8 11 0x182a506947a06ff1529385a9b5fe8d0c57f90319f6184a74555831d1667f8c74d8315029710ab35c879214399526114e234ca8152adc23cbfa38fd16fa09b4cf528c528267a963a5249bc742053a1669d58cd61212a5dd1ec5047d1e4efd0b342894d3d031d5cc944680fd3a815993611acf0fe4aacd722345381be3e1b54f77819668523a54e3e4748d7fb1d4aa112e19412646bfd8ea152893ac4508b147d3c3f6a68bc7d66cd (by decide +kernel))
    (br 142 (chk 8 8 13 0x24a9cd3cc70cf14a334508a137a96a74f9cc5c2fe8e21ca514b39a985cb0410d02a50b94788f59b3c206b614b77206a209d3990ea5abc7e2f3324e23c294ff8b95761a359e08fa9c5c9c88fa3c9c304143474da951e1ec23d1b5767ccefe2a2a083275d52df440a8e504b8a854b5314a29ca5cbdae73172e24e6fa296a62e68fa38496736928b4db5c9c23d02a38b8a84a8aa54b33a78a0a677727a14a46e1682206a2c128255cb5aa7519ed363f03 (by decide +kernel))
    (chk 7 8 13 0xa554a342852a2835312a295430329b1746ae419e9d59850a5433e2efd0a5282cf818a0b3e2e8d5cd1433ca3aa75d9985054b730bbd754a67cce2e11a69d1c59829d4a6d17260850984a752a351f4f2fc4e88d1b47ba7b3e072714f639570cf50d1c274a514a6d58e374f1433781bfcb1a3642d538b88d8ff50a958e3ec858658bd3d66cd (by decide +kernel))))
    (br 44 (br 142 (chk 8 8 11 0x33c92ac4296cf92d0497849d3e162c4a524e56b310224d1f1272f598c56086264b2f42c8f89397ccc4bd2753152285272b52b1c7f8a52ce9e8f82baa5a7867dcc6694152d3ea739858a388f59b34506a653450a068aa52e6ff9595318e306fb512da54efe10260df6b72f0cfa88c133eaf3999c5c23d4a4adfe272aa9b6fe2a7332834d8f82359ea113a4691eb111f6186d5289cb3d4d7fd05521554eb3c50941aab057e2a6a2c9c306fa5ce833318614acfb98ff1fe8f1822350f6b2e23b953638c109a8110236a86faa5a7ce62f03 (by decide +kernel))
    (chk 7 10 12 0x13367a9b6b06db0933a2d1c5b899a34182a128f25aea9a6d4786d2d59ea512a3485bd04a0b04598932cc67cbe82a15290312e59881609cc348814943fa4b6b166b73988152d753b0907b5293a2951a40c4e9cc2ef4d23436d0606a55b849a9484a7542ff0b35a8c707b538feb350847acd62cd (by decide +kernel)))
    (chk 8 9 10 0x182af14a295532f25e2054a62d4c1a5522a6a9a097d2a3416088f15b9e842a3c37b15837d0b6438bed6e5e578c1314bcab62154ea58fd45031718a9288108d20582c563889314b124a294a9ac689a688f99d05521624bd032511e97b35672b14a274a5234449b5822356223447d129d5f8536af412d6a3cac5ae7a29f63a08ff9ca4b2714a1c4b3478618f852a3d9f335484794d8fd044491a11f46a2682c118208f62b06fa193a7a96a22fb4f92a062f03 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_26 : Certificate (0x408001020002000000000000000000000, 0x2000000000000000000104117ffe800000000000000000000000000) :=
  ⟨(br 146 (br 142 (br 129 (chk 7 8 11 0xc102154359618a92dd7245c50a838510a6d112a952b3c314b754541182bf0ca508973db58b5cf49ed2e2f1f2a245e7210b60ce4bb860d5e1733ac927544314d38bce6d65046142a6e6314a9c9a3e2e149d0955bdd0617598d881216204859b672a50cf9cac442e66216a1040a962ec59cb06fb4f0679534b948cf1a6b1a48b4a6cb5cf454d3ea32f (by decide +kernel))
    (chk 8 7 11 0x67a9f478da84a7894d3e168109b5091b2968dd3c49cb1e0d26cfa0852a84426c72f28251e365943f852a159ea194d3d672b14a265822742ca6cc1256a515ba8ccc5269e95acd024cd3d14a4cc164eaa3aeb0421d5140acd42c70c30fda5acf0215da3c2d6228e0c1bea969f0b0b11a62058ac1a7cec11f4f59859d3d4f1b9c90b0b3b38acd3ee619328553599ec6ea22b634d6ed51662b65dc14a4347aa69eb3c98a130449966cf0a9ac8932cd6e24d4b4fb9c6e8317 (by decide +kernel)))
    (br 135 (chk 8 9 12 0x950c52ce5741069a3d5234d2a4ac934cd2e42c8890b90aa54a0b734e2f4142d665d23e88833a1542050cf6cf33217375990b217170c54b94a5348dc86ce25e2ea91353f8978bace9ec3049a2297222a55481654228666a563823eee0ef2b062d065653b192b16a29d04b9a7a04b128566cd0ee1fa5ba5e9accc9b8bea6b33a7c2d664bd351664ce6f0b63824d4aa114ab2a6a26a24e7b6327ad397a544d4a5cbec61dc3ba742de66cda7ace5709 (by decide +kernel))
    (br 149 (br 132 (chk 6 8 8 0xcd50a945de5e4bd3ac106d50972cf09d265822649d09397a9542c712f9088f4bc4e8b947a052e4b47ea044f65e57a854a952161427b14a4e8a166c2e9e216a5679492ee73169a7a4e5eb3 (by decide +kernel))
    (br 102 (chk 5 7 7 0x1644787f23d02b321629447852abd0681a0b142be4e1fd66a1 (by decide +kernel))
    (br 92 (chk 7 9 12 0x12108330823d9e61938d30a590b14b3a7d049392d8590b6280aa954190a54b3c2159eb35082cd07272360a547a54598c52cec68193d3423d2e2a54a59850ace9f2da08505674f127418a533cb2504a96284994d674d909748b82a452a54548a325d2a6f47dbe76fd (by decide +kernel))
    (chk 7 8 11 0x60a8c2a51206140b1582830fd1a634c9db7cb6823041a6fd9c8d3969849692d306aea38581126162a8e42a50818b763ec70b2c347a784eccc4e8b295678fd153590974a89551d04284c5b9840b155206315542cf4aa0d5e48446e832d1638d859e4d63b09b4bb8c11fb638589dd8e4242c2572659a4cbbd8e836f12a0e69550906af0a10a09d5426d30b3d4b27 (by decide +kernel)))))
    (br 156 (br 58 (chk 7 9 10 0xaca852d0a1528b9a4849ec22ce9ea515950a7449ed24ed27adbf66a12750d64295869d81c2ca582fc8fc28bf7ddce4e2941830b52dcc40986142fd15952d06e6af2fe762173b040d057218b410cf8dacd4b2d09399f8150a769f17 (by decide +kernel))
    (chk 7 9 13 0x33c50aa4276b219e8ba766a0698b952af528a55cd3c528cf142a559861a940b3c095457a96169d9084ec2e060b3a0d3ca394f40c96c6e83738bc9c90863a75821f64ec8420454902895784ecd44ec2e9f1752cec53d66cd1027e8fb45c45cc30b4ed4a45c20636b36697e0daa114a5cc9d9e10b4ec850306d50b0c4b4c218a85c5c85a5a6f9d842a8586a5052c6e82b9050a94b38bb369e67 (by decide +kernel)))
    (chk 8 9 13 0x14f59ccc818bf47c509671b9addc14a892c4a113319e95a7ace6a56c999615053393d34181a7d366602bec681a6cd54193a7642102a6c2433d029d16652b36070b16914a9d88899a6c18b5d84b058f3b0b3a092122e1cd671b42cba2942e6ce25ab985c84a7847996e717182c79d8bf2bca0a22a519eb30bfb997329b333b867ccd67210cf2feb60ca8f2fc5f95f0bb9c5e4e294c711eb36692d17b96c5c888c115ea5638b9a5b118bcec536a253e8223d660cf4f1660870b52dcccf2fc506e6af8bc9ceb47 (by decide +kernel))))))
    (br 143 (br 98 (br 149 (chk 8 7 10 0x276c760d5456553b0cb416eb325f69b0852961ac9b5833d19a6389dc244babd2a16ab93356625eff12e225ff1d2762e4cda98b93351797d85022a543492929d84bd53848a9cb573492da61ebb3bad84a9536d49c97bfccd8b907b54db70f3ba6c844a8d554847d84a91522e65e17295b0d6d2e1844a8ff90db431d422767a9912a638834ed854a1a76113a26ca51cd4207b52a76c2c760852cec49caeced4ad32d733152668672a54a48499c74172754ac9ed753a682052eb911ecd23a47509bb9cc2d5724bda60b9969d4cda9d3c334aa8c099f1f4d14bc7866d76ef61a9c9d6741 (by decide +kernel))
    (br 142 (chk 7 7 10 0x4bc5455215e5469aa9998a895154cee9e52c54666167a8d3696810a5029abea333bbaa67b1702ca6d021641cd4e81136a1528a7a74995988bd2c9da5e2133b0ceacccd375d60b1c5aeaa556a214a548d5aad44b4840a5d36284b4d45134997957151b587197da417481a8d367b03 (by decide +kernel))
    (chk 7 7 12 0x46cb338cd481bfc3366a5044ecd4ca50490aba88921a6cd69e2cc549fc14a6f54abd12142c32ef099ed4ca6a2215930b058f3b0b3998c7b58c32122a54b210574184699c469cd4ac79dc3c1064e08f57d4c104db3d54a062bc951870344814d52af041448415481b69b2127b094ab0d2e25c25e222c2a6a5c8990a54276413d9064467aa9528a712a52c24438fe14d584826d1131105a44482714bb0d66c9 (by decide +kernel))))
    (br 92 (chk 8 8 12 0x8d19b2b2931d11a19a612d65629446a7ac18eda44f4a9d25fa0a537a5da612ed30fd4bd263b1710a4390f45c1846f428fd1072757cae9a07e98656a35285066667136518fd69cec95c3d2e9511a88896a5e23b5522cae82174556228d908b6d042d41e92a2e986832b05546846db61f21a68b529b4143c5a92f0de409145a85d4a88f40d368211ad52774d90cad2e4f48ea9a08f1bd125d534c34144495aaa25646db69b2152aa43f6a6878c15042d6921a72f8bd3c2828110fa69756b3d8e82de2e9702a6834d12b6193ad656b3 (by decide +kernel))
    (br 80 (chk 7 8 11 0xa71fe8d11a4da9441cf44750e52852a3b3d46b1c528a545c20dfa3f9274746753d4ce623b1714a4759b5343889324334e68761acc4da6a22e9504d9b50a60c0d4a294214339cc9ea70a7669fc54e4e29414d92859ea1d67770a559829666c74d899c84c75f87f89aa9c8da5f6d399374102058f1d7ec26561fa7325a26cc38eaa429dfa09e53974816691d0cacd438c961ace935b (by decide +kernel))
    (br 74 (chk 7 9 11 0x26690cec4eacc5055243d2e2c4878c99dc8443accb5a7612ea9649058650458e77217fdb48b935618c94b8c959d14ada9a1b5a60af9590f3da05fb09153848c90a964a1f116192b22e81025c3493ea2c9618a8c2502b3bb93b05dec7619dcac109a8b0ce2c926618669d86770fb494126b3b2772b14a424849c40e2c39ac4676294b694a7fa1317a8b2499834d8f352c72b9dc3e9b3d (by decide +kernel))
    (chk 7 9 9 0x1537eabcb729b1d0b74395e3f4af4eb24294295034da889d22e43b048b9512de9a8141c0c8e84ae770f1862aa5541d64206822d73318703a8c769a25642a9b4121f1152aa4a88b504b5ba76121929723a4ce1e9d618a9153850875a87353a054ab3 (by decide +kernel))))))
    (br 100 (chk 6 8 10 0x3fc6d270c33893b7e838d464f1706d588a9908b317f174248101b6a2c34266b119ea542cd864bc295671b0b315e41618fd52c5e7aa10c329428e2e879784495259b0cfe2a55ec5 (by decide +kernel))
    (br 156 (chk 8 8 12 0x57b145bc57c9c93c86aaa4a243348bbf57222eaf62d840cfa9c5d8693cf493867a350b30c93cf52a23c93cf54245c8b99b0b5c823583173345788160967812362e643551211359d86fa9c5d5ea562d3c33ccd12752cf54224228e2e2a58645d9a2cccd3fd3d8a0a38b8b33fd3c8bbf4a3a2e2772145e83275c99c8ba1626a2959b1b25b17628b0c9c336b2a794f97c6cb9aa94f25f452166694d9d8859fb69a2c5e9275 (by decide +kernel))
    (chk 7 9 8 0x2a29dc4485a07270a95bc94d3ea71b12a2e66618b371092dab9c9d3ea629b4f167a6c9e172122e2864e0fec56686f22e335676107f8d97b19b278192d8bd3d7231421e224b92f3fb344b4cd8d8cd0cfb6c460623c2a62253e932d8bae4eb47 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_27 : Certificate (0x48001020002000000000000000000000, 0x2000000000000000000004417ffe800000000000000000000000000) :=
  ⟨(br 99 (br 127 (br 137 (chk 8 8 14 0x18a9528421675508859d52b3118a28488b14ea8926227a896292d1132b14244cc4ea59c8ca56c510b23a84cea526aa09419d96f2b6962c51d4640a187cd51a255622863b790a1b18952597318a314952859b6333d067e13134ab51209d8e902c513544ab5824c4b1a5b4125aad2762348511d8c8a131d8e7e6752a9c0d3394754e21ca7449412844ae82c523a95c648e91d4ae8275222ad5293b52c2366a26b498ea8443b158317 (by decide +kernel))
    (chk 7 8 10 0x11b18abc8508c12867e674994519b3f8485296373146c58b8832a23367e2954623446cc48941dcc4a873126a520d4220c284cf77146a562d8e832b0476332b11995c26c604f568a50b4ab4f64fa5c5da71f (by decide +kernel)))
    (br 106 (chk 8 8 12 0x1012264db1438884a758a4d42fe26fb2261cc5068f133b8a74dc452b31057a0d3a1cccd09fc46131f4a94b216027b1118f8b795898c7d0109e0df3f3ac4c809178fc750e1118f9cca74da2411a29d0aa10730f639ced139e844cee6198a541dc0c2739da273d0fb3bcc52a4b87889c443483b8f48d30cc44ee1e4ec9cc4e2e23428a1662a1262061959e62e1de220ca6f0c28ec7d0ec5338654743b939329b48990f1121bd4313a09171131f7dcd602a5 (by decide +kernel))
    (chk 6 8 11 0x2ce89227092324fe2634e3f17262056b4d4a6f9f839abd0f21e61928095c3ce7090733aabe6295014d9a930429ccea6f98839cad66a10de1bd9a1421cdf66f43ab5630b (by decide +kernel))))
    (br 89 (br 133 (chk 8 9 10 0x12a4e50f3f26625d870f29230c56cc67e0aecd55b319bca461c5c4393f4d464dccfe3251f2713726a9ca5727479375dc3fb0e1e11db3ccc2930fb38ad9be2c123671de66c32929b8a4dce832767c943b96143877649a64ac5050a61c744bb266615a69cfcfe3242af2b84b4c1d864bec648c9b08529ee56619fccd1e1727f0ad3dccc15b3526afb9b850464d248a2542b4ce9130d9e66324fb1619c89cd844ad265b17a99cd9f13 (by decide +kernel))
    (br 139 (chk 8 9 11 0x1921d4204ea8e9958697030c7592324649ac6189164ccd2e54c8cccce687046666959418eb24e64cc99a962f2669761c3c3d8850818ca448c8aea564a3ca0847c9c879418ed6e4a1cd2743c4e8774254b1d0e614a8f938a088f48a963b738c953039a96a62e4a5acb0df650454ad7190a0a148f5286494a8f4896c8c941b3919119a0c9c0aea54492a11d3292a6748cb6a6244528ad4a95cb393a77a59ce26cf (by decide +kernel))
    (br 136 (chk 7 9 11 0x162ad20211f61a1e959e84cd9efb568ec678954384a9ec56c752219efb11dafa9d4a8903ac24c54389109153d7d4a040c763262843ccc8ec4d4aa705763a878f84495b1384d4d6e21244c89aa5f691065899098ea959e0ff1f09d314ff5318a02e93e3296a452a8713a4ab3d873f (by decide +kernel))
    (chk 7 9 11 0x15a30ccb0f46c2b67e07f19d0a30c7f54cfc1eeef33879770c3a8d4e36fb262618c393c640b7a9c663e464a510a214528a142c66ba879f8a553848c7c15a8704f43c667e32319294878fd4e121524c50b13054a4452d525050aa5524c32526a8cc259e0216275f4b9dc326be5ad5f33c29d0a67dcc1924f43c7c14a77a984cd028514a42b26bf139fc65871d (by decide +kernel)))))
    (br 84 (br 139 (br 103 (chk 7 7 9 0x8dd063b2524f012a640452b26971310f859418095349c12b49a9cb4389934b89d9c1232d5c82267741808649135ba9632216a5929334ecff172254d5489193249352c4cde8f052c95722e41c4f6c31699ea5a0914ab0e4a739d81936f37cec5c89ad9d124968ea981d6d353969ce26fb (by decide +kernel))
    (br 82 (chk 7 7 11 0x204629ac8f98695186878de7711d44a023fece2247fc663eb711248a02494649274cc45a0c06ce20c404ee4ab0df654c9dd6c20d22951fe898f8954cc358eec320227502831928c896cce3f4d1022026b9988161ddd8aaf0a3648c92160dac564cec5ce32ff0c9518a324ccf13378ff0cf1320224e334d113b0a4b0b324c28f (by decide +kernel))
    (chk 7 8 10 0x23eb908d48a8437842c4c4a9dc47d868327afc8990119d9a10c2199c939fe835c818c833093c4348a3c4cca5c4d9a2dc89afd221424f619191fe8ca5420d1ec5a69ec48a4a8891311357b15fe44c23d2288ae5aa890b935846c4d1e048a8d72fb6a8d50de29a26c56491343c579ec8c95e770ee14c809dd5e4ee1efb1013285d1aa71255224053d464953dc7d8697 (by decide +kernel))))
    (br 159 (br 97 (chk 8 9 11 0x2a71324e0cf3389c2c3883250a4f11a8999d4205d1a49e95889ec4d84db14ca314e2222c50ee444ca8d08fb55722271162a6cda7f2322444a9c42452aa3898912143ba3442a32710f62663a91348d9cde3ba566217211abf3fd8c4a923110ea3b84457e915cc2df6cf23a232a0c749ec46264a446652717d8fb23b1304b899fefe4744d91126d8b13088b1488cf4e211338c44245730b32beece43c62ced7712221f11324e23f0430863f38821995367f062a629b8e8c5254c910f55676245f671889be3e42c3263a85b143abecee97 (by decide +kernel))
    (br 125 (chk 7 7 10 0x24c9d883b1b55730f1721fd9a1aab9052b141fdaab9b099411f48b5572899d8b91d49117248b3c48b262711172222b90655cca67632491122528b92248f41d8e4e2949894a753243541135598ddec24d4254eb555fa46270b (by decide +kernel))
    (br 146 (chk 5 7 6 0x43c5ca022249ba09314e9410513b94144cc54b1d (by decide +kernel))
    (br 153 (chk 8 7 11 0x14646486a523258c74336222a71f20232633778e92c88816e5388c3e3f3b04ac451d67a6c14acf9b828522670f6226628f6a8a0cc4afcdc64abe4c68f61888aac742bf1d9b961a0cc44ad4a1ab3111f612c5225dd372d85c4c11f2b0d596a331f8e8294d598c44219471d18a6a91952829593198e8dec62c311029d86231f9d88f1aa6794c834d8c9283632aa4c6822965b0b0a6af95f88862c75313064f85cdc678cf3388f498cf51b56266f (by decide +kernel))
    (chk 7 9 12 0x11d14a12b752c651b15ff1903ab348c912a51d88f294c625c67a6ca6123790a1488c552b269623c13652b151e214755087533ca54a98c5b99e5311d464ca355121d4d5508ff629fec609567a4462a954713 (by decide +kernel))))))
    (br 149 (chk 6 7 9 0x314bf35462a630b0478ef4bb994d10f47a96c60ce23ed2c518a52a173189bfc3152e404c55282be628fc75aa28e296833185ccc8e92e58d4b25 (by decide +kernel))
    (chk 8 9 14 0x2452abf12a0633acc536cf13d27b6921e476020ea914ab3c21ebca944f522d5448d5508b1a96912970f4acc6260295935fadc7443e762a7018ec7c2ce8f67c4e664c444814662a0a254b1d0b3d054a14a9104dd0662b14a9430b929bc0a499522cf3594b282912970f9887b03dd04eabf5092d13b88c3c1b48e9d57ea18f86795517e43e8f4198c2c42d7ea1928cf23ea50b8d7e6619ebfa9c7602c31316793b18608d4ad8d9f318784ed228911a47d862c26552a270113d22477b18892835f089b1d4e37318882fccf48d244b94a282a51129167c941dc91b18bfa39471611de8f6387cc616fb (by decide +kernel)))))
    (br 74 (br 139 (br 103 (chk 6 8 10 0x1292f34146428291bc95b1309ddce7249e321c4529413390b525233989a3c09194d44af0c394a16a630c9e90c9e826a4761d1c92ce6ce739d856cec24aa4d9e722c6a629335a39ce26fb (by decide +kernel))
    (chk 8 7 13 0x8d8989121d871124a8c8c310df62fe3eb11864d43382da3d2339898a5c4e3ed511f069336724d523136a89c93d9ac4dfe1f6246224f29c48848a8489ac50abf618879495fb0c61a571f15361c669a7b12d8f8c5a091f18b13888913144888788ae5aa8916146502a38af08f1f488fb87823c6fb9a4443d873d1619d884cb6571f6aa5c14d18b41b9cae324d5772ef41898286c31f1432b2262854195b149da5a28df614339246273d6a892a32af0e62322764748c7d2e12527689d06c28ca049aa3e831469157ce4929338cc3d86a5 (by decide +kernel)))
    (chk 7 9 10 0x58d4b6184c3c5fa6a25b31294aa82fedf5598cd6120672bcdb31a0a4b0b1622bd4a0db3115ea5899292622bd4b418494d14162a94a6867a0a4c2cf0f0b139d2e622965cc66a736333cfc19ee6296a1bbacf31a0c4d4eff (by decide +kernel)))
    (br 98 (chk 6 8 9 0x113141808af49e3227627111a62969ecac296c195c7626ff053a74f61198fc050f0afb987711faddf6331d4b813d4e9d0f64649dc3cce464af3ba5d4ac32b21dd2e11f4ba1c4189737abd12c9 (by decide +kernel))
    (br 146 (chk 6 8 9 0x14a8f14a286827dabd0f276216a0a942951f27b9919113411733989b3c4e8c114e15e7747d2ea5328cf09fbed1d32a5c0ce654ba957221c57a9542c3 (by decide +kernel))
    (chk 8 9 11 0x1292564b4fb1871f32a947d842a3f1da28af274448cd23a3da14cb3f50d241061f74164cd53a14122a0d4a2224ad4b1f5c86190f9a9933f14e61a95433d047d2ecd3281944eeb73d47d054a22693913479357da959e33ccd1d40e2974ecd42867a0af9e9399abec5096ccaa56184b9129d64c042844ae9ab91225086799caf23e975c994509493aa768a25c3294223b1f3252f4542822c7450b0c276e62746192b80d370a3523e40430901a9c447dd051244cc350cf48f85ba3c45142c32d847626ff439954b19 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_28 : Certificate (0x10208001020002000000000000000000000, 0x2000000000000000000004457ffe800000000000000000000000000) :=
  ⟨(br 146 (br 142 (chk 7 8 11 0x4cc2836767c9c8c8d52a682466660b33f98b7d26b27b58666e6516f7412d33385d3c568d5548bed3e6a07744922056a547e2e3218a7f16a4e88162df6d73f185a2935a594110345938bdd3c59d9c62985a2c666615a870cf1310e6f2fc2ce2619cbf4dd9c06d41dce4e0da9128aa589b3c2a6e61537359cb21dd8ad59fd7c2dd02548c5263352d2a9a78a9097a586d9fb55a72f (by decide +kernel))
    (chk 8 8 12 0x4acfc33cda9d186106a5548b13697221c16c43369bc2c8679fb552acd29e26e6e18a5bd7e7e42c5889f9ecb333884cdc4495d36cfdab5f3f8d514ed30c53174b9acde5e3ed9ead03dd8e7e2d64e4de16488cf19e914e844cf73f42cb7cbc488893b88c9a41ecd2394a81a52b2742d0642c49cf73f24f2f36b3c978a7cd52712736cbd9e24f2f1129a8309f75d3692b5f9fb555b55141938a2cfc515414fecf27af931166cd978aea4e6d0695cab45495aa5678669642c73f668ae9233f047b356b41939b5aa2ce4d69f27059ad59e2fcc5a7c5c9a89b66836c9c98aa4336634fa09457dcbd8701 (by decide +kernel)))
    (br 142 (br 140 (br 167 (chk 6 8 10 0x29d5b35053cd5fe0ea2c8a736bfd36a519a9ab14438b5294da14b55314a6a05862945a9b59f010cd9a8eabf19e2a263a94c53782259ea509d3fb15860ffb1cfd331627fda56aa9 (by decide +kernel))
    (chk 8 8 12 0x18a6f1fe99d1c2aac17f8b551d9f272d626ebe262a514a4dcccde54c58d4a1bc4f3fd8a77618c50a5315860da650dea543d4c338a540898a94daff5389b49caa8ffb1aa56b3f0b518a6f9986f33c4c48f529865abfe8e16b6319399d7c574bede42d6d2aee2ea616a14a6d1454f53b1cc4b195d5d7062743fec6b55a4c18c32d7275d9ad5423ea614ec3628b5067529645396a6d175a0aa66251c1bd8b5f99dce7f132a6678a9b344da951e14ab73fd4e25c554b3511473f9fec527e52b358623ccf081a285bcd6a73f1274fed699aa56b7f (by decide +kernel)))
    (br 137 (chk 7 8 10 0x13326698d2c7f8a9a089e98b390c5becd6d631569a9d3c569312fb559a862e7a4f583aacd5317f9510c2cc6825feab35a9cfc9887fb121aaad9aad6aa2629ea64c33124f41455b559aad69664c3fd5258e6b31052dcd639f89aa9444b559f010eab9a0d1c53cde15552c043160234cbcd067a9914f4fe7a604c0cfeaab59a81be03671675b85acf59eb30c937b16675f (by decide +kernel))
    (chk 7 8 9 0x27f4b2cf41062ccea69f93fa38b6dce5f310b9cfd4a27e97a954e17f272e72f6193525e9b25e9fcf49f93f9389b1026516ea797dcd6b550a95ac62d7c18a4fb4a632fa5854d6b9acfc58d9e57d3727a084e94a590ad2d4e262cd45a8d52d45ab0cfe6d0f64b88352aa5934f (by decide +kernel))))
    (br 106 (chk 7 7 11 0x15ac527a2bec59a88f048df4da1b68e2d6bf5593cfc16e919e85ad555acf15f4693f2da95628cd2275514a07f4eb0e7ec59a848cd448b0c5692a20c915494f44e6b3f9ebec9f8cd24f3f2ca7a2445ba94aa8b789cfe6b01 (by decide +kernel))
    (br 102 (chk 8 7 13 0x5cd04fb09faa461a554a4dc61a568a186959ac64628959884db166a186b34c67a7d854ad45a98aff06f52a447d9661d48d122b30999850ea516653d4b5d2c852bfd2b451f62d4fb9f88316a6d988b523d663fd2a3fc2d5fe7562cd633472529aa7e98a6e7d8911847faa6a69a420e625289d5992b4507f26259c4c3167eff3d8b5859312626d2cd63358cab4516662040ca47aa54b3da09312949894a59d158701 (by decide +kernel))
    (chk 7 8 10 0xad0209ed2ea5053a6e320df5f09d4dcfe26b703d9b55a0755ad1c348752eab632ff17da7814e599fa048d8c829e7e44854cfcfe9d6485569f2f262979fe02c314e408236333f6186d1528bbfd060989a632c7026d133fcd26d8cadd5b3d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_29 : Certificate (0x10008001020002000000000000000000000, 0x2000000000000000000004657ffe800000000000000000000000000) :=
  ⟨(br 99 (br 106 (br 152 (br 68 (chk 6 9 9 0x3ec26d2a1b6ba730a609aa537aa42967a1b55d09136d063a290a5548309524d8e8610311554a730aa915695d07b348319fd4e4f136a94e94404a984e6ad5285387330ab6268d (by decide +kernel))
    (chk 8 7 12 0x1c53a0d22a8fb1f76928ab52246cd45887f2347d83d23ed324b339482390c30b4e7e915696426d8aa913a4951f2166f217533989f89acd17e8fa6e669509b2c88d6283985930a343486f288d32345b99b712ca455a2a4469a45681e9dd526290f2b51a614aa94629419a8c5528c52162169189a54254de15354a46aa152959ad3ca627451e172519a39beca39011f74742e7f133b82ca44576ab090911fe5e266339224fafa9d361235f13f7d848cfe27350e25be122464b551361bd0e1a69a8b766da5225109fa45a643e662a6737d93f89cb55a6d (by decide +kernel)))
    (chk 8 8 13 0x334316670f18a57c4c66a3b011f64bd1d14f99c3eba14b2aa243ec6b5691d44a466b250a94d8ad48a12494b193d49666fb668fb4b429e767d84266a870b737a462755096a1e26c50ad2763b01095309361556986f89d2ca9489372baa0c7c5492afb66c94da45ca0bed1d26c8e8379b451489844f4554b5c7e4b1d48aa5121368707b538ef0f0c544c89844d063f3315f99a26282aac7e77253091f23f3b44d4e1127b1dc62a1df63f062cce4a24aad12a31b35f6254165267716e7d98a8711d314c22455289899bd4b3f (by decide +kernel)))
    (br 127 (chk 7 8 10 0x51c9ad2e63132264fd4f190b1d0459e82263419ad2e270123623ed3a58a5cc4a5acea789ab446412b199ac4e7e4651f232932028c846501bc89ac66c66b9fc4d4acd23642ca745e3258c8ba96d38f947102a714129c2351dc9d2e6ac128e2cf41a59478bcc48e833a34b192dc1c769e2362e26a96c0453c54a26c71da0cfe26c5 (by decide +kernel))
    (br 91 (br 98 (chk 7 8 9 0x10644c1e93ce60eb2d36a242324f03f9aa1c898b366a04a69d2264fc9fc649fc4e668d1365056699112234469b43788d3db36660c2875984f23aa084fa5a1c439126f89823456a263e0b2895798444d126f044e5a3d25aad44a64e6a5 (by decide +kernel))
    (chk 8 9 12 0x13f10254ccc6f11954c04202734c839c949f87b1ce67192342a63e2a64a808f4c20d6163aa9862644ce74f2669294f1233f89d9cde891120864f0b2a5489451191b5221651aa530a124c4a2c7c96c053226c43936750999ed2f3c82ce6a4f0de911326da589109d9ed13210f66d30812265afc7c4c93c2c891239bce6a592ab42cc59d7c9dc7c5989192cb55a505250533aacc24666a08dea58088f966650e64680fd22b308e99566594389137a9632cd (by decide +kernel)))
    (chk 5 8 9 0x51e4ab332c64999358c89684891c489fd2fb69ce4a24a9124a26492cce627b13548acd9aad (by decide +kernel)))))
    (br 89 (br 102 (chk 8 9 13 0x26a9101bbee6a7f0b1a444651f47424328654888f52a9e2624c8f10e9714a488489663223b19a78498f75f8993e662b411987c2e4a530674e94aa79a88702ca9522a7c3c2d8c518aa59e9253289119475296328f8badc4391925e1e12e25a710fe814eb144b90e12e438ed398f86925e1e959a827413a489fe4a2943fa743fa468a5923a4887f4baa4cb19033a052e25c1955243cd219d027f4eb143d90e4ba567ec3 (by decide +kernel))
    (br 98 (chk 7 8 11 0x99254898ea1b406d27ad626974490919c89a5d2a8721e0c27b1dd32a511e15b13226368758e95a870dab94b889cd424e39a9d02028cd61e9944a953ab70ce21e73408c9438870c92550e3b88727cbc3986d648734090109e224dac943c7c39917475030f4b81ccba0865d4488e965029721e19d019a84b4924761e4140880c644fe27251218da970f2ea74fec3 (by decide +kernel))
    (br 90 (chk 8 9 10 0x7b0959fcc456c2412f351fd131d06136854c4d27808899851d44a944792f2172d47487a5b1710b4762735328772264f4490b23244d533d15287880d2c93cbeba6d1135490193cb44488f36827d2d5290c7572cf2161fe8e2967f0fe9787898cd6022943fd1c12e958cb24a2c043f87f4bc3e5a22416d122253a7f1278f85d20632711121c4892322064a654baa5211522083dcf4e20fe810ff2521f1932cd63ac3 (by decide +kernel))
    (chk 7 10 10 0x21c10eb7309b4186330114e5156e8907353839c660229c1cd4eb744cd44bcc6186896782cc043d832a644bc9ea739a256e9d0528081eadd12928774c826a2586a914a06541a953284812273184ca7f155ad842c8f274886905d9aa44fecf06d13335488873a827a243d8da1b66a9152ade4aad (by decide +kernel)))))
    (br 84 (br 159 (br 98 (chk 7 8 11 0x6723a4c45a47a44c764a899bc2c6b585853e5b3b8091d89bfc8e8431dc1473d474d24b47f91330cf4da6f0ca1dcc29952b244f51d8983da83136685a9aa895c9134d83885132a742ca6c13d366d14624a9d0c70f2ea25867f0773389da267b1dc3bb554a4d9411fc3f8226325d8e9644d89685d8c99502670e23bb258697 (by decide +kernel))
    (br 102 (chk 7 8 11 0x6501bec68332adc0ca6f2357224c48a3e838c8076b5b1c4c4d6624de4ad514d1c632b747826d6a711f61dc419aa8f2269b5aae48ca7a3553792994fe6d24a0868f16e4ec04ca2d49e82ea3d6b19388bf4a9ec14c7da4d722d43888f2c71337994408d52d4e2535b8fb1c43d85948a558697 (by decide +kernel))
    (br 106 (chk 8 8 11 0x41bed1326e618837d89189a249e877529361dc9a87b244777da5d8623a6f0de5920c2171d27a6c5052d36a443f9065ee3a1fcf61743ecbb2d1b522c344cc4aa8244deb79e8616825aa173109b5a84993cdf558e8a78c39dd548b9862a71d20d6b3d8f931161554e34f2c30b7dae420d4a2ab2d4893147498837c7c3fa763ac309d9886f1663a41a943787f8e84bcdcda91448afd5521189aea6f1d21e488a394f879be662635d4de3a5d2ba5551d9b85565b37489b57325 (by decide +kernel))
    (chk 8 8 12 0xb78fccc85836a3d926f23ec309d32883194106499b4de5964c0410cd613cf6379868915d8c86d4664a23c81a08408ee9761ae44494a5c8a526621e6d61ae69a44e7a0e24ce173103dbee62c325e2270b404ca3ec47a3512a5030c9f3387a0230c21a3506b9968c926c2dd4a26e3e0630fc648ccdaa547c6430c9b8c9c447c3da3e8d61825a3c47877519134952f0d647a4c9e3d52a241071f11a6b3f889a3dfe44c99a2426e4f3a8348ea2ecde6207b4b35a4c8f67ae63ab5 (by decide +kernel)))))
    (br 139 (chk 8 8 10 0x10f1a687d3498825e4f87a254a1ff4d3ec4bcdf0f5ccb425e3280887c6492c06b6494959888f30c1d5358cda430c7b9690f9acc4e24ec80d4c3890f4ab0c9ea0333a6b344ba263ec388c344d6e7a5048f3ed0f9283dcb457a1f4109761a241dd4a4bb2453c87cf44789da3edb2d7d9c662d50834e90f4490f1c49eb251e43c3bb241ec649dd4ac34b8beb248d93d99c3e6223c4bd4c9e93ba0a948c97334e82ff21e20c254c77d57b0e9ac5 (by decide +kernel))
    (br 154 (br 98 (chk 7 7 10 0x1e9bc9b1679d881aab0c584ba58502cd08f4d95e20431975861bc9b1922049ac33352f5b1fe09d64ced862324bb0d9b4d089378368ca832541cd3a89618810e60c481619dd2e44c64b4c0a26da098c519dc9286493e029947a9419ab502ea24fec38d892a74465871b051334de1464b4b398a3a761fe360da224fe63a5b0c6193b4bc30cda224ff933191b24b0b3bd8e1f31 (by decide +kernel))
    (chk 8 8 12 0x21699dec1b56f532aac32c60dac9192324ca9930ea70109e2264f1e89104f8984f418f55e4dc6f1dc9b93da985d3babd868904b9a44a9133112e25ce256c35a35131d61869089adc742c6ba2c62c6aa718ecc5360c41691d326026511e4b4928ad9967a1ff3d46c74aa4b4496162274b9bc749e8952ad42459e24448bec48d6d120979da26c30978790f3bbec618c321f418d8b509a28d041b68291898910aa9fd870f7da26622442d48ecc54a04b1d1b5228992b541d52e30c3dad66247c710b21a6832516a25ca561c642823d37852a441b55e13d2f0f61cc52acd (by decide +kernel)))
    (chk 6 8 9 0x14ad509a8ea24554de21efb4756a09bd9eab1d47daab904ed873d7d95310f61d8e9ac513712d85d1d4a24f55a6851d4f85b0e1f25 (by decide +kernel)))))
    (br 139 (br 74 (chk 8 8 13 0xd599ce44f6673519a30c876a8d50a8df67653c975744fd4f87b3662c39abec336629c8d556856d84a0cc4cd172273730a79f9935f2722e787616df5398cb64e19f2d282a587dd7c3251f4b9fcf41935f9f81ce8b5fa3a77319ac4c3ed86336268789f8cda0c4e4f251457d830e670f9884fe26fb43e4a29625c4ba9522c366c6444cc3a08977d92d2273d4c40d2890aaa557b0e72131b394e4bb0e1e30c9e9a443a744ea24a5226528891c47761a5d92c5 (by decide +kernel))
    (chk 7 8 10 0x7dcf41874f7d8fb87c64898cf7da1e2dc274c6c380c9446a3e44e4a266af9946188fa5cf453d5ba5a4b27044d33479bc8994b1fa0ade02cd119406a619b41101a0c7c57a4f199984ec043aa5ca08de14e666789901202d3203137f82793914a4f53a74a688311a7752abc8983b877a6a960229f3b87a5d86c5 (by decide +kernel)))
    (chk 7 11 9 0x4ec6189db0e1f4d0971870fb1a7f3d15aaa8c64ee7ed5192504ad6a93d0c59eb2446a162771f6aab67f13084c2d35aa92d29e25e7f0f0c3a68899eb258afb12d9995d5361628a56d4d93c2eaa3145369f0b8795512e528fb25a4bd27aa91cef0b1130f7672c9338fa6d5b25 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_30 : Certificate (0x8001020002000000000000000000000, 0x2000000000000000000014457ffe800000000000000000000000000) :=
  ⟨(br 128 (br 142 (br 106 (br 99 (chk 7 8 11 0xaf0af8d9139a9fc5093214333afa6c2bf4b92843d742b4de4d90f4b9f88706b37a449b3db4c26d3a4c8910ca37a64f627e40d3a91089cd481a75220dea1439fc43881a1d3ab70da0caa19ea6d1247c5091209b8fc0cb2b706143b1444e968190392cd54b41 (by decide +kernel))
    (chk 7 9 12 0x12f3fa246289b314b2a528e44843a144da5cde4bd923154b4d09b4b8714e84494b552c844ae4224b29aad49a936a547837a6cc962cfc619322644cb0c5aa966acf0de9a83b94a9b1255a8acad6ab35a5844a741cca7a3e874b9c413351979519f9fd9227f1f33c4497e5ad1f2709d47c11f6b9f974b5b264e133259a9fca38a6c7ebe9ba0895d349286f1fe3e24ab547cfda66d (by decide +kernel)))
    (br 100 (chk 8 7 14 0x8943a3c9fb1409a93d0eb53884c9029704f43a158a03093d0a8750821c9e8508742b156e18aa595acc999865983b93b38b0d2e25d6a1dc308da8f0ca1951e4d410d44ee9901b51e28ceeb52ca154aa929e1fc40a62c56181b4de850895bad50e0c2970593b90aa952c0c438da212875981753aa90772693a4384ea068a9713243acd8a06190b14429064789909926a143ba76a6a952d3449d1e0b529452d564e6d8181fd0eb511ec518aa5598c51061b46547a95531b (by decide +kernel))
    (br 127 (chk 7 9 12 0x294c5b9cac4792715bb992b93d054b1b0b1d463212d0b8966e6b1d054a0cd41d041751ea562cae9a51c4c56a2dca69dd4b4f0c5969470a8d8d1e086b93fd2d6a314678cfb1ad447969228c5b1a96832b0a5958b53144c58615fa7cc4c5b9a9683178daa426d17628c50a93165a8ce0c3163213252b1683639589f8a5a8d8c24d9b09978a9177a7cb4448518b4d2c316ef4f58e272b52d0636c7 (by decide +kernel))
    (br 103 (chk 8 8 11 0x1354649a8a18c9b426522b3054a5d122cd134c91b4695e0bab30ba14195a14505532559a4c498a98da3572b50b54488f8c860b0c224592dad51a106a112b93a3c23c214b2778da9a8d3692510639a443a8611b51e4491712795c95224d408f95c6e4f414298c3988324a739a8590ce399142c93d2248a3d42add66256b511234dd4aaa1496a644aca7cb452e5741a9d348191711e23e9703bec9447a2e95830ee25d0ee1dd2b32a665a5cc4948b4f29a24f730e73d59c5c5b836d8d1e08547c9d672ba0c6d52a5 (by decide +kernel))
    (chk 7 9 10 0x535132324648ca5e3e1dc3b98b252374d57a941ed0212f2f4c56a24a25d8a24a7b5fd1e2e2aa972f2a0c94aad4c97cc66a47d172a74d1362fac53bcbc4f517929178dabd4aa90898d8a54663e09e774b49ac649ec6e5eb316b47c4094b5f9284da1c2a49b52a5e5e47c29536136a5a7cbe622d4a51664956a7f16a4954a54931262b53fd3c296d2b58a5a6c7e824cc14b5f5aed34f23f4d8c97f03 (by decide +kernel))))))
    (br 139 (br 106 (chk 7 9 11 0x46a944d6121357da34c534e9f4d14fa5927629352949394acd7dcfc61889a9412f4f7db0e6acf18a66a1234c23ed25054b27928908fb679e4234eea552c52a824fdf72719e14a4e522cfbec4c5369223cc5a7c266a6d2126689129b4722735988872bc3795e9904c9e4e21ac69cfc4d6127956a44f61bc9f835a7682b70879fcd4a6843a756e5066b094490344c09e9d44a1eb70a343b154ac7 (by decide +kernel))
    (chk 7 9 10 0xa508f52d3457d0442465eb7279994d2b6072f1a6296d3a6bfc818bed3d3a2049d13ab39c8aca7659840abeb69db083ba342952e20d3a1029d53b2481c669ac310a12e81a286289ca34ee8cb0ca6a261954d61cf54acd172152113275995d4a1275ba955a33c536b2c51315487b0ee9762a643ecb327436902cd318b312ecd5482829d40a9c6693b1915e7762a958725 (by decide +kernel)))
    (chk 7 9 12 0xbc96d7dc940fb61a359f1b0c54bc8426d398f8c590a4a0893ee9b1f49c53e4e5e4bcbee4b099a9b429b33113038f9310819bc81a6ee2a58d85bcac2dc7395d8c9acce1ec7192506625c81353236cac4791f4ccd444d2b47b244686d47847935332152830e9b312627b1864ca9413a993d8c32654b35628b514b8989ea3e56a566889a9410f4c9cc8ca8e5689cd4316561263154f2ba0b358eff (by decide +kernel))))
    (br 142 (br 146 (chk 7 11 10 0x315350b19a849cdcb512249c8550a9656cf2564d66e4de1e093bbd14accdc5ad2493a6f35a7c2c9589aab66e24447cf6b16ab1c449021b5aa13667b04244896a891142ad67afe9653c1ad222454a4bc36c7e9ad56995f53c9996b9fb0c244489a436afd5a0913499c2aa23ebb3f53efa5152b3e3303 (by decide +kernel))
    (br 140 (br 129 (chk 7 9 12 0x16b9fa0440bfc19e8f2e2a5a78bbd8d530ffb1ad74f9fcd45b94f3797f53d1e08760cd4c513543a945463f53648b315353cfc1de7e8f9bcbf618912be5fd5447ad428441a448fbe88f5ba959f331792d751a2cac545fe282b1c7cbc862ca8de5933f8fd4e4f4d (by decide +kernel))
    (chk 7 10 12 0x4ed2c61a5c99a4e4b86530489439728f1423293aa50a5498ad0aaa509fa6f413054a26c529cd5b5d15a184a152b344dd4b4d85b1c8f843c7c5b84b2a64f43cfc9fb0c398b53894f5bb3e6611f530adbbb3e5621c9bc3c4dd0e8784eb3ce78108799e735694152d740a524d0a871fe7e2de1ecd8589f8a59bc2e9a54c4b67e52c40cf4bb8a5add462e27f7d17156cb433d1f4f9accca795164cae5eb3 (by decide +kernel)))
    (chk 7 10 10 0xb5266295a73d16a2fcff09fa154aa1aa94149c52d442d69aff9e8b5282d50a0cfdab4916a26d4a504a0d35ff3d27e2b6a627b4d7f93f2a2ad6ad54db0306293d5054b6915b4d8189fcb42454a2456f5505289dd4d135da0b15aac724e2958a29493a067a2140e285294a143ab4a8b1592b3 (by decide +kernel))))
    (br 106 (br 74 (chk 7 9 11 0x3265b0b06d32617610aa90f2b6c32d30887b4d22a50c934e2e1930b12764893b26172db0cc43982fd5a4ce1f35859490adaaca606fb22e45e7ea692d43c29da6ad10f6992d6298425aaaab5a691529032564c49152b4c9684bcb62ec564c7c878c59596943e9a31c891895352d908ad25b2b48a96162749fa444ada69708190369ab522a59484e8dab1162aa8394c493898b4ed26d569314ea466b25 (by decide +kernel))
    (chk 8 10 11 0x2b456825ce35594bec85858a76564bcb156c945865e3ec90b166a4ac4d6561134f99d54316b24d6aaa6cdc484c24889f891b4a3e572f929b413a910b720d3b3144889112112515288914a3daecb4506264ac87c4e6281a758a132cd2162456e21691226246ab351ecc44cd2baa8778585bcb496ca63e09138cd41254cb36670b7d9ec8185b9c53139847d6e730f30348a2443865224c20dad30895b86f26b2505f1f699cc8f91f5ba4b0348a955ac7 (by decide +kernel)))
    (br 102 (chk 7 8 12 0x2324661e2c4a5568b12947dc3d8e163198b8b10ad52d865621e093369fd5a25aad63beca09423ec11526b3155a6cc431c42aceaea118e284c7368438933f95566ad58c666a2c49bc3cb181dcf6b15682aab430e6ea7c3d673513716f4d26f3556c0c4081fd43591261fd433558cae4b0b0ad8194195881cd4628c22833550a9632ff (by decide +kernel))
    (br 98 (chk 7 8 12 0x5b92d0e641a5b0f25aad9ac2cff15d2b4ae92b2b6424ae832d14115aa13063209fd761e56c665e30493944879829d2b64b358590f4ad2d0c785850ab6060e6c797cd5fea503dcb6568184293a56c640e659dbe332f0978c850a965623c3b92f39a5d672d8588190a4e8a156c644c5862c271226874b8a1528b50f243a5d672d05d4d6620e2c34b8a15289712156a1c42c3c4294a8f59cf62ec9 (by decide +kernel))
    (chk 7 8 11 0xb30204db19649198fc5ca09194ac64cc62e15a95b3c4a95ac959c9c2b5191674d859334ac43ab43b90e47d5a2948115e10275439c632c98ba5c2c55a16e2c66aad5992140cb1067b0d670f1625995996cac598b318e43d66b74c8c71670f25628433a4566cf528989b4aaa6295206439350993f8fb254df6d39b1c0c3570c34f3f8cf0ca7f26e33cce7321e6ab358ab61725 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_31 : Certificate (0x4008001000822000000000000000000000, 0x2000000000000000000000007ffe820000000000000000000000000) :=
  ⟨(br 97 (br 126 (chk 7 9 10 0x1dc12311a98f9afa0c3b95f0ea3bd4c4aa1f4b8da2c2457a8584c9948d94b85a866a2549f2aa4c6968388a143269242d11998326932721692cfdf61278dd4c9fc2c9fc4626671352662038fa9c4636444a98ff177d94b0a12452a2849164d4c4887f9ac5c63ea6095214919cd2d27b5c46267b (by decide +kernel))
    (br 76 (chk 7 8 10 0x20c9f22c1064d3493180aa43ec8edac4194419caa815491d42b1409e6b22ed6089c9d06c510a49d2242d626533a748291220cca1ec4fa143da2d2a51c2148b3ddac44c13e8599dae6e4744590b13a78fd8b111921ecc923b351fa1e4443bc744a91d11d4291677152429ed8a3fb58195528315288a5498ad6116898888b1cb16271b (by decide +kernel))
    (chk 7 10 12 0x2444482a7018293522bd13620d12c50c9147324d24f54869325161a522952c6a9839d8cb1268aa99c1de6a3f858b118a2a5425d0774dc9a19626818e820ac54d1815ad425d8289b0a41753b13099d1e6f1d01953a3f9ba3a4668ec505d1453a3d8318ba95bea0c4a841c5c53d523fbea445e8730cd3498d2a24b4b17b370cd4ded71962a7e2285 (by decide +kernel))))
    (br 102 (br 136 (br 125 (chk 6 7 9 0x1590f64c6a651e678b1472be4068f333d94785a6c40935348ad1b90b1a50b4f1014d864d1c92d7d161ec1ed37010693fab455d5a4d52ac9b29350959ab26a622c4d93126747459ee1713 (by decide +kernel))
    (chk 8 8 12 0x3f52753c52e4e4769f0b24e1ce9e2b47b0f9a5a3e2626f0128f1328f0b9282153e9511e4a8e642d0aad12242af4488913ab26666115f5ba6e4c44de3b338d8afc741a5064a8852be1a56e830d23da54e71b0f68d96e19c23665288baad0d220ccab71bc2e9e06508e8dccb535b8b71ecf98bd2c2631d0ba1dca2ada582468a65255935f0c5d7c8bd4e5a04b32adc34c945b8f67cc5e962f03293d6e32496e24f651c628279956f5f8e81847f7f0611fd7c13ccab785cce268b (by decide +kernel)))
    (chk 8 9 11 0x69116f91131138599542c908342c2889a6288ed44ca45c971345adc50a160a932942cf94829ddc81256cf8e891226b742d7a2a4a887dd44ca62a047d85d0fba8a04ca910654884fc8b2b053a7c2d02b782c944f9015e8ad2dd9217b2549c9c94b64d3e1629eb9c2c43e4a52e031710a2675f5ba2626e92cc4a88c998cce9e8b8e90124e4044fa172540a8445822d52811474d82ed44ca9147e160a15b310b79c8b756e0453d1e31493a555b177cc6c0958089548af4508a4995222453ec98b819d22bd2521171350b26160ad89a133105bd2c89d24ca4aa45f2fd (by decide +kernel)))
    (br 77 (chk 8 9 14 0xfd3ac2c6292b1110a05ed568f138895f4acafc4df217a8529e13e267b07962a3c31472678585894f8ed1c4468e28f4b23a1d48519442a5663739b8b723c4a8691ec9e9111124eb7b999e9f0b29c947e90103acccf69504f3d84a9d59f13888a8b0423ee725828afc9c4449e444ce11342af51f3385bec23ab74e849ed725091b5c4df30919e2861621433c2c204655488129693adcf2f90a39364e40440c755305628850ce19c1e91133c4c9aa23313daa52a99 (by decide +kernel))
    (br 72 (br 137 (chk 8 8 12 0x7f028ddcbafd24a1165d07ba596dfa8f0fe39add7b171162547dd4c449fd7a1127509e569945684f09e5754c4e90b1d32a656f110451fc3aa3c34add124241948ac105532a6408a730453f8511251b914e665a5add3a1a44ca125512744834d2d272ac9441a4e1a449914fe07328a2ca5a656e6556854d7c1165556927478dd2af910609f2504f92ddc2b64a3b4788518417a619293cf62f415a61a399c930ad184ce8317a2152a16ead254ce7b9987b047cce222864a4f0675683d8feaa266bd14f1f89317a61bbcd49f390f633aa5170b (by decide +kernel))
    (br 147 (chk 8 8 12 0x13258c2c399f64c88ba166b125239cca61f2650baa11097cbf432a64ce1941b909279cc0dce6849fd6e9d11e1cc0bafd2287ea4a453f9ec0fe691ba3c4948a2eadd12bd202544b19284cade220cf370ce2656e8307920d1e2f423ac4fe2bf0326251eef7333c96165dd0914b8b839af8a5c5e5620d6557e17257cab441454834a148f1b398829f2550f93eebe215527310a9f3390b111a38b642c88d1c9e530a620b2b2d91107dd1e4b052784d33a1442c9e3f4aa9f3d85b07d829d2e664f858f92aa7c8888891cea2a22a33329c143a82f4b1b98e49e14ccf0b92d1c1d4a624b2b2dc5d1e95 (by decide +kernel))
    (chk 7 8 10 0x26a1654070b4b7ec5c8590b2a8733f91146d3240c889cc08b92d3e9653c52e4b2b398dd6e23cb71258588f222853f82ab25229a56e895e93708a2a93526b1b7c9fc2972512534a169e045348ba83133a7c94e6b71252991181c2d5b1d (by decide +kernel))))
    (chk 5 7 8 0x4eab412599ab59e95c7449d1215acf89be4202b77e840495be4c9a5bf62717 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_32 : Certificate (0x4008001001802000000000000000000000, 0x2000000000000000000000007ffe820020000000000000000000000) :=
  ⟨(br 129 (br 92 (chk 5 7 8 0x12724f3b08d8e8a788ab442a52858b70db550b73690a46ca61206b4692729445f6d5 (by decide +kernel))
    (br 72 (chk 7 7 12 0x2729906d9286f44ca714e2af35589b5fead25288829eaaff0892ab2419d92a1099898239cd4e0671ceaaa740ade6a1430b928a7ce453c649994eff10216b1f7872796b10763339b41ac672aa7e732782a74849421379a99c4251133d7d36496161bc164ce9b2353e3ec2de9b0909b2dcae09b4c8e6154b73790c6b93846cee12651f684811ea305348fb64a24dad5 (by decide +kernel))
    (chk 8 8 11 0x18a19d1b5720a213550ee234cf4d93859e734d95e4c4458a4d4c54cc4c62863314853396ea70896294d4dd1a4acde2569d14d9584151d95c9ed68513a2763ab75393b2b446b5420d3a495334ed9e554896ac7453bfe12731fe4c8994184ee0b1b1621a50a3fd1a6711a4143787353c7502b74e8496bf1d11da5c2c23cd20d2834094d0cf3b4f8810e6b78ec14538a6a3c4cd5e6e2348f16ea79594f14f4d227578ebfd8a2dc89c443691142885236a6d2c9f1d12b33882a24998ec2c8888d59612214fb2286d23b354ccedaa9b (by decide +kernel))))
    (br 137 (br 99 (chk 7 7 10 0x33a444eb248ba6a52c831353287fa5a453a2349287f42e6a9156899276831328d27246c41c96973562be42668d28e2369f359c89a8fdb5a9eaa1cd571221cc774450a53a5bfc20d1a2843fa6409e13d8a6141a355e19414e858d9fcb18671fe72a5c2d224fc15e36554a794f1133cec7d8a5939b4c6c674c88328452d0639a4419df68529d1d36d5 (by decide +kernel))
    (chk 8 9 13 0x2644787b0f652c613ca6d32c51069d15e07927d2d361cc88906af8b8556573584a349c98a3147f829cd54241a355e11d5b85569f3921220e4b4b9acfc9ca962128d30cad362b4d522e4f4886306ad554e4ee132b13a245ab17399b44750a0e74b22ea98dc511fe84d54c99a818d1a9b2224963a06aa71166a73448ff273110d2133352368af90851cd36136853c8af46c758a8122211795be68a2bc508ff449ce6a4d48d08d7c88d7f87fa359e7323a2151ab9568fd1559ccd44d5f23f49ca97357f9351f325679cd3a2248d14222ec94c8994251aaf053c4517939177eae5aa77 (by decide +kernel)))
    (br 125 (chk 7 7 10 0x125092c14428d520a8d3986f235469f93a441bdaa51e0a29d263544f89f49e4b0b13f052164055f4fc46669b20a2358aaf039c151a1511b49b39a4451a2413cc62229b39a35aa127398cf3313993ced02b9 (by decide +kernel))
    (br 133 (chk 8 8 13 0xa310227caf26ebb3708127d368316e5194b9384ea050628c24d1f7312246847b15028357905272815cc5c59caf145298479bc7fa4e531da4696544215fe0766f93a44468ff2a31142a3606f33885299053142851a8521a7d1e9b089358c5378c540abe6e13b2710a33a6c1858aaf41905205733316353d3a56856cee9642856a0c8113a9f938852b5720f61ec8533b1c62a7c1b56e9318a06d8ec6d0206d8db153e834d8a308324d226d3155f25 (by decide +kernel))
    (chk 8 9 13 0x21526c708108a734eadc41535299064ca344186a9e41bcaa46a0c9e3f45ba57251fa92939524a4c96e71739820d4e9d4088d13a46a8d3f270d5102c50856aa9d3e51c9f0c54fa8f0524e0c59ac9676f9040d7c9e0d54fc744158a6a8f993cee4b7341846d9c4eece29a9bdae57270b2810d51aa8514f838eb1d2608523479afa7c2353e10c53d674cd444454f81429050a3c16ce9ba7e731d99a6c07710663986733320317829391032508d80863a3507170818bbe58a495172ab391272709111b174188331441a34aa9b672c711a4c9ddaaaf11a27c8d216221de0a20cfd0852cc9c8d11245dfa1bd3646a7daab9 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_33 : Certificate (0x4008001080802000000000000000000000, 0x2000000000000000000000007ffe821020000000000000000000000) :=
  ⟨(br 102 (br 136 (chk 8 7 13 0x7b4a9322643da56fb2d0833dccc45ee64041536b3b937376194f0aba7e6e9b11e7e839a7d377399c6c22d6e4fd190ee4190a8dcdd864744288b26f1b3cd1412a7b2b51db391b9bd449f885264ee0eb190f31d12a2dd06c945d3e670b0834585ba0d5a27c28b0b3ca55323260a1873f11e49d07330832555b4f8cc0c498399ed2a25532139a8cec3bd7c99cfc5fe2e99d3e5a2cb4709954a174f2673f9bc4c4d899459392b53a4fc45d3c4ce2644d2aad8588588f274999a88f54c4c1ed1942cde13b398a91ce267b2670b9aa5592fb (by decide +kernel))
    (br 80 (chk 7 8 10 0x21458d5293882a7d0243c89c2c40cfe21537290da22caa2562ea7d0b1d4cc9442d0a42d322a44ac2d9222c4d93722caa43c6f42a663a10c54a2c8585340a160b1b019e6a9531895859360cf350df0b0fb3389cc4c4fe2667859dc25735318c34da7d0a24d0b2170303919e6b133f8819fc4766a33c2d16d5 (by decide +kernel))
    (chk 8 8 14 0xe6ad4a8ad014e169556b247cbf4f2255521e43a849993654d49abf4f2954c827cf21e43f4f3354aa64136794c8957ebe48590a4c93512932bf49ac2d2ad53085ba7424ab74e9944c9250c9494aa834fab4354eab928cc420b0b5c842a6a9512baaae421ea9414cb61928b742c1e50a2152b3509a21739292855cc144a9614cbe6368116e2ab1d09b8dc150a3f47e9b41fcda9327d5a11b64adc3f52532a0a8f54849dfad51276a8a98dbe52b01 (by decide +kernel))))
    (br 97 (br 106 (chk 7 7 10 0x404ba8d0ce8b09baa8833091d24f0588a148e83fc4c4dc6c80884c0493a2731be861067429965239a386124e46c066a9912a0f68d0de33c2d1649c4dca419d3e4dc4de72554686726e98c76165d067859bc22d1d2c913338674fcd50aa1 (by decide +kernel))
    (chk 8 8 12 0x9a9947f8ff5080e50b37202137428dd425d8d82270f9aa026510ab97ea3451ca646e024049d88b91df6730baa68ff446424f3d91b1114ec767b4582c4e7350b17e9058d93c858f6830c69f42881234750f63788b0867b2221be6f3180aa5469509ac3e62194b109f20ca61526533c4422d421cd2a2853122313278b109534c448d0ce1171d37a86da4c4a9e048b16298c3ccb1b4289f26a6d04299d16654c86f1d42052a33bfc08b50c95118e995469d (by decide +kernel)))
    (br 92 (br 66 (chk 8 7 12 0x8334962fd02b6ca6988a5422c8791180a549e43c319373795b5442d621173316f0f13656616fb6aa8445daa1fe53e368b9b88115a6ac5c35657297da341a6222555a2dc4d96e8583a93e222d6a8b124f117e8b1162fd0eed5216222fb6a93b216fb58a547a216b10de45b554240c35652fb1427ea2d1b5521642e4e4cc93c0e22059a7cce3622ca492753ca62a5f60ef4f45c6d1a22c3b90b45d3c37c9dab05 (by decide +kernel))
    (chk 7 7 10 0x7f07345adcfd2522c62223488892c14548df113489cc2c3fcc2fd58a2d1e9523a1d4eead1f64691740c89a16613b8236764f12ba788304693cea939dce44a91a2dc8d8d9cc3691a53e164248d5bc0d16d5 (by decide +kernel)))
    (chk 8 8 12 0x950ee8325614e6e8b1161378888ca56728b51d3c568a32befd2b66e252afcdc6495b55252fd064dcebe0ee752728b116859bc452b3307756885216a31559d8a31930599c452b030854483bc2d5a53c4b55229f2b85a8d2a0c69d07799c2c4aaa62245c6485495b650ea3bd1623337ec4c5b84696e83998a30a94ac443bbf457d466f1924e69e2a4b5ce677178992553c5dc4696f5f41ccc496ab3b2662c55afb1f23e55a16b9bbe5fa0eead6ac4e12731011069f11d6aa850a44432a640e6694281624f878733accc2649f133da555210b3ee22532571b2660ea819282ca047389add3a9b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_34 : Certificate (0x4018001000802000000000000000000000, 0x2000000000000000000000007ffe8a1020000000000000000000000) :=
  ⟨(br 137 (br 170 (chk 8 8 12 0x2b43256e3355b3911e2a8ca0c98f9ed2a56c44d515a3555e2b59b5d08b9c856adc95bf4e60613faf53626ad52b41b4fd6ace5220c2950fd6a8a4a6ad5bca459aa71296ac242452a2444fc5e98672955195f0a922252ea6914a89ca55471f7e89a86988a541849551916a10659c88dde59a26caf84acd6a71bc0a45aac31364889cc2cea2c4589d4045bcd5cd5c0a457a26a85ce48593511f0b9c953611521473b27f5f9ae042d8b4d2e17114a87eac45babe85a455b25 (by decide +kernel))
    (br 165 (br 40 (chk 8 8 14 0x545023348da2a6a990a1216655b96d11a42c48dac7faee2ded68b56d3e6b39032a2c990ca234449e57a7ba282a2b4a44aa22d3a668ad13a6546a666a1fc2759b170a93db0d8b1126e1228d0489fccab70c95e8732451a7ba28ad0ca910c9afc266a1925c67a2a73749e92a113d64c44a9a1261cc58afd1625f52208b4899422e6a95add3a1314453247c758a09d4592722adc11249d069d279555b251324e49ccd4d266856992892128d0cd9aa66620c34da248d888c90fe9b5093542c4c95a06f4c994c22b46566a2c137a99be9242d176385bb34ad16e7e91b4945e0522d5 (by decide +kernel))
    (br 157 (chk 7 7 11 0x1354ab24255168d11a255939712a859927909526a7918b178883aa851d92a3c26d428e8790c54d61e6126b5323636314809e45aeea276da28b371129d808329129d8ea362299177122a19a892c46160f2cd07b459cd8a181b5aea9108b9b9cd1aad2da264496730b498929e498a2e8d888a7a851111a53d4298c3d019a898c2c47b1592d5 (by decide +kernel))
    (br 27 (br 19 (chk 6 7 10 0x9533448ab44dc48bf6a64d4fd7f8ff0da22cf291568488839ad4c6188348c2daa0cd3c83a96d229322c16d9a77b594c4a91a13545d7d53c0892a455a20c4a91ab14cc6c22d06116ff368c6b7 (by decide +kernel))
    (br 26 (chk 7 8 11 0x16518b59111a7cd430eb293c2c4f53988862ce48089988cde3a26448ade6b6b11129ead2db1b088b2516b79a85b9322651a8590964a2e635f0917eaca3f64e61c64d5c47d6492dae73171171278bd4d1e57c328af99622cd22e92a456f3f2a242e9e42cc58b8914e495cd4424f24251b317e9394a49ae049a9359cc0446a72abcc5aa11e651623ccc4478953c86f2dcd532a464b77 (by decide +kernel))
    (chk 8 8 12 0x23c8108f8ba0c569175b9cc194919a89156ac422e534a829a544d995321026513aa15b98c9a8b2cac61cc5faff14f9a98a3156e5c45c67b2b056d658b3125642663357e92723a4889156ac49ca3b319289ac0426b6b8098dab770ae3351e0cd32942635bcfc32491af8418fe910c545a2e18a2b7f9cd5a22c2b67aa11fe2749b31a35323fd170569547e8b4789b116730b5a451627a9ca462ed50c945b1f355b892a448baa68f9f9391ff3113a4c53512325569aa3f05b3252249a3c2369e123097e89b11673628a1212916a845a449ca3b3192adeee89 (by decide +kernel))))
    (chk 5 8 7 0x23b374d40e6fd8bcac2456e1bc54efe7f47cfc54d6b2dd260915696ca9c6cde54c31adcfe27 (by decide +kernel)))))
    (br 155 (chk 8 7 11 0x13242e720a798d65fa11d37b1cb594faf9519da2e22c5292545322bf5188848d7ca4dadfb3511693a16576765751b49ebed52564453530c22d1e272c3519bea6222a323b57afcfc4d6c64a6ba09194d4e4e314a7aa624f53b5b54112c52a69561a8e7230c4c9453273932727a799c08b62c76722729993dac224246a69561a8e225ac2568b2227fa64ce4e6d6cd2124acb1d4ed6917e829f5166a2c5459b3b1350ca8bb5b0e3627 (by decide +kernel))
    (chk 8 9 11 0x2125156f310fda28b78dcd49aa224d5faa91aa2a67615b530b78bc444a845cdeb748b566209fc4516ad1aa29e22959ab348d848c6d860917eb0d099f8a29cc3f6923567a4456ba2a8e2f271531934f9a98a22c6688b4ed3c95aa6c55b9350c59c8c31394ce3c5854eb79ad4c4e55153d324589ae1d8fa9cee360679fcd44f5394d5321ed1b61d4dfa0cd15d8fbf67a2dcfd9cd4c22e733b27e9d939192b1e069e584cd091538489fd8781a9cd5ab0f (by decide +kernel)))))
    (br 141 (br 97 (chk 8 8 12 0x4c488cec3f85ea444ed22953dd9c0873733a7c03d62a544aa45aa1361fc9b48b56aa0991eea7352622a4959a891222991227ba580fe6b6309d33b264f677ea0c4c84caa60228d3e27c4a8957e9bc54c5ae962aa95a9d9dfa7348818aa74fdaca34081a55e4c84f26d22d504b62f4b54ecefd4180c931696aacef2f5304f13988c5e9626423a44489354a8832555355a98669592564e96848a54c526e964d153559dd9c25522404955492d14b62cec9a12aa9aad3cf653 (by decide +kernel))
    (br 102 (chk 7 8 10 0x9bd7c7ec5c62855602655b8fd12235602b78b848add4f530c53f66e556762dea62165545b8b76ae06be8b077afd8c98a8a314b79c8aaadc4b4f299b38548d5af9555ba2f0353a7a0ca9843cf295136122655ba9ed64ecb9c2c55616106435bd4e9e2b5010de53d272173ba5a562e93 (by decide +kernel))
    (br 87 (chk 7 7 11 0x8f10b9c91e3dd4c26d0b4aa6424d224dc6ad3d061aa830551329b4aa4c45a8e7606f3da0c30830b1ec6b9a8ebf251271063dced0f2764cd2ec61ec9511e122a31395f3da0ea64c49912a1928f11a629ed0753a7811e93a0ecf531064c9476395848b249912a12bbca35068f11a48932234254df275189ee717 (by decide +kernel))
    (chk 8 8 14 0x2648326a4c8ad235062de9e4f0994691714b9ad9e765469f3917aa9117519731164e62ea9d3d6e29d2516e1b4c09164b35569cc28e02235062bf6315f8f864cb4c6ce4a690e9e2de575353880a4c20c4ecde5b9cee7674ac7e89551a7e4a09d808ad538a615a9506e0957e8dcdf9f4184ca4c65e726365a5308f4a90549a0e9e25b930569338d96e7e57530a7ce60a4ae976316e255052c8156920dce6951fa830275073982e04de0e64189537ab48f588c6aa2acced2da5dce2f2701b5ab254f95f1ab2524e7ea64354b71aa5b9ce4b7341895c9ca7c2c478954cced269b (by decide +kernel)))))
    (br 133 (chk 8 9 11 0x26ecd0ff9babc314b9a6c9c9312232d56b350615a93272ff9ba646a8cd24532254ad4796e5344159b3922258e7327066d860b2b29a3fc6a96ecd9c93995a2d074f167a4896d26fe58d05a68d525458e0a839c87b66883041b56e68f2c663d2aa357c5c23d2a19d5a1ec67b18812dd265244d6578358d4624d632561eec7274d8611aa14b40dcd1e8327249e56a357c942053e13b4b419226a89cc944c81966e8b48b544d65222339132106cd48b566e1fc3f876911634e9328393dfcce0919f94993a541932788a4a9ccdd46c3 (by decide +kernel))
    (chk 7 10 9 0x2f447d929517a22d2b2d027a5592aae5c52eee13a4adad0209d8ed2c9acb6229909ba464e4441fe3e93b24f64d41ed2218c99244ff1f0993f8324cf5f0e61d4ce9f48c9ed6d50a9b990512a27295548bd35d54256ab3f8f82849192c142550196d9c0dd3e2226f2f4c64444f3706f3a87313f11448378c69540dce4ea3 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_35 : Certificate (0x4008001000802000100000000000000000, 0x2000000000000000000000017ffe8a1020000000000000000000000) :=
  ⟨(br 159 (br 97 (chk 7 7 10 0x1fc50a14193131851626c7f489550eea109128a0a0eec550974629bd0ad52762442a78b89a2e7a244899fc48a2c4896c45b25ab1120a18c7f3163a41448c2c898c58e8349529182cf41ecea324eea19c87b173899133d8952a5233d888851229f206649fc47606147429d4b0b261603b93d8c324c7133d9ddaaa3 (by decide +kernel))
    (br 77 (chk 7 7 10 0x17a34c449906d3f853c450ad511109e21c2e6608d30c4437b5458d7a7f899ec378991bc37c45aa4cc5864a44488c96ab038291113237b56168f11142e06173330c61bc858ca31a1437a457b13037a4448c148a088cee3a6f4e89985c0c9eb7 (by decide +kernel))
    (chk 8 10 13 0x54a0c4945866a85bf430c457a09e4591c5697a7f6ac4c5ea225484d5016a90188966061252b29abf62e8585988af416c7f5e94b22efd17711c2d16d589a3c8ea16549110692ab54b2a307622d0624b1d15588884d56573b20a8490553c9e0622ebd1174957a1113293c4963a6f4e88580749c976f31d6493daa8b2aa24b5f44606445533389adc8882362711568accc42bf133fa6f116a892c4d0b11b110fb88c148191a51c89c5dfa22f1329afb93837a2c22e22750869185b551e4444461610a0dcba7f222fdaeb5546414355218e95557e2313098dddaa1b46a9be6623448b556d8bc2d6eb9 (by decide +kernel))))
    (br 166 (br 97 (chk 8 9 11 0x1dc1cd529106334a7c4060a2148b88a64155220ef2707f53dad324446a8829226f446aa830918293d88bed0b1b06b24ea7c1422e3e23f6b828b3c9eab3b2a6fb88822e666f325aa20c3f90a3b935123278bbee367b0ea1a4fe3551b26f0b3b87542c4fcecd613f0b13e1531f8084fa166f3323e1dc3a9ae661ae17397f8549ac549cd2222c2a63e2a6ab3308d8086392863153559d9ac62a4e1ab638bbecf6a3 (by decide +kernel))
    (br 133 (chk 7 8 12 0x31440d174f2aa629554a88b2aaa39bccc5e93218f333d9271330329e3b088d3c184877399cdd25478995ba6c4788b5191117a8f24ca33a87eb1408d1b9858aa341abc428a90d285419832564acdf63928857d8fb468d5116ad10624c8345adeeeb91465555a3ec22d5a4cd2b718897128c1a5469d8288f2dc5ba4c819f61ec8f2de67715e8b72aa4ac9c1a56e49af422d6e116931266f1fae5aa91 (by decide +kernel))
    (br 129 (chk 7 7 12 0x2dc4f8a316e9d3560a444648ad35435a7e4e5524e356be479fc28aa4958b9ccc9596b99e2c958c999ddce614f2b14f5308337d7e4e14eb6d9e76b78ea445b91d0998eade2223a479555bc444463648453933675b8aba9f9347c16769b0d21328f14f192a91a0d28b265462673714b99c76222b40c72ba5848da66a2f32baaa9c39a34938a5cacbfccd060e76b10b4b53c756eff (by decide +kernel))
    (chk 8 8 13 0x36b5441b2447992af28a5151a49c8d6aae423572578af1164686b5eae6a71109136935a288f5482369f1911aa9152273016aa15721722e6a681306106b9a9c4429ea66aa464f0504456e735e85b9b5aa0e6b70795bab4404dad537888d55054288d2a445c443262e264de81578215253788b419fc26632479b99ccde53c56a56133af8d6e6a59cd16b710aa9488bd17ad50e617a934296ea70516aa65371d1aa17a7b1aaa3b188f202c95786f2328508d9ccded55c842ae4c98889511e22ea39ccec53e36214a395ae453925578a3485721aa7328c9f48c9e0afb (by decide +kernel)))))
    (br 106 (br 133 (chk 6 7 10 0x7f1f685051cc9afc4d4604745a8ccac30552274b458569865a46ae48985ba4c23ccb131534ce265d12653d061073389d2c898a3a5b139d8369bd720fe96614591326d2a91 (by decide +kernel))
    (chk 8 8 10 0xb9055b1851df572fb048d8df6142858d8c91519d9ecc6c324e28e51ec7277d8b718a93b265b131461926399841936550a750a1414285afcde3622c4ddb44d8b716e92d2d224f28e1ec92d8e96649cc289534cd5d2963bd8c3b84f3750a16271d04b537a998e661065508561a9f4b2aea7822e674fafcdcfd8d8a388dafae4c97d831e96830a3bf516b907baf8adb48ca296316a7399696caf845d65536195f99cdc458328aab748b262711 (by decide +kernel)))
    (chk 8 9 12 0x28458cc72746c6182b64b4bbb8c33f51b0b226ff048a7e4e18aaf30e16154ad25451986c516e226555692aff0b72a95a28c51abd8a13b48dc52b0b9cb248c98632489b0d8a30ca58afb0e2630d3256cd464857d171361b163609bbbc0c48a2c5180772edb50aa126a9d4cb0e4b1d09d15ab94589dce452d579ba7d1d103a589ad2e3b1309f18d3218a8f0d2629845b8afd155d89a2c4198a5765a99b8c2dfe2165509145893a8cb71463195f52d53899566a9d15e22ce6c5216116551ed229564953167a5aa689a144283fcc7372a7136293b54ca7cdd2aa30c9629ed8711 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_36 : Certificate (0x4008001000802000000000000000000000, 0x2000000000000000000000017ffe8a1020000100000000000000000) :=
  ⟨(br 61 (br 166 (br 97 (br 125 (chk 6 7 7 0x234bd1aa122d54457a5910a2051a192552141d50a774cb140af17399174291149c93b2446c9e9b163939279d91d2295 (by decide +kernel))
    (chk 8 9 11 0x9fd4c4750a2225721e43e7e4f4d8911aa215465935dac0ecee6a84aaa516879691ab5541488a0b7b92d3c4e6964155593939302ae91d9fccc8ed550fa78aa8a382c9449d92d513611a5155d4ac060a2eabd2dac0aea95aac463f3b0b5a56a61176b09da572f538884452aa92229b1362154e235065acc91535ee77114ad542c4c542925939369e3148085957a342ca9c2236b5486489a4f117218b127aa4aa91d22951222931d40837a22914aa6c0aa594685490436a452a26b177ea0ecf1b (by decide +kernel)))
    (chk 8 8 12 0x4ec2155215283afd3c25620a47b1c5d2a254929ad464942560b1741c9c244e624f258285ae571d99a6c146996a8a5c757a44480c5c488912362ed52c88b8414da8347aa420d021370109e8330a358aaf2c64acaaa566624a6b2aa7fcac9384964e95aa94c494d6105379337fcad2aa31525689d827cee2e2aab192c9d2a834889929e4ae4a67257334d80611be675558b54234ea23c30a3506c557c2c938a7162959981054ee2e474a8ad0861348e9551892c2c192554aa7e6727489270914ac148893b8284aa4b3b85ccd3624ebd10146b155efb (by decide +kernel)))
    (br 152 (br 137 (br 144 (chk 4 7 6 0xc9afb546aa6cff1aa3561f1d (by decide +kernel))
    (br 66 (chk 6 7 9 0x88d1c3284fe6aa122849e8e9ac5ec6d51424d89548c2c3f40ef63a3cd5aa26afd7fc3c629570eeb1c75aa08baf96e221fa5b7f866a2c446be25429b3517330ee45c96174b (by decide +kernel))
    (chk 8 7 11 0x9910b44448932c966899222495118e91164d2d8aa91353288d2444c9942165d48a85aa24465085975aa64a859a14b85a44649472ff5357c1deff4b85b355a8b132325420eac924a2bf6166c2d5a15a2b522b727e5644963b5fa5cd4196be54ca9cb54b48848ab428f6130a859b0b6a864a232d22215450932cd8ed2d8a25b0b32461a1623b3944592c554885cfc46e6b0f15da983159311abcb47f8889cc9ab35aa222c517588aa453b35935f237512161cca5cd5aa57d5702ba46f33f88a6d2b3b (by decide +kernel))))
    (br 125 (chk 6 8 9 0x24a46e6a9502654ecd25593110fd3349b4a91192c2c6488d19258a56c60aa0e52b2748895116254fd39d4c10a48a5617336684a68e12b0b88ccd3607b272144d8b1a849142a5586d5 (by decide +kernel))
    (chk 8 7 11 0xc91ab1724b1d2a611ac52563251e97110652565a8bcec314f22dca995757e773330e221e62f1b099a542549993a0d9a15393c6c51c949292a52e4f334892511d51e4a444b7419110856a88588d1d2b334dc2c09554b262209564c4454c96524b50f4a67609520ea71145c0b76692ac9889e63623a45c944da542769527226e3b25a594c4aa8c335324fcaf04da549e494ef33a59178ca0e174f22e1921473b6acb415f531ab3396a0e172b (by decide +kernel))))
    (br 97 (chk 7 9 13 0x4148ea0b3b1172b9177da548ec4c94882ac40772099c9c99a3942a866a123350cea8c75021224151d62a85472502c4ea12a5748d8df64d458551afd1e26fd10547424e9564ced1390913254476263f52a8522d422f4a12522524f4da5522d50c9b394b5563e19a4894f25b3b4ab246694f1d9989ccec9d845d4efb5505724b47bfd2e2648491325f711 (by decide +kernel))
    (chk 8 9 13 0x1920556a8ec47b1c9c9b25a20325096c04c99dc4666cd0d5418a12548ba0e4e205334d8949fa4ee23332c6a7a668366c2c80939649010fe9c850bf4b780b562e08b10ad550ce6163f445af4a592d51ec30b0674a899255522c32d45b2622062e4e76af89de4c476675f90c444463a23b119994b3ec88ccf1f0b4d8554de192b745b542c82dca6fd0ff3524b635687e9552a3f47ea4f470b2b71639ca5a404b1ad339a5cd5ab1725a9393516599d25fa5fd551696a96d9a85d6a76196c5c4b5aa554d5ac8a108b6a9666afb9cc2c56842d444a95357d7b350fe5b1f64b6670b2cc452313 (by decide +kernel)))))
    (br 159 (br 106 (chk 8 9 13 0x1e4808f28d0959090580a64194ceb10b71851e40cfb29d1a16e85c4c2582731337a3e166116f03459511630b2350ab9014592ad13730a543f92a99988ad1929580b345c89928846974c21728d116990992e7262154f2133b0c184588bb0b8990b419130af0b49810cdefbb5861885c4cc342ce41729b14efb61c9c26d86cd0b94683786f328ec37a54838583acec4a6be859bc256a2586af354dc0cce0df03226fd13237a6c8190329e819be9a2a30399c2d1e4c414d7289c2c2b64a326124949293b41ab420d16b9a8c0d6e91 (by decide +kernel))
    (chk 7 10 10 0xce9108f44d42c91f609e672763a10a9b0cecd1422442aa866ac30694899a8f82c94668404d28f898fb61824e4e89a444683bac42452b352eb0c99a4e3ed29668c94a483133a3c4d866723e16fd065819316689d284cd15106ea7938c6d9e76918292715599c4c6697252e260b9a9d3e333913215a83489335cd3616b7 (by decide +kernel)))
    (br 106 (chk 8 9 11 0x2648f064a456e2bea9c6c92d2e6b131537d91e51cb1aa6a3a3c24592b70b7648c9d1ebf5789c5c458953384a9d437a451b1f72b7e93708399848ce51747122418ee1949145d2cae88b11733a395f13b9cd249bd1f2667047a5ade26051d2b2d3088b28ae41479b9852a126954cabc37992192430de831c88991d169147c2ca3885a549149e6e424a8c969615e95a3d570af4c9942b53251092d2e162af4710b66ade6691b489b1164b2449aa54a596e52d4755cb748ae51a2b466a646199a9524e1c8cd5ba459329 (by decide +kernel))
    (chk 8 9 12 0x3344d4652a6196bf1b4cb0c5b8cd15e2559a8f8d8fb46d871709f4a9262455a10649a4413f35a5848ac4418ee5da3b0dfa2440cac313619587934cc944a9354cc4586546d1d86fd3391e3349112a9904fa366a297250c341a6f3558bf448a3e3624c9913a4ca6c8b8a786f4290d065962609a995325a63b4b92a443aa4a0918ca1448c963ab95bc2c8e864a56165762608ba592b10b458236577753d2e074d5b84994b51d8602352b7fa5ca6670b1511874b9ac4dfaff (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_37 : Certificate (0x200108001000802000000000000000000000, 0x2000000000000000000004007ffe820000000000000000000000000) :=
  ⟨(br 124 (br 102 (chk 7 8 10 0x62cc453d314acb44c52a44d1b450955482547ea94588d296b3283038ba3c53ca9ce65a2768a12345a358a08b499676b2564ac49d3e73171279cc8e0ab70479166514e459e58a2de5aad05946a3e2542ca36aa2dc8d16e4a94146d56620b72c8e29d0794da544c5161553891d2a2dca72ca368a1c4504b7aaa442c941aaa360ad5 (by decide +kernel))
    (br 142 (chk 7 8 10 0xac84da2c9c508b257827d33274da342a6222a447987553a823c9dd55524ee4e718289b11f692ab3b92af40e32792ab42349bb1c478af468c34cd2c30d321cca5abd1b8d1e94b29f4d0ad64967918c1958c348e6f4913626697314e88ba34275250c34ea664e531029b861a645a50325af8c1494265027993a868ac5 (by decide +kernel))
    (br 130 (chk 7 7 9 0x1233068f24611e939589959dac9589da764b810c1468468e3174e939159929251be73673688fa3426a7532910506c74f93a461bc931259bc8c3792593d9c2f58a8f8bd37a2c938952758a2f4a137c5e76af17a2a52212a4eb16b624f2d4c862ce40d27f4484dd5522bd0d24ec62ce5412cf4593a75aac3 (by decide +kernel))
    (chk 8 8 11 0x2cc48a3c9d8af93847c9d2295153a78a361d54408b7246af1319192351b0d3a2b33b5684ea8c9d8a3578479b523270a9aab0d7b250da25426d1226d226d5e850a449ddb5310799dd64224794da622847948d053a23555064a0ebe22cc9136939dabc264da9889d2066f4d84c53ac962b0e9a1174b16ea1164afa2e44493a5abc4ca6c98a4e315132be57e9f0349e820593cd9c4ed2681a6c1667257ee6af131938711e58ac31384c6bf4b2da2bca09ccc3afce4a9846a7d2327ada768ad5 (by decide +kernel)))))
    (br 130 (br 71 (chk 6 7 10 0x3344aa448babc4ac952355245d9b3313e2e55226c37ae437bfd7a890da3fd1ac111a4a89151b3c2f47d85ea162ecd93895b345bc9c66921299274cd1d36b3 (by decide +kernel))
    (br 170 (chk 7 7 9 0x29ecd24e355861f76323246672c318727918c324e8559af451e66272cd476461ff331518e8ff30ccd9cc8d7a0a3a6df6cd30d674928aa883069eb929eff0b6bfd0a30d67812da2d76d8eaa6663fca6d3e7321 (by decide +kernel))
    (br 181 (br 16 (chk 7 7 13 0x8d25430ece5b63ea928e255461b499bfd86c51721458ca56423ee2e30c215731f5489b28c16f1f3ed7245d1f7f9cca98fb90b0eb68918a21536c10b9468c350866c5cc37db3c4eece2a3678e91d49ea623a7fd9d8e1733b2a31d04cabc4cbfece6b3ec9c9678eb16422342667a69127b993bb3abc468c0cf50ab924a163a898b499cb362f231322663a0a91fa658626c5b9868b16e508674da159ab3 (by decide +kernel))
    (chk 8 8 14 0x62a8c1ece69b0cf51c9c5198a48c534e72b4d85be46a114d8f88d50c6491986c545c844e448a151a48c3363a815b8cf48c95938af116cd62c5c2dc93c7cfb39927618912344ed278b93d525865922e2748dac88d8eb1493bee46bd0cd628a39ed234db1c22d6e292b76689d0b7958b7338853fa464e49c2664ea4d044cc753626586b31f645e4e62846c5c48c9d321fc9b4644f62f2742861d6c85122b724e4cc24e853f96f235e9ac2462e12317ada842f5862163245e4efb4492718626d2b210cd468815ba4f17678c560845d6f39adc429175bc9c2664e9b1020e69124e815bb344db0d6637 (by decide +kernel)))
    (chk 8 8 14 0x2341648546a841432346a7c46a54315172c8315fe4d9658ec112a264d20ff27334c32e85ec9c8ea6c5b936cd42acc53d9a30cb313db1a4f23127618fb919bd7a0c599c8c7f8ff91b1c4d986b3a4841bfcb91232cd6ecd0bdb193bb3a9e1677fa44cda8845b358b392ceb1aa63069e2441b51d61973712fb45adc9e2e2429b12ac911a4ab1445d42284951274cc748d0b250b34468359c522bdb388cb349ec9df72314210a9b0c350a353e4ab3c938b89cc8a18a598b810b337f9658ec105eadce654c4a97b179389b899a3c753622eb716f6328e9b6689961acf024d (by decide +kernel)))))
    (br 142 (br 98 (chk 7 7 13 0x9b0734eb0c40d4ca4a6e3fcafb3b1c4d98626d0b2118630e630312b28317b194f9995b61899215aa2a76f163cf9212d3414b72645f2f4f296152c396d9ca645c4595542c847f992a9988234e2c31324b587492d6b7c840e28d618af638af152c390d9e467b0132792158e9b6a839c851706942b1dfec11360bd3887554bf4496964da6586b3 (by decide +kernel))
    (br 106 (chk 8 8 12 0x852675f13681b3c81c8ca586f17a914489f06f3fb1d8224b032a2496d2bd91891a2f6913f4529e112c98bd24998526772345adcb3672d29b85961893a2682122b716e2dd27ada24939417ec8ea626efd26e9b6384d88b26ea28590867a47411132cf3b5ba2c48d36c381d5440eaa2dc4fc9c4ee075522e8189d1764f45b4881a6cb7a089b2064996ecf15e31d36c10de0de9f9396e59b88c31fa8b1227e86f4da7c2bdfa4db1e9209f4dd7c4ceaa40c4da16475190a845464210b553f53e2be9b2be15f5fa0bf58f31 (by decide +kernel))
    (br 66 (chk 7 7 11 0x121246b727c2295f909a43c88b46ae436a4464856e4f1767bf4235237f8598c2a84dafd166b76492b0da53c9dadd17031fa2ce4e08ab7236831767b3419273b38ff1cc2e626504e68baa845d936713324490ae4819112ca6d1355a688d0c9a8ccd251023887a2c81364fafc86663f551a0a4b5591839a2c49cfda0c5d66bd (by decide +kernel))
    (chk 7 8 11 0xaf87eb3516cf131818153335056f235e89da8323888cd0c350646bd7ed5440d224ad9a335862d22dd1e50567175ec948b95209297566c34e88bb3c2dce645e4eff56846953310718bab42c99e2448bab56745037d059e61d559a22491823e9a91da64b67071548b71b48b30c398a09cd1661d6d1254d33494a08b2c391d545b893c5cc3a58c34dacd7a75 (by decide +kernel)))))
    (br 136 (chk 7 7 11 0x62a26cd1fa6289da559a1ab13266b92aa6ab0c9d9874d4487e98ac328327918fb49c1f713bab349384abf58ac359af414f409235edd49b94f67a54af92767d159a19e4ee473d6ac0c33c93d6c7d8c92352b310cd49eb698893d6d314ab568a3ec2f4b3967335ba140868f54a547d9312f56ed59e861a8b3349dfb17 (by decide +kernel))
    (br 127 (chk 6 6 7 0x5bd544a8b7aac8c11ec9988b2cc495d042648d98d34f6c52b629ec595899cad922ce7b2f4648b2a16cf17918192a19ec5d9ecd (by decide +kernel))
    (br 139 (br 106 (chk 8 8 12 0x2bca6a7ac92b65eadc11b5f98931ad8b7928b3d44ad949b3c9e7b230cdbe8b9a68c316ecd9292717266a849399afb9e86288d5cce45367345182919456199b250455c99a24ec31272cb045257d93c8ece49ccd7dcf7024d1454f5f6234c12ce93c8d5e2f46d3eca149c5eadc2568a48e428d5c93d12345adc33cb3a4f239ea359b6b28a18a950a0bee4e629b64a40c48df68d2dc112244e3494f867a46714ac9e7a791f628f4928e91a564efd (by decide +kernel))
    (chk 7 8 10 0x296793f58ac30853f47e8bd9a0a927532c5092d2d32fd61d04187457e8a0adc458679664529f4d428a94acf59ac90b309dc8cb35b94148e4e859e8598a35955e3f5877d0da28c7dd955e27d723f587690c3628216c61236359b35277e89da9f4d24eb347d064abd (by decide +kernel)))
    (chk 7 9 11 0x3f41f68566d04117655e9216294b3f58630c2bd8c49c59d6e7342d244ed1649d7a4acb42f50a9ebf59ac90b79e8cd0a22b3277dcf69226c2befb4dd8c578aad7d3731639670c33ed594eea22827dd264f3d26e2de8226c1b536c3ac95f59e77258185eb15672cf3b031d377399cc4b395198cf642d5 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_38 : Certificate (0x2000108001000882000000000000000000000, 0x2000000000000000000204007ffe820000000000000000000000000) :=
  ⟨(br 102 (br 89 (chk 7 6 10 0x649150aad10a1ad093f9254244948a504a68110522a14e69d08288e738b895905b0d8e4a9118a09a8110219ce2bd92a129b11f338678e8428dc47ad842c4442d64a690a216671d42716554648a08bdaed4d3f88a1488b16268b (by decide +kernel))
    (chk 8 11 12 0x1c51b0529a6ad24a69924960a07128d35aa4508d88899cc5aa1233b8286acc4ff0c5829676acee9a5911a234469659e244f68113d0599eb543548a274b34dc596f05988846d759f679d9112aacf40c0c45ce641439c94e2468379941d4e24162e5945845cea7124a3a87eb24ca8b0ca8d3daa41bd3a4681cd4e21491235ab3d2c84e69ad50916ac963e10ac929a11f468b34d276721c49192b56aa2444148d2cceca9a9a034a45ab3b3886564d54f6bd0236ba713141cce2b1a4f059c8590593f8710e2911172ca757a27f1345cf5aaf9 (by decide +kernel)))
    (br 92 (chk 7 7 9 0x9ea9aa92728b11110a8d54bf48eab42350a11a5108d988ad9dd36ba23642d50699283fa341bc959cd36916a8851bc214ea44cde8b29a909cc4283f2aa45c8a37398fe6b09fbf63a4ecb0cfe4a1fad59c87fa2c7f90c8b85118daa73a6c7d12bd (by decide +kernel))
    (br 72 (chk 8 8 13 0x11d0e22a69aff125599277ca741951114122a3552fd092be66a3f4851f32559ab40892cc0c1c40d4a28998889226512c9cd3ad508b475125be4a1aa4f20b171aa1ecc223a7337a246a8ff01cd131d6a9be67552c9391aa229cc4ace610399a125933a6c92892aa5133d9c4378899bcc244cfe3fc861646f084bf4a2424c23f0a0a77518b91622651378691c44965a453091ce6898f811ce69cc4c348b2424ce4249f27109136544e725b7c7566bd (by decide +kernel))
    (chk 7 10 12 0x359173511d5e8bd62d349988ba67353488d8288ecac82c5c0e28d8291d5ea2e9a11f4d50abd166112853157afd494242514e8389129d2b6622358a534850d68d11a895eb56127318a598265fab301ec5a4f178ff338d21ac2f0323899c899fe6904f3492b3dc754e18ad584af50a0a09cd121594758aa749502f908d20411ce6469a4235ab0928863256047428df1d424b27344af41ce3a84acd3a9b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_39 : Certificate (0x2000108001000802200000000000000000000, 0x2000000000000000000204007ffe820080000000000000000000000) :=
  ⟨(br 126 (chk 7 9 11 0xc9619845ca121ce569f21256e262bc1426557b558e1ac6aa44c34fcd42e89111132ae417522175867b6a93167a544953127e22e75939ad9e18b27098b3d2b3561aa43095e194308e28d0d295618269ac10cde47495239c5221161867f9381b9fce69d03accc7123a656188b1c55e8d0ee8510a1ccd50ce7535a44a2bd (by decide +kernel))
    (br 106 (chk 8 8 12 0x449f27705d18703aea2c2e50abd22e5366245c4a8695ec7d860e6ad256128d10a50a822744e95f5d458855e88b0b2619a461a269109f359f70912a2f49161857e3d3f27eaecde134d1162cf1722cc33483db0c5ec4d233946812a8dae88d2544e92a6f3984693b3b0aedbe27599cabcc73502bd3b418b85ca149d5e830cf7212121fc61ce4d216522bd07317a6b6195548a7d1a13a7ddac4867a17a6f8eae4505f21bd7a23a6fb38778babcc72703b9450a9a8950bd28a764a12abd13a469445e91317aae985161741cebb0917a694a9ed862542f47a12a30c8b9b9a509aea343c8d22f52728a755ec5 (by decide +kernel))
    (chk 8 8 13 0x48835bfd1b05039a35fec52265564e13b2708b5e9d4144b95ea163a1031f37d61c758a2f43153d5462f3b122aaa5b2782c44255225c8aab0e4e15e6924489913122519ddf4488af266914685e6c6136cf174ccd2ff9a84ebe47c8f9aca5ac36293309dcae6a93abc2df3595973938aab1422d53628951eeaabd61951555fe692562748d3ec4e8591c57b55619fe4cc54e675527e275618bbee4e9126e3ecbd93ae60b391729a93a254f95686190957a3a30d535108e424e62455e1358628cd4091214de9b9ae3b195e88e895349f22557aaf1f222c955e8a922c2e8d2953db0d8b25 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_40 : Certificate (0x2000108001000802000000000000000000000, 0x2000000000000000000204007ffe820080200000000000000000000) :=
  ⟨(br 61 (br 106 (br 77 (chk 7 6 12 0x2628d33448899469b49e8505fb31426563ed4d4f67648898c4c3f5f72b66a5409ecd4691f27e594480e73b2ca9c1cc8e27bec694287ecac29884c7c9391166bec873f48af442847cfb228854c98c4884c9b50a532790919a539319ecad1f2186314c6f177828fb27cec7dc7ce69f2564c67a8896323f3105ed7c5052a3f6576f3987966c25f6c7 (by decide +kernel))
    (br 87 (chk 6 8 9 0x11d06f6691d90994318e27e86924f1d116fd3286b24e49cc66523e649c4da9906b3f8fd296939b482818727278f6aabd38a444893242516574a12bef9ac83345e651166684f489c57a8d (by decide +kernel))
    (br 97 (chk 7 8 10 0x489b449c738b8cd3f52295071469130fd3345a8d3f87f12a167acccce24f44c2b335aa9414abf522bd06519afd23871272c52768ec84338a12549e2842ca34fd9c8fd66e2c7615584cd450bf4988d2c5117469177eb3404d4699c5e0e226d7c7e239ceb6314286ea28459ae8a593432af4309228d17cd44d6aa8bbf6268b (by decide +kernel))
    (chk 8 9 11 0x7113e8515a18d1f5ea24194569c5168d079aea9a3ec7dc943188c2d75f45cee6a4d43cd05fa95008b413cbf52a27aaa88bcf64e953494d0a5a2e7a710a1111179c51b510714688ba2d421c413d8b8e4f20bcd26f4abf4e6cd038af466a2d1a3f8849c4469f3510718ecd48e91a790714f81beab1d23a715e88bd8d094abf4e652c7d94b8b843ce6bd051baa2c5f3514208f552aa715e8570739a9c44594b3991d2afd8988d1672c9fc4f9177c8fb27c4ec9e3f48f1739953219c64e91 (by decide +kernel)))))
    (br 126 (chk 7 8 10 0x9aa44594a091b3548c4ca68a8d6e6a56e830912249541ad84adf6cecd048d555b9393f54e2612247d373f123538ec4419471469220e2914a81c5521d522bd9a9472c34b13daf93da9bec93a7a254bdb0d9c4f46292b414c848d64244d7415ee9e2ec32564d6be2850a618bd578a11d450a159ac9 (by decide +kernel))
    (chk 8 8 13 0x1671312d66be4ff1fe2344289963c74acbe58a26448a360ac107945d8617a1334b8eb14ad7c83158626e3a9982c949282a62f3b11b27828ad2b3054b49f84c8f5f31d62882abc629257c87cc94829b0416a2c39d9554164e57d3f89a44579362bece26c5467a49676f924a0e34b4dcfede214c3a9c757a296afa2f3127e54d3fb7827e9564cf6befb05ecccfb1316488f162544a9e5862355e45c4ab264f6727a54d5f4fdf649c4a98af92769ec5eb611b5131417a8bcf95e61c7424b615498b3b12a3896727b3dac8c9196195f8992718a7dc4e7e18b4d0e6a6d4e2e22c1e66244e7a9527ec57cdfd9b11 (by decide +kernel))))
    (br 51 (br 181 (br 126 (chk 7 7 10 0x59c9c12341aac742b49d9a8712f50a1d450a159ac9048ace4e234236122ce26919ab3c2463a1f64ad561214139c74336c6163a0c25f6959588489fc25f650a6c5052acd638cd1a446ae4468e206a8d29a44234e6141469230935927283097d9457ad513a10d1a3a88d3edaa0caa9091359f611a7124e915e8b388d50c75526d0915eace6ac3 (by decide +kernel))
    (br 106 (br 147 (chk 7 7 10 0x630aec753e5356c242b9246668ecf4424919d8499091d4d57a095244df7381d54af8c32448d8189d2128d4f8911fc27d036184fccce68db39ac4867a669334882449b429929f8ea84818aac24849b66afb (by decide +kernel))
    (chk 7 8 10 0x485092b21735d486762e6273d2769f91d21242692bd272f9bf90918c8fbe52a9b086264912584c9ad864ed4955413d399c59a954692b125535f73f0cd369092193b087097da55375115a116514e822cb29d254c62aaaeaa2fb468732067f10a1fc4b8184ed54545f68d39c244587139c4d222843ed3a3e51b392ff1d046a7cd64fdf7094d8a106d3ca449b091196722449d819fc4c848ce50336a358735 (by decide +kernel)))
    (chk 7 8 11 0x30c9384d9671d08d93c1424b1f3ed7a49d9e16493a549f1171d59b350b110854d893acc939cd2246b0447464c24e622264a148b6693512a690d2bd1259abe52217a9117b2712748accfe4d488c751aad (by decide +kernel))))
    (br 201 (br 106 (br 147 (chk 6 6 10 0x141155428aac860b331034ebec8ec449a94162e7a1869d2446684d53a7148a7c99a1295282bdaa90315548af5f761 (by decide +kernel))
    (br 154 (chk 7 8 10 0x2347dc949d84ea9b55149afa6e22c1c8b29faaa36124fc46ce626910a144d16151369e522227391f7033f82c95581a44bd050d66aa89ce51ac32c626e6b81885254509e67a12b090b7cee273946892c244f92581d7df69b (by decide +kernel))
    (chk 8 8 13 0x272998cd44ebb1113184d345e8f910921a353e057145221b51ac38195d13e2448d81b0c46c24b20c784a9c2448d81b0d1323846a7c446e6c724af99892550884cfc0f30921b1c27f0921c0df69b10a40c7da157217a9122d9a40c91619370bd7dac6cd4c48886d222bd66a1498c251a23430d7a486bf5501e67a4c51a4faf9ac9098ea126337262475432b1039d857486c710921c0ebe10b3b09557e12439fbed3751 (by decide +kernel))))
    (chk 6 7 9 0xc303ed9a22e3abd12766b3d0b11092be53631cf94884d8ff999277da7d1ac107ca9e22325f617afb22246a565a4463a4e66a2453109dcfd9efb23a33479389ce4aad (by decide +kernel)))
    (br 126 (chk 7 10 10 0x23a3ee26cf2264459a21592b308e9cc39c4d2222d92425aa47423a32b3d1aa92cd8735212141aebed2b2b1278893f8e85559a8d1aa30cea913591108d3290b097d84fec645c7442a121369f29854ec71d619ac4948b84becda222cd42422ce248c743a93548b0d66bd (by decide +kernel))
    (chk 8 8 12 0x11d04da4f0324f0509b8ea4ebd42c444d5fe1f29b26a7ca464e284535ff333ecf946b0488888c9e5a1927fa15118e9399a87cd8c2f6327392ab444eba2667330e7207390c269a4244257a142854fc84bdbe4ac89bd561230d09c58954e5f7034d95b4948180ff6392c0e121cc276728b89a44848aa8911e53f7dc26069b1258489cd557a4e5f23ee06c39a8cd186f91038ec4417a9d61a662ce9fa9c555224dccf162069d7dce64ed5 (by decide +kernel)))))
    (br 41 (br 181 (br 126 (chk 8 8 11 0xe6b323493845b35668b8c318626e9f46c266acf0ad6689acdc3ab348babd160ca38cd42836550b350ac90858e82792b558481b51a7105d8ea852214b89ce45089593cf41432748a13358b84c8fb9a9b4256723ee6a690994dc743ecc54c818497414ac240f3414ab358ed513a2751611d4f9cc1dce68b0fb38abd1a1acad4884f93684ccc0e29f399371d3ec47536c54289111a6531413e7345922ad1161c4654689b26a7148b5432a2e9286fb188b8567313e9b8484d93c389371f8e857517acce4316a7414d6268536827d0acd039a7d0b090e64883990a9f38c7566bd (by decide +kernel))
    (br 106 (chk 8 8 12 0x19a4869a9ed64116b9428489ac8b9ce3f3b22e8fc244f9f61094abee7e10b3f14939b1cf98fa6c359f6618951dc50a2d5e2844f85d279cc44e966f1863ee137b4887722c3b8b2619a445839a7d8622e26910d67dc251a1f29d0da951dc3ba3450a2cc607dc24c64f08d31c84a5450d2c9e791f62353e731f68e91d508bd11f39a7e76854dcd4426aa50848cd53d8b848a85f21bc3353a26d0a0e26f4893c1149e9dce25553d469cd3f2724a11a4ebe6722f49f18e4fa1422d1aaf30eb249c8b8e93f07742c74938c722d4989933adcd612c5 (by decide +kernel))
    (chk 7 8 12 0x4d4f90eec34747c87761b149388eb0d8a31493c149398a468c72b8b3277254fb3408c98a51398634da7d7b1d42c448e8bd9283e63b11938495f2919a9354751a1fe73116cd62ab4468f992849df291027accd29b13d93a360a09a9a51d7ca358ac1 (by decide +kernel))))
    (br 126 (chk 7 8 12 0x163266a5c74629f7130ee23a8d1396aa44e6c3095669131171d549aa474aac4c215363b8369234745b557b3f073618cf1167daf6262148d14245b2456d4b45b561256498d4c27c61a664f3583aaf4e62ce7345d54aeade4cea75b09f6a8283671f95939a45874b8ecd43546b33d9a1dd8613e6b218fb09cbec8e6d45893d9cac8d58985cec34793bec649f62824f667732388d26abd213413bd6ce717 (by decide +kernel))
    (chk 8 9 12 0x4747c87961b141dc9d26d8a24f0520a2275366c5c8983989b9fc663abd42c448c98a3fe6a23b27316220bd9a9ce4aad0b342a6a1cd199289abfc4d89f26a9139c9cae81ce4e9129aff4fa360a0d2751174cdfe4e5f28d62b0430eb222f4d98a120e6bd22e3a17a4f9ac23b4b1dd8652ca598d364f0bd1f2793184f07a953babc1c48e4253111a13ce2254da3f57a2c3ba66286962148b27d8a42489ce51a2125ed5445c4c8e4d9ce6a4d41b53626c91358862928d09d4690a4d14229e435539a7c3c8cd282af318af3bbe64ed5 (by decide +kernel))))
    (chk 8 8 11 0x1f26330c61a3aa90711dd16c50770ee8b6291349c5472e93c748ea26c727a0debd8e8cd59e7693c0d0b111fe6681a4f966a5622474cd4ec5e9f273929354751a116cd0de46909459cd8aad08d428f9928912360a15e27cfb424e68d62b04458714688530c6186b48a359e0fb39a14085a0c258b2b0c34c88b568b342cd59205123516732443151644866d4e220c58eccc46ce446cd5867111349c45c76a60ca510e2cd64a157afd (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_41 : Certificate (0x108001000802000000000000000000000, 0x2000000000000000002204007ffe820000000000000000000000000) :=
  ⟨(br 125 (br 136 (br 137 (chk 7 8 9 0x61acccf12a18259b6903afb542143dd7e622635f6acf49f9531536acfe62585732c35f99bf4166bda995333e7f2d0bd0715ea467e354356ea910d5a28d5152bd48d6c5144ed75ab314482758ac313a428730ae8f0e67b48af56622e733559f35 (by decide +kernel))
    (chk 8 7 11 0x1371f1334dc944e63ec30c3187258b8146c38bd6d538f849566cd24aafa6caf99d14878adb0e2e0cd3dd7c66d4e6654cc30cda9cce5a30ca9ccc998a31ed87358fd3c234a392554db44ccf75f668c37e95304ed7d36c726b176acc4334f60afa6e667b19a51905125669ee66a99f851899af4f6af0cf18a1234d5e9ece627c7b51b0e6a4d462d9c62dbc19acf33d7e0633c6a8af82d442bc51b0cf6c52721aa910bed74bed6f267b61cd62f3b (by decide +kernel)))
    (br 130 (chk 7 8 11 0xaf30c49e8e2b656e6b3b9094d8ba24266735c8a2cad270b98c89d08d489b45cd764f170b98c8b908daccee4f219cb049f9272a73fb592b2722454661c9e2ed526a45c26c349c56763136d566842af4a90954fcf660b1451a729f8aed36fb359d88ba4456532c309151cfc3693ac109d9a88f06d48d862e13299a441a4dacda3ace4f25 (by decide +kernel))
    (chk 8 9 11 0x66ce4668a6a65861214fe7628c4895e8f93d843167630c48ace4f7d5ec942366a0b3aca645152a33d1b356184fe83270cd2c727a0848c9e7f2501cd677d93893d6d3f89cd57a334a2c9c49e8b3d2b6519873564bf47e8cf40c51a073f07fb1a7f399a87ed8ca2871928999edac3783fc96c64f4bd89d1c898fd11ebdb188f81cd64e49ca311a255fa3f69a1fe4b6b1163f5273992747947475c867dac92903a69033f59e8f0bd2e8fd378a3cc6a62c727899ed9a262731923264e263412466aa32c24ec3d1fa91122bd9a9ed86d5 (by decide +kernel))))
    (br 137 (br 136 (br 89 (chk 7 7 11 0x1410f6fd0912142dd6d31a2a7acd14b9a90a254c50b748af46292acda0ccc0f6bd4a856d14409f2c50691ba544a8715e8476671917b415ba159a8b12a214c1628852b5229909117b553d84c99c5493228e8b4a9ed8ac3 (by decide +kernel))
    (br 124 (chk 7 8 12 0x4dc54c5bd7e629d22e2744ea558a52c4a91a2356e6a891314a3410f613a8b5bd7e62cd091236be2827b4a94b15d9f8bad06975f6acf413a619a4569414ea463e2b4bcaba2345d51251a0a76622fb452b49b88b5ae961656d24e51a0a758b35098d766a576aa5542b4f647aab5d264ea2ab3b2769bd14a794f66cfc2a58626cc34cd2d8b1d (by decide +kernel))
    (chk 7 8 13 0x3f46284ad159b1712a5e8952a4d210a3faf5360b2cd2b5233f15547d1661812748df6aa1233322e3ebd9a93515f7e9419ac7e2e0debd28e17b198ba442756e5c88ecee9e2eb1da0d542de246a6bd8e9177e8b726b3b135a0c5dab1f9f8fd12713b5da098ed598a2401d53b357fc7453a2ed563b043a9413367e186d505b47986cd818cd12afd1ab351524acc62ecf (by decide +kernel))))
    (br 126 (chk 8 10 12 0x22cc30989d6a633442a667ecf0891128b13699a388930592c70914c862d7cb5c7d3561acc505aa28f5547d16116851121ec368a244d74a3cceaa24682d59f84d4e2c359af42cce62ca22c48cf49fce5aa56d2b8e817a9128df44a986a19a9ec4757a58ccf6a8cf23ab36491d2f49a982d5488bd163a3b55728fa5854d0a9ca445258a49e8ac928a2cc316a2a2b26571d8c8c906ab251e354b73d9353544aa85233f04ac9d9acf0c3122bd9a8c926a5ea451e2149117a0ea42a248e735bace8317 (by decide +kernel))
    (chk 8 8 12 0xbd0b79ec9c48cd42b7419ac7c5b48bc9d559e836a64aeabd5515a1e489089649a53b1f9abe40cf93cf4245421429167cd696283350df330a0cd54206eb7999cc4c8136851754335136c563b063a26c316be9d050d7e4245c22eaf31922a193cf4458991168daf94b49c5053a46a9c5166ea5a4e994d8a11326d037a845a1931f34a758613b45181a9c7cc0c9d23357cdac12b416a8d59e8bd19e2748b46846a4542d5048acd7b190b35e850b3dab419a85baf5fe50434b14629274996e8d2822828d62848db5aacd16e8b9176acf44689d5b95e6189923e0d35590a34a5ab42363e24542a588f946829d6acd5f339 (by decide +kernel))))
    (br 129 (br 136 (chk 8 7 11 0x3e4598f992af45e87ca74479f2bd37b54a9842af66608fa5a8b679d93f17b270b267a2dab1d0b3282a2be64e35533125aac9d6e13af905e9be3a8f0f99391f379da6c2f4a8b551e9882de771d678bd53ae44944dd274e99ed533893a7631493af66ef933d46c316e18b3b8e83568223e6f4593898d3c8ccfc4955249410283a0adecf3b1864c4a0a3e8a1c64b2767845cfc496beb70b7999864947c9874593d9c92cdd66cd (by decide +kernel))
    (br 142 (chk 7 8 10 0x23c22cfe5ba448f8715051e6d0b7429122dd7223cb748b043250a62845d4166b3c599222a6895e9554f49da56cf66a144db156e59d1f15faca6cc5091a08165228945addab4d1461351237795c642dd5a54b359e09d16e4524e4d508a361b15f2054a45592ddf36f5e85b8c14e8a132d544d8c311691678116ab5960cd447aaa5553abd04d93548d54ce26c37963a0c9c1c52335479b5ab25 (by decide +kernel))
    (chk 7 9 9 0x50d64acaba8f92cec2aabd5189d2aabd6ab0c28d8630c5ad2226ea361b566a2835f26c51b0e4b1f1255e93549daa355725ac6ac959a314bd24e12327324a7cd5ab41518d51255e9276aa4447ccf6aae44c44cce71fa68d592b356f17 (by decide +kernel))))
    (br 97 (br 153 (chk 7 9 11 0x911231108b1169507745b1566991aa4948ea22c50bd17b5b9aa22fd5999c4d4a98f89f048c463e952228dad86311a6b04fcd68246c5daaa31254452a5e88b136bd6a91d35488c5e62222bd04d6a75582c842bf1d5e882a8cafb5642414d54c4829fa2a48e5fc88bf49ec58bd6c888d5908a9c457a56cada2c2f6ba47553531fe2a60b6351c7e9a4149a85ecd62efd0915e8a92658a4ac45667b (by decide +kernel))
    (chk 8 9 12 0x11714f8bc140f993cd53a23a816284fcd447e6af90f99389ca466a9522e0c7277caf48e9058b845a745ea544ecd5f2c551c941069d1fd8a56d1733c4a8a0a758af951815e9a8ba5449d2a4c62ecd25a335f233440a3412a5d2344da6df62ec50488a9c7ce3977c96f1229525ac5a6af4f71103188d35a8d122859e33c4a9ee42056cc67faea257a47c2563e93d04cf29652cf231462a54bd8893108f4b9a9ee2e13aa11471f0cd4a92708993a8d3a23e62a5462a769a13d4a9274ec843d912274ff1fb5b24488bd28acd4a9351121fcd222444946839724e49c87cd63e794ec45f2d5 (by decide +kernel)))
    (chk 7 9 14 0x1931728241454820b7f1b9cc9942adca583d96e45398a2c5c0e76bb7adec725282fd8e85b9148e847c94b2935a0bf57b17045e971d92be45e8b74cc164e9108b7e8a9929f24660a3e4fd1259387ea4b271ba3cc587e9cc0f9fca0986c62148c8dc215236349c24e5b42a3ea6b78bb34495f22a4a3c9e0a9b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_42 : Certificate (0x100048001000802000000000000000000000, 0x2000000000000000000004107ffe820000000000000000000000000) :=
  ⟨(br 149 (br 127 (chk 8 7 13 0x29b6304a9cd4d0c5a4b06c7411318e96f297775ad4e28aa13062e2844ad542a63ac518ac1177a595d516b731a0c4c1c6ee515678f84769777252a6d9e622966d2545b8c5254f67328a5b84ad8d450c52569b672963168b773dd7412b639c8bd2844287b39b168b6b538b3d945bd2c47ec659ea34d0a1bf96e31494929bba54f7458b94b12a22495ae8b5af63a17ac5b2d16122de326bb552caaa952a10a12a592c52965087b5883391ca146a568323 (by decide +kernel))
    (br 130 (chk 7 7 11 0x66d143064a53683270959399a2552744a7e23448925849b582fb0b73ed2224a388999cd16918e82dce71784808b6b1f68bb2522712859ab322e1ed397d8c0c94a6cdc5be4a214cd14e9baecfe3a2c6bbd745deae606bb470b9b881cedf774a82164a4511ac70e258a56ba04a9a6ef6112a22ccd388cd4ddc67f558488d1821d5624515e668335f64d488579c562bd08b5897257a568b23 (by decide +kernel))
    (chk 7 9 9 0x33462927a6a241c5274892622417512915bacca0941848c518b41898912dcc5043244f6afa2c8c2157a5067e608214e25bd4d09598a131493d3456b04488449ce2617a42a451eb38b850b145894228c6d38a1445cea0e30914259c4d0a9105ed14ea2858aaf0912b4ea23a71212a142b3646c9 (by decide +kernel))))
    (br 139 (br 137 (chk 8 8 12 0x254a28a948a8412379122b34a8b3244549427519eadb2ac49c8ad0e291598c5162b3092cfd237d95b62d1c918b3073b1bee4a5f5454aa4682bd02de2e8a62c67dfe66514a29d5f61d58a2a7711536516b4aa4451d4b4a8910ea30d2b5759db67219a59d1416cbfcfd232ce8abd015efe717d85759a555b111664e6920e6b31662c4b35e8a13034ba4d14ea56cb30c359ce50a284c12fa5ba5b5b6286099f4706690a5e68f5ba2842d6efb3f92c742fa2ced71d02163a715988f21512bda28504d26d15e892cd8ac9 (by decide +kernel))
    (br 125 (chk 7 8 10 0x1710b34899339092d5c4a895489ee4741037b3c25673233989ca7cbdb1848b24a99392b77f919cc3256656e4763669390bd38b255e12264848992b342d5c2157aa30712568e2f442a55227b61d146489eb26b62b69112a2549e4fdfc27d4e51eb67b15b429225c95ea3918a38b1a6ce419b23bfd04a089f5c8414f65188d221467761cfec727 (by decide +kernel))
    (chk 8 7 11 0xc938acca309502bacd2a91889ec9f8b19c90529b39a280c961d767f0929a9cd16c21922d6c9a5bfe7a2a3330829cc4ab0f173918a928245867b4ad042cb8b16eb5d4e7212b299e85799ac5a0c9ca88c9a58314914ad8c6292a31439a56c74ba08bd594abc1672ffb38a2ccca29422f52b4120a514ea17b451868362d1ca295d12b27888bf859c464f455eab4186ff9e909a08569d44495a450a3a9a82bda2b26b723 (by decide +kernel))))
    (br 159 (br 145 (br 94 (chk 7 8 10 0x852e44298bb89852cd627110a117131557d9c522c92aa59e3a1b6c214c22c85298f69f23a26e3e5999d6228a8ed456112a8480f77738b35f62cf51213619287d230519a555864dc6290aa70289c50a62b0e3a0c54fb0c6287135a9e4e1f74531461842a2ca37d8246e2c323b5da5d562711 (by decide +kernel))
    (chk 7 8 10 0x50a351d14221433a8592cd105849671059bc263a226569c41ed9224a71829b449e0a954887db2464ddc888611c592ad11364a844fa559a033a450a711435d116244f69561acc2860a4dc62b0c33bee4e2449e8851d6aac30674a95564d04254c561a822a73d10a468913ad55f71189955226999673175561dc430d0a30d8b112aa2864a1132e8be944eac362d063aa9 (by decide +kernel)))
    (chk 7 9 10 0x11110a09e9166888cc4429422f47538c75527b03b9c63a20a7131438855cce718ea159210a710f69588acc99a8a19b3330c2a69561cc6221927b03facec76b19a1ed875303d953474dccc1eed6a3c9e0afb071495522145454142b35920f664aa46290ab3618cd0fb0f6c359a545bcaedc50a1d448b0d2a116c362aa47d92223ab9246ae2de325f745136c51861c523553d88b30c4a9235f59af62313 (by decide +kernel)))
    (br 164 (chk 6 7 9 0xa08bd50626ff2ba92a82192a124ac163857ed6c359c7454e7a01c59353668b1a4448942c961ace661f614248ccea6b3030d935ba9d1494bfe3705 (by decide +kernel))
    (br 169 (chk 8 8 15 0x48d42852467d923272fb66c14a2a827d83ed23051160e6af44df7114488ec4cfb266415f64cd395152acd0954884889127d0a7113e0e65d2661ccae7148a5622c35991d2c68e87135a44216ce1ce3eb9113256aa1d58b4104ab3438992afad94118a11f44a46b60ce85167333882de671f5c9cc1d4c5adabe3a2ccaa98b4189a2c48a825562622242ae41c4e6af111bfa82cda2bec4ea265c84f9cc2be47489ed2a5549caab45155a29639cc14bcb022cc65eb66f998488f6b1d9e731d38b0e46bd (by decide +kernel))
    (chk 6 7 11 0x11f047683317fc4c89866d152a0713d8a1a2b342868f091431d828a10fb39a15921554aa2c254c5a5a9c3345153958a55162cf4b53c7c506af1319a12ab123b311554a98b41abd6dff23 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_43 : Certificate (0x100008001000802000000000000000000000, 0x2000000000000000000004147ffe820000000000000000000000000) :=
  ⟨(br 130 (br 96 (chk 7 8 11 0x750551763a8914e081a2c5e462044e54f1d8192316f0313e2566381d5caa87140c96122cca29095b881c25064ac09b3929b1c5bc0e3a814d891bfc1c53e1746713d672713e1c48908b25599cc554da1b4b72e94114184cd4339b5424249aca4e30348a748195e23a7114591abc50a4491a06b98b895819c8ab950c0c81d361240caf033ae5030926aae8b981815502b947c5ed28d (by decide +kernel))
    (br 136 (chk 8 8 11 0x54c8b8851ee7e214cd59b245e99e53c9ba4f6b59ce461a7254c61b263e0b3a99c45eae6661875b0af15f55a9c7c4fcadce6a65fc5ca6e8f33a2bec578b913ec344849ce2cd0f638b0d66272c319e59b34a3955adbfe6b1b2ce5569e2374f4ddfe24e4e0fb51b0c23ea60c92ba8d874f3162e51e62ed7279f85ae2ecd04a976d6c35985c9925d0837f89561a7464b359f031f62362e5e83de2cbd668bd17acd4d8204bd389ed5e13b7d1f64dc4ed56fa9517d9caf58656c546cf030cd3d8b781a9cad967818b5d9e7ec31539c945adc5e4f23 (by decide +kernel))
    (br 141 (chk 8 8 12 0x89103b5b3cb5848a269a17566850a94682ea157a106852369a11e8d67ae42e91a48d7a3ee064cd031168d6787b1f723578cf0b5c869f39123abc0c9e97a1225d5989cdae9a192fb16b59cde468561d14538b36182cd9e28c952ce9b6b15b13f4dc1d1c2569a53d4e5614148dacb329ecf26e618917dc8e0727054b0ec61cc5566ac329e139b5a15865542d739a7c0c2ab7b8194fb1cae834d44890dacab8b3d24a1adb0e4622c22d42554c338a74a793a36a559eff04e69ea8aa4e20a746d9c49ed67d8572668daa94285167389427b9192b40c548fb29f2b81a3d9e24ea11163d83498685aa88b479c566cd (by decide +kernel))
    (br 146 (chk 8 9 12 0xc50915088ea858a5d0e248af42e450b14ba0961770e747b0cad030907da54d2914ea24418a16181c612810ea24e9548a853acf04ea042bb47b0c8e56059a8459a063a9d4d849e82a11273a91238acc81a46127a09b494a4e7159af522245722c2710e24fd6159a459ab7122424cd17a1c59b4f458b328e99c24ad89fdf6c658d33a3c9df62f40d2c536853d4759a157b090af4084dacd7b1d85891091b1c5c16348dad7a8905b9b4939c493a55221c59ab32d624434b36ce2e49aad6cda7b3e068f (by decide +kernel))
    (br 91 (chk 8 8 10 0x711fe14e2f573419382e6d73f0b98bad7338e829d227f8cf5cd065703117a7871668bd33d720b3a7ccd370b050a35221424d850c5d228d7f8908d650a35720a71fe8baa9c59a4cc2e51640d4f6b18a546bb5b8ec8c4884fce2cd458b90b9958b919a5caa6c74f26e1611aff21242522b323a8499a2cca948b242e51a42616212b38ea064613658d9b3f0918b96b53c9c0c938b3414f279fa46d62748d27f17b1c7c668ff11a895388e9229da0cae074d (by decide +kernel))
    (chk 7 9 10 0x24e255427da4462850a34bd91abc235422448d38893c8c58e2e46bed2ac31f647430c3da44488635cd35f6952e839a444892ac3050c8dfe0e25d18a6961a2d3a12aaf0a1a28598eb0d1a8920648899a442b66f48a84ba25425586a1468ff0b21cb0c3892a48a853acf (by decide +kernel)))))))
    (br 136 (br 98 (br 97 (chk 8 7 13 0x2342889527cd227d1a26a2c8611567a4d52535a7c54c74ba8909f409310b31d5491d5e827e6a2a4a29d23a21e0de4310cf52a2633d06f28e7e10c755213f4d23a4c51d4f9066a5d09f8eaf5121454fb34164ce164954f892a7c535132c99d029d09d9a8474b2a90591ccd295278418b29d2271b09f2271d9adae820672c8ac89859339069d0591ccd2951039a9232737da28898ea7eae5d10219c899663abd59a14538bd10ab389853af422d0aa9338b32bca94184aaa5927b (by decide +kernel))
    (chk 6 8 11 0x92b044eacc40c3ed0b13a2844842c8cf6c78eaf41ed520ba8915204f3a993452a723899ed7aaf2261d445a7566cd23618ea728a60a6317898c12af3111d40a9e06ff (by decide +kernel)))
    (br 102 (br 74 (chk 8 10 12 0x1bc4ce629f19245d03349034fa3c4f89f3488b648370757d91652d9e6927d1e16461926710591867131af48ba2629a71a28899c66a0c67309adacc69f619a50ab30bda7986859354fe66919330b63c88bb7c4d1e1167518e44cc39ab266245c2174f3aa2c2bb0d662446722e7312d9c83aacd132fb339ad3c0cfa7cd5179c84d0e675a3899cfc9f8911ceb73564d1446ce61535e9ce4627ebd89dbc488915e8690d3450d21a4729164a15f67b (by decide +kernel))
    (chk 8 8 11 0x75152cf13a0c348975524747d8fb1f687974f6915e87b045883479ed53352a88b2cc22d66bd13a1357a24446889a4445aa4f76d9abecea23a31e8a9d1f692af409ab0e7a692c8278a66926a59488fb44c19ca2c307345833945871d5eacd0a710a7166713485ba2c4f9ec1451622ce2b311e4f847acdf64c489c8d16313aa4a236734cd1323a4fb3c1071303095d34a4e9e0d29389b250a1cc47842d6e51458b723cc3133aace6aad (by decide +kernel)))
    (br 94 (br 89 (chk 6 8 10 0x3ec1ec429cc3a8e227e39c943884f23a54ba8b898710713aa2e3a91048c8e1745727a452a44c48859a2a261234792ccc0c757288f628e670634f8a9d9c7e16444a7ed74b38c750ac3 (by decide +kernel))
    (br 68 (chk 8 8 11 0x9f24e8993a9113b1d091898730e6afa2881d1447c4c48a7c4891f1d3781c68aaf1139683d97473a2a442dc41aa8a0a3e4ab90c59ce3e18d1f1d459d45c90b488c311305738b0c164de11d874539a44f69509fa288ba7f1348844cae411f69142d722458613f5b0a74d987450379cd3f8981ccae590fe5d61a466a11e91ae41c48224b230f647c4ca29108f18d728b23e26cb2a70924dca2226630c63f1ecb2226593cb0e3a85 (by decide +kernel))
    (chk 7 8 9 0x56caedbc389413a8619c50b5528e4feaa2de42cc3aed1c8590b55a293f27f4515a6b8ec9439a4e02166a292ccfe2618689a44a2936489d44fc56a7f1da283ed22c309189887a45873f9a954e22469107349523130aa227352265723f3348b0d2a7b (by decide +kernel))))
    (chk 6 8 8 0x31cb3040df60f67159b3e26950379759eb9053a1606aa91326293c0cb9ae91329f0311324b0b6388559a466b1d (by decide +kernel)))))
    (chk 7 10 11 0x1fe58ca0cf63a2d69fc76460bd8bd8e16850166559aa4562142851433564885a689f18f1d1379ac0d8ac116229e9aac44a8add1cb14f95a4d45991326aa3acd1e851665351f0348af61612224417d47c0e9f0b58ab4c510a21428834a248b45488ad58af63b25 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_44 : Certificate (0x28001000802000000000000000000000, 0x2000000000000000000104107ffe820000000000000000000000000) :=
  ⟨(br 130 (br 92 (chk 7 9 10 0x2b88b6acb454a3413b38af5163f49551a7c1ccd59689512ad57e8fd174548a0c96368524a37a3c5664a55525889c57a9110a4f941484469414951166a3d520852452ad585923444a489696392d2523177eb3c112fd12b11190db4ce3f4446436d39a353ec1 (by decide +kernel))
    (br 146 (br 72 (chk 8 8 12 0xd513525b4938af4548b09c57b571526a8599525db19511337e9cc5ea162f5aa9b08dcd672c3149598a891411692b35e8349955240c91d443f539b09334d6a35936d8ce2cd12a369411c4a09b5520c338d8458d2a27ebd12366d84e27b047af6c2899a93311e5354689306173b25617b619f824685b1cfca3cac9d92358e570bb78be9639fcd4ab97358e7e2f5639da6e070913e379260e34d478c33380866f36a54518a90ce6db1cfcf61c503205821592ea84a88bdac9c4a3ccc99598952f495a064d48ba8e9ad44619476ad65418d94d2cd1e6d2a2beccd1327 (by decide +kernel))
    (chk 8 8 11 0x27f4709d214e2166aca1542c32c648e3613250c8d8e10b409c440a8566cd10a37a8e284b30814eb045768e48c42a67479fa6e122044e845c8d3242d027119e214815990b91a859b2b18261837d044aabc9f94159d1e4e28eb322e30445a8e76af07eaa4e21b542c3ac9d4b193f15936b06760bd42acd3fa38c50f649d024d4fd429c40534ea156629cf6950ce0c27b089314dac101867f2333a16c61ec4fc62d74dac11fa2257a85a3a6e1204134834a742b966bd3891b0679fbf54285225869f (by decide +kernel)))
    (br 98 (chk 7 9 12 0x3f433a743393ea7292306da152449c592af11a448a913a7f088aa4f69513d888369c6b2896487f1324a9ec2769e13f2345d353889512a4eacf026908daa92127aa9ad94f599cb0c236420e7416a9477e8990e2891418593fa394791bf45567e9d923a3c453e1aa9d0f6991aa9564c245088b598938b38d859c6e56670889c516468714c9d4f6cd (by decide +kernel))
    (br 80 (chk 8 7 12 0x30caf091b0cce0858db0d3e550a3a7c1cd0ac97ec2410ab39392702364f712e9926d060c6d1a6adb4e249c27dfa24efd469b54e49c2a586151504ba6d93c6cd51272e26d03ddc64f2315b93accbafd4aa44a2890cfca2c8d862727b048974c954859cd53a2b2cf13ea2c8d1ac309a3242cd360b34d9366a85b589b47b363642c2467a2459f0311767b35aa1176691722e7b61cfc4fcba6491f2448f8c38bb259a84acdfb49 (by decide +kernel))
    (chk 7 8 11 0x27d32c31277e9278d92799a447e8649c5868481665761c6c5eb5484bf5234913e46d22446122f49f61a9c546462a3238d95e1cca30a988b258628e64c46122a71f45c6a8d58bc9c84a2c93857155a8a26233b4884e68b230f6326da2471b32448e3721a2844c7c6ac8c94c6c6a8b37e9cc46c9e354fd239ed22c32a2546467ec269295 (by decide +kernel))))))
    (br 136 (br 98 (chk 7 7 10 0x2cc4a8ad4492364c849d92591c0c2cd0a11a7312528eb35ea153e4fc2258f3989a6c274486725ea2592af33454851a344f5458da153e1324f52ac93d8950e73b17b0909ea1439a752ac90774aa7d12274951021dd52991322a5927b1478d833d3e1e27a956482731fb5a367309ad1e360bd84cfe4a674fa1566c3 (by decide +kernel))
    (br 86 (chk 8 8 12 0xd513140daa8d12afd067d7c2b75d92d1e262b6d506ad7e267b33e7613bb4c96673517a48ede9a925123aaa4ad58187b1673507310b259a859bf50b4ab3c2c215eab3f8593919f039ab544cc15eaa5993f0c2733dd7ce20f68585af62691028d74155aed7e47036a8d511a734f8fd42d2a4ed252160ae857ea257ab908f5983d9c47535516514516261671363c2cb20ea44d8f0b4a839ccd1311e1c47328eafc4d0a262714aacc40d2a2544a892c4c4a9cf127b29f0b59b3e6acd (by decide +kernel))
    (br 92 (chk 6 8 9 0x22eab1310a2452b3110a4ac5c858578ba06cd0aea7ce21234f9c606d506514548b54fdaa87ed1c2a671919fa0e6d50ea8f96d5448d471f84faa50b47c9512bd (by decide +kernel))
    (br 146 (chk 7 8 9 0x40eaa122a344a748584d9223d146894ea545487b0e26901e4ae713db552a061cfed33526628e9fa6586a909fda66a356629587b344087333482246162044cd3f20a45361870b06142a6d6627c4ce1e4f93527689cfd227b21e13e8515d86057aaa4626b33885149ac4c7e911863a8a90fc227353d9cd234707311e4ccf69b84c3d12bd (by decide +kernel))
    (br 74 (chk 8 8 11 0x12339a6c2450a2450912285a687b2764fe26714251208b38c4d0959cd44895143d86fd039a6c9a889459c52219269192518913d8fd9189a9cd9e5761b54998596193b05796a44e22a5924e49ac3c8b87b9ab259e30c3d9526912d4d83ccd61ebd07b15c2bb0ce21ed52c959b34859368b88d11367a766a049c2d0ac909dc3e6a1c5aa42c9dcd5927b09f9ed522b72d8591343c44eca237133da16c99ab3d9a2bd5715f530d59c92222644eaf474d89113e3dacd873f0a92ba75aa83ac4e8e55d4787cd5fb31 (by decide +kernel))
    (chk 6 8 9 0x11307589cd42752d2275d63857461a7eaa9d9ab5444e6a44d0a10b13649093240de4ccf656ce71348a157a27c4f8915eb0c237354589fa6d7a1224ff033564c4dab3d (by decide +kernel)))))))
    (br 126 (br 139 (br 137 (chk 7 8 11 0x3dc9433ce61235e9ce4a254588239ec5f66a22682735ec96c69125a4b57a3366aad0246c3519e893a4459a8692c9095588a4b345ce7ec33a84ad04b5839b3ec73526a919492ae474ab552222450d1445b14a4cd59339 (by decide +kernel))
    (chk 8 8 11 0x2444a9494e467a46734fb5449512bd256304629c592af0239cd2a48c1cd9f474f85250ab364851a7c59b26ba192b351d5326a4f4a0c952b239c8b113e4b522bd0a39ce4a4685ea450ab919252492aa532c5acb0c64848a3f6310aa1a48314e33d0b3a989591d14356da3165626a6aa4459b2693639c941122c314148af64acd1452c74d9c8a126a4aa440a3afa453ed50c359ab653b267a1359fac428f63159b1acd86091449b57b4192832567354ad5b166147475e824547476a844a44c564dcc28cc5cfe8e13ec3334a6966919a846d673529ac564d8e9327 (by decide +kernel)))
    (br 133 (chk 8 9 14 0x751864d9094c4c342a7c2f64626a8d4f9ac4cd2759a4c3249136a2c26b2304d6663b4face4e1668b899271474fd1713669234d828592b351c48cd53f6199c0c3cd49cd4e8e19e7f1345833c4caa92b98893cd6b64d64a2f46789c8ec62cf332625be4b232be91abcb3a4613d67270c993a6a4d4ad142c926c5dc9e5dd16919fc4f267b13f4ad720bd998ea934d8bbccd5e1225ed1c5488b9c89aa4448aa6633f898324bdb1c4c9a9359593506aaab31278b90bdb0a44872ba3ccc27d22b393a3c4a84e6b7350573d9533f898670ad5e80fe6a7b4acac1b8951fa7e4e212bd5c81ed7b275785cd5586a3 (by decide +kernel))
    (chk 8 7 13 0x262c3149938b9609351875398c6c95858d47bf895d1cf69598c244c4b1aa633cfc24ac39fdae1e30c43d4761cd636cf0af9ea622b2c3059b26c6256aa92925a0b3456e7b2708d3892a5689513e1bd2ac3af80734ab0ebe9f6acc66a1632515798856ac42c67e9f92cd44fc9acc40e2953984ad7e6b554f8ab98aa72824d466d054755e62950735189515c4a4c66d33ae656d50116bb454d55a6282f68a1ee6aad0bd3db154ec9848670679fcd4488a11559c85f6df5d989d58ed52ae555451224598e31553399f8930f68b08b66d541228510a50b36a33d9ab262723 (by decide +kernel))))
    (br 106 (br 145 (chk 8 9 12 0x3157b610ad4a81ed4ec55ecaca09412635fab8c718a8bb0d7418b3bb08ad172bda8c0cb0a9219a4ed312c6bb556394142e572d16f18b3dd7e625567e81881d5445a54ae8b92c6954ee4e9fa4d3411b510e225557a8ab6aa504a881ed633b4f94105d3dac52295a482aacdb188b4fd7c334c615bae8950a27166d558f5798cd44c92a01b6aa410f6714a9cc254e6c517a112304e24f36a6d3e40c4d4c21b4954d4e2cd15162834d8c4aac4aad443cd5e6a7356885cac0e3519a84aa74bd4dc0d2325 (by decide +kernel))
    (chk 7 9 10 0x21f3526a40d9e4ac93cd6622f52719f0348ab454493db69a95a06b92062540e72bae88f819b448af5364cccf13baecc414d99836c0e7f69bf848ab531aa9c66b250b91259a9ec1ed22895e95d226928929ec4d55b1398b358f0b (by decide +kernel)))
    (chk 6 9 9 0x2072909d24653355685693566a6490893cd522b11022552213534acc49a8e2466a894792126a9156af61725 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_45 : Certificate (0x20048001000802000000000000000000000, 0x2000000000000000000104127ffe820000000000000000000000000) :=
  ⟨(br 89 (br 97 (chk 8 8 11 0x2763a57df22734b8bd642a5397c939b59170418ad3af9a5c8c0ce9db48acaf4f910ab1aacd44d5160f9174ce8b4e8278cf231220f64f3a9330ee0ee5d1fc74cf35055338f60559a8fceec942a840ce750ba4c4ea09675214e28b5488899c41883889c53a19c19d524463a2a5927b07cc6c9e4248ea2285338e28b0f92971d07ba5c8c7cc449e23a88a14ce834cb141223a93d161112470f4c93d0610f7ca225b0912a70f0e3237c8918893cf695 (by decide +kernel))
    (br 72 (br 139 (chk 6 7 8 0x14285a596c508395695c2f512117354a94247032be45d08a1f265928615091ce6b712505da4cd4c910a17b614ad046493525433e7325bed2eee8f (by decide +kernel))
    (chk 8 9 11 0x15b350c9478a13d95f33c2c9f85bd24293555be9735858731ec7107556d1e1d4b1a37553384193906e4b3999e46957cc94648b5cd62217a3249f4b858670a2650a2329cc568b61947127a4e06556b3d233991423c674a985f3090a1918095279eebf350fe224fc4ce7e4fec26154c33949af8fe161947312a6117a1ed2a15f8dd245088f19cca4d52b31c0d0416f6ba59410619c8308fe8b23ab91b514329318ed2ebf257ca2c7c90b1c44963a49419d07319a8678589a9e5f2551319a88f24a837c84f19ce20f9259e433887cd46e835b9955a99 (by decide +kernel)))
    (chk 8 8 11 0x2b42166ac917a64c5c2b66a4ac442b820e46670ce5bc3c22ab53a15a0ae45338f7234abe433a2214b3ac2c4a8c5254a10f7233abe64a13a4abe47cc3e12123444cea907516e797cb1442cce67a15329b15a4a85692a7910aa115a09a9e4e2f94a91612282950858f68550b2408f26a673cc252af9039cccb0b255b113084d622ad12abd0ea1c55a0eb554abe4308770551f9c5260f73503f3b81fcd4e29350b2516cd (by decide +kernel))))
    (br 124 (br 98 (br 152 (chk 8 8 11 0x8913241132425137d116ac90f9188928e3a4acc2790ea26e7591a8456d57918a5b1dfe48c9194b7fd6e57411522651e425122b4a5abeff0e615a7337892aba753dc8d422bea9c744495b59296ff1463a90f4a925574ad3dc8cf36f14243c39a4e834e861a843fe5741549111875343ca2923045a5bfe832b3184da648795a8928214137d5e462af23505fe8363944334794595d0832291e6d0f6459d5520ea57a3c8b5083894b3c8833d914508614247ad503d9e72a928669be82754a86f030a0cdf410614dc945b8732b6be14b41a6c106656a86128c8a7391c251355 (by decide +kernel))
    (chk 8 8 14 0x48c28eaa52e571d1124c889648226df95aace410f8494414591c24a2834e818d068ea6d32c11233a95a45c91d141d64a30ea68be067226c879449eb261222c22d873f1371d702556e3451fe4aea651d24a9844916c926e919d723398ea840cfdf595228a283449429380e6d55bdb555192a124e9bd26562a452d63a2cae4a2dc5b8ea52d92a107550c940dec90a337923639d543559cd04449378e94114164a3b3714bb594b8bce6da09cdb456dc4d2c915a112459a593239e9092a434a541be46194ad84a26ab11 (by decide +kernel)))
    (br 80 (chk 8 8 12 0x254555394699212aa33ad04293459cc5c11a9511b6f918a0c8e1e4944dcaa58cd55a2ab350ca9d64c249b8ff2da1235592283170a60e695519bc5066a4d5fe5766292a64eaaf0996a8c72470946833b5430830d76629906319cdf253aa6c878c90da194548aa6728a751621e754ab0c0a9de66335494184a746d54da24a750ce2a7311d49e6f4a8309492aa92c8c92861d4e93353aa543288d3986491c5537811ccad5135a0a36aa52439a74ad2aa4995f9aa34a28bc089511a4aa9c596725967b170e29e91a3084e9442d739aa87328a34ca4aa2dfe91 (by decide +kernel))
    (br 152 (br 74 (chk 8 8 11 0x10f13587de49aa4725157109b8d164623c9aab69615b25be9e4256cd28ab184a3446cce518a99f9232ae48cffa5dd41334bb1cd61e3fc8f12230a8c9b13fadaa62ef2748ec66795d048790fbc89148e4a2a6ad14591cac2b64b7d3c8a5abe26aa2cae470946dbc2ef4b9a91ba9953153b7977a5cd48a106a91e72a17d9ca97232965de7f35928ad0cd28b8faf846d2ee3230e252cbfb36c611acd30a91b7cd61218420cd4489819a9148d0de1bd221226f0de19cc619d36793a88f46b368355 (by decide +kernel))
    (chk 7 7 12 0x2473916fa5c744746a7907f6a85bcd492c742a8993286f26c1c5167328a0c0109cc8ab716e3994516914ea2455d4b638a58891c44d71ebbd2eaa8b398751322fe8b3ccd59a09146c444889146c8ca5ab61cec61dca5dfebe244489492a9e448a36de1177d2de26f635bc575175fc99cccdaacd61252d230bed2ca345a464aad (by decide +kernel)))
    (chk 8 8 11 0xb12446494116e9192a249286f0db233fe565045894134c94ea504452569ad242bf35c0a832548a54245aa1ff2b048d0657350aacd48ba6a71668ff4d523494a91726a9bb3455493cd6129156826a914ad042b67e1234b85d564a8f0b0a766a245aa0b09c59a2ab8148cd42a691c3ce22d739888a89ab5548cf52a22f3911b3d19a11b5d272955381176bafcf613550714a922525322aa22ec2cdaecd55a2fb3901c5636b9cc742467a9f93f8e89d0e2b1075b4d8673230b12471e123239f8912c4ad9ad564b1f (by decide +kernel)))))
    (br 94 (chk 8 8 12 0x11123a88a9d414943262e1559ca6aff29717a894b26b5588c7c959418b8af1529106ad54a2b94585ca2cc68f23a1bc8b92c649868245e22c523e4e4c58b851e3ab922f1f116c52991d0531fe2f1f3156e1c40af0b5682995d72914788bae418cde122b9458888918e9bc489fe3e62adc4889aa462e244de15b11069119529145a3d124944888ba16555689192a3ca9a221234b8bc7ca0936c53dcfc15d38a2e7e488245519a96f95c2e4a424a28919aa145155a1b672b927e2235d56d5427e71a88297595f4db398bc963e4e55312a4950aa3136289791368910a5117d041cd9222cc31873faac458b23 (by decide +kernel))
    (br 99 (chk 8 8 13 0x928265ff5d98ab46aa8213ac984a4a2aeff067aeb5662a110655c2af3141a663a6ab146281171d33a84d56683552a3fc735698a47466858cd51605739b350ac950dac13faaa8592162aace462d05ff579189186715dabc8d2ad52dea593515a2b5334b23b57ae895157314ea8528e16262d76b667a0bfe626d24651c754d86f64895c7535192214755088362d044d5424d49aa86a22569aa845763ac5a0c8c23b57ae8a31369910a519d683317fa2450450493a5cd456d766262883578892342d891a0e96d54d85689a91aad8bbfc324754491750b54e6c1 (by decide +kernel))
    (br 84 (br 103 (chk 6 6 8 0x19a9509558c949991d92cfc445722452a22e9114142c764a8f12230e1e12a9130ea6141aa9419aa44aec444488d2aa855cc767f31 (by decide +kernel))
    (chk 8 8 12 0x2153122230d1ab915564a3a24b359889b92b0919ecd5fe8da0a84378e63f9171ff414c506c524a266562c462b262e31464925234c9b1a86821065303a94c6750c746186f4888362b245c89112335141aac746686199d22c95098b0b9f81d4a633cfc187558e895316824cc5bd065624a286836308d419234b9ac2c1de964cca5ab622d0656ff989b42231f4a91d3245551a1228564d05424442f2ffa0cad8a21688a5442d2218755186758e8cd64a8432438c7464c4586c59f8c518a7105166c4446833a55630b11a2970f4a84cb15352b63148b4195bfe627b08bb15fe050bfe8317468418ae2289 (by decide +kernel)))
    (chk 8 9 13 0x39d044ce838118b5d17231462add06284e74b1aa292d51ab4b488c52b450847ab4a1a5a44f63146aae46294b488d55c9845ca1428696324c5a0b34db3f1624467a1b5359c8852b5924d4d52b42a3359eb25422244b53d649b58b2311624e913d81ed432316fa59552ef4baecc4628338f6a13164608daaccc10a7bc0a8a5debb5b52e63417f819c7b4ce634710998cd43d8a1b094b14243eba52e136f9886709151a2421491228244cdaacfec67ba0c8daa272d5091316826a94c3a9228f1416a8ff09150d0462b54a72319a488c50e6a19191128448d04569226294323429ec3da220eb396a9414458a8933e2e95 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_46 : Certificate (0x20008001000802000000000000000000000, 0x2000000000000000000104167ffe820000000000000000000000000) :=
  ⟨(br 136 (br 98 (br 86 (chk 6 8 8 0x1f26f5544858e22c5ea343890344b542766a22e7a2243488b38a36aaf9849cc3d8479a5662d33503f9167132cf5f2cd (by decide +kernel))
    (br 99 (chk 7 9 10 0x1364ecae8d09b0c2579d94b91b547cbfc988679a892c8d7a6686089b4e84e8c2c19eb55074709d234896a834a742c8d230a3498b34a5aab350cd3296b2af1746cf5f3390a391842b04896a8a728c9188311aa766a65f226419d362154ec109da5be5ff1d (by decide +kernel))
    (br 190 (chk 8 7 11 0x40a7429c81917097ca348ba6a2cd9a2ce5a26cb32257a2a621440a7586b32d69e89ad3e82236aaf93384a8429ed8717034a144d53a42a6586b31174c53513752e473d1b885945a0a36aaf941ce41648106742a64408814cb0d6630c11f37459543d07f22cd21121fd02512a88b32a6422c993288930420c89318cd40a64a29d07b5383fdac8b4ca35f31d0bd275f225425586855987cc5c478f90eabd45abc28d1622d661469d7cb0d12c9 (by decide +kernel))
    (br 203 (chk 8 8 12 0x46be53d14f5e66b411672d045eda8d7c9412359a22f6d059d3d5bb6d066a22f239e8b319b3f45e5a830d52f4a9a462f4f99ba348bcb67a110897c851037a56da8907b39af66a12a7b15e899694b2cd3f0b30d35b41c5c448510b737a253af9039be53a10a5d152225f29d9889d21612119eb24a088921464a829d0855ea35860fe5c53af913a2e35142acca94c89d09d21532b32a662152153694ecfe4a16e7ca6419d3615791a744e89d4daf42caa4df3f40c571d (by decide +kernel))
    (chk 7 9 12 0x96cfc27a5d10a9d61acc9ebe47c99a11791a367a4d44ac5e5a12352e2e90cf4a588b166cdb49690b3a5b076d2da336d35ba0cd68e0516aa7445a068daaa0c908810cb237c85ed1c2a4de195f24842f4a9b7d1cf6c39f87fd2e060654e9a432a049a84099d0ac310a0ce8327e6561a65671d0424f75b398832aa98816516c31ceda894e89d08b3da544597a899688b1663da641519f944b361a163ac9 (by decide +kernel))))))
    (br 86 (br 89 (chk 7 7 10 0x1f9c562254d3250459c430a166a17438a663a0c3550c2bd0ce5b85bdf4717c9942b819ebe8b38a564a9126a4d4d21ecc90f67f08fa28752c852cd28511e759aadc9a93592a670b3087b3e47f07e26b515152d33c2c0a22ca159220c8e84b23a4fa296442ca3353aadd16cd (by decide +kernel))
    (br 152 (chk 7 9 10 0x5747b1aa17faeb54b35f4d43548d518713d8a38c91c6b72767a544964e1ff5554c9296f8ed2e6b030a78e91b4494b1339f95552e6a9133616c729652c52eaa4d64b09398aac2415f9adb69626b4b4feab254895f474a5879aecd59af9 (by decide +kernel))
    (chk 8 7 11 0x91038cd4b9aec743f8b7ae8f9172bdaf85e88b90a150326a27f515cd763aa718e3e4c72b88b19f033e6bf090969ec264fe42d2acfb08d512da2d446785ba4697359e8938910d52457a8996d845c8cf21256e2e4266f353f88b5bcf7160f9848459fd0b92a445e890a2c37af67e6090367ae6aa8f17a2f56e4955524a2457b233d91d08d6aa549ab1c1bcfe458714881c54e1c517552a32339af5120c3356095d12a2ddab3d12a14f5145a6e576ab3514b26b5548c95f31f (by decide +kernel))))
    (br 106 (br 152 (chk 6 7 9 0x48a24122892cd7c13f64a75133511a122cd3d838c9d9e950892561613a6488527522899ab1c10ba28bca12719ab259a234950b25b449d4bb6cd53d44b253af9 (by decide +kernel))
    (chk 8 8 12 0x15529d375f122668aaa459e485f3351f2476aa13a2bf3f207412caf44e8c78fa0d3640d5f13a1c423e512da5937a757ab72aa2aaafde67e47555a591fba8cf296476ab3fc0cd5228912a4fd7a2568252c44af63a27e0e75d44af63e48448af49f99e9d0639453a4fcaecd47501f9453a915ea2426c4d87938a457a24441a253a95aac9418d0b49c45a4e85cfd7a6089567813f5bc7512bd8f8c108d4a98230d9f03122038add16751272da7e1e4e29144af6aab9 (by decide +kernel)))
    (br 102 (chk 7 8 11 0x54cfc5e9e42f67e818b30b332af68b1d11f25a7c9eca0b3d1e2f4b0d0430e5b390c33888b54b256633c1c57a135b0a4682b39287b0eacf0712647ca368a2644cb3e5b392be1662a4f73f19f179681ecf2412663a9c50ba288514b1ce82cf282f9109afa827b9ab26629526245d032068ba3d9eb9 (by decide +kernel))
    (chk 7 9 11 0x2bc732766a2dc64d468b1d09f945361fc9b619922675b4fc144df1d48a1430c7b0733da6d2295075aa83ad54428124e28b16e08f3cadd16750104f28b3aa16ab1d44ae448c5ccfeaa5993f0950ae713cacc5d426d2b457ca6a9fd55220a8c8e3e26aafcfeab6f042922719f8f94fd1e2a33f8f8c31867159d163b25 (by decide +kernel))))))
    (br 124 (br 146 (br 86 (chk 7 8 14 0x16e3b8b759cd52b077a5935284c595c8c35676297315b8cf0ee606bb5f11248d5f38dbe6b550a12b6599433542e7249c1545b9cc47893945063f89cdf56e65a48e2b30cf476da474f22dc19566cf17757d6727becc41ec8a1b4de2cc8bc0a86966345993133d1b2a9fc33e62116452cf02b70dea5c2eaa91 (by decide +kernel))
    (chk 8 8 11 0x254a112a50cac4c9b425702122899c9414e6624e493851b68579be56751031d92a1544aada759ca45429d1090b744cc4508890eaa1aace491a573d36840a84a0a0c9188d954354de67a0cad3a264186a3449323d0a328a7419ed248d493c829a053ac10b72688115f230af38a8a58f036904498c5aa33aa863ac509c9367118a8e9e457cd2909635511e6288f4d8699cd04ea26c0c21e696b75989cdfeaa47c49cde8f08a0de9d152557024528ade82891c522bd (by decide +kernel)))
    (br 106 (br 154 (chk 8 9 12 0x3249113b6111a0a0a46db1b4ecc447d923358148891484095d56d27166d867a2742c941308a2986c938b345559a3248dbc88da0c6e62950aa0392cabc42d169146864abc325120a4965926f45b0c9896312b49c0a453aa11313690f050ce4ce265829b21e0f6368e409e2730a0d16af46828592c324e22ce74128252ca0db61e48444a85936b18202da0964c1b6ce53ac511f213316684ca724e555a7e0522ad (by decide +kernel))
    (chk 7 8 11 0x4db029109b246aa4ea844a89b2454219252e836d15f29741b6a8428293216c9b6a553a061a0a4ca0c8c2c90b38b259b3121215f84d752b0831649baece6465b9091095bdb428663390895088928b253a0e3215eb14274e22829b48823f27b596e91568274df6b508c949c938c9256555092b3245562d1642142b719256d7ca089d64c9ca5a764eca9d2eda296b719a52d8ac9afd5c49e468bce6633d (by decide +kernel)))
    (chk 8 9 13 0xb784840abe3ac5016e47cb32aa466aad8e81c52a8e86488baad84919aab59a23454cb1c8e8a5542a626eb68daec8d1798cf43053a668304d28d2b446a82cdaa841132c129e14f85dbeab2124293860a751fbed06db3505bb36ba304a99531168d1176b91add4e11ac111acd4c8812be2e0509bd176b16f3d8fe0ae7b1fe7e0a9329bd172361c758b391325e44c98b419884da644e54e136994e6836d16e30ce2609329d2b49c887c7c87cc5321c58a6055acd9a8a10993366aaa84a6be5c6a355a7ab42dcff08b668534ddad32256730a69b262cd5383fc0c2a6be8b26e7f845a866a9961b163b1b (by decide +kernel))))
    (br 106 (br 146 (chk 6 10 8 0x55426b554eb05310ac8939d98b2b968ad1351ee6295066d1e62c7aac2c629472de5be633509d60b158e3157b23 (by decide +kernel))
    (chk 8 10 13 0x12b18a9896f1718a060de506c52435faec8c2bf555c92362dac5b917ab9414a895c8c4c6be26290d7e475762a7462823d12b948af44ad17a589508d9892162a2ce61593cd85314499ead098a2ccd095cc56e338b8a4921c4b14aaa975f918cf121aa84a9491925698516624db2162c8ed616e186466794144ae45de7e07b38cfee29192194848a4f1706d12a6148c2d1e45d238fab495a423256515a1853b4ac8466b1e1642d278bcc6c32d09156833e42adaa83250fa08638649b5175590c8d8b35 (by decide +kernel)))
    (chk 6 9 12 0x39ab66a0114feb19aab4958b30feb156c0e5215595955132839ab349594b9a85f567492960a49556731aacd4b958ab4225660aeb356af61725 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_47 : Certificate (0x8001000802000000000000000000000, 0x2000000000000000000124127ffe820000000000000000000000000) :=
  ⟨(br 97 (br 141 (chk 7 9 9 0x54836c859256ca0a4227cffadd551226a649c4524f690dad67050e68781eed74d9084fa341c5129d1922da5ed4d664d9ac443260a4e64a13a9909da6b24828cd9ac3c9a1ab4d04edbccd9ac3cf22542253e7fa22bd336aa12a49488a55075543dfaf9 (by decide +kernel))
    (br 81 (chk 7 8 12 0x3fc8bd6c3fd3e4960a3243195b3ba7e228923a285258289fdcc1fd924fe738b7cc0c474c982845b2431a7e2232437993050a913d37a5593113d84f9c484a22951121fc9ace5929d0989c64a88c75f33b064939a49ec8e87ec74429123e69209a1e9ed2ac912a44a7f16771d87e9dc92944a6111222715e939445677cc7411cf607eaa48e8b3f89c9faf91fb173bb2484a7eb723 (by decide +kernel))
    (br 171 (chk 7 8 11 0x13f0522e11257d760ad50831527b829fe324b31fe7b8bbf456cc618d3f15818d0a282853985050a2828539e5ea63f5989893c41a971d0954289554916c93dc4413af94153e2a3058e88e8649fe0b3f0e63fbe5ab032d63e4f22c3053e6d24e440c41a2edebec74ee143254c440e3b052622a30399c25aa5acb589fd57137d09bc75f29fe5e221f2a8c94aa87ce5ec25d44adbe634b2728bd6dfb23 (by decide +kernel))
    (chk 7 9 11 0x82be592d5045dbe3a5445ec244f5929cbe5aa52c92c747cb244da0dfb230e222cee27d2a11677099cd6b617a9f1928ed056647646858890544426445ce5f3237e86abe44083f51121a7d0a3b8425f2212854fb544e5f242bf4e7232982cc92aa6467f83894f112cc74255f22647ca85fa224909529927a9588b24f76b (by decide +kernel)))))
    (br 145 (br 132 (chk 8 8 12 0x9f852f2f832062360a235f389aac74a09823e48ed445eebb41aa92d1f35598951504a0842d558349b582f42f4c2a39d96f4509587cb6c2d528a8e94b13fa5be6ab110c9356961aa95222bda28a8b54829ab3f0d5a2882dc63b2b0a14466ef9aa844a56d517daa95515fbaaae83136abd6e96f998bf423abd4d89543c40eee255469f13b1373fae8a1a4c760a4442549b2d628e7673aeb1c4dc0daa1493f52a731313cab4448b74189526c52e624aa0dfa4dc116bb3b56d5426e73137b49a58288c75f325 (by decide +kernel))
    (chk 8 9 13 0x11d23af913d23b4b216a226ea6d7662fd11d23ac18289523b6b4cdfa730c1829fa16ef924b119891104f9a50620cde9922241511ad84fd2c6f08592827d8281539ced65305088d609cc92aa60a29c92ace227b10a0c140a9c958c124af9819bce6b78ea6c305f2888c9ac88b8e91d24a22e72f912a3e4de4c62ed51f23e52a4588d6094eae24b1714223b2560c144c55232542fd24a23507113d83e4df110f98ec947e8a8cec92c760b5d1fa2d71788ce546af0998288ec4445bf5f21330508b117517e93d47622f92990504b38a222c288ce5317ebe6ae08da8c1426d671113650422d3aa739be56ecd (by decide +kernel)))
    (chk 8 9 11 0x84be43356e212c17ec148288f5bc5c7e8b1cee0a1f3552cd338880fd41a2e235f57853ea70512a59a9e21f5316e43d3305a0be59a12b2b07b829f21f32ba0a0c4d5f24c49393566be506a712d95a2227c4fa56a92568926ac182ccdff1b039adcaa8aaa7e425363ac17f8b722eb3668204a5cc69b1d2f6a7cd45ba36730a5c963a2dd1b7fa6c5566a4d51da8917988aacd636cd7c89b96b9ec147c96e7fc743e60a3063ad514b1f35f8ec961303 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_48 : Certificate (0x28001080002000000000000000000000, 0x2000000000000000000000007ffe820800000000000000000000000) :=
  ⟨(br 86 (br 102 (br 136 (br 99 (chk 7 8 10 0x27627e6789c2c7f05343e6a8314a9287521725868830833d925859466a991aa1764a42cda40c4ee17130fe83125052796a9c66a911fa8caca44c36857169e5aa4ec119b3cfccf1313b338514a7333d92324b634eeae7385a5439a461cc8529828a16368583bc6c4cd06536a883236b30f224a514c81e52a376acccf69b (by decide +kernel))
    (chk 8 7 12 0x12f4945889924ce3354642034f9789d2c632126712d32514f08fa3db5621c4f7139a9190e2850e24ccd44e96a127334bc6fa28734dc858f7139ab241e5aa25cea2748f1b87942ac61a770796a9fa55e160cf0b1a56a4bc4fe630b21649cd5921aa3dc4c97c64fd8b8d526a99c660695095399262544a963130732b8cf4f14a4cc9acbcb1a791e322c4244f61eccf1326a1d52a737e86725b1310a4a8a7c4c96cce6a73858b50d21cd920d2935aa14494d23da6e42d37a78479ec48c2c96947929a44d52247ac626373f85713c24a37369fc23c7328a613ac34858f6499132fe1d52b3396cd536b3 (by decide +kernel)))
    (br 134 (chk 7 7 9 0x4aa6e25481957399dce335113928996a8958c89ca4ab17e8b112a7b0371cd62b32a229eb14c41cd2d58d44f7139ac5c227394c5aa31c929252eac6b231c98a540f333139a8c4d8e991321cca61756626c2e9cceeb19a84c92b2f0349dd3a1c477227354c8714ace5930b (by decide +kernel))
    (chk 7 8 11 0x1633508f230a18581a49ba6c8d35588c92942854b2514224d924b5633597acc9a8fe0a5ae8556c7579a9fe162649b2ae7f24a48d133fc2daac706d184a2a56321b42565f196492518e494db1711b63a6dab011013243fac64619233c4c3f848c4cce26c289629139c8e6a14a9ac943f84d6ae834c898a652b2363859c048c96592ac4047dc54b019e88f8cb24648b192cd62efd (by decide +kernel))))
    (br 132 (br 99 (chk 8 8 11 0x8d22614e46d5113858949b5fa1373f03da6e7e90d8e4a2267f0ac8d0a6495113da6eba6120292945171446ab352324ec9d9ec6aaef579ac952303129246949b50d2621599bd5e4694d7480858cdc236266740703357e8aea6ab11314c891296ab2907b4da6b1127619e6a226bb0b928047389ee5219e475f04cefe8308daea1a719495d91d4491a264eebb0b089234c226c8d388894c433aae83404a78a6c9555229c7020e35548c99a76556af2581cd5aa73 (by decide +kernel))
    (chk 8 8 12 0x7308358844d37b5a5e6539ca441992494d55c8589cc324e6719aa32494979aa135abc8d2f929ccef03252222670833fb56c61073723e76214919fd361aa1fe072f080a165e1539a9234d94c91cbe6e4f1334d9ece69f21a217292333f2330315958cd48ca16a523214b3385899122b19a9cc3f87f308092654b5627f244e61d485a950a9b928b1215350fe1b43ccd50aa50b19b8a50b194dbc528a52c4db5d9f8750ea58d766a9b1925fc92955496475724a80cbc5892296a03379a9cdfab3 (by decide +kernel)))
    (br 92 (chk 7 7 9 0x354b188c3492c6426daa10a9b24b0b88894d443552e9b25288c64ab8428e75788c2e1a44448a23177ea548683a9fc3f92afd5888d26c94847cec4dca6a30d6a87f1fb3b2669b0fdb1933908a2a772581db6229f (by decide +kernel))
    (br 82 (chk 7 7 10 0x10397cd53b2264db5426a4cd8f574d93f02b984feb38984dace5e226b31132af3b33b1e1626e91039a44cf0b0f23fa6dab1101ce2f532230b1221fcc24284a984ab91ba9e066b31598889cc4d90b59888d5ce7312221ac77216469ccce8dc4d8efd (by decide +kernel))
    (chk 8 9 13 0x1f9fc42cda2c50b4a90b22eb19a895106a78833fa16c76ac449a8144ce39cd49a8e6b159bf46a8610e23f81ee664f4eb54077ab8953dd766607b99d75673f306406c631dab35889110932565206125cea9588cfc2ae3d9ccabc8d8e2c491927571635d59cd5fa08580c44418d51ece6194450f6833b8596232d4aac42227b41841a5a6ac4666c715d948574ca57d0b25028d14c23984accc9789599986ba7588ace1a1110c246cca3dac4ef0d2461cc15ce6b19a9474e6524e43491b08592cccf64f0ae4b56229e573d9ce22b301cca311428918732162269278434d24d5ab118db1e269b (by decide +kernel))))))
    (br 92 (br 126 (chk 8 8 12 0x233571316a8619ab31948d524cc388c3c43c9b6aa7c52c0446885256222324db360a4451311e8906347a6daa9110f4284950a4659a910914291b66a060a44441833995230516233a5480888d5c54994cea513614a891f848c2d1e05d61994ce859facc4984f2593626c9f858850511e53ed59482a4da20d5744b54898b38c89b93d36951314be02354516032faaa16230d1520819cc150a2532512d82a534940488848a065208b2b9866752896a4496a2dab61328a5226d514a2929525b136a9bc4e5aa4e52f88a0a8544896a731112354c86294406a69537d163317 (by decide +kernel))
    (br 106 (chk 8 8 12 0x4da071b207231253691b1713624697c94544e28d81c24174e20db4166889ac30b968929b4a88e2a98b8449b4a981c444a8cd2b21d52d8dd2488895d3c5249332a451a06548848c6ceb411231166db55227291a5425b493a92949496d2522a985c141fca99c8952a48590b458a10df335494c7224c8d9bc4be7642e278309d93c8f3a86f125858fd07574487925c26e4f80a143faa430c59c7273b684cedb2f46c9e9f4d8a7ca53b097202854aa6c9882850a1be6e04999c4347dace329a8aa441c2e570d (by decide +kernel))
    (chk 8 9 13 0xcd01ac25775a09019099e9ea9b6c14299595242ab21a79376d82c3442c18713a8d74da8289326c6712532c0c494cb1766885a0b3916a8590142ca63908385875aba2480902414ea9b86c4486845d3c336564f814ceacd59a6c335364cc8b149b5a73030ea40ccd33ace9f198290b4a4cd21616b2b94c3427cba1a49b4659b05929191532d09b96c14858978c885a156b0d25a06da0c0552494a92030d4d89b136b321ab109512a7559d0632cd88a3c40d1e4453e27c4ae9a1029b155a6c253e8d828ae919a2a04889112353e465112235711aa69454960b2b40ad61ac1 (by decide +kernel))))
    (br 80 (br 106 (chk 8 8 11 0x26c83054c6e9e0ae31c8d3607f91a6e4ac709b63883338c719aa93793748d3e2928bd3c92d649195992c2e72c3103528916188db1d362949b09b48b0d1a40c237234db1d9b011825491b639390a6a911b63a16621fc42a0c8b1524d8538b92b85b1d9a0aa8d0ee1ec169dd1a44aa4949170ce41ca68e2b3310f6418df29020d8ec218d819892946ea3358784d89b4dcef1b1299b84db1c7785db4256c67b9ca15870d (by decide +kernel))
    (chk 7 8 11 0x4ad0bac841895c2ccec79ac9426c42953178dc0419e6a26cc96093513942a6429e53226779aabd2a1630eec39ac6c32461c3e6a32489c96169966c3420d9a324a4a6a07759c053626c2ea7c868a4dae9e0f70dac92f9ace586858d848d3e1dc8363a3426c469858e81c24244836388ccf54a40491243592321b67b23106154eea546b0d8305 (by decide +kernel)))
    (br 126 (br 102 (chk 7 8 11 0x1d442a44888c908991f4164a9427f41548c9a493f4bc8625ec947a4632652aa13675889258291322c25a3d921d48b897c64968f0fe0ae7f3aa6d624648cc14a991189b252271232041cd67a6740821a441e6820c798d04ca0f2c78c99d4a95 (by decide +kernel))
    (chk 8 10 12 0x112991322230f4484099ca4a6a9f25288a6b0f38a741948942844a222266a730e2328c944a142066a58a5626910918583ad562224701a08889d66215c24563314a87712a15c7f389d412d9a9ccf6914ea6c0fe75244b138888c3c9113620a9a8eb552461ce5f392390548c4e68b19b39c53a26241c8c4652209e7b162734e95c42a7d2ac3133899138788b1cc39883319312024051723633b191b89d04ee8511b26c48c4cfe8f4485be83010ea89a3c1e496244e60af358999d2aa5 (by decide +kernel)))
    (br 136 (chk 8 9 11 0x10a7f13d1532d479945489aaa5033d95911238d342e9099acf50a5641dd32a996b0c978b1cd44ea6e4a14f2ba549294f8ca748b8a94a95927e2a66f6392a1587050ea214759893a4dc54c944f90b2a532b528e2253e9d61c34a3859082953389b1193aa74ee0ea9b08cc34ea19c3fc3cca9d24a91288649948c8a9a784129e792066a4da546e2834726c898754d84896a710e2950ee242a68e26b473f84aaa41ed2b19a7852c053637478244ca4d8b12d66b4716b0f21626e4a19cc926e7a950b1328512c66a2d4ea416730d1224345065e58cf73f4dc050acd (by decide +kernel))
    (chk 7 9 13 0x1010a94d81c4ce9d0ee202a933ad5870d0a96190b8485a80f7313299c7754a16c307398a6e1a2d480a0aa5119808710e2a94643882199d53631622960248a6e0acd47c944b54a45d9a0eea928f350810c9c39c66acd8684a9ec38a7c4a8a59ea4419c61c94e22449314b014d8979622b83aac4a69b47b360b1b (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_49 : Certificate (0x10028001002002000000000000000000000, 0x2000000000000000000000007ffe8a0800000000000000000000000) :=
  ⟨(br 98 (br 79 (br 68 (chk 6 7 8 0x4d4a907e13a6d29a5c4ba6412b3d8484a9dc82174a38ba833fa149a9352a4613582567a5d3ba8c2e4da2c6413b83b92b090953b9050abd (by decide +kernel))
    (chk 8 9 11 0x90d549fc942f6b33d11a4089ec84e61dd210e628ceebd42dbc4d8bd4945ecf6b2a909d2f64a4dc1cd0aa79ec0c298a908354b54298186aabd20a16b24844de4b0384829c46ae4ce9b09b548429dc33a6cff5920617a9ecd50b099f9b4354e640a322b33f27aa2dec4294d9edb4e21750d2049c8611fa145ed1411b374d4bd248266435b2f64b093ba5c4a8714253a1069d25d321b45ac345a89fcbc9c9239fd9d519e9047e919538591c57a27f194f49e8518ca7492c34d34517a4fdfa0573f1259b93f8fdac29e7f2f9ec250ab3 (by decide +kernel)))
    (br 135 (chk 8 7 12 0xd54bcb44c88fcecbd4bcd42aea79d841a969e4f496d3c25d0b174a8554378fd33ae52e855ed349689ed4c92a157a4d42f6f32d16512e5315890cd53dbdd4e9e2ae4d45ccb69f939d88b9b492b3418c3f13628232a0c9b5299cfea91354943891792dfca610ea910e24ab942af4ce97b1cfc11f9e91792cfc8c8abd1cce8bcd50a26e8758c26f2db08bdcb410b631f94e6710b859ed4e1219c19e7e7f1539f84d21619ea73f9aa1e9eb3 (by decide +kernel))
    (br 100 (chk 6 8 10 0x8910d03d9aca74e9b4ff0314a4cacc398591c50a1ed4e9521a0ee8727a950da254f69d3481767a404834e9fd4aa9 (by decide +kernel))
    (br 128 (chk 8 8 13 0x436731b09d2355f1709dce62f1f25a2a73729e516a72f86886a8b2f81853d473727653e6b172a628e2f1fa68334f71905d5492d25f175c994978b9969459a8a78b6cee732f868a7cbcaf0f640d162e531468f9358b88ba1b59979deb6970f60a7cee5aa99a84ed140c253d3b2c9ed5e19c4e4d67b3fd362e24b2f0358da7ba69fe06a52b20a357a3f5129b3b15e8fce62e4be072322e4dca2cd6a65844ca6c86d165eb3 (by decide +kernel))
    (chk 8 8 13 0x26d2e13626d72a50811750ab33fd3c53e1a21aa7a9a6a0734bd4c3b8639dc344350a2969eb3adcbc369661671315240ae47b4b84dae48188d204ca3b8694d9b44e936b31722a4da0ba8559d042c903359367b3f8992328513b409bc43442ace7a556772f2c62144289727c4e7b1753cfc428855988129452cd42e49e1a43f3fcfd5209f3f096aa6362ae679f9fe8e44c4da1c089abaa4a79f9bc1a4528fe7e0678b975667f117246a93dabc2a67e0991faa48b89ac5e7e673f848d52294598b9ed5f6311254d215291f599cc14a59d3cfe14aa929f1757c6e7283 (by decide +kernel))))))
    (br 92 (br 126 (chk 7 8 11 0x105036aa52ed50b34ba140db174888fc5c48cfd2e122b3203173f8a291f23f239dc5c10f40a15665e8911229754cfec26528e277319788520c1ab5d43c5606d53a7eab2f0a925d7a25d0a0de9106d96a7ece530aaa62a9bd85e95323b199e7e9b246518950a541aa50d9889b0a38bc7c41cfe8b19 (by decide +kernel))
    (chk 8 7 12 0x27c528654baf48c82c70fa8a144bd3fa8d74da968a508132a5c5988c98c1667e9b4b84dd353f87a157b251821fc892148354854a349faf4468854a97b458cc14174814a91219c13e8d4dad58208d3fa0ca8a728d93b1d8fe55494c2c46d44a8c667e27f554e46d97a450b0d0a3cbe6227e062bb1f25436c0c27d1227d821474da35259fc341952e36819c36a5d233f4daf6a203694d22971312732f2724a69f3f48c36164fc234ca7f07f389129f08d32867026cfcce874d82988927e7f4da7ce226c8921c2389da62631f82d0526f29a5d226d2c246a5a1367f9f89b0fe8986a0d52d5 (by decide +kernel)))
    (br 83 (br 140 (chk 7 8 11 0x914abf4122852c8859a88510a1cd927b4ab3445e1e4348fb36a64c43f8f627487a149f33d8c3268a26a4ac3c9691358e7a7b66d4c5290a2152a3268b6b9f88bdce5e2b01ee3efdb185fec717033b1d9b3f9191b27f0d0379ed8e27e19cfe8559b36a683 (by decide +kernel))
    (br 126 (chk 6 6 8 0x2444da7cb1831cfc87c5d221b53f3d13e2de7b8b93d4d65f0100cb61b1c5e7e3049fcf49dd6e5f0d (by decide +kernel))
    (br 154 (chk 8 7 11 0x9d2f50128a27613a67b1a44c99fc342f6aa2aa852661a8084ba031f13e1fc336c76b86cff0a7721e4bc98ac73f8684b99a649ec6493b87c5c4c4c913e5061e1ed9241bab552a2c70f4be033d23e404979b83d90d33d8e7e20c4f99c41a3e31e1e7b9d89fdae5e9b25e47e8a2549f9d87b0559fa5e9d86839c044da157a27b3f23e4f90fabcc45ea5a2759209d64cf42759331ba9049da1225d5d989b44c53e10a9d63a0daa89 (by decide +kernel))
    (chk 7 8 9 0x27b1f21b3721e40c1ab6f15a7cce47c63c3cf73b21a40466cc486b06072f10d609014359a2545e99b230fe2267f0d0971126d5e897c059b3d468d50da42af44f8916aa546a97a2f60620723b1c94336070116b9fc353751 (by decide +kernel)))))
    (br 79 (chk 6 8 9 0x12234844cd532226130504d8e2912260abd0794c88338ad44097a4ca5421ab52da9d2b2bd38836af51218c3f5193983731c5d2a85 (by decide +kernel))
    (br 63 (chk 7 9 11 0x910715492305033a6d52086674899440d221c59a20c419227105da2c060a44c3d8cf6324b0f0f62a4d3550668e683494ba5132a744d92e43c81c6413cd29b3dad44193524a65041808ba43c2bc966a893da940ba65059349c4ce648711fa1659a0718bb361a9119a204e227466a461a672080cf3716a44d8e4b0f324da46489135488fc45d125461b1b054946320a23321a3f4899d0685 (by decide +kernel))
    (chk 8 9 11 0x3f5322544e92afd334ae203531534e9014a95c9f1f2b221495668954d68e33c3c42897ad6022c6b50bd38a161e0e3030b23891f32b34328549cc2099c5e9524f38a15221ec47c43488a91522463e1361e733d8fd0daa9428fc878bd4894f2029b08e731fa11e32911364369ea93d87e9b436aa50a4f4aa1c10e530856699d2209bb1c948b94526b63a9c042b854cd40cda9d8d0a631fdae3e13a2759a710bd4286d4a8bd9288510a6d66a4417a89608da4cc065e2c35313f233531f99c4def627b37a9cbe1e97 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_50 : Certificate (0x28001002002000000000000000000000, 0x2000000000000000000010007ffe8a0800000000000000000000000) :=
  ⟨(br 130 (br 79 (br 96 (chk 7 7 10 0x4e9646aa36892e44bdaaa113f9392747c5064f25bf93d225532e63608a36b5444af4de243612724864f010892f6361131b5391b50cf4bb59085235420ce9b2aa2867b71488928ce712024d2257a17b2726c8cdfca289ea664f2f0ee5fcfea98adc9ce624f6f41c6d4f2308c87f9793d6a21a7eb55422649110d93a247ea320572744a754ec9 (by decide +kernel))
    (br 89 (chk 7 9 10 0x45c434adcf62f270895ed64246c63988bcfc1c448935377f338a12249b18b5921a4f5920cf639a94103333d6e2e40458e069acf647278d95b2b701203230c5398c533b265e9912a141b18751225d91992855083990a17b6343d844d99c9a891232bd216a71b08512f71bd93d19309a9cbce2fd (by decide +kernel))
    (chk 7 9 11 0xa11fb350649c61a3f58a136fd5099cbd90384892c253b1366353cbc4fcbd6a90909294dfa915089392c92a4f2f03fb38142859edbeb31b53c8c504e6584e256c6ac240c29524b6384a8cee246a358572972b21c5aa21b2748c49d4ec92b614549e7e4b18d4e9997818b59ad9221ab5906312eb727539fe3624e5d2542eb154689 (by decide +kernel))))
    (br 100 (chk 8 8 11 0x10d38a8d12295327713523e9ed649e89990cfcf620d0152aa480a543b8fd8f82ea8c8fa547e8851f91f3f49ea99f8c5448c121630642306333f0837e94a1dc8309efd60c7d8e2367e88354c8cc157a84224739790d22414a673f9dc8c8894eb0606083608911fc7c4de0209d60c667e7f6382464ed54aa9c246877e81227110e42b1ec6fd0ae15cf61ec6693d4e13d38aa44f5528543c6e3e1ec4a9cc5487129242a85fa8797848cf4c10e262bf4feb3 (by decide +kernel))
    (br 128 (chk 7 7 11 0x8ba36a96286a983270ee2a6a71b37d3c234ac953250c79bc6e46235821dc29e774aa958aaf27649d3b0a6cee425355149e6a990c55e8899d8971de4ea39293b2a231ed7416a92d26f21153538dc7c608a137893d6e6a29e7715e99127448c54d52f0d14b174a8b914a9aa1ac512e54c3bd3d4a995484b84a9dd4ac51274ba46d513b5292744b057a0ff2716b9a8770ef5b93a65672f (by decide +kernel))
    (br 156 (br 87 (chk 5 7 7 0x20d8e8d0a63b8f64191731d232312a14a7751906c5 (by decide +kernel))
    (br 63 (chk 7 8 13 0x12271314b1853dce2e2aaa91663dd8c53dce4626ea91c4183251c4ceb30a559ae433a9ed72724a283255c890aa47eae6ce22e86b1d4f3b048a9e1a14e19d06611121dd3271628fd1463f536a95cd645983399aa71665c8818335999d4f6b14e236a92366759d6e4e2b6b929e772f083529824846aa0c1a5520ba9aaa532716288d17497146a50c12eacd734f (by decide +kernel))
    (chk 8 8 12 0x20c53d064a8a93692759a1c26cb333a5c338b30715992a910a6d5438b926c7eacc3da552e430f625c8710e7b4893b0eed517253b04cf0320629e7359866acd2e2066b206975383b8e2c5166b90da53d668713d4ee0659a9cce49c7eacc12271255664ed729724e86a3210a65085939dccea72aaada8aa7cd4316aa46eb62452a1cd031195099d4e5246aa568b2327cbc48e92206a756e4e2a486a9e7640c295462557297182c7a786d1aa4a8f60d548aa572972322946716320a0eae304a348b1c638c72182164e6781a9e7e6f (by decide +kernel))))
    (chk 8 8 12 0x63c7c48d527f18a31cf626ab159bf42a51247c8923f3f378c791b542758e24e33a7566c12a2295823552a136d521a29632c1638435aa970fd2352ea907e9bc1366f9fc952ebd5c8a724e871fc1fd532f1192f646c11538f96114193a566a2a3354fe46fd598a526c0a6fd1755244a1c1831b1aa334a992cfd8e6f11793952af0a96a8d510d4a8a926d7a136bd8fc952e21ad53f4feb91822a4174a639bf50e07f254b845e4ec1057174e25c854c7c7b0e25c99e7efd3facec691 (by decide +kernel))))))
    (br 106 (br 134 (br 151 (chk 7 8 10 0x122a707f27d36194912769b53cc4518735e86f0432ea85224f82ea44fe1cc1bce6851922a73146d3e7f53a240de9b4f8c910a326be7ecc4216db275089cc9c3f662224a4a864e6f1220cc399dd12c953b0425a0fe5d28a45122aa80c953621e650ace04fd93ad3016284da44a9c04226d64f535a9c3d4e97 (by decide +kernel))
    (chk 8 8 13 0x89acce54737c943fc9c142a393d3c0ef315184b9420df634d99c4a8a13ba8e4f3f14d2c33fb6842a257218f0f2369f5094f0ee224a73f877112a74fc9c878a94f88da7d4f316490113f8787b224fe6913f3b90f4b89dc3cf61129f8da9c21e1e236c727d12a19ac5c1c487a5c02b4da7ce21c52f350fe19522c9c9827b0f38cd44ab24f624487a5c4286548b0464a1e7bb5897147470488e29729dac9889ccfd2e01bca73f48a5c46b06d69b5c89b10aa9244378852a61f3110a43c6f0e633a7e8e64b054329 (by decide +kernel)))
    (br 128 (br 139 (chk 7 8 12 0x46a543191f7eb1c48891609129f0a69b4fe2241b4bd44d351a255fab92464ee1e1dd3e1359dc3ca99fcf629411a11b85a6cc6be4964e894f6364d4a597a9c8f825cee8da689f28a77929230f2a2a5c4a87f3ba966ac5 (by decide +kernel))
    (chk 7 8 12 0x24e8925c47c60c6e922b69749e6abd052b164a5144e49ad152f4d8f94d09bb4cf6370306d398a35667224e6d26c898481dca9cbea31f07344893d24a99fb09978fd07b224e7518fa9c3f6b226d278d88d08d62dacfd84a7d7a5bc4d4f71f0b1ce4f607f26e9a9a9ee12137398dd7c47d36255faa16389b1229f033af536b911f4d87f2767b29a77928b1a6c236d6770a8cbd37099ab160723 (by decide +kernel)))
    (chk 8 9 11 0x97898984711ecd49f052cf62e91097a8913246bd28a43d4b17a091345e72c507f4d891ce487ca6c244c4bc3d1f9884bd4442d236127eb0891a4ca57a07fa4a448793e122252914baa4cb618bae42781762f3f5489ec5ca4b053e2735d08b9ce92c11920cf3d87a958ea104889daac8c66cd58e31c7b13f2f448911927b1125ecbd2a149224a3411121366d2253e2168906d1be7e9b4ba449192f13f23246bd4d89b136bd92c0d7248c9722423e9f43ca4889112184ee974fc8e82bd24a13f2313e8da8c0d8b09 (by decide +kernel))))
    (br 133 (br 126 (chk 7 9 11 0x97142628c7b39bc6284d67ec7509670f05eae5463144d67f27142c1067bdacefe9f033accfe578324feb31421927f59c34316929cc5e5e2949713f948a55497ab9102438a510ac963a844389712f29878b919cfeb3b09944f9579c827d0b2f8689c97a19d036112724b2fa483264f490ce81b0d058a15e5267f5713f2f28d427721e166871fe5e31c9f24a4fd23bf99ec69b (by decide +kernel))
    (chk 7 9 11 0xcd1354fb1413f4996a545658a17a0ef3f62a7e5aa33049090f27d7a53487c8466866a6ccf354c85e9dc910975e8bd62a7d472527215e113354fc9c4fd1efe0ee730629c6b24fe6b392e69fd1c59b265e22e5864e9f28e648c95099c5084facc5ab262f2f6089113ebd182a10bd4bb15470d (by decide +kernel)))
    (br 139 (br 126 (br 140 (chk 7 8 12 0x48c29cfe92cfc528a55998a1427b578256af4d8fce44e6ae20cc99f8b92bd471307bc98c915b4bdce5e0914294a8109140ae458cc954833a9502c515b123633d8c95ce5eb33f88128c589dc528833db155e494b1b146292e59a153f272724a539b18629fc5092e9fa38bfca425438a153e18a9fa3af6460b3202b90cec5409fc4050250abd4a29438acc52b148f8c71829fbf88127cce51a859345 (by decide +kernel))
    (br 158 (chk 7 8 11 0x135264216b29a9923250f32c344d53a52c044fa54aca6a214469933526a27592658684ecd487852a065e65809012af0f27d2aa7020ca29f43e8219487d054a21ea8ce592c528e3349f918b35293f2ca14e48a368b232965244c80c8c4295733502b310f59a966a1b48510a48d8a5d09f4293f66cd433a9592a1 (by decide +kernel))
    (br 59 (chk 7 7 10 0x1833f2549ac044d602b3272051b26c7398fb144e55e524b128ea4cd64e293290a364c7cada02a4cd68aa10ab9c64a80901538a4cbe4e19ec627213e9742b1547730fe2f53e40458a14a553844d639a9931f11b59a7c57a954219cb32022153ebd0a34ba958b61 (by decide +kernel))
    (chk 7 9 11 0x16697064cfcc15392f25e674b93c28ca53598aaf14a123295c90118a296020cea592a054e32443452c948667599fc4e8675e848a7c87a15721828321caf1662cd0e32449e92b34fa15424044b90a9f166c9628b917264acca50a79acec2450e4b8f71f033a9e7e17aa76085eae4674b93c52880c8c41a958aaf13a28b5f0f73b5288510b0d598a55c94116647c6728e72c9629fccb61 (by decide +kernel)))))
    (br 134 (chk 8 8 13 0x2734d51ca7d644be1ebd0b3166a1af89fb190f09fb1e049a2cc9f044accfe27cef6331cd49f90f4b89398b734f90f09c8ef619acfc509677f3385098b610839f898cfe1e1639f93f87d84733505ad65122d49fb16c2813d8b4c9c9ad149c8b329cc5aca6a63166566a72916162897598ee1fc3253598cf56153cfe5e51498b2421e8598cd42866a29c214ee9f5990f0772254e7fcb98e369913e0819aa254213ebd11a448773f8894fcd4c962a8c3f8bd53972194b90a787af6fa093af53e2c4feb32e68e4eca12d592c1 (by decide +kernel))
    (chk 6 7 9 0x13d159ad83d8bed8e46127bed6e5ec551cd427ca75e82758aa503d92e4d2958abd5189ecd4a28974eb153325 (by decide +kernel))))
    (chk 6 7 10 0x56509236cd09d0a59ac058e0a9429c452c0566464294858c88116566a14a59eb1c49d134067b355087f1138caa58afd (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_51 : Certificate (0x28001000002000000000000000000000, 0x2000000000000000000000007ffe8a2800000000000000000000000) :=
  ⟨(br 130 (br 102 (chk 8 9 12 0x8741932af13b539361ab554ac95d6450d8eaf1f08d418489bcce25686cec7e62848cce19c6f41bf5433f10d26e7e08d41abc20d0188d3c26c8357c8c0eb3b918205069d1069937cfd8a7b064c44f6466021cc959024e45784dd8e7e2a733a7c06227b0a09fd3651c753ba658a47c1dd0b929929907309bb0c8ccefd50a944d50e4fc464a0c063e4644dc044393619ec67f9fa16222468c89199d373f14a20d42192a158c7dfab3 (by decide +kernel))
    (br 132 (chk 8 8 12 0x9fc8d3b08d608957ea846092352b141ee464d812b2352bf446b054229450851cad4afd24ad513652828e5641d5d1ac162841b048f84aeaf1f4d87b24ac157c8c4a936b327d742354227d8a0c162d3c3058a142c146850a577f13d95d5dfb1f33895315aa13760dfc91860d4e5628cc19babc356574f0fd09b60b16c620c9553460d5ea60f69f119526af2b91c7eba257234647eacc5288d608c11669519233a95faa11532ccaac8d062647e982a526f2342e5613246b053ec5b79cc1ed3e4f6562954616f4fa545989f91b1622153538a5235431905d2649d4189f46b15825444ec444eb05ab03 (by decide +kernel))
    (chk 6 8 9 0x1bc47cc97e8fd42e4aa1092cfc4ad3e724fc29ec2a0bf414e81378733fb0435a8e56c514a2443b9068d608abb042a5360e69b4f8c126d067b13e11ac141a8d8aaf (by decide +kernel))))
    (br 106 (br 132 (br 98 (chk 6 9 9 0x7308992b047ea4a4b53539826e6e2f6776981c442b4de504adae9458195764c27ca2c7cf7034d83b935524b995b25aed7c29d3f6f276a0949544b5cece20b0d7677252af45b1c7ce723 (by decide +kernel))
    (br 86 (chk 8 9 13 0xe6819033dca42659aaec8c0e75d9889195d52cc652888458e6710e29112a88a26a28d131a39033d94a2773107f92cfe222b3575ad4d13e575038fa7e7b1313f8aa89f4ac0c809114052a1fc94c96635d3395523f254fc1c64aaa92998d74f75f91a6c03d5469a7b389134ec5564b5d9889dc942662667b38b364b3f19a51ce69ba273188855e621ec734f87303b24a4aaeaaf3107b58873b58690f238b36af51aad7c157a8d559b3f91cd4919234deba44c9195789b367e12dabc4c94923929ccfe1ec9d9479a931958536c7254ae662577fa99ce1f0b (by decide +kernel))
    (chk 7 9 9 0x5764b5f06d38846a952b9304fa6ce67b06f338733b89f4d84fd753509b1fa73aed7d1227f632660e68915d3999a65b1d7e4b1119248866cfc4689f4dd7c4e9221cd2b573388909b3fb34404fe4f9ccf723 (by decide +kernel))))
    (br 136 (br 98 (chk 6 8 7 0x9d53c7c1ecc2398890da613fab41ccce1cd4f0f06f0c2534491f48c918ff3f4d8871166f1353f90445c04438e62248b37846984893fab54b13 (by decide +kernel))
    (br 86 (chk 7 9 10 0x8948ce45beab0b1619a857ec69da0e4a13bb0a164ec9b92cccf6cd018523559f80f35d8f8fe9b22651e4b0b66c8c3fa7a1fd361fc4b62608b89cb6ab3f858929fc929256694628e273f9aa949b94527e1854b5d0c26489f9ec459444ab24e2cd9a93928c518a389cfc8997f3d9fca389fd76670f8595f4d49f07baf9fc528bc278734fccd3731 (by decide +kernel))
    (chk 7 8 11 0x7fab8894fcec3687f86833a0c4ceba4f4ed7c7e90f4690a57d36324e61847307e1fac93da2676a5044bf4abcc41f8e7238f83254b579fc4c496021bc7ec04869130919ad8e4a6d125b189b999ee7e21efd0abceec6326a73501ecc641996760f67139820ca27f4dd7e620de3f4469373d9ca5407bafcfd362941c4ca957ec0646cd (by decide +kernel))))
    (chk 8 8 12 0x46ca522e282cd4c64643e269528264982668b19932321f3b13f09533c8e731352864d14c13369203ac4e17474d44189f47d3723044e1f350e60ee7330a54cea598a8423f398b939879410254cea550ce626c5063b18fd0a5a78c527291272a59fcd6260daad28444d2a50bf59a3f43f63e9b14227a6f12aa17e89c9fd37630a17e847d2a46d42fd668aac6d3731034a5450cd63e18a7ea8e7f1391c044a68e1cc9ba7e9f9a894b04a39830f0acd5c51a46722449b058efa919cab6621466f0ad9c8a31fe6a918bcfe2614f172667b14215b35538ad899474cc4e6273f85cc59b0d (by decide +kernel))))
    (br 100 (br 126 (chk 8 8 12 0x132cd089c45162271727aa0c8e02123889ed12a511310a8952852a2d9ab3112579234293542c3fa6a23e871fd0a85acc8c89ed950a9ac8d9a28a26b0991857c8e265742d4aa11399f91f8b89cc7e4613f230a9c3d664044de6a9f919ce1222c4392353a02731298595388889222226c32353cec4d67e0da85b789aa1e2b9cc4d4a43c8f84d47e8b89966080a273f9e9b453a2614e8999ec33552c440ce735288b23e87067439fd67170871619aac63e1c4990554e339ac8a5556c62aab19d9b4aaac3353fc8d9aad (by decide +kernel))
    (chk 7 9 14 0x9da9488885c454a84ab448e361359e9638c9ec52880a96321530f4a842e6a714049542acc8c8528e20f6714ac643f88cd5e7f0ba284fca7a2e325115f988b308353cfc43e3e57a981553fa9c64f627f318599c59c5e6aad88b342c552a2866ab4336c71b9a84ccf61ee7ecd13f66acc9f857cb19889526689a9e7f3566ab62226244e7e2273f226b388b3460abe170d (by decide +kernel)))
    (br 94 (chk 8 8 11 0x2bca546c8793b5790189bf443d137e88783d923a0a5602fd66a9c4945392d163358fbf626ad1232955e28a814249da2648c87a964a4ad2384d05fa099c94e70909539a7d5b0b07b6687b0f64ce4b0914a26a8cd4c4f6a626e9b333db361e0209ccf6954f84050f3f2464a89f44c24514e624a5340646af0953990142d46404f6a56290b044b14f66f10314d3d9ce7a1eca6a352a1fa9a923b79cc19e6b039b88913387c2c309229b92c243f458c8e3e146fd1375d1626f10e1362b2b845d4c7e2c4de859fc4d5b11 (by decide +kernel))
    (chk 7 8 10 0x66c949286694cdafd087a1dfa49432a273f24b0f142fd66acc1b4a64b4fe04acb436cd6aa4d4508b332d7487cb411cde1ed3f6f929ce1226a4fcda4fc39a26b33fd5c0ab353883991c599fc21d670f929ed9aad (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_52 : Certificate (0x108001200002000000000000000000000, 0x2000000000000000000000027ffe820800000000000000000000000) :=
  ⟨(br 89 (br 136 (br 137 (chk 7 8 9 0x2dc3cab44d92208f48cd516bd1162b5558689b282911728b5e95f4dc9a919c1cfc489164c9ec4dc56d7e6a2972315b5f9fc75fa8511d4795a3e4994db141d63a23a48df27b23a8f4d8278cef909b27cfc2f4f609f3f8ea3d0eb5 (by decide +kernel))
    (chk 8 8 12 0x2bf25042ad53f23077af95f0b532e858c87522cef539fccc23d196288f1160ea9f30a157a46443458c7f3f429c56b3710311f5b9cd3a11f29c957a24a85569352f49292567ab64e91132099afb149b87bafad5f233c2f66a4d4c513ebd9298456a643d8a3ad69199c8f9ed3e4fd1eb593813f3f91af4cf15f8f8c518b5f7c8753141d55a5550abd929841e55a62a64216be5ead63a9b1021028f6282167e1d48145c757a0754795c2972747b3d6ab9 (by decide +kernel)))
    (br 126 (chk 7 7 11 0x4d9229926a2a72b56c3152ba08adab66b6f19e14d3f3718a4d50a8784b2427c067bbd05224d44fa149a8b713e95a0af4e72b8483d9fca08919ab3e27172564f9198f895a7c0619fa849b8619fc650a87648b91324d5234d87348ab59f1d (by decide +kernel))
    (chk 8 8 11 0x8542427d5a8eb2464be4027e5717399369d8ec148484ae3e7308b90e7142af448ab63ab701354896e7f89af62e1175e8b786c9c5e93345e1b137c853848efe54c33cae2e914f89147847a456f2782ce427e562464e10991ab411e9aa4423e5691a6d5b1d6789f13e51d1f13e913d94747d2c13e479a68e282a3a3c14eb2a3a7d222dccf282a3a3d732b21a4ce7e27f238f829b04b708fb7af44896e33ca0cfd0a28f2747ae49188f132c7a3a6e571d8288523d3d0a5da57a19f639593533c2ded68f93a4411d99a6f5f9a84dd6f137998428f36fa5dfd3f1d91a6df325 (by decide +kernel))))
    (br 83 (br 91 (chk 6 7 9 0x4e96a8916a44daa13a1cdaa9115a10b0d6aae5128b24a27f5f08b3288e9967eb52bed58980f6729390a46b545be56818639396b57cafcd4284c649c379ccb2d589a7522f9 (by decide +kernel))
    (br 71 (chk 6 8 9 0x4f8f936b5422e0ab91aa05aa24db114746a91d7c9ae6e870a614e9e12ac91824456af940e262b449cda11136a153ed548845c15733b (by decide +kernel))
    (br 51 (br 181 (chk 7 8 9 0x2b4468d64f4b913f1d50b5457437c75aa2270f358c3509b46282349da26854db1622314910de1b5231306d48b0daaf916a569720ba56ce4fe1aac707713ebef913b4ad8a4351d6aa7c6aae50a2b41749f3989f22f1342b5522c1 (by decide +kernel))
    (chk 7 9 11 0x11709f6a89b7c87ca6c46b0eba26d2f3323e23af91ab1f4d9872323e88a2e09f1dd4d179986195a4da7c6a8735691d40d371f91e2c5c9f213f776a82b4d560a446aae62e3545763a84b046aae6472b0c3277137c8c310d60c4e2e48c2162313af84f647130b995c5e1e10a9292d988c30d521b259a86d18a8d88a6df33b15a49cc70da46b0c46a6dab230c148882882b04f33b4dcad3f93 (by decide +kernel)))
    (chk 8 8 12 0x257051862e65657e27230ca29e7f8e88696a8764848cae0ac11820fec530586f906a8829059ab0522355732b8b843c7456ace30ef69f0354e76387852e127326d3f2b04ace6d58489f4d91761c7e464ec4ad8ec109b9583153b3921a2789be421a874d8c1116d55c88ea1b251724961ad518a5ccec1833b8292724e9b7ccacdf3f182095cee7e91a2daa29f3b6181be6ad5086a44919bdaaf989c3c8690d7ca460d550c8e3a2244e8da1de9691b5586039a85aac10858e8b511a42b15f29b95a7ed653 (by decide +kernel)))))
    (br 92 (br 71 (br 136 (chk 7 8 11 0xdac511d1b4ba1b51ab50c5a682263f5b45815e764b46ad06266f2263555a8b9faf49d8ff4589d81d4db4b8ebfc93b556a2d4a6ccc56d6b531161bd373b8f95b4b4ad91d4ee7e8b27e6794b2773f4693b6aad6270d0476773f899271aa8eb3c9fcdd6b03 (by decide +kernel))
    (chk 7 9 12 0x1033696b253f44b84992b37d4c25d6e8b8685ab04b58b4cae772581810b413a9043482dc828537a5d7ad517a0aac350a62cce3a08d99af672ff0c19993324a1846f4b9833b9f837b544dc942f5aa43437af64a893063e11ab74944585b5eb5422d0a46d34a38bd22c4a8690b26f5e8bb259d93908b3cb542ea8f2590a5c2548b6a8d515d1d92b3c2d47a428b549b065705 (by decide +kernel)))
    (br 77 (chk 6 7 9 0x3569e6f0c17f8c1a7a1c19f3f092c8d9f2b4b88893d0f7f17a3fc81c4486b5495892af4d581c8cda215036091120723182ff1133be4d2e67 (by decide +kernel))
    (br 59 (chk 8 8 11 0xff24e0a6c761b337fd6c17a2e7f8acb0e46a313345c4cd2ea35e8b2ce48bc75fa2b4bd0cf8697a7508d869fa4fc89146975ea1428d038e851c741b460d2d1f7fa361ab58888b40c8f95f98c34509171d0fea58cfb5c5c4f62e22ccf90c8dab1314619c5363aa34b86f18b4745c29b1fb1c8daa24a28f2751a5c5a91a216d6c182846c1492ab42274722723113b39422731786daca612b171178692c8e91da091d82d3c4692b1333b559f2b (by decide +kernel))
    (chk 7 8 11 0x10d8baf44fe7222e9faf63afd20612acf8b86713d3faf646d50b58e9415e867cdc33d6a6195b6716b3f868c38194135427b235e8bc4fcffbfa1e2f1122617a0ba7317c5cff0855e885255aa614b8bd1fe09192daa9510abd37a5d46234a91120a6c5c5e22e65354de41489c5c3562e6f22a247e917898fd44c8b850446618e9bc8a854baf56f1f (by decide +kernel)))))
    (br 86 (br 77 (chk 8 9 12 0x23c48c7c3d91a0f67512e858eb149f8854f93f1846d071aec7e3b2512b8e8478d31d10d8ec953e2147b63b3c5e8c707762d1cf2067d766b3b06f4b91f0f26f3dd7c9b86723e57479283796a8f113379eed613f4dca72513e11f40ebb1d4c4dab58893717a6793f7f11f5e8a147d8e6707713e27d6a4957b7f8f9ee46d504d4ce4d6129f46823e12855e847c8f9aaf672226c721a18f1f9a88fab73509bd2c46d34c30d62ccc3a8a5cdc1d66f0d4fad622ff (by decide +kernel))
    (chk 8 8 12 0x4245361a4463b33042b1cf21328bc7448e6735222793b8bd0bd254c510d8e9d6667703a9e6b61827552c5a5833b29a7d1f1f011f779accd7a1d44293a4cb1e231322e2f64631dfe2f56e0c72f673171aa4ad1f0b7448c767b562f0989947097649ab172563562723113918d59599c45d821533566b0f918d589dac9a88b426960d2bd18e4c90d8bc4626ff3b9cc26645e271102859f1789b558e22f5103fcd62f67089c5ece4fe4a3fc27e89c5c5e97298a337c7d7a08eb5606b704d4dad510a93c962227e697faf51e91 (by decide +kernel)))
    (br 77 (br 71 (chk 7 8 11 0x535258f86d3053e24a97306570513e2d4da1b43cc94de40be42a4bd8f9378186d16a3693f4290434cdd3f110de11b116a84952e60cae0b471f210e9f4687713e8d4c849df21ed529914b2a66a1d4b5a361a16b9bc349bc75f2b523e5044f9537dad80838fadc7c3a8c337868a696a5345ad163b377c83691d56f2f379fcce22ff (by decide +kernel))
    (chk 8 10 11 0x3fc1f2734fcac3fd0f4f085305fe13cff4b84cd82ff060c4c9f3f438c108d6ac8c91c7d3f7f0a9888bd3f44ab552e2d43034d9995151430c756b370de4de2246a6429f3b8184ccdd3e1fcded57c8991328511b1104fc76569dc1411a9f11a42c76668987f27e76f908ebe45451b0d5a88ea144fa366606146827df31d42cce9aff6099c3f9233f51122291dfc1fdaa7e8548feb510e2d4ff7f8891e7e0df1d2761fc6f7c9337fb043f8ded5a78ff18e9d0ee48e0a52d860854fccdff4d089c46be354bd1aa2a45ed7e4a4f24a356067f030c769a9f91933267117fdfe3e7b (by decide +kernel)))
    (chk 7 10 12 0xfea34641fe12732322769ec30ff53cf66387cb547ec654f8ba1c9987ba59171823dcce2225d23222ff3986acd43fd2f4b03f2223b0f227c77234ba8c298308fc7f886b247f7fad9ed8612e43e46d5959dc0ef0d8f81b4c3331f299888446a6f910d23af988bfc0ada7e6a86bfc436b68ebe622b50ff60c242f622505fea7c4d0e8f (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_53 : Certificate (0x108001002002000000000000000000000, 0x2000000000000000000000027ffea20800000000000000000000000) :=
  ⟨(br 89 (br 96 (chk 8 8 12 0x11114335132464eafd052c25ce4d3550ff6b11243d1faccce6a4bc2b2912692f2231b31a7c434ba46c3acbe467f93c140388d32382a6c38c64fe1194f828c64fe2067ca6d1922c948c9d43f87f4d89789b4f8ff272c84515913b2739a7c48d367f38c152227c8ccd4ac8aac7e3a4d51988c9447cf64465e1b43fd644e64f118d87f12fa8c744f88727d361744d3fd66470544af4185120cf0f03aaf5132f4b88312f5b67a0719793e3a794f8b5d2c1d43aa3b4b9788e964712257a1c489089179358fa6cf7230f94d89b0f64757a1ee8a9d93c6cfeb5 (by decide +kernel))
    (br 76 (br 151 (chk 8 8 10 0x1365382f1364f1cd3e26afd2a2a4c74ef230c9868629de2e476069883163b0325a3163b4991d2c82c6c868a718a7716a62a7c3bb3e360b5a893662a7c4f4775498a3f91cdc136a58e89b82845ad42683f629dc894b84490538a743b827904e24dad43bb153e1367ea943bad44a89b1523f52b1c2d5361dd8a9f8d91d27afd09b20a4d5a89f25a8e9dd8b4920a3dc843d93d2252e4144d9e53e314448c53ba94fd3991d23b9707754a94fd1fcd6475b (by decide +kernel))
    (chk 8 8 13 0x539ec4a8549371d528628fd4f6b2b2414c591c3c5291d227350f6134eea95ab3c48e4e4a8790ee4d4824dd056a0ce26a045a897269dd8a9f23e04754a7b3bc7e969b8459dc4d94e4b45a94b0523b5f3b9ec59e230f18a16a7733a7e6604f52c7c5a8b5295522d45a93e4d9e44da966a09a94c9e7962dfc628a914a9b6389b23a4eb153e4d59f6b91c94a0a3a294c5ac83d9dc8b9370f0ee33a7e664d41ee3ec50959aa6c1ed2a22ea733d4b3d91bf4495521354a1234167b67278c55387ec4454c1452a2249e0aa78f8969ecfd1367ea9419c19d167754ad59e112414e27e98a9d023a613bb149ba0ad53f1b (by decide +kernel)))
    (br 126 (br 61 (chk 7 7 12 0x3a92a13c8e870ea5285494a8b1f9dc0be460bc38c649b979fc4892acf09ec66461fc998ff1704d53a529fc4e92ac79ec8e1e67d9c17b1d0489752b114383ba33538d84d93c2a4ee13d36872724d9fc2b2911fc5292ac7a99598bd2c4bc48ccea61371d9adae471f08b3ba1e29438c642d74b8fa6cfe2559f13 (by decide +kernel))
    (chk 8 10 11 0x13523f1123e45a322331f88ccc3159223f195ec8c679391538ecd63e4f44a9555e84ed66c33512a1d5224e52d5ed4efe5321a4daee4448c919438bd3b8feb64751f2fe2f4ee2f47e11daac663f5391cbc315922f49b8e887152770ba11948a1c9f5ea56231b087c451da9917222bb8ee9f999414f40a59ec6e2f611424e94ac72c214b3dc5ad7359189b2221dc7e9723a244a56789b136c513626ceea597c6c6394a4766a4d49aaf40fe6b2f3f8912959f23ad91d43c52b3e2667 (by decide +kernel)))
    (chk 7 9 11 0xd30d20a4152215d2acd12ab503f29e662550529c829fe370f20a2d4958689518a4d04aaa49b86a6a4f4384ec14448b28b113233fcbc8689aa3220b3312b4b4d93d3a26ca9044aa6a71d5284e8fd4e24e9129a152c98697a950e21c52a45ad44591d0db5554b150e49c9ca5f0d26aa98b521a9ba5c4c2263a17a8ea254a52d8a8cc8cff1f (by decide +kernel)))))
    (br 83 (br 137 (chk 8 9 11 0x4d44ddff1106331cfed51aa435177e84cd4b88bfc2f6964ec9e97d9a8a53f5034b8ba067fc99ec4dd0d315f22543e5fe81a747c8f93191d26af9819fcf607f23e5363c8dfa0fec707f5e89b1fcfd63c8c12737a253a488a510dafc9caf89398cf65b3fbe5aa3f47c935889fa652229a93544af43fe3a2f5faa510e10e18ea7358795f24727112244ce653fb55836b1fa21b6b40d5f3f860d3c514d586c7e2227321182c77f95357ca989baf9fecd0c59bc745164e24f6b2d74f0ef5f9b8546a73987c35f31b (by decide +kernel))
    (br 143 (br 141 (chk 7 9 10 0x18305112608fd18b4d88c34828cd7fb1c3694a0a0d4d3b050a0d4e0aa59390d132669dd8af92321cc7eb1cf631e62464fd6090512d829e46304fceca0d4c2624fa9d3d3ac57c94c21ad544848c1436af58231482b543ca55f2354529aaf958c9294d6a91186dac245aacd183889053fe934b63a069b (by decide +kernel))
    (chk 8 8 12 0x3f47ed2c4d6c20fd328ee6b4c87113e466467f0fe1fd12bd07ca766b3fa958213ed513a225aaf907ea74448731c50ed54fb04244b663c8ca76b0bd1034da95820ff3b1f226d8ea56a91722f3b2968bc8dfa52c8baa629492c0e972308c90cd614b63bfd3733bf8770eea5112bd0a639a742744c98cfd1fb1c63a76819fed67b22e2729f6092523a43536c1b48fd0c7a7c144dd2e9a07762c745e936c18191923a33632182a5a8af48eaaa11db58d5afa6d1963d244f8c509b63a96c2584b7c76d73526a13626d8b1d4cc0e4629b5345c608356be6144a7e772f (by decide +kernel)))
    (br 167 (br 141 (chk 7 7 10 0x62a9460c3427436a94fe0a13b9658af9122304cd8cb1c7c91a3e58a31c2226d468bd62b548cb06aa2644ca544ab344c62e8d314f2532423061a24f5f1bdf20a527b042658a5e8f9529fcee17a66be4979fe3fc335f2a5afcc47ca230d638889bd770528df6388cbe069b (by decide +kernel))
    (chk 7 9 10 0xd50bd356435306aa951a628cd0d6a504c8655290cd67b3fc5c54c2560b211370d278d51fc2054ac58bcbc445fe222ffc9814ac788bfc445ff933d88e98f4d13a136895eb04304cd639e4638c106b4db1e6a314d50c74db0642a597ccc52e621378f26a6289bc1cc462dacde4ec3151a0f24099d3a10d4a6b3f8a526ec51376288ea6ec552cbd3223b5510e0df5544af43da958303 (by decide +kernel)))
    (br 96 (chk 7 7 11 0x23b2724e49ed64be073518e27a4fcee6a0898695515548e4cb29f93c143f8911226d07f31a75f226c1375f8d9fd8e0569891b86a249113105386c9d1210d2bb559aa24c26d0359fe4e9d4fb5443c93837a0cb29d0ee2364d9bcb31d7c839c643693a7f63a9426c4d91926cb226c6b329fd3a495352d6464c71d097c24ca82c344d5fe48d1b26a928f6b249c1be47358ed5512bd (by decide +kernel))
    (chk 8 8 12 0x136951f23e43f92f26a4d6625d31a261a9d1f2508ff0fec78ea948d9024d8f925e26e372325e973bb148784d9fd3e1fc1367f7ca7ed612e8d1124352e25d7a631129f97888906679983e4b5b1cce7f0fe13a7f0c28daa849cb613a7f19a8d33d56fe0372dc9c1acfe4699ed69f062ce5515e8cd4e6925466a1fc3f92e7790cbe4609d7cc9c3f98a1fc6f31ebe830ee2bec73f866a443e50d9399a6d4fa6e36d5 (by decide +kernel))))))
    (br 98 (br 77 (chk 7 7 10 0x1033f881a3448e06794b80f26d819fe360f93ca5ca61e47717a46d137cd044b93e294ff3733b5420c757c85a9355240c1d61a3fc8ec6c9af90ee81a94fe9909d9fe064442a4b31b09788a36772225363303a78889ff3307cd2c23623334b9dc919396ac0e3e7b (by decide +kernel))
    (br 137 (chk 6 8 9 0xaf081a94fe67054a94fea309511757899274fef96a8369027b07b93a549988d3c8892324657c5dfb190a53f8a79fe221fa2cf1753e22af3d8476b2f94663683 (by decide +kernel))
    (br 143 (br 59 (br 141 (chk 6 7 7 0x354436222a48d578ff446627b20a1fe2660b21ada94828872a74da08a90f70d335065050d14b0520a4e61a66e14536822956b82d3eb6f9 (by decide +kernel))
    (chk 8 8 12 0x99025b8f2ff615cd2e99adcbc57921105929044b8af0829728c44466221462efdad9ec7c92f05d4388ecbd923f21a8bd8c4a81f98d2e9fada8c25ea3b9c0c21c9e35425d7afd14911d4bbe6fe54e5f972984e57afd0d5a9852a666b2f2624651606acd51752dfd2e14b4bb548bbf6be7b099398c2c7443a843da548bbf44dc7a5345d6feb7cd65e1ec4aaf6c6a523a8eb61aabd1323f139266a9ad9ec08b8e9ed7a1cc28a8d3f9714612c3e47c9cd323f0e6a3ad9fed723 (by decide +kernel)))
    (chk 4 8 6 0xfd1faaf0a5828af868990fe19a4f43d3df31b (by decide +kernel)))
    (chk 4 7 5 0x1fe233b1f20c2770f932d2dab1b (by decide +kernel)))))
    (br 77 (chk 6 9 9 0xe51a13d3e11f46a5d7a244971222352e678683faf48ec7c1fd4a0da1b4bdaa9fe466781b541b5aa246d509f05468912d4368ff9b882bfd133ba361a474a510e0ef2f8f923123374fb5606c1 (by decide +kernel))
    (chk 8 8 12 0x10546c342963fc6e1ad50b54f89f3f44fa462a323819fc2328d21a7f4fb065e304414d531a24102b511d40a95127f518d51830d4180fda8a5c8ec0e472f21a10d469feb71b2064850d23b03979030ada36230d8db04998a540e468d9111fb232a31d10d233054b84b98c4baa56a45d4a0634aa5c17a957b33ada8cef1f23a14a91af67225c86a544a89748d02b511d3ba962246452e230d60896a949cc8d0d035a94ce51c5dfa46c4386d3f8469fcef2721a1fd3d8bbf5ab13 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_54 : Certificate (0x108001000002000000000000000000000, 0x2000000000000000000000027ffea22800000000000000000000000) :=
  ⟨(br 103 (br 89 (br 137 (chk 7 9 10 0x5056ecd11993a1b111395288ec6522244f63344aa96824747b12a2559a2dd4b4122bf45054a5066a32456822523535048aa591c248d8a91133546d4a096c452a9b869352142568256a6c56a444f6820830d6799aa455a2dca0a1512a57ea6454852a1444aa63a11247c749a8a94d63aa515a1ec854a89685da59ec9ea4e256334147b3622b5 (by decide +kernel))
    (br 149 (br 77 (chk 6 7 10 0xf90851d55a2dcac8b1ade828523d4b1d15219b0512356c750a5314a10a34ab447a963a15930ab456a965f09011f2546e83775291d0ee792455a99 (by decide +kernel))
    (chk 8 8 12 0xa5052c756a1c59a29acd047b3447c948f1d56c648e91d2972547aa44b63a21240e4b1d52881c7492c259ab714a16b1d08f5291d66c955214d8ea0aa5045e0a474991ecd5b88eab45496eb92468291703f97742d056f1b07f9a88f548bb9fd6f258ea946f631412c7058b91d13e20a81478b5a3cce20a631b851d0b1d5c88f4754ab520a2c68298d9a282851fd4a165cb945566ef1d27a3363b4114a66854b34a70547c5e362951906d66d048bbe452a6e19b635b82bae436a941526d6694d1f0501fcea9347919488488b79f8912a4ad479a59a16e28e1b70693479640feb7b389ad8ca09458ca4d1f7752c764b27 (by decide +kernel)))
    (br 141 (chk 7 8 11 0x2b44c62ea521a2831d8bae44955a11d7ea15724945b95a1332f133413bc5d4a10a7720b2516e3b8a0bf49fbbc5d9a7309942882c5d222548ba44f612252c5cb53f84888c66a9252e2e45c6694a3dad6a65b47c9c4161a2b5f22472511f272831d4ca6c92866d2682434f9246a09411224294a4f8ea6536494a08a0c76474924aa08ad3344ca4541b5be64f37 (by decide +kernel))
    (br 145 (br 155 (chk 6 7 9 0xfd283630852784fbda6c4d8731fec615b350ad9a963a9a82fd8491104d612854fbf64f6b24a3f448ab61202da166a77242475099a9cec607526aa556c242c6fd849218ea65372f (by decide +kernel))
    (chk 8 9 11 0x12524a1fb4d4d6132f23a4959a2b49a856cd65efd848ad9388ecd42b54b091fa14b2f8ea65364f2122de2e45c3f4a584cbc8e16e8b9399ae2c0ad84c766a8bd8c4c91d15b099aa6efe9104cbf6621fb6f8e852a648e9098ba5efd11d5299ab7b184766afd097cd5fa9911d5299ab74dd04089a0a95fa3f454f16b707ea16821fa9f15a91c5d642de83636689ac944955afd042b344b512a5a084d52325c5ade3a25b1122efd0829fa454884159a282917e914fe2b4224e6a54cade4f67 (by decide +kernel)))
    (chk 5 10 8 0x4744459b4b08f5a9198e804548c756e0696696b11b5c664b27 (by decide +kernel))))))
    (br 92 (chk 8 9 13 0x4344d882a3a77b1826f069386846e3a116656ac8647370b1c764e3343360a8f02a51f4f26e0b0d0954360a6aabc458772944954a2356a4dd0a8f54c75262dc8c8369528f11eb7147429272f34747c6e831d8189288cc956b1d4142543f89b4fc74d6ad1064ecd61ae9a4bd36d515e19a334b36745936b791cac44423e22cd54a124ac4351a12ba0a15531d24ed52c635454c76063561b115a90d28a86c440ce47a564ed517991bf62f13 (by decide +kernel))
    (chk 8 10 12 0x31c4f8934d84da7c1ce1229a9aa4b2f0758495d4ca8536c791cdc4a89f9d9397f84d453e6a6d92c642dd679dc8e062067f27c6491a9547847632cd23aa791a2464be9f033fa94ee23b2524a6388ec94475354c58f099796f234dcac3359247632264669fc9b7c8c923b191aa2d45ac6e3a26e6af907eb24e63f59a4dc34ee3343dad52a26c9a83fb5536a126a4b43fdac5bd75370d1ab0910da791935c5d8f13 (by decide +kernel))))
    (br 89 (br 130 (chk 7 10 10 0x4cb144fe7ab709b8f93717b4dc7e7f250a9546b62b733496321213149e994dcbc4d96308b529373f5b93f928242c52a532a527e52e4a9b97cac295371b25e4d91758c9b13623285b1c8e2211724b1d8c9361ed6388c8c1ec979cd22408166322749129d8e2e45cad6ecd (by decide +kernel))
    (br 124 (chk 8 8 12 0x2844c9e64aad01e6471f1864a504569e532c513603d929e4ad62a9429c2ce7ba5c964626e362149b2661524d9ecef2309bb58a2a6e3737978a522215199c45254483d81fadd227324a875691109ec52a2524ad97a640f697dee97254dc8e3f1d22247e5e4b443e7ab709b8f95b2f13715b1f8e8c921f650a7b3a967b119182a4ee45d5a870a55b90f1554893d0a9b8db3445c9ba671d1235b923446d7358f9232a6b746e1f13 (by decide +kernel))
    (chk 8 10 11 0x4fc86a824fe471f0a9d063f1303d8fd97a666a4a8465431d028c750aad22254a550e48d3f0a989c7d1b042917355688525640e12ad3f917265532f15a4d43692d2df35569de4626ead112214ac9855b2329aa087b4be7e1454144cae3a077338969519adae3b1f43e26fd5287f0ad36bf45b8fd4bc285fa5b8fd16851098c90f8d8ad2156e1428527aa57ec8c438874ae1e214a0a56fd2572f3fc5c5490a0b28729c2ca2d4a4bca69c4a94ac459ac9 (by decide +kernel))))
    (br 83 (br 137 (chk 7 8 11 0x434f944487a7e1fe2ed5141545fe22f0d14f3fb1486a6aad7c8c50ff8eb048fc8c50523a8a6a4dd2362be62207f52b1448c1fccaa5378c123e6326ca7356a82569ab561e296d58fc8dfb6b23ea78f9bb9773e43e59b410bbd2d361f2cd1834b62c75ff1b (by decide +kernel))
    (br 141 (chk 8 9 12 0x2074f05687b0d67f6ab14fd2be286571db188e9fc7c91d81b169ea525e1075f1f32f0d597cac29b53889f31fb18a995382d340d29d295f2c5a7b344749b8c11462252646d513a5683ccde1a48e3a4453348e7218d2309f9ba461738f93e5188a0d9af9af840e9f51246a7be442812dfb37368b9d2646151b1abf372074f7ccc42960a24c776a89109e48ca649a15f2cd97a6c5ea0a414a595923628296330526291b14c214f8cc167218a91c7414b4f8c95147d3705428a548c2227cab5064cd2323af942b159aff (by decide +kernel))
    (br 145 (br 143 (chk 7 8 11 0x4951d356be9b26a59e3a9cbfc2995f0614294d360fc4d8f91f9fec60a6731373546a964ce09c9f8852c99c0ed0a0ec9e1cc4e534fa6e3a545397fdac14ac5256fd27895bf41a5123e4caa53f86a94a3e59a2578b25773399fec612a428ecb59aa16ba8c75f240cf21aa510e24b669fc546224c43ca44444e6853393d3647482a6452e3b1929225673b78968cd4ed2696c513910b51b1cd5ff2f (by decide +kernel))
    (chk 7 8 12 0x4c5367f06acc5369f0a64dac60fe29d8c3f98a9b8edac3f4a65cd1d1fa62e6a6ac247c8fe3e47f39b36c647410acd3fb1488951bd97b7ccc5372f21e19a2c6fd6acbc6690597b149623b6b0c510937bf6c70f0c5528a5c75097e850a95053fcbce61fb2f13f3d8774165ec54d82860a1678e86915d8e94a39d9cf6c5a6b0414a995084da644314b5bcee7362cbdff2b (by decide +kernel)))
    (chk 6 6 9 0x8ea3ef926f112324640d67f8c9ee9f17066da6223342b44e93556a6d8a28b1166cddf20998ea945e95a26498a6ead52cd5932f (by decide +kernel)))))
    (br 98 (br 137 (chk 7 8 10 0x43e66f913f889f284d4c8e8a329f3388bfc2fea59589ace69e334519395ba9633170b7888a0c448db54da264264ca030c74eaaf95b558243419b395b8ff8dd3c8b84c9a66a1a49946e3aad7ca0c5056e43df2445fe5ae1248cf923aff11d7c984279417f827995417cc45329b (by decide +kernel))
    (br 77 (chk 8 8 12 0x3e43e4ffb9d3c19b4f8285bcc51d7cc948288e8a57faa4889378ea153202be9e7b66c141ee0aff1fe2159a29a1ef1305a7899262096370b2634fa166ef930ccc35498a7cf90c16a9257ccbe6f0316e0ff30adc84cbc8e2bcff03549309069278ae9939cbcee1f31d0857cc944753e990fd1213bc75324d6132f9b84298c4fe3a4bd3f7cda44c6962f71d9fc44ae8cd82856b3462d6f5d8e9051f33107cdecaacfed20b7b4af4bd94dc59eebb1d929849692da68791ab4d1f2b71fb2f988216a32f14dae98427839d6d49979dc7cc463a990a4cbc4e8a4c0e5e776ac263f23 (by decide +kernel))
    (br 65 (chk 7 8 12 0x1bd090693e46598a3aaf91a8c246f9668d551c66a3b231aa7ca2d5f1b19a1fe870ee29abc142614250e1f2872549d579fea3132264e657842492c74a6a143ade4613af9057a2df2cd03dd3541484f999bfe371f0a0bf64616f1713a4963a5051d12b097ec8d5e1029d304cd8289909d57851ddcd215f1d98c6dff2b (by decide +kernel))
    (chk 7 9 11 0x1467c821e66f9668414f999cbd5e4b4266b6334a7337f8f98183f4e69924af913a255aaaf132b19332b68b2662794d0e22c4594d5f1d0e612b5d57c249a91d9991d4d50926a26a793993552a665eff919232064745352b6391a942823cc243694a39a2e46af18229a92c8d4a66c142cf5d8e89a9498ea64a8a3b09978a501fa64f6334a7338dbfe5677 (by decide +kernel)))))
    (br 137 (chk 7 8 11 0x4de1a3e547351178fbf4348c123317488918d9fc4c91f8b888d4c8d89188c7447d0f48b551247d1721a54daa4e66b0f7cadc2643e5fe732221aaa12986f15cf951a1e6a23e84b25fa03f52a2c39850b54ff52a64fe7722e10e1d4d539a24399333081cd12454388bc650aa55b9ac9a9373fe3a8484d5f2354f93fa847f8ff7cc35329b (by decide +kernel))
    (chk 8 9 14 0xa30fe27d47230fd66c6c46c84c8d9a21eb76a93923a8cc6dfe4bc03fcd65f0939c8cd5212293098cbfcef2b19a7f89ab54f98183f8cfd6ca31327f8ea127323a3f6128725e4ce6aff9183e59a7fcccb5897c751752937464c3033587f24639adc5ba1c1ab4d8b839b5647091f23552591b348ea728dbfd071f07fdcdf23e64a24b0f1fe611f23e6224b5fe53998989f2263254265f37818d51ab0924a8d92597cdc3b9aa15d4cc741dd32d59ba84535118e9690aec76a3110bdae9864a2baf92bad50ee88822a9ba713f6ae56bb1d29aff4c88ed341e4eed584c7e469b (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_55 : Certificate (0x20008001006002000000000000000000000, 0x2000000000000000000000127ffe820800000000000000000000000) :=
  ⟨(br 136 (br 190 (chk 8 8 12 0x810f6274cf3f15e15e956a9093f50af915e4b5230fe8910e3facc4c8993293d44be6ae2ccf98d84eabcf63e41389da081f90d20a15667f11a4e91625b175392d2cc9b42d2e1f229d029d3782c8d64d9ec5388d204ca4d9b4428592053ab33fcfccf390a58ce971ed0226ca7136978184292e890a78f8fe52ca5cddfe45a644289fc8c224a29d3d82ca150e817c85385943a1453a644b88742842a1cf71f11242885224ba19d027f59c74106f94e88922c1aa691663e7b06b1667a854a828a0c51a255e19d2e25419cda0daf9438819b4953da754ec9 (by decide +kernel))
    (br 203 (chk 8 8 12 0x5943e6a615e7b8bcf4336333527e13a36aa50e4f4354caf91f31b3f917089a0be55e2b13d4d632434a0be454e1aa0a333f378a9be4b316d9ad0459c649e935a08a9cf5358ccfcfe670af7c8a728253e061ee7e7f7f81ee969d12527f194eaa41ee7e9b02957a7c93d3aa7379232633b3e4214a6338852a4f73f11242acd0e13a7b0f633cfc5047b13a1ee7e6f2c9fc8729e8187b19e7e1ed7a13f32cddf2a706f528879f83fc8c33aa7377ca0c2329742a3e27e6743acc571d027a9527c7d0e036944897ca7427552af4189502899d061b4953da754e13aa909d54abc2a67a10a674bacc4a8954ea9c22c9 (by decide +kernel))
    (chk 7 8 11 0x851649b11742a9c21481539bc5288ca74b20caf92cc20cfd4e2cd3f4d9fc538a73789b3f84e9fc9b1662074f4fc9fbfd02a733833a1407b27a167e7f0ce27e853facc234f627eff42a9cb31d0ce21a9508b3dc7d0e12a3e53a7b53b240a29d9f840a74338f6a9278cd2364e62e4f04fcca9959a154e2e627f47c5e4ca38d5458f9a5d5c3e5fe2ce8f1b3f95709d7cd3c194894089d549ed5e83 (by decide +kernel))))
    (br 126 (chk 8 7 11 0x1027f0a6294354a527aa4673fa0c4b97a1bc64906530de10b1d4099df2a702fb8aa2435fe282142a51513dc8e72830b38f92e47d5e13a4ba054ec98b8a9a9615e52cf723aaa0c4ecce7fa3e54e470f2a2a08711b48729d4950b25f33d152263412f5fe21c43a0c25c7b40af4a595787857cce6495791a167eb38e8a5ce451e82bd27e7f84b94ea3cfcff42c7429cce25dfe57b262f1907fc340c26333833c3d2e3fbe6ce10f1d07b8e9fc91c3d661bc69840be497bf94c4b8fe419ec3f8b310ea99999e7e9b (by decide +kernel))
    (chk 8 11 12 0x8909b8cf3d7c9fc44833be42cc389064f8fc750f5391d28218c9b8ebe4fe254152511f2718e9fd472515e43c45d7e62131afa1c87881af9fd662bc265067f11d3f86713c279667f092d06728787fc3e3aa742d3c3f90309e8705ed06724d61e3fc878e9fd0a9b7cc6c2f4419fd120ff474d88e86f192539ee721ee433f23a4d8a926cda21ea91067f44cc61a24a6d054e1a6598861506421bc448449bcb29d50ce421a833f890cd69e48d579ec3c2da2e4f44f4a29d418a5cd445c3420d3b3d579350d33d53b25f2d5 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_56 : Certificate (0x8001006002000000000000000000000, 0x2000000000000000000020127ffe820800000000000000000000000) :=
  ⟨(br 143 (br 65 (br 141 (chk 7 7 11 0x192142c9868892cca59a8892cc3f8eea5356430515520b63a689f2a66a14a4fa2482c84b3a721eec70d9d8356822955289163a6c84225930d2aa21465c9e27c7e73141429fca22148754acea7110448eeaf3d84f9a50a0fe22285c0c344dbf4a213aaf02794d3e9926a13c7fa6850e061a8526692a62fd548a1295312221b4146829d3fa244f95f52c9e9b0af21aa694187aaaa9a990d3bd3daaf9 (by decide +kernel))
    (chk 8 9 11 0x4d90ef91aaaf1cc549f2474f9888a926c47552fd15213b1d28c46661f24f4ec1786f11a285fa771d888c647e9dc9f33579ec0fd4ebe4b32783893d0e02788a24730854d93d3e0a988a24222b3166873295f3b93c6a888abe774f9cc7e0a964bf423aa9a9c441198bce4154ee43aa4763f47e9dc9eaf3d822d121331d272fd3bbe51726c9a88ea62a9355f27f08e9713fe62fd1254e9118ea242ab317e9590657ecc5ab617c9612de25afdb8b243f68b398bd2e4757 (by decide +kernel)))
    (br 77 (chk 8 8 13 0x111919fc8e8449fd3f2f0104da449fd3f1b09710ea98e8444da894f94c04136c4488c8c9e1fa88949a5c8cfe12e16d3f3b10213ef913e13e699fc450f232990d09ac45671d09190c889119193d0e3ba7e5e3e44394e21ca79a88788c3c869fe56cacdad0f32ab5895c7d8e225050f26a4447ec96b24d4cd3f6635521a668ff9894119a7ecc6b3490a1869115e81fc561fc875553d8df29f8da144281860697c748dc3cfe14c3fc5e15c867506abe50a7703093646978f98d9fd3e990614b8fe14a41152599fc8714229c5993c3e50a2349d92591a167e87889663a7b (by decide +kernel))
    (br 89 (br 141 (chk 7 6 9 0x1029f10f2b2cd9a84deb29f29e9ac3e1a8524a98bf44f8ee05daca7c266b20d33da8b24e3050fe1536343854a1c449527f6493d2624c67b5319a2645057a85a9e140e6814c84f6d73727b4142d653f11 (by decide +kernel))
    (br 126 (chk 7 7 12 0x27c21c5489e97649c48289f88c643d80fe3b2f4b864a150e652a623a829c48cc46d607f5b9788522cf677054a1c459dcf609a22ce24f07e2db24fe28a98cf44f95212e870c942a5a9f38d8415cb93fa3213142a1c43961263974f9cca7574bc4a8713f96129d927ba589f1522e62359111172770ee714fc2414c99e14ee29d538cc76d723 (by decide +kernel))
    (chk 8 9 14 0x4d289dd0f014e1aa0c76d697031be6ae14486a831db5a7c1dd0a648279514c4971d08685338e5ceec94b820a4d4b9dc25e2e8298d3f2f064cbd2e0c689031cbd2e774f858e7a51564c916dc29592db819ec746498530b3d8ed044dd5b8ec640ad0e1cc466c6630863989bd64c76b119b584f31919398ad3f571414653f2f42854a1c214a905d4aa2d0ec93d8b5a5c1c52e13e713be5c11dabbe6aa2c28713f979f90909cdfe7b59116a895127215530d666e9f7c81c53e1950e2b9fc76d6851164955223aa9649ee4711 (by decide +kernel))))
    (br 59 (br 79 (br 81 (chk 8 8 11 0x444990b6444a61da141929198471428714c52a1c4992461d8acaf52323ac938a14a2f913f2d87f8cc434b623b98711fe88904828fd7f87f9047e985a78b10517a2ec44761098e839889050b5b9980a2851a6710b94c1c461428aacc5090a230a14823b91a5c7c8637f81f33f2ab2499bfe1a43448df20771d88cfc8691146eaaff1e891cf4adc348d90d40d2e082288ec0411d986823320a86c6eb6630332823b888414e223818531a63b91cfcba89 (by decide +kernel))
    (chk 8 9 13 0x15b22273206399414b90323b237c81dc8dfa1cc1450a134434a220a152f3388dac3f52e2d68509a495fa09cd5df2fd07ed5df24d429cc7c892c457a475090fd24b115ed2ed6971aa1c696222851457ea5c8ed2e7e554fdabb4e465314d10907e634cd6d2e2e697818bd3f4818fd1d94929838a929a94ce79722256c3fe065d259fe472f15313843622579110d519d54429aa633fa24a0963549052c70d02896d0acdc2be6b71b (by decide +kernel)))
    (br 100 (chk 8 9 13 0x45c4461a7b117388a904bc3454be45e715183f272255527b097978f93dbf4869814e66e3fc7f8878e8beba05ea90f97e9ff5d2d620b211f2614b8ff16a31d882a1a972d64748b8a554c14134f70d97a8c26a7b3683888526aa63a25e970a9459ec8ba8e1b111455084c875549ec20a5c47542f93889722e86a649a21a9753bf6b73307e8ec1ecae1f888ad63f1dc767e1e45393929efefd212889faa38b8b5a5d3d0572a35388c74a8a7e4767220b5907b4ba9e7afd7cc8c5263a86ae6434131b99c63a5361b2f518449c407e2d38820a934d90a5dab03 (by decide +kernel))
    (chk 8 8 13 0xadc34999332c2496b3237ec5ca08bd3f646f91fe2f50d9787f8cc7f8ed46272f991898a477308e1d917266675b01eaa4999194c2692315242a864a021278971eaa44cbfce27b06622e33ad843c34a53fc76295198185b14c2635f2090e3b91a8eba4680c77f4beb7330535e8aaa96517cc8c49432be64611a9721a7ca14a20f42e9c5527b01c6062f548a64450324a216225124620a71146a22a214e7f2388aa71604d1faa51708528888945f24455323ada8c508f643912d52c87e8f988c8c44471458fd22e675b0af25e465310da690d2a317ada461251c5332381cbc971d (by decide +kernel))))
    (chk 7 9 12 0x1aabd246f90ff1708d04a814b87b3e410e4f556a621e7ebd429aa5923625c8724644523b59bca70f036a1c36888a06414a9ed3a3f41f28b94dfa8113b40c4f4da4f4d54abe4827b4b8819ec8c851329aa9d264fec90fe1f27f4c8aa8b5c8c3f8573f28c441be6640c3fb5be50a1663203e5fa734090e9d11148c888a17e89c6a851889bcda2825b21e7346d237ca14a69f (by decide +kernel))))))
    (br 140 (br 89 (br 126 (chk 6 8 9 0x22f2322226c54a1442a9e3b3f14e1531d1fcea29d924442a28588c742231d428fd1b33cbc8895f8ea1e204256d71145c1ad02674f84fc463645cab8539fcf73f0a28ba7e4767 (by decide +kernel))
    (chk 8 8 14 0x29cff6719213b1d46ccf2f10d8d8a92784ea9cff4f13e5ac5ea1b1b10316b9bc34a20addae66a714db588da0659a290d98cdcce9f0a9c754f9994fab8989319bcd6370f21a18e66045d6ccf0d54a2f2f29e2a41fcdc4bca2a78e87f418a906943a5454c75920ee2f41fe6e2bab87729c5ed5f0a5145d3e51c4e93f6323aa3a9f6b26aa29455e963106c929f0f9e9478684beb613f37a9cf49b89f21efb41181b5d142c8a92e88329ca3518eccc4c4abc748ea7e6f0b33cfe2285 (by decide +kernel)))
    (chk 7 8 11 0x2a49a886c4636890a924a6720cf60bd338819fd531101a53f3f06b5493e890bd33a5e233742a6c2057a25e37a052e103331028332412acd868670ce7f5ec446483f9790d8d87745e074f3d80cebd8ebf48e88ba3a812f53e2f497a366720c41877204cf4f3d8adcfd0f1538e897af4979024bd7b1dada06674bc450aa7 (by decide +kernel)))
    (br 89 (chk 8 10 11 0x33c44a394b0269ce9711bfa7c829350ef473a813532776481ccee994fcbc889118e888b2488c744463a3f978968a714e77338a797a653f331f28e99213d88c1426cfe750fe53b265e29c854fc6c43c1ca7df21029b4f63a47446cce7f0bd4496a9f8889ecbc92892925888e6da2224d53a7d33371518e91d2689d324388c94a93c96889649fc47429cce7f9ba16221031d20d0f21e850853248e9924f9788bc748e993119fa5d334f (by decide +kernel))
    (br 83 (br 167 (chk 6 8 10 0x277050356727f8dbe425e5e46ea223499988778889da0697236f9b58512544ab544ba659208bceca6d50c97cc6e1e4d1173b91d409034742553a1dd32c9888468b594e1f3b21e2147b4bccdab3f (by decide +kernel))
    (chk 8 9 12 0x4ba142144fcce2267042a7df31b11b4c8d513f1104fd2e632f09f7cc6d0a9b05ca3ad523a1366788cfd2e0651451466685b5c45f33d04fb544fa6e5e127648a61ed373f1374292d29a7c829114d8b1cf63a45c6522f3d6484db553f2f9d8fd1118ecfc47622ff25b2f07b64d8408299d331d132c94b8670978e8a991a7fc44cf37429dc12e8d0ff9ba14ce23a973fcf69b9991d192f91921fcf72f0829dc9b7ca7e375b (by decide +kernel)))
    (chk 7 9 11 0x42c3b84e90b9fc44caf913e214a590b4f14208898cca7f6aa27031b05c9fe360ff1b3b8429422660b1d0f98dc3c9a4ec7f93ba5c743d88ececfe96a1e672776b9f8a10439d44e6626daeaa428850be53e0fe6513e8d88898c843f93e27c4fa366311978081afbe4ee7f1317c8f95ea7e36850ce2851246cff3fa666e9b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_57 : Certificate (0x8001204002000000000000000000000, 0x2000000000000000000000127ffe822800000000000000000000000) :=
  ⟨(br 137 (br 136 (br 86 (chk 6 7 10 0x99b1c1fc9dc7e1273030a5d7a2258e1127f5988d0234653fb54c28b538d51124e48990a2c9aa96b3112bd47a940cf336383fb1daa24a851094ba348fa4225b253f9ed7a9b (by decide +kernel))
    (chk 8 8 15 0xa911ac114e29c8b46a945f51ef917d26b1f1fa8ccfe8211f1f9988fa24a0c662e3f43789b3f91ebd0ff4db1e8e750a75c90e2673f14f035286f0a399bfc4fcdea70857fa3df22145988d0ca2ca152ebd0fe4fc1bc993fd7cd657cafdad4e51d1ea52de0ceb3af92551c3594f5f9fa1c25c52b1e6619d3247bfe7a23c0de872ccfc2a67e40d6aff8c88d04eb044b84f43a14a612f33153253d964a396f57e760ff5f92c0c3d85ad7df2b30fe277258f8850fe51d5733a65fec74dc74548ff398a70549bc36cd6320c28b448972cca9b1a3d4a29c1c51629cdf3f0f60cef98bbfc7f97a5493f59a3d0ec9 (by decide +kernel)))
    (br 126 (chk 8 8 11 0xa0a3c8e94b3f8872b67e1fd6617f8ccfe831724619c47acc3d91ebd5288cd042f67f1d051cfcdf1743b240c999c3452cad1e1329b04ca6ebaa52f63a2f45287f4db1e461fc0cf4152982a78bb545457a2940cf0fa09475e63a996393308f3f09764c8e2eff11d479314495f256506470f3fce625c33a9c22e3a8f21e3f90f3251e89123878a164cf422e6b3f96f21e675391f2b52814c8f98c3c14ca38bb2423d238794b14f5f48d933d43895c3c3fd0e3fcf629443a04ff479d412b6b31e1e4ed1d7f99d36f9 (by decide +kernel))
    (br 146 (chk 6 7 9 0x9aa830b05d44a426088911dafd6535988568c195a3c98c8e12d52828690d33837d3c3791e91a6c9088f17b45a0a965648c1e91ea52be57c973113d0ce57cd6a515f33a6cfe47b063af9 (by decide +kernel))
    (chk 8 10 12 0x45c9f9368108f528a58792b868c723c4c87f5391ea527645dfe4cd179ea1e3af908b29ebe0de45a3e16305318b890a3c988c12954f1709b3f92b53c8e1210e6f2467f09dcf61e1ce56a72569da3df2292c104d9fe47090fe1fca089e99e42a723d4a1528f4dbe6d6d518229f3f64859887a5ccc3551e22d0f4f85860b54608d528e7e878b837889304a3638990cf173f9ac19cfe27a7f0ca8d6aa9c4d6fa8f1662cd4e23a19e7a7f8b94629499a9e6f08b53cec3f94137c5daa8703f9650219c8f6a90f1327b91a6df339 (by decide +kernel)))))
    (br 143 (br 77 (br 127 (chk 7 8 11 0x82b0420583112224142d4aa4d50a4149b0d60a3c216661ed2afd2124ed337e8851fa8120a8d60d5419d3e26b1126ab43f5115e89bc4455ceec18694d2aea5d241849960cdd3e292546664d6394d2965ccbe071d (by decide +kernel))
    (chk 8 8 11 0x474b911d4b88e99e6e0f64f2e4df334244487b112413786707a0a2ad369ec9fa14c3250c10c15392b474df2f86852b0431d4a256a598cbc0d35d4ae6218f1d10a469fa9f60c8e1211e1b5132517a2253e2432f279bc0c18ea14339fd8e1453ea788b544ae96a4856ea28124a6ab063a0c727e9b1d054c3e7e354fd9584cc44112369be4aa92222264ac14fa3e7644523141848a59dcac292994090d60c765f05 (by decide +kernel)))
    (br 92 (chk 7 8 10 0x2222060a2146084099d170597a5c2235f45c30bfd2e182b522eae3fc414d5958858ea5d467723a0654ed02674588112b40cbd82234976aa9c12b18275a6c148cc464e979411bc4254a53b54a0854a261e18267183591fa97a9657059d860c3497c0dfe8f (by decide +kernel))
    (br 82 (chk 7 10 10 0x19c4aa64458731ed127f20a12ad54165e5345a53799c464e1ab0908927ac9548929bd7b111115e92f4aa4b059d82a6233325e5692f2b66721098cbe13037fa3c4c9fa2ccfe4ec0c24b978f2ad45859c451e1111963a09a612655a7f212956a8c907f60c74378818e83fb25332f2561024bb06a69d92b059d45031d192486573b9799c4093b97a3e0aa7 (by decide +kernel))
    (chk 7 8 10 0x1fa8892d9191125b2325a88cbd662229785999cf25252b7ea654f05222446a64ad57918990aacad3e852569553b544a8fd228fd11d86d2ca61fa9f475324349ac14aa8469c6a31d26aa0a1b4d22e1ec43582264f64d99c448b90945e9622ec12635d99bf4d244488ccc29a61ad8b98c1ada7ea2306130d40d1eff (by decide +kernel)))))
    (br 134 (br 77 (br 127 (chk 6 7 8 0x590ee678e89f957999031d5cb041829f88a1e2af3104d3388d1d51f118e84fc744b9832f3f6121f28eb043053e11ef98ec456b37 (by decide +kernel))
    (chk 8 9 12 0x14f4dc1e4de0dec17c82a49b8468de3a61b5a7e233312553e4e13d4f999ec4f853a14a109f53c45aa1ec9f44488b548793e2045cce65631c81a7b060a4e453d2514f6b60a231d27e57c25702304b1a16d647cdd3f2721e4dc9bd3c7ec3cce2051f2b7ccec4dc4ec764a25688a3c2e51ac1828671118e8614f9394251d99a3c4f8596084fceccea7031cb2b893b33b063b4f047ad5094f8b53041a4409853e8f8e9112b22d54588a7e77370ce4951e52c47da44dcadda66a6760cadf20f32514227d2b10a46b06123054f3508552c4fd6d4f1111d18303a782e6430518369959bdab2f (by decide +kernel)))
    (br 92 (chk 7 7 10 0x42d111ff0f14f9d9fe0ceff205831d10208f4ecce43c23ccf39a7a058223a9710a776aa9c42dfa22d1d889110818ea1ec182acc2ce2e2166f1594ba8c4491a4ec25e731711a25e554799d02c182845d0aa712197a3c8b89790917415826f0de0e297538a70c24be9e6f47d65ab2b (by decide +kernel))
    (chk 8 9 12 0x2cc2144292b2f53b5427d599790f25e87d6caba5f37539251aa1ab0f9dd5c43cef6b1821aa950f28553cbe56f910a4c4c184bfc3b854c4440b0427c860ee13e6788c750aff99888be40f98e93c1d6329f2189f13e670674f854b247cc749f11adbfd6a1924f90c449f21fa97be5920ee475354fb05ff5b84860b54ada1e35592f912f9b89f4783bb5454cee1ddab5b2ae14ed64e42cbe5034f60c754e0c19a992f9047aa457e664657a8515211f330c2bd42cde220c238a04204a24d4f28560c756687 (by decide +kernel))))
    (chk 8 9 12 0x90cd49ac947e823ab940bf567171170758ea2d7208159c766f11022e22b39b94e29c8f061428a750bf6123f422d5a7f12a2a48b10b97c266e8f030a2d5a12736c451ea752b24978b5a3ca59533540c609fa25f3504fcbe6b0b40d1f099bbfc4850333903609231932f09d205831d49c1031d60d3d4e3049f8a79782e6ba5d08753a05831d13f14e9f60892cfc495532f47c9c4f8b947d9c0818ea9c0ce972eae5834f598a50a752a048e849cce5eae6421368114b097ea3c25c3aa3c495521fa754aa94c2a313611f2524e8ea9d4a1123aacc7e826a3cea815cb065705 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_58 : Certificate (0x8001004002000000000000000000000, 0x2000000000000000000000127ffea22800000000000000000000000) :=
  ⟨(br 137 (br 124 (br 135 (chk 7 10 10 0x4694f3526a22c53837cd69f3b338299bc214dea70ce224ae9bb5891a2d4b09b99a9e53ea6672661a506d55bce45b89b9d94b4ee6219c5fdfe4fd6e4dd3bb5a649da9e3a50466ce4575098fade46fd15ba0a1a106276674da64a72aa2ce85a8cce3a153236822c74111b5199a266b1b (by decide +kernel))
    (br 160 (chk 6 9 10 0xa988cf411b9a9858214461575aa0c26911b30a6d0a8d33451a7e4c5fe48e7afd29e909fa42e6a1aa7553c11266dae9f3516757bf6aa28c8316e9f8284ce9d8fa6c3691729452db4b25ed3e4b39 (by decide +kernel))
    (chk 8 10 12 0x26c4193cab84c94f6b2374f568988b35299ea67f07f14f1f568fc4588fcec47c51c448fd5ce6ad84a1c569460adabcec4469f6b5393f27ea302ab1dabd3e233b419bc1aa53bf6ba055e3f3144bf4cd84931136fd92857a6c5391729e7a6688ba1c43a2e6916ecd8f88ba4b5757a0e721325bc7c21c517ea4a8305be22a7b594b4fc53dbe4b3d23e7f9255ba6e3a16e28d5729cdf3f08d6081fadcaad5e620fe27a64a7b38872dd6b2f488a62494c3cc5075717c7c14f317ebfd5b23 (by decide +kernel))))
    (br 136 (br 127 (chk 6 8 8 0x4fd4f09fd8d1a98c5c45e624cd551325389944c767f2d0699f8fd16798a0e8e52c26ed2a52c6c9a96c148453ec64d54bb3cfe3b41 (by decide +kernel))
    (chk 8 9 13 0x29a2429a6c51a9452823e858e94d372309b2263a29c7f56845c476835313c7c51d06af988af033d1d0709106a71062754e4d53926b1d8f8185068d57d058219c531126f11608d3f9173933a943fa6e7e0fead15e830a69b91b544748bc654a418294ae8b598de14f43a9448e5a8908bce51223439a2536750758e81b66b4148cd211611da0a9f5348cc24746a0d5e15546a3a0968d98a0c0cf1da9acca089ece62f238f8295162650622421e2e8d359fc28c7f52887419be7eb7 (by decide +kernel)))
    (br 126 (chk 8 10 12 0x89294a713f3ad042054a08bd0512b726d5f0b053d457a4c44c4d2892626089190ba5cc4c29b106529824fe5b171313090227e452328160a9e3a2242ba33cac8a2546734896a248784f229453731099137311363354e67958671ac204cea787a949185b9f92332658eaf3f448c9cfd4b147238c9790674c91940b0433902a506f35873146af41a26571da0bfc4c451e63093a852ce495d062e1329b0994db044d88ba1d06898e8a93044d8a58782a4a22a5428357d044e55e2828343e560b73aa6c2bcde5b84aabd4683aecc646d5 (by decide +kernel))
    (chk 6 8 11 0x98ce512b73055f0b3fc578af8b843e3a831329b13687cc512293351324dd1c2734f43c3d82d5026ceb258592d1314feba9bc2c20c95a4273ab8121ab91e5639a0c2d88fa34e69baec8dab09 (by decide +kernel)))))
    (br 143 (br 145 (br 83 (chk 7 9 11 0x2141f29b27b341f33d7ebfc1fe761fc31ced9a23afd7f8fc20c7f668e61027320a4f4dd5c4f845c3f56ced4a10b1d07921ab420643081299cc4e9f4d89f0864192d13f3db5bf5fe7b04f8e91d4159a3f5378487719a105aa7f04fbe484b54fe73b18102453993c218ad668b190c7c91cf67f4d8073a8a62990e6c125c744693210a691da7ca599a213597cab5ff2f (by decide +kernel))
    (br 65 (chk 8 9 12 0x52df23e499c163a1ab5f5be129b10e45c9eff20a0534e9364f6a9097eabc23b115789b1375513a2755e7b84888a127305317a1c8487e8fd279ed12474c13f4a6af7c892d8c7e982336c64456f356aa5265709125286a242525465831d82884cc5ff570fd4f9411051798411a617cc250e22e877f8610a247443d5447298928bc929096ad54c35d034be5fb3957a8c4687e9850a1a430a6c5e15d8e9f2fd0517ca4a1f30938a8455e0a45a128d5789b1362f2b80a2188c6997f9a4668c6af1322647ec24ae733f83982f45cc2430e6308cd1fa509848e8a13099a791794d0eb7 (by decide +kernel))
    (br 77 (chk 7 10 12 0x26f1d2dc60c149bc4410cf65b87ecc45e827ef6c1444f71d7c83063b59828182792a4818ec14155b4c76962042a4ea3dc767f1129c946a88eb045eab65e07baabe450a23593564a30481c943d99a532222935d1fb6f609255b9847644488b552b090e62bafd9782627b8ebe43ac148e953119284be3af925b0516b97cdc8e8cd0d5a8c760b4913535482a231dab84304f30a7cf725268fd153053552a99 (by decide +kernel))
    (chk 7 8 12 0xae12a3f4c8568fd9a212890a544ab44a817c2532571fec673060c760a1119796e3da95f28707f4c91112556be4458bd1478b92c742930f24a225aaad3892b4a9371ab4915aa315a8e895d16df2fc5c24e64950f1464c51110a3b458f94164b1d0731791d3e6bb094390f47482a224750f929841cdfa5bc88ce5468b095959370e2f911a43d2ad5aec255e4747e95a1535d5263a990f9388fd4ac25fe77 (by decide +kernel)))))
    (chk 8 11 12 0x66adc54e12524c18ebf45b982116b7668a584cbc26b0f7c8998834e54ef9888a9c447e8a787be44dced4a44443df33104f3d8a69b262458c18281aa8d30d7c1ecc33b7ca0d5e11a59a0c1363ba66664bcb759c1453ca75990510fa989982d050621f0d1330599be59a414b1a82831f21ee9666a9c335f225652aa60b337fc6c15b2f0ad92a6c26e6acd1aa27b2f52c25f2212ff8c8611f29922e106c1a984dcae5f0908314f1707729d4b6b9e88353c9b99881132a51494cacc0b333a64e6a7099528675ba6e5f1d0a7052a64ee15940d2d367ba690908ed4502a760bfe0b03 (by decide +kernel)))
    (br 134 (chk 8 9 13 0x3e4a3c1487a64828835b897a8e9588ccc7f841a4a6124ac182c0caf94f99887be59a23a1ff1d60c1606a703090e33830cc51d31a7c8ed1d360a7abebf3105d4394f2235f51d831d28f0510e4953e29c669250c3334da7c236662348945abebef9418cd1aa276afc453e35498c465e9b81892a7c98831a7c4c53e672629988cce17371338e99a51ca30c1829638ba0d5e08951abc99bfc3fe669b8584dc2c2dd830513211ac14669aff81cac8884ccbc5bc3df2061928511e50f21e4d4ca6e3a84826b0f8dbe50514e29c9e3f91ba7c459ab3 (by decide +kernel))
    (chk 8 9 11 0x40c4dc940a79649fa9e6152c95671125612353c463a3f4496172184af420d1712a8e8837ec265619a7b2228da570323a20c56cbd177e852bf41027b7e8fd39cbe572353bfc959113d820d1a615b8a3a0c30ade9e1233d93ea722e48c19d4ac153cadfe304b7a6f2305091ac19ba7c9284e943255b8a17e8a514a81a7441a35832b848a1024a615299d3613b2559adc52853a4a8128646fd09da08a50674da3485d06ba494a71062954e670af4194f1740b063b05 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_59 : Certificate (0x4008001000022000000000000000000000, 0x2000000000000000000000127ffe824800000000000000000000000) :=
  ⟨(br 97 (br 141 (br 167 (chk 8 7 13 0x42ce4c9232465224b4c94a96b11042aa50e214fe0653389524552850f6464429fd23119c8cd1529564c144d8648fd523042d66e82a14ff1d19217a5a8bd2a52a7b14e1c4a9438fe41a1622274b517a54a5488b045e8a71fc2eb1d3f96c3285b3899d020bdbf9c4b903f3fc74448e24aa448388a14435516a13c7f93936244538f93fa74b509124e9d3fc5d8225448c44c90a79388b1dd536b4c82168788a3a678b53fcdc3f866a4623050a9438fe4151757d53aca8f0f429349c8b515f3fa6c87aa63a26c1232db5d44678bd214b53fc9e2313 (by decide +kernel))
    (br 143 (chk 7 8 9 0x15925b531fac92d62a70f42885aaa5a155669c45aec62ab5387a16b33524e1513fc9d523245467a27d5b54c1fec76b9aa16b3052c6566b62c73d27b59066a14a9b1ccea62322f6aa8510a44aa44293d82d644a99ac924e5a8b5aca7ed711 (by decide +kernel))
    (br 155 (chk 7 8 13 0x49c88cd44193e890ee4fad449e7a54a54488831029f09b8e9f27f4e840a7c49d3e7f5ab040711527343a44889119aa32679787c890a063b5f048902f913b1daf99c122bd1746d449355467a2c70f4dd64218222514185d339953aa93f9470ee756790b17a1ddf25f453a063a17fb5d8e238520a2d71923a17b1d446c7853899c2449a1115e9c45a94277088d557a89c294726b6b9ed653e85 (by decide +kernel))
    (chk 8 8 13 0x27496af4c90c91cbe464c5c64c7464a2e8ed4c15f38a157a10a7f1925b1dd19538214c63faf42157a7705a92ac94b4c64b482e04836108b98e6a17a7793cf6fe9f0464e29d26cfe214ee0e23282ed7c42d1cee8b2643891d32a74ce10a4f4fb3c9a992445524e51d19d364144f9399689aa73278298c4152241493cb53e1ec3aad4cd64936c24447ea4f2d24f059e832c452d111238753baa6332f23a6783f90e5fc87afd2c085bad644394e899ad4c9e8a70a99a9fc9bafc761f13 (by decide +kernel)))))
    (br 126 (chk 6 8 8 0x20cf62329d33b3c192cd88cbc648958883f1f288a1cf61935b4465f1f019cff27065ac8339fe4f39bf83fc9d2f64c2c2ff3f888ac94b9ac5c9a93f4ac467226b1f6494b54e1f13 (by decide +kernel))
    (br 96 (chk 8 8 14 0x43c2a89b44e1e85027338fe4dc8c9331fe0b354f84f27c14ce63fc5c8c87f0a7cce0a8ca166a67489c44b91d8790b4f8414fe9111197a7d0f8ba2485840d8e7b9a8448fc3d94e912329fb588894e7b1f207f3dc768e13e8cc76d7852888789f85cbc43d4e3f9ee2e44d2507f082851c8851fd6255499a6e09e87a147fa7c14d335232811379c8a39fc1559ad3d23059289ccd513879944d50646429f392ecd54ea133a740e2c94b8859c53e1ec858c988e14a21930b0fe7b8b826b4f4bc3c9b8855ea7c28e9b928c932c2c194fe87c4cceb5 (by decide +kernel))
    (br 136 (br 61 (chk 7 8 10 0x49429cff6b0bec9c9ad2c53c66d73f09908ea9828a9a5cbc8e91d1523f29e5e19d9e25aa925a3244aa46532f08e1529d33b3e9e4145ac9e0570bb1954a550e910874ab263f3312a12aa90255524f43c7c7fa589d19e833242452a64df65b13 (by decide +kernel))
    (chk 8 9 13 0x891232d4140cf3899d1602f97a9d2233d0665064a2c9e09f4b23acf32ad46493e951198f91323299cfc41410f85546c71999c7d220518cccd3e039dce6e9f2989cdac4e6d73f0cf938cfa7ccc16b8ecce7e2173921c29e7e859fe9f191192d65ae32911f90b29c9c889a16650ca42e321d488fe9e464b52a6b58bfccec6bd4fcdcce41494cdc8e8a799a9122e9f82866d6e3333056e9e3f9b899d3c336723fcdd2246416b4b336b3374fc2e5e85 (by decide +kernel)))
    (chk 8 9 11 0x1ec829172d13163aa408b9c5059aa9c7b44820e6a20b3553a4431d35878474cf471c59f3109619d2e4dc41cb59eb132a748b8899963a0ef1d2268e266a5cd487d1c2b251544971d1055866a27e076338819d9e6521e7b40ad4025e96718ead6b21dc32a5ccf54806742ac4caa920a53e5b352421358bd84a3c84e2b513e9a95227e2e95998b528419caca6a753889f4ace49692d4dd3f470774589f4ab26172f (by decide +kernel))))))
    (br 103 (br 102 (br 149 (chk 7 8 11 0x829c49a929a8a04828546b26510b05b1ac4588a996a4a12d4dccc464cea9308a945882d8498903775a91d11d4da7c4cd179ac3c26e6a0ce8bce64f0542c6c1c52a8981c63ab50e3178d89d26d7f1264662e95049cd613379784d91d93a165566ab192ab4569522ae96be456b24a2085ce60ab94081fd5a9313613a3c96d26530a94783fa7a2ce2b7 (by decide +kernel))
    (br 137 (chk 6 7 12 0xf6ad2621555896938ab66a8ba4b091318e89a887cd666f945dfa2b44c44a88f162859955b459b8ad96cce22444a39314d63b0f929848e93115b351271d8d81ee6ac915a9311d9ba3e22b5 (by decide +kernel))
    (chk 8 8 11 0x12507b28e8b82845ac51d8cc4464e4e28b173992726c93850a7d36850fe1372f32888c9499a6eaead9b91903a8ff579bc741c52ac925e256221cc39cbc3fd5e6e0b533a5592ad0714653a0ce71119ab911324caa945ade9f0b0b51358292d8b8751023398d6a8f939354448ea0b254d83da7c3ba2c8e94782c947e8858284aab445c749fbbc5ce620b2516b271f22b62257ca2c463a2c48192a6e6e1114a9ec93a4a284f71d2722d6aa2c51e476ee25485116b7399d47c88f254718888f58919bb834a54e6ad067388339c5161524d08b329c44586554ac51e1cc2a4a615d168f22ec74ab269f1b (by decide +kernel))))
    (chk 8 8 13 0x10f1f2fd89a74266064d44ddf2fd26a4b64a9989ab444e1e15c8503acc46154c9443d52994a83d95c3a90b371fa49657094e8b10938e89ba1423e264ad7473889d41ed3a09e7111e51428289431d2c4429554b6161dc8f89c44c3251621849306124ce3259596b26ef989c244b4f69956a6c446aa2c454888d3d168f116103292530f0d26980aa8195c964f0533a152a12740c14474ea24f0540c95110618e90b408670827514f90c163624e859d43893753c8224cd31d88a156ab9 (by decide +kernel)))
    (br 105 (br 92 (chk 6 8 10 0x22e4a8b73ac2c21ec14456b0521607f9582a90a7f48a1f177e8ad88ec952f2f25e8ea3c3a83ac750a8b88867010b0b89a2cea8f08b9cca61fd1622f0f0ba429fd124248b47a456ebd (by decide +kernel))
    (br 77 (chk 6 9 8 0x27c4f8489ee26266678ec948ead48991d1ee6613f115abe45a82864ac11824b212817c91d23a5697b4b05ed6e3a1598eaf64a6111e988718ead6232f (by decide +kernel))
    (br 72 (chk 8 9 12 0x1c62e1cd0553b041179c9fe9e0e253ccb250caa70450dc413fc5ce6b708f116b7a7842ccc13e8529c94ce2730508c914feb78baf410f53e4a695b82aa2c9a96e2dce31716e1a43f9850b255eab45e8f945cbd608222ad29c94a747c9c5e8f94787e8fd145a7c94fef91335b8855384486556c94ff11af8a791f2514f5686147a2e1625cb710a0715692d44af4f617b3914f9a9f2410b5ce67a2b6d31d5b9fe2f13058e961127f8984ae6afd4aaf62e0855baf47ea55f309 (by decide +kernel))
    (chk 7 8 10 0x14538ab44ba2627d2a0fd4fa557b170895e92af90e245c3892b2f08997a7c53e1e8b88112ac953e5f337c80cf3788a1442a3c0c3114291e8b9c40799b94e8f8888b992c123242c44e2b58e87b0b788c745bc2c5e8b58e9fc2d6168f0fd7cc3e2687 (by decide +kernel)))))
    (chk 8 10 13 0x11114f87a5e24b2f85be48583fd3d6e23224a935bd3c9e4d50b9c94f818509d4514d90b1178cadc8587f42e2e1fd0b45a1c3e64a9b56c741d499254e681c247c88bc2e7e3e45ba5b178fa1f1326e43c246ab357c838a44216a1ac9de0a184539fc494ca2be85995f28ca0a85889592b325024eaa7758be41d56244c859c48599542c97e93722e0bb13459fc889334266af907f1c516116510ee71184aa45c42cfe8b32885c4485a2e714ab255a256711f244e2243c19cfe8b38a743a9138888b11345c44e214c7c9c536ad20a0867f0fe7121e538b92f0e23f25642e267f45a456ecd (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_60 : Certificate (0x4008001000002000000000000000000000, 0x2000000000000000000000127ffe824820000000000000000000000) :=
  ⟨(br 103 (br 137 (br 105 (chk 8 9 12 0xad4444452e15a234956aca511b594c4e652889392731d23a8bb569e1179c86ace6d729476566711a40adc3555a2b437b56569b046d655a215aa35425a14ff8ea224e411a6ad66734f0d58b86a974ff8ea237f3382734f6ac5c56955928a7a34484de9527a4e69e676aca425d5a1d66f11b59dc5b9392b6b24cd632b49992ba7c9423437b56673994849537085b2ccceead88939222d506d548289dd5b2527e4fc7588ad63a8f (by decide +kernel))
    (chk 7 9 11 0xfd216d524e39c4492895888957fce44d911a888f8587e9371113685e0ca78aec4666ff3bab42555a16f0b6acac8895530c2b6a253eab118590b425fa444fd06a93e222cb117e94ed610b5ac443f4c6444fd3b899c2d6aff1519ccad1e1dc6a93d1d8dcdc4cc496a32b948d53fc9b15f92a367f9de3b0f (by decide +kernel)))
    (br 149 (br 71 (chk 8 8 13 0x4964f63219168320a928d52b56e535ff3305aa4c2deda24c54d274f8ccce0a2a456553058ec6c94a3a13993b549f90ba79395664f2510b4669e8b07fca58224f4751642b582c0ca795a2a48b5b9595545b95c556426d978356120a96acce9e3711a53c53d262722dcdb4faac85316a9642ab213c8b52551aad9486a8408eab590d3c4696a572721038f152b7a7860ce45767231e75a6c864f33828a903a830d5cdeb56aa4b5906d214459d5aa56ade3ad3 (by decide +kernel))
    (chk 7 8 11 0x3551d0a9378951022b49537ca6d624d0997b4c85a8e4a6d65b88cd14254df4f1479bc76373323a1332b36d90aa60a29a34e3a4660a2151ab56086988529ccc858ff818a7ca425e4b5969ac440e322a35969c755a474af031aa63a931595a90ba7c0c84a9e53ca7c2eb212e12b0545cce04592e6f2936d3ed6d36a9dc1164b55b59ab86f22d6e4e449cce5bc160683 (by decide +kernel)))
    (chk 8 8 12 0x61c2c276d3378a9252d347ccc1524751ed3999572af1930e173f0ff0498757fc755a8f6988f858c3267578d9dc8487f61842885569dc53998399bc9f4be162b3051aa930ee0853bc15111c8ad0d588cc45690b1d27ccc4f81fd52d50259d4ee85b6b0e3629e6188b7f8af1fe139be8adacc94e7731aa2b4d5273118e92d7fcceaf0b4191d4944d9dc8c93e1369f88a3b3304329e8b4188894c56c9c222ad1ca6c4a6724463a56bfe670b08522daa222750851dd2622cb588b563a1267f8938e8b58885abfe167756b4d1f37 (by decide +kernel))))
    (br 97 (br 96 (chk 7 9 11 0x778f8910674dbfc27c83889fe19d427782a3427c4fc44d20710673f9463a772227f8ff8fa7d1a11d20e2f1f2223fc3bb4e3b1340ad44d85dd224148d449071f0fd49d22037ce60b2744a9c12fa5c463e40c246366f11a23523119ba6d3e2229bcbd1f1278289f147419114fdb41763a88a9e6f1b088a9e6f1308893f19ed6858eb4ceed5 (by decide +kernel))
    (br 75 (chk 7 8 9 0x1ab2f0815a90aa31aa3fc4a97b3351a7c7f85aa8e3b1302caf487aaa3b8444cf338cbf50a0d28d224776aa9c44c7fa1f594286f6a887846a46228510a0de6d0c6379c522d597848836ced1a37b54414962d74f8884ee234f97a1e44d117fa14ce9b (by decide +kernel))
    (chk 8 10 13 0x16b1104ac4626fd046a9ca38df133b899a7c8993c8e94f88c6ca786f2529f0674f98e6f2f4db54204835a89514e26e1e857e85324213e531118999ece770de22653e77112d73733a5e9b6acfc26d7a20b5953815c5d48af4a7888444c69f0aa414ea775197d054976fb3904b53f390a7b5c14ba09b859270bb5982c6c4d9172f378d30a2829be9b7114e566362a4b5b592d0fe1d4de2a4ba5148d4485913a38418df0b13e53cbeb331048cde5e08d54db53e2d4a714e8325e0baa98f94e154549742e944fe9105d488369fd4e11b6d25f4b1471f54a7eb627c4fa5e9b20c49c564883bc150aa79fc45aa89 (by decide +kernel))))
    (br 96 (chk 7 9 11 0xb57fc7423d6b111364451ed50a626c932663487f9491387842851a59fe3a8d5a88908f9993987a360a4e44e69e53e1f29444508879bc53c450b1d21e888a10a71bed62d622858ed7cb5a3e4762643e57176a9dc257054688f232127513bc7443e564aca79699eca5198ec156a81 (by decide +kernel))
    (br 75 (br 86 (chk 7 9 9 0x1692270b08b4680968b7f9dd620d630a4430ac41bc822cc457a850b137a1611a5899c46a3c4686158a2dfe950613c8519bcb7a696b4fc51c7cee14c2565e6f4d837dac8ecac3886d09e7197a2d4e0ef2525f6b116b708ea5f699389503b309dc9ba79bc4593b137379f86f1dc8badc451ed5 (by decide +kernel))
    (chk 8 8 13 0x29e8d1fe0b1aaccd174457a1634f82a149da0a28dfe9509b37826ca63b9a447e22514691f082414c34f42b540812de722c64abd8594f48423e432513b5196f398287712a204955196f0509b0de8fa785bd363e11e49536572aa98a426d97b54cf2b11e4942dc9cd4502589250827716622855e87706f36aa48f83bac531a7a140de773c8379dc889040a72f539850a4b6ac748888bbfe3226c5bc151a28c3fca61863e8506b1fe6742a6c2164a214de8f5e8379030b4bc555097fa2efd10b5e963254a8519bc224c60da3c97656214c214fa68a8c7492c2e572737a3c29895cbcde9b29daa91 (by decide +kernel)))
    (br 68 (chk 8 9 12 0x9788d99d542151e1dc216ee8f99a4b0b02de3f4da8c5c47a721d497a456e11ab716e24ab5479d643051630751545dbece4a2037a3e670527229d6e4e429c8a28d24df2f0850a327a4855416734db8848a3c2de3e4acad2454f17a892b4bc494fe22d1e2de2e14437a3e5ead05d152b728a4662d511f8b8aea3d1611f56ce6bd11f3994ed548837af47708b9da261bc7f9dc288de4fcea8b998349aa18d74da8f1160ba6d0a28b6aa9d5b11 (by decide +kernel))
    (chk 8 10 12 0x44ceaad1fa56899a3d6f0b01d63ab5888852a447622b54d84791d428752b41d63a8f5ac4626ff12f5389b136ad1171d37853dae522968fc5c53e765ac47cee57290915386f4d85396914f595b84ac86a937a451f1da8847ad426d0e53c8e91d2cb29a79651ea990892a3c544afd7453963554dc74489162cf4b227031515aaba5755192c9d1ead88b542b56e3f44dced130957eac43496b1d7f823cff1d0859296aad88885a3c1168fa7cbc97847cec0f51f2f8783084dcbc96b58e88b5684b64a8f29d2359089a5e2bf5d9fa6e3a11647dfc45d755b1115a29c4895a8f95addab31 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group85_61 : Certificate (0x8001000002000000000000000000000, 0x2000000000000000000004127ffe824800000000000000000000000) :=
  ⟨(br 126 (br 97 (chk 7 8 10 0x289c4fe8312e25e96532221ae3a1dd16670eea30529fe1612a22d0a488fc4f64626d4a678886710e5647e48cb8911bec64cf3f1191f8afc649b33a963ab316611f2cd172da9888a14539c451837c8ce31f2ce7e025a04ca26ce2b38783fc8c971118cacd22bd04bbfca305293c599feae8324648daa528ff509190fea55999e7219e50d242f64a3565a770a53fd420cea559c663b17 (by decide +kernel))
    (chk 7 10 10 0x23a23e16b321614792c2d2e599230a3c944b5230947c2e5647c8cacc47ab4466224663b334967ebd0ff33840adc91892ac55a1473f8e9de3e27e8508ebfccea5254257454e64606f29a445bc7e7ebd3591d0654097a339fd671711d2de622451e2164a16292c2c528b192c741b6230959840adc69923b199c446728ede452a3a0b148ce48cc74ceb30953552211d9292a918ca3e2ecf (by decide +kernel)))
    (br 136 (br 103 (chk 7 8 11 0x2467a1873996b543396e2451ecd1262d50a354b558cce1d4a55b9410ba528aad8eba6f2d51f1d19a4f4cd4740ce54a163a8f5aacc56896a0c85ab64a25a751522b64e13faacb616956a8618c36a83489e855ad541d4692a33d5aace3b2104ac659a59469b567a11e9e99b47232ad928d52b65b1719a49456d55aa1a6851223bb55860ad474ff1b0cd3a81b55ad36a81b68f198ea3d6b03 (by decide +kernel))
    (br 97 (chk 7 8 11 0x1fc20a5b5510abd1a61fd5225b214185e9fc9e8c18187f5edf522d50ce28c8d448672a4574a998c0c2a6a22148daac84fe0aca307eb305911a3691eaa10b42d94f321119338464cea77f80ae4133a14ff035290b27f030fe1419fa1f2ea96a84391a85053cfe3e59815d0a970b3329367f2c8ac528d36a8b314a15d2e59429e57b1d (by decide +kernel))
    (br 142 (chk 7 9 11 0x51cff1675f08ba38977f8c112e52a2c5296ab3afd543fd8229655d6aff98c0c2628b4960623c5755a8b11e1644855a8f458ad4b54eb7528519fc243553aa3d6a0ee1b436a2d1f030a63b86f155929b51ea96a8970da3aa3cae955a08d52eabc836aa6aa591791ab89aad764a6f18b8f812ccab7598599d492abaad47a2d7b3f (by decide +kernel))
    (chk 7 11 12 0x14145e722673f14b675555abd0b32828f13f479e42ce2e51ca3b3763136b19fa457a21658c850311f4ba16bd56c9445d0a22cc140c8fc5d1a11e23d7b25038a8292cfd7a608db553a9251531727f0324624a44a3e7ebd48857d7faecc423d4b2112547c0c2660827992a3caa89b28e8f929b67e0da7f91af55ad5 (by decide +kernel)))))
    (chk 7 10 10 0x47d1d2112d47cae1615ad317a23c2168166acd9f2b94c9440eaa4a8a51a6cf568b8a82895e90b0ad5282dee2ad8bb4c12b52a3da6951a69f91f91af65a15a96c8433c17b6593a3da72b0b15ec8c69aaa0aaa3e76d381ca64ad5 (by decide +kernel))))⟩

private theorem closed85 : ClosedState 218 (0x8001000002000000000000000000000, 0x2000000000000000000000007ffe000000000000000000000000000) :=
  (br 107 (br 136 (br 124 group85_0.proof
    (br 134 (br 103 group85_1.proof
    group85_2.proof)
    (br 144 group85_3.proof
    (br 154 group85_4.proof
    group85_5.proof))))
    (br 126 (br 124 group85_6.proof
    group85_7.proof)
    (br 101 group85_8.proof
    (br 141 group85_9.proof
    (br 146 group85_10.proof
    group85_11.proof)))))
    (br 101 (br 134 (br 89 group85_12.proof
    (br 124 (br 102 group85_13.proof
    group85_14.proof)
    (br 103 group85_15.proof
    (br 96 group85_16.proof
    (br 75 group85_17.proof
    (br 61 group85_18.proof
    group85_19.proof))))))
    (br 124 (br 128 group85_20.proof
    (br 146 group85_21.proof
    (br 137 group85_22.proof
    group85_23.proof)))
    (br 130 (br 128 group85_24.proof
    (br 140 group85_25.proof
    group85_26.proof))
    (br 126 group85_27.proof
    (br 136 (br 129 group85_28.proof
    group85_29.proof)
    group85_30.proof)))))
    (br 95 (br 134 (br 89 group85_31.proof
    (br 96 group85_32.proof
    (br 103 group85_33.proof
    (br 124 group85_34.proof
    (br 68 group85_35.proof
    group85_36.proof)))))
    (br 128 (br 141 group85_37.proof
    (br 145 (br 91 group85_38.proof
    (br 81 group85_39.proof
    group85_40.proof))
    group85_41.proof))
    (br 140 (br 126 group85_42.proof
    group85_43.proof)
    (br 125 group85_44.proof
    (br 137 (br 126 group85_45.proof
    group85_46.proof)
    group85_47.proof)))))
    (br 125 (br 103 group85_48.proof
    (br 97 (br 136 group85_49.proof
    group85_50.proof)
    group85_51.proof))
    (br 128 (br 105 group85_52.proof
    (br 97 group85_53.proof
    group85_54.proof))
    (br 98 (br 97 (br 137 group85_55.proof
    group85_56.proof)
    (br 105 group85_57.proof
    group85_58.proof))
    (br 134 (br 89 group85_59.proof
    group85_60.proof)
    group85_61.proof)))))))

private theorem forces85 (c : Nat → Bool)
    (anchor : c 108 = true) (picked : c 123 = true) (red : c 85 = true)
    (gap : ∀ i, 108 < i → i < 123 → c i = false) (last : c 217 = false) :
    Goal 218 c := by
  by_contra no
  apply closed85 c no
  · have support : ∀ i : Fin 218, Bit 0x8001000002000000000000000000000 i.val → i.val = 108 ∨ i.val = 123 ∨ i.val = 85 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h | h
    · rw [show i = 108 from h]
      exact anchor
    · rw [show i = 123 from h]
      exact picked
    · rw [show i = 85 from h]
      exact red
  · have support : ∀ i : Fin 218, Bit 0x2000000000000000000000007ffe000000000000000000000000000 i.val →
        (108 < i.val ∧ i.val < 123) ∨ i.val = 217 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h
    · exact gap i h.1 h.2
    · rw [show i = 217 from h]
      exact last

end GapCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro r h108 h123 gap case85 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have last : c 217 = false := by simp [c]
  have between (i : Nat) (hl : 108 < i) (hu : i < 123) : c i = false :=
    (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ hl hu)
  apply GapCertificate.endpoint_blocked_blue r c agree last noRed noBlue
  exact GapCertificate.forces85 c ((agree 108).trans h108) ((agree 123).trans h123)
    ((agree 85).trans case85) between last
