import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1` by extending to `218` sites with `217` set to
`false` and refuting via 512-bit-lane SIMD unit propagation (`force3Fast` / `force15` / `advance`),
lane compaction (`compact`), 2-free 15-AP hybrid auto-splitting (`two15` + `firstBit` + `stepTier` +
`stepPrio` / `probeClose`), and palette-compressed subtree encoding (`collect4` / `reject4`), checked by
`decide +kernel`.
-/

namespace OMA.W315Cert

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change (a ^^^ b).testBit i = true ↔ _
  rw [Nat.testBit_xor]
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  unfold joinBits
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  unfold joinBits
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

private lemma one_lt_512 : 1 < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ,
          show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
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
  rw [Nat.shiftLeft_eq, Nat.one_mul]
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

private lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

private lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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

private def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

private def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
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

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_cases hex : ∃ t < 15, c (a + t * d) = true
  · exact hex
  · exfalso
    apply hn
    refine ⟨false, a, d, hd, hbound, ?_⟩
    intro t _
    cases hc : c (a + t.val * d) with
    | false => rfl
    | true => exact False.elim (hex ⟨t.val, t.isLt, hc⟩)

private lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private def force15 (M d b : Nat) : Nat :=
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

private abbrev State := Nat × Nat

private def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

private def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

private def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

private lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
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

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

private lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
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

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2 ^ n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq] at h
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2 ^ n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private lemma diffuse_bit_of (n m i x : Nat) (hx : x < 2 ^ n) (hb : Bit m (i + x)) :
    Bit (diffuse n m) i := by
  induction n generalizing i x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simpa [diffuse] using hb
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq, bit_or]
    by_cases hlt : x < 2 ^ n
    · exact Or.inl (ih i x hlt hb)
    · right
      rw [bit_down]
      have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      exact ih (i + 2 ^ n) (x - 2 ^ n) hx' (by rwa [show i + 2 ^ n + (x - 2 ^ n) = i + x by omega])

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

private lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

-- Bit-parallel 2-free 15-AP detector + priority-tier first-bit selector
private def two15d (d ok b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let b1 := Nat.shiftRight b d
  let ok1 := Nat.shiftRight ok d
  let z2 := Nat.land b b1
  let o2 := Nat.lor (Nat.land b ok1) (Nat.land ok b1)
  let t2 := Nat.land ok ok1
  let b_2 := Nat.shiftRight b d2
  let ok_2 := Nat.shiftRight ok d2
  let z3 := Nat.land z2 b_2
  let o3 := Nat.lor (Nat.land z2 ok_2) (Nat.land o2 b_2)
  let t3 := Nat.lor (Nat.land o2 ok_2) (Nat.land t2 b_2)
  let z2_2 := Nat.shiftRight z2 d2
  let o2_2 := Nat.shiftRight o2 d2
  let t2_2 := Nat.shiftRight t2 d2
  let z4 := Nat.land z2 z2_2
  let o4 := Nat.lor (Nat.land z2 o2_2) (Nat.land o2 z2_2)
  let t4 := Nat.lor (Nat.lor (Nat.land z2 t2_2) (Nat.land o2 o2_2)) (Nat.land t2 z2_2)
  let z3_4 := Nat.shiftRight z3 d4
  let o3_4 := Nat.shiftRight o3 d4
  let t3_4 := Nat.shiftRight t3 d4
  let z7 := Nat.land z4 z3_4
  let o7 := Nat.lor (Nat.land z4 o3_4) (Nat.land o4 z3_4)
  let t7 := Nat.lor (Nat.lor (Nat.land z4 t3_4) (Nat.land o4 o3_4)) (Nat.land t4 z3_4)
  let z4_4 := Nat.shiftRight z4 d4
  let o4_4 := Nat.shiftRight o4 d4
  let t4_4 := Nat.shiftRight t4 d4
  let z8 := Nat.land z4 z4_4
  let o8 := Nat.lor (Nat.land z4 o4_4) (Nat.land o4 z4_4)
  let t8 := Nat.lor (Nat.lor (Nat.land z4 t4_4) (Nat.land o4 o4_4)) (Nat.land t4 z4_4)
  let t15 := Nat.lor (Nat.lor (Nat.land z8 (Nat.shiftRight t7 d8)) (Nat.land o8 (Nat.shiftRight o7 d8)))
                     (Nat.land t8 (Nat.shiftRight z7 d8))
  let s1 := Nat.lor t15 (Nat.shiftLeft t15 d)
  let s2 := Nat.lor s1 (Nat.shiftLeft s1 d2)
  let s4 := Nat.lor s2 (Nat.shiftLeft s2 d4)
  Nat.lor s4 (Nat.shiftLeft s4 (Nat.mul 7 d))

private def spreadUp (M : Nat) : Nat → Nat → Nat
  | 0, m => Nat.land m M
  | n + 1, m =>
    let v := spreadUp M n m
    Nat.land (Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 1 n))) M

private lemma masked_spreadUp {g : Nat} (n m : Nat) :
    Masked 218 g (spreadUp (tiles g (low 218)) n m) := by
  cases n <;> exact masked_and_M le_rfl

private lemma spreadUp_at {g j : Nat} (hj : j < 2 ^ g) (n : Nat) (hn : n ≤ 8) (m : Nat) :
    ∀ x < 218, AtBit j (spreadUp (tiles g (low 218)) n m) x ↔
      ∃ y ≤ x, x < y + 2 ^ n ∧ AtBit j m y := by
  induction n with
  | zero =>
    intro x hx
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, Nat.pow_zero]
    constructor
    · intro h; exact ⟨x, Nat.le_refl _, by omega, h⟩
    · rintro ⟨y, h1, h2, hy⟩
      have hxy : y = x := by omega
      subst hxy
      exact hy
  | succ n ih =>
    intro x hx
    have ih' := ih (by omega)
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, bit_or, diffuse_shift_eq]
    have hk294 : 2 ^ n ≤ 294 := by
      have : 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans this (by decide)
    constructor
    · rintro (h1 | h2)
      · obtain ⟨y, hy1, hy2, hmy⟩ := (ih' x hx).mp h1
        exact ⟨y, hy1, by rw [Nat.pow_succ]; omega, hmy⟩
      · obtain ⟨hle, hv⟩ := rawL_at (N := 218) le_rfl hj hx hk294 (masked_spreadUp n m) h2
        have hsub : x - 2 ^ n < 218 := Nat.lt_of_le_of_lt (Nat.sub_le x (2 ^ n)) hx
        obtain ⟨y, hy1, hy2, hmy⟩ := (ih' (x - 2 ^ n) hsub).mp hv
        exact ⟨y, by omega, by rw [Nat.pow_succ]; omega, hmy⟩
    · rintro ⟨y, hy1, hy2, hmy⟩
      by_cases hlt : x < y + 2 ^ n
      · exact Or.inl ((ih' x hx).mpr ⟨y, hy1, hlt, hmy⟩)
      · right
        rw [bit_up]
        refine ⟨by omega, ?_⟩
        rw [show 512 * j + x - 2 ^ n = 512 * j + (x - 2 ^ n) by omega]
        exact (ih' (x - 2 ^ n) (by omega)).mpr ⟨y, by omega, by rw [Nat.pow_succ] at hy2; omega, hmy⟩

private lemma spreadUp8_at {g j m x : Nat} (hj : j < 2 ^ g) (hx : x < 218) :
    AtBit j (spreadUp (tiles g (low 218)) 8 m) x ↔ ∃ y ≤ x, AtBit j m y := by
  have h := spreadUp_at hj 8 (by decide) m x hx
  constructor
  · intro hb; obtain ⟨y, hy, _, hmy⟩ := h.mp hb; exact ⟨y, hy, hmy⟩
  · rintro ⟨y, hy, hmy⟩; exact h.mpr ⟨y, hy, by omega, hmy⟩

private def firstBit (M m : Nat) : Nat :=
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  Nat.land m1 (Nat.xor M above)

private lemma firstBit_spec {g j m : Nat} (hj : j < 2 ^ g) :
    let fb := firstBit (tiles g (low 218)) m
    Masked 218 g fb ∧
    ((∃ p < 218, ∀ x < 512, AtBit j fb x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j fb x)) := by
  let M := tiles g (low 218)
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  let fb := Nat.land m1 (Nat.xor M above)
  have hmfb : Masked 218 g fb := masked_and_left (masked_and_M le_rfl)
  refine ⟨hmfb, ?_⟩
  have hfb_at : ∀ x < 218, AtBit j fb x ↔ AtBit j m1 x ∧ ∀ y < x, ¬ AtBit j m1 y := by
    intro x hx
    have hM : Bit M (512 * j + x) := (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    change Bit (Nat.land m1 (Nat.xor M above)) (512 * j + x) ↔ _
    rw [bit_and, bit_xor]
    simp only [hM, true_iff]
    constructor
    · rintro ⟨hm1x, hna⟩
      refine ⟨hm1x, fun y hy hmy => hna ?_⟩
      apply bit_and.mpr
      refine ⟨?_, hM⟩
      rw [bit_up]
      refine ⟨by omega, ?_⟩
      rw [show 512 * j + x - 1 = 512 * j + (x - 1) by omega]
      exact (spreadUp8_at hj (by omega)).mpr ⟨y, by omega, hmy⟩
    · rintro ⟨hm1x, hnone⟩
      refine ⟨hm1x, fun ha => ?_⟩
      have hsh : AtBit j (Nat.shiftLeft (spreadUp M 8 m1) 1) x := (bit_and.mp ha).1
      obtain ⟨h1x, hv⟩ := rawL_at (N := 218) le_rfl hj hx (by decide) (masked_spreadUp 8 m1) hsh
      obtain ⟨y, hy, hmy⟩ := (spreadUp8_at hj (by omega)).mp hv
      exact hnone y (by omega) hmy
  by_cases hex : ∃ p < 218, AtBit j fb p
  · left
    obtain ⟨p, hp, hfbp⟩ := hex
    obtain ⟨hmp, hminp⟩ := (hfb_at p hp).mp hfbp
    refine ⟨p, hp, fun x hx => ?_⟩
    constructor
    · intro hfbx
      have hx218 : x < 218 := by
        by_contra hge
        exact hmfb j x hj (by omega) hx hfbx
      obtain ⟨hmx, hminx⟩ := (hfb_at x hx218).mp hfbx
      by_cases hlt : x < p
      · exact False.elim (hminp x hlt hmx)
      · by_cases hgt : p < x
        · exact False.elim (hminx p hgt hmp)
        · omega
    · rintro rfl; exact hfbp
  · right
    intro x hx hfbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmfb j x hj (by omega) hx hfbx
    exact hex ⟨x, hx218, hfbx⟩

private def RootOnly (g m : Nat) : Prop :=
  ∀ k, m.testBit k = true → k % 512 = 0 ∧ k / 512 < 2 ^ g

private lemma rootOnly_tiles1 (g : Nat) : RootOnly g (tiles g 1) := by
  intro k hk
  by_cases hlt : k / 512 < 2 ^ g
  · have hdiv : 512 * (k / 512) + k % 512 = k := Nat.div_add_mod k 512
    have hb : Bit (tiles g 1) (512 * (k / 512) + k % 512) := by rwa [hdiv]
    have h1 := (tile_bit g (m := 1) one_lt_512 hlt (Nat.mod_lt k (by decide))).mp hb
    have hx0 : k % 512 = 0 := by
      by_contra hne
      have hb1 : (1 : Nat) < 2 ^ (k % 512) := Nat.one_lt_two_pow hne
      have hfalse : (1 : Nat).testBit (k % 512) = false := Nat.testBit_lt_two_pow hb1
      rw [Bit, hfalse] at h1
      exact Bool.noConfusion h1
    exact ⟨hx0, hlt⟩
  · have hge : 512 * 2 ^ g ≤ k := by omega
    have hbound := Nat.lt_of_lt_of_le (tiles_bound g (m := 1) one_lt_512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [Nat.testBit_lt_two_pow hbound] at hk
    exact Bool.noConfusion hk

private lemma shift_root_bit {g hit p j x : Nat} (hr : RootOnly g hit) (hp : p < 218) (hx : x < 512) :
    AtBit j (Nat.shiftLeft hit p) x ↔ x = p ∧ AtBit j hit 0 := by
  change Bit (Nat.shiftLeft hit p) (512 * j + x) ↔ _
  rw [bit_up]
  constructor
  · rintro ⟨hle, hb⟩
    obtain ⟨hmod, _⟩ := hr (512 * j + x - p) hb
    have hxp : x = p := by omega
    subst hxp
    exact ⟨rfl, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨by omega, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩

private def PrioInv (N g j : Nat) (st : Nat × Nat) : Prop :=
  Masked N g st.1 ∧
  RootOnly g st.2 ∧
  ((∃ p < N, ∀ x < 512, AtBit j st.1 x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j st.1 x)) ∧
  (AtBit j st.2 0 → ∀ x < 512, ¬ AtBit j st.1 x)

private def stepPrio (undec p : Nat) (st : Nat × Nat) : Nat × Nat :=
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  (Nat.lor st.1 (Nat.shiftLeft hit p), Nat.xor st.2 hit)

private lemma stepPrio_inv {g j undec p : Nat} {st : Nat × Nat} (hp : p < 218)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepPrio undec p st) := by
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  have hrhit : RootOnly g hit := fun k hk => hr2 k (bit_and.mp hk).2
  have hm_shift : Masked 218 g (Nat.shiftLeft hit p) := by
    intro j' x hj' hlo hhi hb
    obtain ⟨rfl, _⟩ := (shift_root_bit hrhit hp hhi).mp hb
    omega
  refine ⟨masked_or hm1 hm_shift, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hit) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hit k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · by_cases hhit : AtBit j hit 0
    · left
      have havail : AtBit j st.2 0 := (bit_and.mp hhit).2
      have hemp := hdisj havail
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp x hx ha)
        · exact ((shift_root_bit hrhit hp hx).mp hb).1
      · rintro rfl
        exact Or.inr ((shift_root_bit hrhit hp hx).mpr ⟨rfl, hhit⟩)
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = q
        rw [bit_or]
        have hns : ¬ AtBit j (Nat.shiftLeft hit p) x := fun hs => hhit ((shift_root_bit hrhit hp hx).mp hs).2
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hns hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
        rcases bit_or.mp hb with ha | hb
        · exact hemp x hx ha
        · exact hhit ((shift_root_bit hrhit hp hx).mp hb).2
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hit) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hit 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hit 0 := hav.mp h2
    change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hs
    · exact hdisj h2 x hx ha
    · exact hnh ((shift_root_bit hrhit hp hx).mp hs).2

private def stepTier (M cand : Nat) (st : Nat × Nat) : Nat × Nat :=
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  (Nat.lor st.1 hit, Nat.xor st.2 hitRoot)

private lemma stepTier_inv {g j cand : Nat} {st : Nat × Nat} (hj : j < 2 ^ g)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepTier (tiles g (low 218)) cand st) := by
  let M := tiles g (low 218)
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  obtain ⟨hmhit, hhit_spec⟩ := firstBit_spec (g := g) (j := j) (m := Nat.land cand availM) hj
  have hit_imp_avail : ∀ x < 512, AtBit j hit x → AtBit j st.2 0 := by
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmhit j x hj (by omega) hx hbx
    have hca : AtBit j (Nat.land cand availM) x := (bit_and.mp (bit_and.mp hbx).1).1
    have hav : AtBit j availM x := (bit_and.mp hca).2
    obtain ⟨y, hyx, hy2⟩ := (spreadUp8_at hj hx218).mp hav
    obtain ⟨hmod, _⟩ := hr2 (512 * j + y) hy2
    have hy0 : y = 0 := by omega
    rwa [hy0] at hy2
  have hroot_iff : AtBit j hitRoot 0 ↔ (∃ p < 218, AtBit j hit p) := by
    constructor
    · intro hr0
      obtain ⟨hdif, hav⟩ := bit_and.mp hr0
      obtain ⟨x, hx, hbx⟩ := diffuse_bit 9 hit (512 * j + 0) hdif
      have hbx' : AtBit j hit x := by simpa [AtBit, Nat.add_assoc] using hbx
      have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbx'
      exact ⟨x, hx218, hbx'⟩
    · rintro ⟨p, hp, hbp⟩
      apply bit_and.mpr
      refine ⟨?_, hit_imp_avail p (by omega) hbp⟩
      exact diffuse_bit_of 9 hit (512 * j + 0) p (by omega) (by simpa [AtBit, Nat.add_assoc] using hbp)
  refine ⟨masked_or hm1 hmhit, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hitRoot) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hitRoot k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · rcases hhit_spec with ⟨p, hp, hpiff⟩ | hemp_hit
    · left
      have hbp : AtBit j hit p := (hpiff p (by omega)).mpr rfl
      have hemp1 := hdisj (hit_imp_avail p (by omega) hbp)
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp1 x hx ha)
        · exact (hpiff x hx).mp hb
      · rintro rfl; exact Or.inr hbp
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp1
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = q
        rw [bit_or]
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hemp_hit x hx hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
        exact (bit_or.mp hb).elim (hemp1 x hx) (hemp_hit x hx)
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hitRoot) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hitRoot 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hitRoot 0 := hav.mp h2
    change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hbh
    · exact hdisj h2 x hx ha
    · have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbh
      exact hnh (hroot_iff.mpr ⟨x, hx218, hbh⟩)

private def coreMask : Nat := Nat.shiftLeft (low 61) 84
private def midMask : Nat := Nat.shiftLeft (low 99) 64
private def prioPts : List Nat :=
  [140, 134, 75, 92, 144, 155, 87, 84, 83, 147, 150, 77,
   69, 80, 152, 143, 132, 138, 78, 73, 153, 72, 129, 141]

private def pickHybrid (g M : Nat) (s : State) : Nat :=
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  let st0 := (0, tiles g 1)
  let st1 := stepTier M (Nat.land in2 coreM) st0
  let st2 := stepTier M (Nat.land in2 midM) st1
  let st3 := stepTier M in2 st2
  let st4 := prioPts.foldl (fun st p => stepPrio undec p st) st3
  let st5 := stepTier M (Nat.land undec midM) st4
  let st6 := stepTier M undec st5
  st6.1

private lemma pickHybrid_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickHybrid g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  unfold pickHybrid
  dsimp only
  let M := tiles g (low 218)
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  have h0 : PrioInv 218 g j (0, tiles g 1) := by
    refine ⟨fun _ _ _ _ _ h => by simp [AtBit, Bit] at h, rootOnly_tiles1 g,
      Or.inr (fun _ _ h => by simp [AtBit, Bit] at h), fun _ _ _ h => by simp [AtBit, Bit] at h⟩
  have h1 := stepTier_inv hj (cand := Nat.land in2 coreM) h0
  have h2 := stepTier_inv hj (cand := Nat.land in2 midM) h1
  have h3 := stepTier_inv hj (cand := in2) h2
  have hfold : ∀ (xs : List Nat) (u : Nat) (st : Nat × Nat), (∀ p ∈ xs, p < 218) → PrioInv 218 g j st →
      PrioInv 218 g j (xs.foldl (fun acc p => stepPrio u p acc) st) := by
    intro xs u
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons p rest ih =>
      intro st hmem hst
      exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem p hq))
        (stepPrio_inv (hmem p (List.mem_cons_self ..)) hst)
  have hall : ∀ p ∈ prioPts, p < 218 := by decide
  have h4 := hfold prioPts undec _ hall h3
  have h5 := stepTier_inv hj (cand := Nat.land undec midM) h4
  have h6 := stepTier_inv hj (cand := undec) h5
  exact ⟨h6.1, h6.2.2.1⟩

private lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

private lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (Nat.lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (Nat.lt_of_lt_of_le hj1 hsz) hlo hhi hb1

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

private def compact : Nat → Nat → State → Block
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

private lemma compact_cover {c : Nat → Bool} :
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
          by_contra hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall ⟨k, hk⟩)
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
          by_contra hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rw [diffuse_shift_eq]; omega)
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', Nat.lt_of_lt_of_le hj' (Nat.le_add_right ..),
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

private def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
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
      let gf := ceilLog2 13 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

private lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 13 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        have hjfg : jf < 2 ^ gf := Nat.lt_of_lt_of_le hjf hfsz
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickHybrid_spec (g := gf) (j := jf) hjfg sf
        let pm := pickHybrid gf Mf sf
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

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def decChPt (palCh c : Nat) : Nat × Nat :=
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

private def decNcPt (palNc c : Nat) : Nat × Nat :=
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

private def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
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

private lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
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
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · dsimp only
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
    · dsimp only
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

private def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

private def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

private lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

private def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

private lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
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

private lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private def initR : Nat := 0x81800000000000000000000000000
private def initB : Nat := 0x200000000000000000000000007e000020000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro r hp0 hp1 hp2 hp3 hp4 hnoRed hnoBlue
  by_contra hnoEnd
  let c : Nat → Bool := fun i => if hi : i < 217 then r ⟨i, hi⟩ else false
  have hc_lt : ∀ i (hi : i < 217), c i = r ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hc_ofNat : ∀ i (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    have heq : Fin.ofNat 217 i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [heq, hc_lt i hi]
  have hnoGoal : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hmono⟩
    cases b with
    | true =>
      simp only [ite_true] at hbd hmono
      have ha2d : a + 2 * d < 217 := by
        by_cases h217 : a + 2 * d = 217
        · have hc217 : c 217 = true := by
            have := hmono ⟨2, by decide⟩ (by decide)
            rwa [h217] at this
          have : c 217 = false := dif_neg (by decide)
          rw [this] at hc217; exact Bool.noConfusion hc217
        · omega
      apply hnoRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2d
      intro t
      have ht2 : t.val ≤ 2 := by omega
      have hlt : a + t.val * d < 217 := by
        have := Nat.mul_le_mul_right d ht2; omega
      rw [← hc_ofNat _ hlt]
      exact hmono ⟨t.val, by omega⟩ ht2
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbd hmono
      by_cases hlt : a + 14 * d < 217
      · apply hnoBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have ht14 : t.val ≤ 14 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht14; omega
        rw [← hc_ofNat _ hi]
        exact hmono t ht14
      · have heq : a + 14 * d = 217 := by omega
        apply hnoEnd
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have ht13 : t.val ≤ 13 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht13; omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          rw [Nat.sub_mul]
          have := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
          omega
        rw [hidx, ← hc_ofNat _ hi]
        exact hmono ⟨t.val, by omega⟩ (by omega)
  apply h c hnoGoal
  constructor
  · intro x hx hh
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 115 ∨ i.val = 107 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 115 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 107 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 115) ∨ i.val = 89 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 89 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xa3adb1215e2034b029a830ac28a7a29da1a42f35a03137647ca9a548963a8c9c8f338e3b7e80324b5076699143569ba63c5c669f2e6299365d4968978287798560516174904194773f7558819e5467393e935746385a55787f8b984e887d4f5b84895f954d423d539a8a404a834c924452478d45
private def palNc0 : Nat := 0x34abb62730a7b15ea8ac28b0a035319da43a7c9c33483ca22ea53664a932a1768e3b878f9643a666809b91683e413f6297507e566167997875744b69949f82587785497938427f5a394e8c93907d8451989e5d3d46818b6054895c5588408a5f57539a444d954c4f4a475b835292458d

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d r1 r2 : Nat) {st : State} (h : reject0 d r1 r2 st = true := by decide +kernel) : Impossible st :=
  of_leaf0 h

private theorem k (d g r1 r2 height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g r1 r2 height code st = true := by decide +kernel) : Impossible st :=
  of_check4 h

private structure Box (st : State) : Type where
  h : Impossible st

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c0 : Box (0x4000081810000204000000000000000000, 0x200000000000000000000000007e000020000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3a88da2cd709cac258f51a15e2a8b9a3e623553ecece74831a92fe6c951f3432c3264e0c7eae9ca9ca74bd874e8d6835967db87794e135620d4b44997c23ef2b50624eafaf370f22724935ef1a93c89a3120a6e82a8de06160429c6e3993d4999e13462462e528305c3c088bb39d1ba33ac2c89a02a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x4000081800000214000000000000000000, 0x200000000000000000000000007e010020000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x65ac9bca538a35635d6da54d00f0720302d73d344f6cdef26a05a3f7a02a704cf68b7dc9a4b9dae0bd783d9a890ad04a2d8b41a07950798d7eb991ede245b6258e446b16a350795e16234d8a9deeadf28f9f41ce9478fb6c002a769d03ed3af585b1635b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x4000081800000204400000000000000000, 0x200000000000000000000000007e010020010000000000000000000) :=
  ⟨k 4 7 4 4 14 0x3320ac435ead4be0915f47b626ed0b72a773b19566ac36f2d82072fb629b3da260be1310590a44e9732127fb3b5e8f068824fed033018d1569536fee07744927c6919dac19a0fb3b5c4301c69c90e60c666aa5593849f6bc1493a218b02c6bc2e7696e84817c5f6bc2215770e2c1aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x4000081800000204010000000000000000, 0x200000000000000000000000007e010020010400000000000000000) :=
  ⟨k 4 7 3 4 14 0xbcd8ccda62e799b615746faa2774cc9769bb4b5e2a6c0e63514cd3a7b611362799e4c106bf4cf5247b668f127560ccab55a1b48bec953650cec6493689448becabe3228f4daf4649d2ae0cc06890cc23749c640bd3ea8332196f40f4ce0c6bbca0f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x14000081800000204000000000000000000, 0x200000000000000000000000007e010020010410000000000000000) :=
  ⟨k 4 7 3 5 13 0x16901296afc2a58b2def2d74ff76265405d31d419f0eacabb47a307beac96b37a6ff7c2c07b503dcead1e6c364b35b8780e33dde09242cba63b754eb2a9e645b66ebd8c36ba7f9c109bba7a2fef85b0dfee75973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x4000081800000204000000000000000000, 0x200000000000000000001000007e010020010410000000000000000) :=
  ⟨k 4 7 3 5 13 0x1c92bc0ad245ca8f3ab94973b06a21fd9bc9c3f6bda62a802839c670f1502ca901d7f339a498a6cb4cee9cf0769501c32832044e09de40f59ba04963fbe162a0209d5c95ef79227a36c91fd424cab067aad5d7952f207ba712d599321ca5bb911066c125b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x4800081800040200010000000000000000, 0x200000000000000000000000007e000020004000000000000000000) :=
  ⟨k 4 6 2 5 13 0x2d235b4b8777e277bcb1f09738e59764b04e6133e423b54e9cc39e6559ed659dda71a1b539a8c87292aed3b795093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x4000281800040200010000000000000000, 0x200000000000000000000080007e000020004000000000000000000) :=
  ⟨k 4 7 3 5 14 0xeb04defc3646f7066f9d265c2fd354bd2b13d1ed72089f0d8ad56837824a9561203782516e4b9e9561251f75d625ce5e393b9e8912b1db34d36997a3e5070925a90735cb51f6c022ddcf40819a93f3b274a0403a240f9352bd19a439bab2489b934dae7871598248b5f75298b6ba2c6b257e0d6076f855e068e154643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x2004000081800040200010000000000000000, 0x200000000000000000000080027e000020004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x9b652d7993f7a5d1af344e9e566975ad27149b58edb3fe9d470fe84855794e3d36f59a9cfaca99269ac926ecf719de6a309c301d2579f42455aa429dc32a720d759bdd85c38a7a491347f443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x4000081880040200010000000000000000, 0x200000000000000000200080027e000020004000000000000000000) :=
  ⟨k 4 6 4 4 11 0x26532c5d1e67c2a7257815ef16e9ef9dcd054e6d6ebc32044c162b0590045ce0e1a379b5bfc1dc3e835fd6f90ac2603159272d1e0ceb2479886bc4df7c3f0020390d1c2d97201cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x44000081800040200010000000000000000, 0x200000000000000000200080027e080020004000000000000000000) :=
  ⟨k 4 6 3 4 12 0x699487393da6e104999291e66b8974ce11489c0e1967cd1243fe1a44d3c13060ad424e1a900b089c01ba7eafbe43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x4000081800040200010000000000000000, 0x200000000000000000204080027e080020004000000000000000000) :=
  ⟨k 4 7 3 5 15 0x14aad2e517434fbc564906f0401f0d7a297220699e2fda1a6b64bc25931aa2d66c56e93e26db7db1c7fae4e176919f8854ad56b511ea3eb900369a748dc97eb52c36a67077d607d7ec57a3e166b8a92c56ed7d601495f14b0a783f1beb25a97679bd1f5dda6d664f3e715d6ec964ff552c298b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x4000081800040210000000000000000000, 0x200000000000000000000000007e000020004010000000000000000) :=
  ⟨k 4 6 3 5 11 0xe346b8243827628a6cb5d687248f4feb57b2237a20c7943588b92eec417db1763454812c4da6fd49110f18ad244c55dba1b75bd3b4b4d52c4783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x4000081810040200000000000000000000, 0x200000000000000000000000007e000020014010000000000000000) :=
  ⟨k 4 7 3 5 11 0x72d2ae9973cb92c6d4cd68f66aec3b549ad4ee98d756b24ed37111230e067b556bde64d2690ee9315a71219762e9254c46495c9d35326ec251bbedcaf6b24af3b188d21c8058c37a62926f8e579ed1e44bc957f528cb85018278e25978a59504783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x4000081800050200000000000000000000, 0x200000000000000000000000007e010020014010000000000000000) :=
  ⟨k 4 7 2 5 14 0x14915ba7ad1d7534b37d6c9a4ede8dceb1dac4faec7d9ec8561b513b4c56e9f6574d192fd1207321aca9faa973a1e7946b4ef8083618ed2ae3ca4fd157da6a1922bbb5497ffb4cd325da86661c566cb40f0ede65c0798d609dbc7275826068394c0cad39c274f6a5e45963a4acd0ae9283619e48705e7921f9e759a0d39d93d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x4000081800040200400000000000000000, 0x200000000000000000000000007e010030014010000000000000000) :=
  ⟨k 4 7 3 5 12 0xeb89c1d2728c9867ebb9bded97bf1bc0ec88f6bc4b5f0b0456153227292aed931a69df8bce33b79104e748362e5a45e280ff376f5e7324bd532d146e05a343b7bb5fb87036ed369ba3c266a2325d93f783f744a9316b941a8f17a190391304f1d9bf2d12f82769ed6fcc38acd49aad03b558720ad44d5745b709d1b90ebc1eac01489fd498f315a2ce92c58ad026211ae68ba0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x4000481800040200000000000000000000, 0x200000000000000000000000007e010030014410000000000000000) :=
  ⟨k 4 7 3 5 13 0x76dd761be08b5055d46576baa3c4987d9b67dc38b35833b1c80ba645daa8de9d2d32e6937feb860d3225c46e9d1854f6b3208c14d488d4a9b535039c399356d8ee9c6547f33ace6924afdaba6c34af02fe703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x4400081800040200000000000000000000, 0x200000000000000000000000047e010030014410000000000000000) :=
  ⟨k 4 7 3 4 12 0x4da09537cb0da0d51eb9d3f46245a40e927b446b97a645dc3d30afb871e3d355b8149e33d581a8c12544efa5b7e6d1ac19674abe9cc3a9cd415464595bd304a77a640ee9866883224e8f1eda2e5126358e4b90347b952caec7f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x4000081800040200000400000000000000, 0x200000000000000000000040047e010030014410000000000000000) :=
  ⟨k 4 7 3 5 13 0x6ed2af89d666bf455cd6944f70356719d6eab4f996756c11301e8cd69207893f9a28043f71b51f2cdea595b6478c457a2d5b2de5f2f143ad11195395c489ef2a068b1e0782b56a32c81cc6a9657bc699715d26e4c8ded6891f898189335b631ac932922d86badcae060836351873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x4000081800040200000000000000000000, 0x200000000000000000000040047e010030014410400000000000000) :=
  ⟨k 4 7 4 4 12 0x1e3497e8348e8159d25061715a0587a48f3c663f946a3588a9e254116196a699cae52888f950680fa83c518a72b0f6916645a6d2bd132443fa122d206ab7860bf481268b6d5ba5a9665e34d681c46964bb13c54c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x4000081810004200000000000000000000, 0x200000000000000000000000007e000060004000000000000000000) :=
  ⟨k 4 7 2 4 12 0x5ad1ec9aad0178ad7fe8b7acd455e9c0026348972e8014ad66bd780acc560efb7808f09893448a605daef90967c86ca6b42ae747347736ab11ae45374ceb01fcd5a4a8508e2995e92a2321ca89f86a5e0d11af78d69e544988e568f123d34dbb7a260bc95d33accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x4000081a00004200000000000000000000, 0x200000000000000000000000007e010060004000000000000000000) :=
  ⟨k 4 4 2 4 4 0x723994dd3eacd5eb813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x4000081800014200000000000000000000, 0x200000000000000000000000007e210060004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x7af0156aca90347bdb741cbc082974aead4fa996a336267b4b769e55a93bcc375cab4cf240654e062aa4cb47a9196005769ab61a80ab7a6c34a82ac5caa4b35a5432cd695159e477173aed02aa6f1d59df32200feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x4000081800004200400000000000000000, 0x200000000000000000000000007e210070004000000000000000000) :=
  ⟨k 4 5 3 5 6 0x19b5ef1c94ffd4776b4cd2b5c4e658e55bc9429d6db5120392fadab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x4000081800004200000000000000000000, 0x200000000000000000000000007e210070004400000000000000000) :=
  ⟨k 4 7 3 5 17 0x6cb52a695ed547de6cb8d66bc0ad98d49e397e15e04659cdf03cf57f9bc1bd4ba481e23eaea6d1e6c23f81582e0a55f1acab81d2e0b2aa65376ff3486f1582655b8d71b25806ac8b9dad7e64175bb70abf1bcf6f154a0c888262a1ced999366dc7ac522a14ed2ac326e6d9faa2cd81903cabb00ab52d6680c58358e4af02d533d48782ceaf12578111644ee9e26ebb5f63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x4000281800000240000000000000000000, 0x200000000000000000000000007e000064004000000000000000000) :=
  ⟨k 4 6 2 5 9 0x56c88a03b2da3ec10c0f0cb110013bcf84efc1884a9c13ec688c56abbd302d461b40e1b5079982e0c21c1cf6c1795066f4cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x4000081880000240000000000000000000, 0x200000000000000000000000027e000064004000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1f689f47e172efabc1f207f012cd691e4640d483dd8ef6780a402603d490e9a9c2dc0009f052c140a76c1149997081c8beb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x2004000081800000240000000000000000000, 0x200000000000000000000000027e080064004000000000000000000) :=
  ⟨k 4 7 2 5 11 0x65ab93e10b6200260a27b2d02724f92a79280c15e9024989146b342be1ee3bedb1814e237862597359a071592e0f59527cb58f7a655d8d9ae2364bcbec90d006335c9a320f9bae3bd0e627d8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x4800081800000240000000000000000000, 0x200000000000000000200000027e080064004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x357b204db6c1cab93d93000fbc810ab39a5ce7314a39200df2a7920ad0189331a2afcc262b5fd23d56c261cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x4000081800000240000000000000000000, 0x200000000000000000200080027e080064004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x292245397052335e99564473549ae4b8e354855c9199c289c46c2c962b7ea29f0d13d4845bd192e9793d722dd0364fafd97019d2e4d53aa973d1e6d2a13e8935397019f674f24eb7775d82faaa491c256a49a314e572a12025e9b4d03c4823066ccf0789c20971584b965c89d8d0dba2c9ea97087459962b57d06fa0b3b74b5600f3e7d921d17aa5c6e725db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x4000081800000200400000000000000000, 0x200000000000000000000000007e000064044000000000000000000) :=
  ⟨k 4 7 4 4 13 0x4541730b89e22d86b6c4aec382246aeba739db833af8689fb571d13dd60783d489e44d2e178e6e9a771ce0ceb7cb5e5cece333a027aa740452704d6681e2fd22fc0416c51be5f254c4827da8e45b7194e6a4c09833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x4040081800000200000000000000000000, 0x200000000000000000000000007e000064044400000000000000000) :=
  ⟨k 4 6 4 5 9 0x850502daaab950e6cf234cc91868d72592817892e592a0d603ec8a446aa033bc52aac780c6f2af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x4000081850000200000000000000000000, 0x200000000000000000000004007e000064044400000000000000000) :=
  ⟨k 4 6 3 3 10 0x464f14a51d775ed7d44bf75c09f8dac125413c2faf7fb7aad6e890eea9aaa35c026a0eb8a6e36e3f09b2dd244ea7aa783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x4000081840000210000000000000000000, 0x200000000000000000000004007e010064044400000000000000000) :=
  ⟨k 4 7 2 5 11 0x2e538392ad91e12f9da1a7d373224edc9a45df9be439d56d86a77daa2774f56cf06f7e556d6e0902113d2cabb74a9a3b4ab60a99c675db15a1ce8b9db0a04443ccd406a4a3a493770e9c03c4b5ca906bb1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x4000081840010200000000000000000000, 0x200000000000000000000004007e010064054400000000000000000) :=
  ⟨k 4 7 3 4 13 0x213b425a96a0cd93d29e9bcdbbf53c3dad122b6fbf3b723615a283b51e7ab6288e9454f52f414c5292cb7eb34c5989714e1ea9ee45a8bd24f80046ed03964ea82b0c8f78cd1e65a91a407c01986775bda81cc8a9a0c4ab321a73a48edb2ff81acf93b5974eac01f2a8d0a603c1f30dba06b92cd67bb0d24db575b8ac329dd96b0d2bba72b546d17b993e568f30a623504562b607d707a00f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x4000081840000200000000000000000000, 0x200000000000000000000004007e010074054400000000000000000) :=
  ⟨k 4 7 3 5 14 0x61a1b6abfa0dbd5a871bf5a58ad83837c1d57766e9ee82b74f74aadeb3c9a390afe00516691ee2c1bd49a30662586dba10ff1bc1da8e68162bd403c4f0b439691ad39a911dac1db276f0d473b476873fadf315f484fba58ea9aad26062922d3375cab857ee234399e46bb628ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x4000081800000200040000000000000000, 0x200000000000000000000004007e040064044400000000000000000) :=
  ⟨k 4 6 4 5 11 0xa542ad8a6501e5030890350add6f6cb2ed1ff0807418f14604cd40f3b7284996f512ab78f55eb3222e68850a9e6d226ac0b554f0b76f4e35694ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x4000081800000200000000000000000000, 0x200000000000000000000004007e040064044440000000000000000) :=
  ⟨k 4 7 4 5 11 0x13b42f7490c19ca5dc33a24d47896ac0be254f5944b930663fda3c86558f77120781b55df67a986b619d2e27956eaf55a35f226159d7d92205e23b55115f6aa83b73363dbe46892aba3b489d13e5a45c530569cf535d9d6ebc1c90eb350651052e3419d16f34b23de067444cd55b9945791db9f917c123dd5955826eb0681e80655dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x4000081a00014000000000000000000000, 0x200000000000000000000000007e000020200000000000000000000) :=
  ⟨k 4 7 2 4 13 0x1ab4bfed7ad5910d508cd17875348966a2719a8f4f7103bc8ed0ad672cb1e242f6be495dd12cdec6e3371aa787351e24f9f57ebc5c06a8c79f6d92417e165c6806dafc73f7d163bdae3cd29da97cad524226dc21f2a9e348ad1247525d35c8ad6ae2697a37efe2533c4e6fd5b990feba740f98b3f573b5f49cceb1abeafb69e5ab1e45e2cd15a91789c5e392210ec69483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x4000081a10004000000000000000000000, 0x200000000000000000000000007e000030200000000000000000000) :=
  ⟨k 4 7 3 4 14 0xf5cdb04def224a7c6c704df525ef13e05af86237842856811827de98438a4e4ae50fbcd2e98b389be1d68b3e165834b5e9d37b18289b9cc5cd781f51ed46f8166a0d8bef87cc00cd9ae6504ca7af6bc1b741fe97fe59012b226e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x4000081a00404000000000000000000000, 0x200000000000000000000000007e010030200000000000000000000) :=
  ⟨k 4 7 2 4 15 0x3d58ad34dc46747b44e7dcf6f8048b32ea9ba72b917d99cc5258daa67dcc9b6997962ccf6acdd6749b1b95a933da79ca67dcf2f799754d876b477ac5de446e50395dbcfbd8cd446de6ef25ff1e2d3e5f2fbbbdeb365439cada48695047ae547847366f3dade6c5e2dcaf95f5820b322d84223aa6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x14000081a00004000000000000000000000, 0x200000000000000000000000007e010430200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x74ed30fc1e91556c1552acd69e854a92ebd13a52bed6a9ea5de994d32a76ab4e96c2f4bb918b7eb4a274cd6f29b3cdcbc4a900e2b719599f361be1d5e878ac51ba8f1e858b422ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x4000081a00004000000000000000000000, 0x200000000000000000001000007e010430200000000000000000000) :=
  ⟨k 4 7 3 5 14 0xe53648d52c79f4e132647c7bf782b442240e81f20104d3a66893e74932fe868b5f262f1daa2d3e44f7974df9966926cee3dfeb49363d7bcdaca6d5351b87a114f40a4d6b45d2fb7f2a93ba61cd11a39cd354d46c8d1a6e3ab11a8ac5d8dd66b5c8dc1b4dcb2a5c0e7cc89e0dcaee68d3cbb48ad0ac06bd665d051a2e511779edfea8be5bd785c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x4000081a00080040100000000000000000, 0x200000000000000000000000007e000024200000000000000000000) :=
  ⟨k 4 6 3 4 9 0xb1a65a7d2dcef3fbe1ea9e9a57bf9d5047c4ed2c4f482efb4467b6efe1916a99524fe9273e100b9b94ef5411833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x4000081a00080040000000000000000000, 0x200000000000000000000000007e000024200100000000000000000) :=
  ⟨k 4 7 4 5 13 0x3e6e536f5e020de69b7b660b80d52f5c410c79827b5e9b948dde6df43b6655d9bf0f2e48d119d7520e55eb970ab21bfde001308a902413599e7cf9bd79cb24e08d902774ed2c507acbd35c88cf86a3c12cc8199574f243599eb3cda19026240ced9a7365bca3ce13945678b6932d596cf873b48b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x4000081a000c0000000000000000000000, 0x200000000000000000000000007e000024240000000000000000000) :=
  ⟨k 4 7 2 5 16 0x595bc8f0db0351a3c1dee33b488d8a0e9ce12257915b94d6b59a1fd9664fd76e3cc47c3edb47d76f2e154df48f68d2e9434b3b74fcb3da43b8190d59a158f387e348319e343ac36c5227c0ac4b84bd23355f1b0c5689797bbd06cb77a7ea0ceda25af04ba35c4dd2d87ca34e511ad1d743628152caba9c067c3c1a0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x4000081a00080000000000000000000000, 0x200000000000000000000000007e000064240000000000000000000) :=
  ⟨k 4 7 5 5 11 0x10be2d29dc86f0fc013154ef74aae899da7dc68cb65baf358d0eb71a797afd5cedbbf2a0753419d7a27196906703d2c468d3080c5ac09c13ccf1e011774fa4559b311a6553680333da0e1ea9b654b90fcaf1ed06796c322c5681c8037bbecd7037ccdfb982675d2b1f29f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x4800081a00010000000000000000000000, 0x200000000000000000000000007e0000a4200000000000000000000) :=
  ⟨k 4 7 2 4 15 0x228e70b5494efb2e79e6737b242cfc4c7bab4f99663fd9ae022f2fdb5e3b5a85cc56bbf706bf2cb1f6732add4a2b1663c719cd61a5cecbecb9ce8f3495662a35d8f0bdac668a7753dc8a7840c73b5663681f158342cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x4000081a00010000000000000000000000, 0x200000000000000000000080007e0000a4200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x39aa40c6494ec933cc86b9dafd1a7df4295adaeee75a8278585633646b5623566b8ae7e35b98794eec7bb70f2ae1eed81ab3a49150a4cf2b8e76adc6b9ec8ab167a36a993d415c2ab31da492ac59a8d818ed82f695ac2c6b452df96d0da5fb73b5769739168a4356b0b2ae1a933685e3cabebe717106df32cf0b8180f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x4040081a00400000000000000000000000, 0x200000000000000000000000007e0000b4200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x64db1830bcae0c2e03e1b808f29ac0a7f0324d8e698ab77a4af3354ae2aaba8ed74b7a6e8c1ba25b16c104d30cb1e97b901aeec4c309a95ae001a0da6e3070bed76a0aa511e0b039a74cd1caf3c71a3d4450d16e1425dc6c548ff0f59f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x4000081a00400000000000000000000000, 0x200000000000000000000004007e0000b4200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x4adf9b072a52dd899d2e65d277304c19e5b2db2872ad4457a647a2da5a98309225eb2c6a429a9c7c8ad72da94cd66bdfab62b71c2d06703c48afdf047ad66a95cd8aaddca70f82293d783553e7de15b0c06c370acfb8eb778ad1a8dd8879d8ddae9461bb5d8b5561833f182d7f8d2607586db2e1c3cbd6799af0f4515ea033f1b8d21f8f36fd23aec683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x4800081a00040000000000000000000000, 0x200000000000000000000000007e0004b4200000000000000000000) :=
  ⟨k 4 5 2 5 6 0x4f375ec679b2cf279067293cd8c398d2d76b6b95c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x4000181a00040000000000000000000000, 0x200000000000000000000080007e0004b4200000000000000000000) :=
  ⟨k 4 6 2 5 9 0x39b83b8bdd492ad99668c2bd2dadfe8dd3853c183315aa7873e9aadf6ff523e04d704da6d9c1e3f2ddae0a73b1ad60a45d4dddba4ace729de98c5c0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x14000081a00040000000000000000000000, 0x200000000000000000000080017e0004b4200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x4da0c0da031e71c868f2c6b7ba47845aaa2ab0472da9da419c0c36b513ba23c6caf382652d623446ed61b579da4876362c0686ddae035245b459e68999e1cf325ed6596b87624da657db24dd26cff7d8bf6b5bd7cb47d01e6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x4000081a00040000000000000000000000, 0x200000000000000000001080017e0004b4200000000000000000000) :=
  ⟨k 4 6 2 4 13 0x5a60f749206db2e0bbcf6f0cc17cdbb4b5bd6a4b1a53606e04bb4ade1906659d1e27cb5bdd08fc4b87bd6b89b03a104ea691e5c7491f001bc50f315ba70ac4b75b1790db5c1fd724d8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x4000081a10000000000000000000000000, 0x200000000000000000000000007e0004f4200000000000000000000) :=
  ⟨k 4 5 2 5 7 0x23509642b04d1646f8d93547084d8fc329a8f1d0bb0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x4000081a00100000000000000000000000, 0x200000000000000000000000007e0104f4200000000000000000000) :=
  ⟨k 4 7 4 5 10 0xa53be546f409590151c90d2f86abebe376e0e1adfa30503d0e38d66cc140eaa35f085f1ade0cf93c75ca90e8b98adc4f8dc69d21cd82cfabb2da69116f555a0e70d023f66cb3561e3066e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x4000081a00200000000000000000000000, 0x200000000000000000000000007e0105f4200000000000000000000) :=
  ⟨k 4 5 2 5 7 0x12a45f5a4bc14386dc688b45d3f868a3434ecced71a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x4000081a00000000000000000000000000, 0x200000000000000000000000007e0107f4200000000000000000000) :=
  ⟨k 4 7 4 4 13 0x1c9a837aa5929325eedf1ddc90e3495f5e8bd7ede875ae94668712f3670807390e552f64a5f831afa845c237d2a0ceb91a49d38316f2201b0d5bea835d269225bf00f63646b5322ea435e978b6dc68d9f0d11bc73837085dd6d86decb4586d5386cba517fc365b8f878360ba10fb9174dbe442e358d11b2708ba58d10675973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x204000081802000004000000000000000000, 0x200000000000000000000000007e200020200000000000000000000) :=
  ⟨k 4 7 3 5 16 0x1669cd0672b75f424664b54c13b54a4b019926eb15fd08259d6976a0454e2e6ce56950be1117c0b6ed5534f1a1d635ae42681f43f50c0b541915645fb0fe97fdcf0293c1854f4b02724e5a5a1c523365dcd2ae04c8987a951b1c73e85d74b606f4668375559ca47bf5586b52e94ef1bf886cd52041bc19de5d2a5c93918edb3e1e556a04e48db70beaab3821d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x204000081802000040000000000000000000, 0x200000000000000000000000007e200020204000000000000000000) :=
  ⟨k 4 7 3 5 14 0x970e55c215867378304a1cd0a31e821559953c9cd6999e264a99974982129de44ea94a25886a62904898958fb6951169e0a4b92857b0d46a8dd663f947a991b900b1cedc6dbe6916daa9c29cb3864114e54623067a92dea508b4bda511961c365faee8cb1813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x204000081802000800000000000000000000, 0x200000000000000000000000007e200020244000000000000000000) :=
  ⟨k 4 6 2 4 14 0x9fa8dea8a5e8689f6ad5c09a79173ae09ca4722443f3bf4b366eb54f6a5be458c13cd3c96080c466635684b259d65b4a8146cf8992b08641b3c9ae4ef6da4412da9a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x204000081802001000000000000000000000, 0x200000000000000000000000007e200020a44000000000000000000) :=
  ⟨k 4 7 3 4 13 0xb9c0d5c88a6bcdd2d29a25aba52bbcf3938504d2f56bb8d0d996f528a35af2fba7a8e5a07a71080b04f4f1a1138cea5eb367a370bc1392fcd06236db596dbc4e0834f53db52b8163bd5afdb76b6a7a5d8f15e804a4eda9cdf37deb24dba1b87ed76329a6c4a723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x204000081802000010000000000000000000, 0x200000000000000000000000007e200021a44000000000000000000) :=
  ⟨k 4 6 2 5 10 0xa0bd30e0dd099b036a1722cd78b81371bc9e2107da98306b7f435eb2a46506c4c329a0c0238d11b584d1ddd8ef2b78fe02f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x204000081802000000000000000000000000, 0x200000000000000000000000007e200021a54000000000000000000) :=
  ⟨k 4 7 3 4 13 0x296d6bd7e21576b529e079a200b5276d2bee96db78bbae162361ae4d8c38b812a98e6abe06483342e44a3609a7b085ab8ad1f8841b066b366bb16f79adbc80d31dead720058e741b86ddad36cb75a635e17c950cb2c7dac96a5d34e3d3c2fb6d5355dbc6ba3302763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x4000081802080040000000000000000000, 0x200000000000000000020000007e200020200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x25e96ec272b1781e6d8d46a8da2ed9ba70b8ad97c39db2168b2bc8ed51974c4bbcf51d6234802a0c2665735c882e7b83a8614fc6cd4e4199929623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x4000081802080000000000000000000000, 0x200000000000000000020000007e200020240000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf1a67ab24f74236c5e50bc8ed50be1096a36d9bb3a5d59a42e0cde653496abcae05ac19e10538a52c36d9d564784a9c1a0cc09b57aba41368a8e6504c156fc2cebb1aede7684dc2e4943d552d96a9e82d98a6445dbe29787c1aa483c2cd8634a6a0d6b91a2da3993e476e0f0b361d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x4800081802200000000000000000000000, 0x200000000000000000020000007e2000a0200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x30d5caab891a1309b63c3c159bc41a6137b6cf344c139252a4ab36a78bdc257ae6b65a9493ae43bdb2e9c1169c675ae74b5275a6dae49fc68ffca9b5d8c534bc4c1955813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x4800081802000000000000000000000000, 0x200000000000000000020000007e2002a0200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4a77e11276fd2026e3c6dcebdfbedeae67434da43fa3ce4c27fb5c88a75daadf1cd5a3fb90ebc262344fb77a022e44e2c739d61b4aba5a0ddc9151769c0d3e675b0d6055da8b009b7309daa10b7bbdef71d6acdd9f6d5a2232ed269ab83600b1a0d50ddbf49922791b8cebb8ef17922ae17b3eb9e49ee68f61cf72fcd583585e6517799d126ab79b632004d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x4040081802000000000000000000000000, 0x200000000000000000020080007e2000a0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x39af7b54d05b9f71da47a29d76524a2c468d38b88d1a717e1ce7809e55bcd09b6bb6afdb438d5c687cceb4cef0d2dcef2edc5814dc68bb5e1d1bb799ad5d55c62cecb85b648423df69f73ac464ad5cc6bb7e1c93c267349649db747658681ca67ccf29434c0956cfb67d62ed7699b261964f98108d0a6e91adc743b5ed7041dfc9e4ef0ab779b5fdfe0a7c345e3b24abb2d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x4000181802000000000000000000000000, 0x200000000000000000020084007e2000a0200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2d6d7b43f9a14334fbdaed3caef35671b419439a62df531def7a447a6236cf34c9fa13b8b8732f2205356f1b72f2250dabc5c20372201769b15795ef0456f41e99a57914e3c2f974efc221d745b0de2ee00bdac9f8bb8e1bac5fea55ad7f7f829e1621925fb02b77cc57167bb6d7f85b83ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x14000081802000000000000000000000000, 0x200000000000000000020084017e2000a0200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x146d06ef358ac5a8dd2d15bbdbed46a17d009df23256a56e44c56f7e85cfbcd614f66dafcb28dcb3d4e8f30e8eac2cab169dff61457f6bba9a8ce3d862eb3230a6a58ff6b96bfbfd6aa7d00a6fb69383b3e73344daa9665497250e468a2dec61e44c5f2a930e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x4000081802000000000000000000000000, 0x200000000000000000021084017e2000a0200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1c374a6f42f5f8c6a1714e11b9c54d316ed350ba64eb51b5dec6ecd537bf75a0c9bf06b7342679aef636ac368ff64f62166a36eb6aa2d52e019cb37c2b529749063b3426a9760852b1a29161266cb925162984d1ea6e4eb5c3c088cf17270b392d940bd94cdd2f405999745e2bb3acd8dee8ba77e45629adf8b774a26ab68ca9d96b9902352d8643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x2004000081804200010000000000000000000, 0x200000000000000000000000007e202020200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x13676dd6e9325bcf66af029b708e8a8b45cd3706b31b34c90af45b4de2edccf9966d8fc8a79354f3cb73459ad072949a05f6d6649603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x2004000081800200014000000000000000000, 0x200000000000000000000000007e206020200000000000000000000) :=
  ⟨k 4 7 3 5 16 0xcb6efea20c31d4ae9cd06a1d93a94e65586ba27594380c6e7b7cf75b2d2bd8f08691e928321b806b015cd296b1b57855f8abad06c1319a248354d326e4a9f0839254d8e99caed2ef55f66883c5a475e0d6000b4a233357bc5ba39ba6cca2675d6626ed64340bed20f168d6b5ef3158c8d6a79643935e672f438d37301e5d4d8e7d7c5a34ea68fed592fd60980c6bb3b639850f995f70f62e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x2004000081800240010000000000000000000, 0x200000000000000000000000007e206020204000000000000000000) :=
  ⟨k 4 6 2 4 8 0xff487fb7b573bccb80d512cd1a8bf31a12f064ddc39176bbe96d4a4a33963cd1dfe31abc2549199d763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x2004000081800200010000000000000000000, 0x200000000000000000000000007e206060204000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2968111c123bf238ac53326d943a8a204d14b3b66f9c13b6ff7343dbe312cabafdf680369bb96ad1a67ce4a3bcfcb26f051c53a266a012bf4d4ae04d06ef7e1e966b74ba2dcf2cf682629b700316f321f13e4ef1e9f3a5c6d2acc94529d13b5d2e29ba53bad7276a8bdd3e4e9704f66b575ad537fad5d3b58a664ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x4600081800200010000000000000000000, 0x200000000000000000200000007e202020200000000000000000000) :=
  ⟨k 4 5 3 5 7 0x270b73c49670c723dec7c9b5ea8f860e1408e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x4200081800200014000000000000000000, 0x200000000000000000200040007e202020200000000000000000000) :=
  ⟨k 4 6 2 5 10 0xa966e0464cf712c268cd64d0a50eb36a3fb5aa2c15698d77dd23ca47f729ae7b35062dd62cd81cc72db6bbe1ce6b2b8a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x4200081800200010000000000000000000, 0x200000000000000000200040007e202020204000000000000000000) :=
  ⟨k 4 7 2 5 12 0x4a4cb9b06805a9a629d134c326b574f9355da6277c1c4c13c0d9e960340ea2540e82cb729aadc2a8a27ab55f75b44cc99b229ee6d2c4c8bb8dd383462ea3eda04c137c55f21a05a265bf1009993219ed550e5371ecc4ed7b24778167b66b42693706315729eedc3fded370ea3052a79657847e36f214c9ba04bcc18f1058fd4a7e80bf0b301ad4dd29b7cb62f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x4000081800200012000000000000000000, 0x200000000000000000200020007e202020200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1215e56db7bc833a2c565264d2b34da61aee20dd334b5d999bcd87dca68578a3ee1de8bb9db6dbffb2dae757db5d69c15cd69eedae6e42bcd039bcdbacf9c7392c158b9d22d36ea04e7464cf6da7db9b7a134e4a48f1bc695dde6c9eec221f329b298a74c41e662b9b36271d0ed344692cb9e8745f5ccc144e74f35c7f51cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x4000081800200010020000000000000000, 0x200000000000000000200020007e202020202000000000000000000) :=
  ⟨k 4 6 3 4 10 0xb4fd26fa2f3f12a7c3a0623562827140359a77a1f72946c41259ad45fa0278b5c21c72f59d7e5fa81ff403e67191679e0901c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x2000000004000081800200010000000000000000000, 0x200000000000000000200020007e202020202020000000000000000) :=
  ⟨k 4 7 3 5 15 0x1b9b574993720195770f49a2369b67faf2bb6771bd6235bb84da2a1db33c927e2967462ab53c3d4111ade1c560fa6d5046d0eafbe58b3eda3fdfae636b990db3f5eff0d6135463ce9708839df34b70fa520fa2d0f89a3878d6f5e0c46b7729af346f3e38f810a1db311bf4e64e55305cf9d1e0196d12f2ca9c2ba546343ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x4000081800200010000000000000000000, 0x200000000000200000200020007e202020202020000000000000000) :=
  ⟨k 4 6 2 5 11 0x256b774be8ad64acf465cf8108231ce1d0256a94220d3e695f580db68e5b98710e692a6534d327d871fd3d7e5aa4a68b6f2b6f35b6789db959f323e593e656caf66e35a4a59bdb38743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x4000081800290000000000000000000000, 0x200000000000000000000000007e202020210000000000000000000) :=
  ⟨k 4 6 2 5 9 0x94992abc8d82610aa9f2dde89ce93a97af6cc67158b765b91e298b89763a5d6ecdc1905f320c21acd8afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x4000081800280000000000000000000000, 0x200000000000000000000000007e202030210000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4af1753f53c5f07098bf0e1b78ecb41843b4ab7cae348ac4be2f136d2f7e333dbb575c18a5d2d21af4ba6acf0bb183692186de19106db391713a5b6711c109d5391b4dc184bda488d099ed565de21d2afd80653752f0b5acd6db77a003c91bc5de8accb68d18962a8a59936c89d0b8aedf818b8d0c9f568ab07304121a66a1427ea9aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x4000081800214002000000000000000000, 0x200000000000000000000000007e2020a0210000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3e426e9e8863b2ced998d6e14ffc6a0eb8f4dd39354bf2fad36c174aaeedc71e2572e33556ea4f4e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x4000081800204002000000000000000000, 0x200000000000000000000000007e2020b0210000000000000000000) :=
  ⟨k 4 7 3 4 13 0x35447d226798a46804d41e6b3b8ef27598abde447e6734bf6b720cf7ed073ba629138284cd6c9e95a3b490ebb14d112c51a7cc086974ed304c6bb4d6fcbfea3606dfe6db91b1cddedd8c4ed2aded26b7fb92da9ed6db5abb6daa643fab66592db15cb76df6cc8bbb7c57827ab477a5bb59a458d7136d904226e329a5364b56014aede0a44c17b9b8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x4200081800204000000000000000000000, 0x200000000000000000000000007e2020a0212000000000000000000) :=
  ⟨k 4 6 2 5 8 0x226b9c734dc7277b53d9b5402d1205679c6b59abdee78d389da62f3db2dc86736bb91fa6d771e4562cce6bac53aa68971813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x2004000081800204000000000000000000000, 0x200000000000000000000020007e2020a0212000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2294d45b03bf8a3d6b9de754e2723658b351ba3a32def96e30268a2c82e8b74f16fd1d88a0314b891a75a26bbbf2d99f39cef745b6635ad6236727c761ed8a794f5ae779d5389f6d4610d21a01b91554466e309b24034866b158b35cb88bdd487630278cd8680d7bc5ba6d4e58ea9c4e76e378ce3737cf4c5b87f4a9956302643b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x4000081800204000000000000000000000, 0x200000000000000000200020007e2020a0212000000000000000000) :=
  ⟨k 4 7 3 4 12 0x13b6cd579af4cf6907f6ff21673b7860345bd5322ca6b7709a7de87e43c8ac4e82ae03aa2d6d9daee4e76c9f37bd327dea9f1329b278f002de2a55f06df54e26d4c46db7f21c8f311adde4b8abcfdf2c01813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x4000081800210000000000000000000000, 0x200000000000000000000000007e2020a4210000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2cd54dd6b3553bcea959a96644f7a2b7521677370f821d64343fb8c8c90dbac2b7e37bacdf2d59faa96e3b5ab4e7eade6d9fa954d4595c15daec7c4e52dddf24765b04e2ab9c6ddadc709d6f2cbaed4a5bb5336b9a73b3fad4dbaae6e3c2c69acdaae8d508b354ae2cc368d25305d07d5aa76bf7048368d7837cf41ea4a915cd4199ac5009a8441fba9a94ae6034da074115b8f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x4000081800200002000000000000000000, 0x200000000000000000000000007e2020b4210000000000000000000) :=
  ⟨k 4 6 3 4 12 0xe91e78d1bcfbd13cda1f91b31a22d310be67c8d242873b58bed66cce68d3f1b6d62f63454da85d96b8d174b41d2c9ed49da272a20ce33676a94baee20b8d33ad922795e0a8d1acd884d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x4000081800200000400000000000000000, 0x200000000000000000000000007e2020b4212000000000000000000) :=
  ⟨k 4 7 2 4 13 0x85852ae93c722c2e52b340f3e516a9062964363977a5086d8d46ea58b9670cb69d603d2db36ba588db3e1fa9f1ed683f5e0b9f1fac97ab9c58c5b5e3e055820b9f4a33ac13dd3b6e08e775c4dc6e53ba8a590ddae04d44a6256cae6759b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x4000081800202000000000000000000000, 0x200000000000000000000000007e2020b4212400000000000000000) :=
  ⟨k 4 7 2 5 12 0x74b15738bbcd22d5d8a825c646994de2e0cd2e976bb52e8f79506b8c8d7d5d2e09e2db3f516ef461b5cd86e01a7c92bc84e48b325e88f4b91b5c9dbbc8a050196d7388e035e97191a775c734db279cd1eec780d1fe85ef4b1afb6eae96fb46b018d086b9ebb8d006c2e1c07a5c7359ab34063cb9da53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x4000081800200000000000000000000000, 0x200000000000000000000000007e2020b6212400000000000000000) :=
  ⟨k 4 7 3 5 11 0x52ae58b89ee7f1d859af9367c96a417b1c4d719d66a9b586dd770634d058d1a12bcdd588355162e449c66cfc6089ed437c8ea5598d314a6d03a5355c0a59b3e1d2d280d2a6e75bab3414069d8f733dda8eb70e806988ceb4dbe2a9f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x4600081800080000200000000000000000, 0x200000000000000000000000007e202220200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x15fd42f5fd02a3d1e5a481e78348e47f151ab2dea90555264991a565bc1a85d4934e5995751bf1d8b0a66346983599ea7880564e69683583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x4200081800080010200000000000000000, 0x200000000000000000000040007e202220200000000000000000000) :=
  ⟨k 4 6 2 4 11 0x62b179224d8a016390e3179260d02c29f6d1a45b5f91bf90170368eb432fd66b1e78aeb51bf6dadde1324ed073f9b471aec98b35f520f1506c9309aa72bb5ee129088bc7e6a9520d71583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x14200081800080000200000000000000000, 0x200000000000000000000040007e202220210000000000000000000) :=
  ⟨k 4 5 3 4 11 0xf9aa6023ebd5d792551096355aa2138675ca048b408696932ee9993d5d5c3ca4e26d76d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x4200081800080000600000000000000000, 0x200000000000000000001040007e202220210000000000000000000) :=
  ⟨k 4 4 2 5 6 0x376f514d72d132fb68d349a8b7cb35eac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x4200081800080000200000000000000000, 0x200000000000000000001040007e202220210400000000000000000) :=
  ⟨k 4 7 3 5 12 0x6b61205c8d9c8b6cd6a9359ccdb06b6cf54cf6ed1933a49a07d9774c39e0d549d633b4ebd2cf879ed1cfae439993d5c3cebd5b2ee9aa46b5a7dc84b7e60a0b6399b87dad5300d6f876a7b76b75aad66f7910c982d967524df3a7e031a8b7cf02c696386c19322e8ae3521d0d8aecbbae853942fc3deabdebcb5d9d62ac5c680b1cf931cb4c35b95054af8bb59af09225a71cbe1ea9911ea9f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x4200081800080002000000000000000000, 0x200000000000000000000000007e202220200200000000000000000) :=
  ⟨k 4 7 3 5 11 0x51b592dd8a8f32580c5d69198aad2134bb593a92b9c8db48776266449b5ca6293c4ddf6f9d9c30da85cf3add28c4c0a47bcf32c5cc8db539c8d3ab5b4719fd7349a8cd4984d21fdadd23a2ddf0cd68f71dd230a6a36ebf99886a33c496ee951bf91ad1e723b2e548f69d2aa193b532b2e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x4200081800080060000000000000000000, 0x200000000000000000000000007e202220202200000000000000000) :=
  ⟨k 4 5 2 4 8 0x3e4b7eb95e4379b10ed76eeb25e96feb86ff4e10e13838aff096e1e51ee2b35b098e6b5c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x4200081800080020000000000000000000, 0x200000000000000000000000007e202220242200000000000000000) :=
  ⟨k 4 7 4 5 13 0x1aaecc6e6f9c6b1783b00221db274f21b54d4681715b8df12acf0954c36a734b21eae9e9c5aa9b479c6f9643a998530ba5aa94ef54c67c3a9aac8acb762b487ee971b87e96f30f7974ccafa6b7ef61e580e96c900b88a3589c576fdfac3ee573369bbb3e1dd74bea4721a57f91fd66fa868ee5e54daa5d5becafe2b72f45b1cb7df9605d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x4200081800080000000000000000000000, 0x200000000000000000000000007e202220222200000000000000000) :=
  ⟨k 4 6 3 4 9 0x1f24729af9b2e2a46745364ec3c581e2b32c835c3853967c024e17150366bc367b29f98da19970d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x4200081800010002000000000000000000, 0x200000000000000000000000007e2022a0200000000000000000000) :=
  ⟨k 4 5 2 4 11 0x723bd35a0563f24663cabeda6ffe14c87f1465c1853b6561c24762f5cce6a2dd01683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x4200081800000002000000000000000000, 0x200000000000000000000000007e2022b0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x366dde2c9392b01ac94d9d2b172532f8f4b5444cb718e8c7646e346643428a7f99a08311817cb58bb51c62600108c596524cc99ad8ae441bd05ac2379b38684cebf55be1e0748ab5dd039a4d23bf349b27f08521def7d55c956d3690ec29d30f6b6d62c598d62a1ddf979a3953cc816831cc9f8a67993e5b65d733dac78de34e1640ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x4200081800010020000000000000000000, 0x200000000000000000000000007e2022a0202000000000000000000) :=
  ⟨k 4 7 3 4 9 0x46f2f3459f13eda070db5cc0b89a3c1bd86c93bcd53899935486daeec5e598adfae378f3919ed8af5c3cc9acfa6f171663c61ae42ff9bd4e2a868e5874370b8d57ecd6ef321f6d02718e6bffc946f85fd9e1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x4200081800800020000000000000000000, 0x200000000000000000000000007e2022b0202000000000000000000) :=
  ⟨k 4 5 2 5 9 0x2c6f912b1fe924a43ac06d8d56f95a7b0e270ad679138e472ccd19c8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x4200081800400020000000000000000000, 0x200000000000000000000000007e202ab0202000000000000000000) :=
  ⟨k 4 7 2 5 13 0x93696890f70cb0de19b374a32b9bb6b983ddb5c16634d368d1c193fa6a91df8b725ed91568a4675cf581849b78e6cc77a64fe994de3c079b6fb2bd93b62cd69b7051a6a93210c4987e36eff1b77b1782122aa4466b9c3b130edf6835195cfaeb4d38a482b37e613eb79aa979a43522338014c06635d8f7e17dcc9e93487141cd582483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x4200081800000020000000000000000000, 0x200000000000000000000000007e202eb0202000000000000000000) :=
  ⟨k 4 7 3 5 12 0x25708a7b49bfa5acd788dd8f1e49f871358b9ed7008d002935ad15e88af435ae36b41c9315002b35a28d6bc75a1c26ec1fc6b0d18141afe989b260ef4457a4cdb2333ca4662249c8f0bbcc9e1549c2c9c734c5ad0996512f4d4c935de551988626e36bb8b1038e49993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x4200081800000800200000000000000000, 0x200000000000000000000000007e2022a0222000000000000000000) :=
  ⟨k 4 7 2 4 13 0xda34c02fac59575264dd396d2aec447b2f6a6ffa54a3dad1860395160d34dba7157e664f46ca40b15ef9294cd9f1354a511365ad327c4e942bbb3f9545ad099ed5cb17c5cdb9258bc1d6af3db477764c5964884fd1ae38d4cc9c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x4200081800000000200000000000000000, 0x200000000000000000000000007e2022a0a22000000000000000000) :=
  ⟨k 4 7 2 5 13 0x346fc3d36fa80df243051a769dd6fc9aae980cc0c324ed7f7a8c341f17e4a0624ee59e4be40e3472c55694320daa94ed030f0b9497fdef75a44ca6b01acf6ed664e060af9218280c688073d5d12afa48a55c8730e4b452ae3c91e8d1ae2292d720ceb87f8248a55fcb4f6075d90af6bfe8f9723c2cb35435b1a33b37ddafcb39580daa7be49b240e41efaa68f66c9d1bf90d664c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x4200081800000000000000000000000000, 0x200000000000000000000000007e2022a0222200000000000000000) :=
  ⟨k 4 7 3 4 12 0x49167173ab1bc5cd6cb0270785d48e6ce2e39bc80d09c532503f17c1f0ef26ff19c85e06149f730b7ca893575b74c8de75c1ac334741864af8591c2ad564e9c635e0d03d0694fd48f64351a321af1349bb7c0da2fcb0b81fed15a85e4e4a64c86c9c21af86c58f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x24000281800080000000000000000000000, 0x200000000000000000000020007e202220200000000000000000000) :=
  ⟨k 4 6 4 5 12 0x1aa13587db4cbd5709a47b2d8ba9a07f8604592588eddebdb08e35d592d9630929ce8fff403d137fb89e3c57662315b27d7e1c254055fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x4000281800080000000000000000000000, 0x200000000000000000002020007e202220200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x123746bdec4f46c2f591ed2eceb90af43d406ec11ca5388459a4dbedb79627b5c4d82e55af07337b11102c86b4edb15e28076fc3bac36bb70da9ca2d269ed1c837ca3d33a8271573bb1b05eca3984d7ae3dfd2e02326af0bf3d71173b44b94d4734262b1b483b3f2627d5b29132ba2d8af221262f03dc979b335c950d6736133346ac605b108683644ede27e4c270e82b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x4800281800000000000000000000000000, 0x200000000000000000000020007e2022a0200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x4a78b8ab802fb6f881ca58927739003d099982e93487c4e2ac759beedf24fa475f6d2a03b081eaf9e43bb6ed6c3c7db64017a50dbb7b02ad66a371615326cbe2703a9a211bde68f7298127620a7f402eb3e378bed7b902f3d8bf1f334a6c96057c1f140b01a94eeb9caaedec019bf3ce5368f3494ed6c464bc86db3d6b6b323081957d59ad858b9540c0b0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x14000281800040000000000000000000000, 0x2000000000000000000000a0007e2022a0200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6a8a58bba40bb18658b951160c1e2680d5aebfa04d8722eb8ef5364e27602cccd1e72e4586d5a3ae1b27cbc78bdc6f1cc7fa511e05459964ae962e36af78201ec4b1ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x14000281800000000000000000000000000, 0x2000000000000000000000a0007e2022e0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x9573c862e0851890b8ceb35a2b52ba37aa0162b52bf062eb35c017a58a4cfd495375a2250cda1ea68b949961c626c30268a0c93b101fe389af90641f83130dab59ad2af80da6644e37483720b57482eaa0dd89c6d9a00f9a2fc9c6c315a9971ad69655c64540bf16ad931b43eacd6ef73a567fb6bf19725a8d22454ae043ab2bd326781644d1606817e5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x4004000281800004000000000000000000000, 0x2000000000000000000010a0007e2022a0200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x355893b74fe42335b63256ce8f2819ad808e31a9c4fb6953b1ab359b2785b3ed1efe94389b66a681f2311a27f6d17eba37dbe591665ced7e217452afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x4004000281800000000000000000000000000, 0x2000000000000000000010a0007e2022a4200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x40dd3de7cb574fe563425113f48f818cca69971cd13a7422b3abed2d01ddeac09b8dccba90b916d3766ab2c62b546d8c5343427c3b5d5bc5ec80bf1df74dff67b5bac06996e35c3537bd9fc959e17230db072bda6c56825d8594d23c524789eab23c2c97c78cdb32754e90088b32d57e853a2af383b322bf07a84f1f56c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x204000281800000010000000000000000000, 0x2000000000000000004010a0007e2022a0200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x39436b13c506fa46b5c7e355bc57906419d8ed56a2819c3e2635db3992b38bf8c26dd4775659fc28d2a61b589e175906f1495d5805c289f601ba13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x204000281800004000000000000000000000, 0x2000000000000000004010a0007e2022a0210000000000000000000) :=
  ⟨k 4 5 3 5 7 0xcb010036c6c91def178180de2e046258d59ba6562bd3bf0cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x204000281800000000000000000000000000, 0x2000000000000000004010a0007e2022a4210000000000000000000) :=
  ⟨k 4 7 3 5 13 0xfb5ebb52e7aac4aee2065bd8bc1875c3baec7735b73929ab2c68bcaac5a3ae180d0719c7784ab381f6d6241dc963c2d1284e53a98191017a9e3ea41b91655c2f6d838125384a5200111604d1696cf4cb8db247c0e00ccabf5520161b4af0da04d898af4a74911f6036fadd6eb37ceeb8ee1368b4efc32f0b85bc89eb5837426c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x4000281800000000000000000000000000, 0x2000000000000000004210a0007e2022a0200000000000000000000) :=
  ⟨k 4 6 3 3 10 0x5640ac0885b16de48a9d36de48a809f8eadd2b7e9f56fbeb56990bd1367476ccd34790be93f00844ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x224000081800002000000000000000000000, 0x200000000000000000000020027e202220200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x237b6a104689caf67fda1d78f46e9ce8fbf8b5eaa70685e970fc4feb2276d52413027add609840ae958a8feb493ff689f65d89a76cd160cd53f5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x204000081800002000020000000000000000, 0x200000000000000000002020027e202220200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x9591b2dc1ba930dadb709bcd06f5bb4ae2bb6dd027cff1c13b1a234f6ca8f1237c1008f5ba7b6fdef595f5ebf0427970211827c7838e6e374f910af5d2857abaa37b7608cd257d7ac2ab9ccd4bfcff1f33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x204000081800002000000000000000000000, 0x200000000000000000002020027e202220200020000000000000000) :=
  ⟨k 4 7 4 5 12 0xa50b9a4ab526246fc1d6468f8dc4ae3f93d7ab5eaab8b8d1d50be9615f274e751374ba511d24e7a506785aa4a98992917060132a7eae75a69e39de21b302d1436b8c3c08c32ae63616ef7174260fa6b1ca988d66bdedb4a9f8c46e164a3a026ce0ecaedb7cb11badd2b86054bc4425974f99a7c605837ac36fd412524402ec922ea99660cd96c13b1a59b16681189232a775c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x204020081800000000020000000000000000, 0x200000000000000000000020027e202222200000000000000000000) :=
  ⟨k 4 5 2 5 8 0x2127350f234919c1f136b034608e19ac77560cf79bae4af4247356233e563f87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x204020081800000000000000000000000000, 0x200000000000000000000020027e202222200020000000000000000) :=
  ⟨k 4 7 3 4 12 0xb7e866806680cef171f564abd1ef19fad1fe8a0ec5dbf4fbcb1ef4129f0b963c80260454e39dd6e993f17423a64e04c9655560724c3284d19d5f63bc02afc3c72b25f89f7bd307f5cc0972a4d59c6632c206434cbf0c330f0f1bf8d8cf0d8b2bedbfe8f0643205ae7c6a42a719c0c3871ceebc4bde590af18119623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x204000081800000000000000000000000000, 0x200000000000000000000022027e202222200000000000000000000) :=
  ⟨k 4 7 4 4 13 0x1d387d77c3d0d2ce108683350ab4d45c5e0ba9286c179173b81acde06a0f12f5c734a619fafa12acd71f2d35fe0b6dacd6b8fd9df256fd7cccb25941c73bad5377f882e37dc3dd6f17466c921cb4feb56789bbd584752153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x8024000081800002000000000000000000000, 0x200000000000000000020020027e202220200000000000000000000) :=
  ⟨k 4 6 3 4 10 0xc379bdd2cd7aeda5bfb67e7c48b329b7794d16f6c9a72321e2ced8257381b1c39a55fabeb16664f56d84a54e331cfa1678b5bfe631f12c5f8c6bc599b81fc65b30abbe68a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x24000081800002000000000000000000000, 0x200000000000000000820020027e202220200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6d6ef5bf0a1afdb7ef21c64a916b779a1ad94f991f4f98465b60b6e068576d6e70f5f94d1df6d02c2d2659b846804c1315fd3f9b87b28d3759db5fb9db7fbfa21cd3f1e2a24f9c0dbe602a5a61afbcedbad34699d62bc5feb49a8921a139db9565cf865f467995f2e1f8f9b92efdcfaf1dc9c4e069005c0da1311cedca17d65c84d351bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x24000081800000000000000000000000000, 0x200000000000000000020020027e202222200000000000000000000) :=
  ⟨k 4 6 3 4 11 0xca07a3759bf4f78e5598578f138962eb9f5c59cad7fd288f35c9457a6fbc1a7c62fe9d7f48e0fd566480523067d3ead29e715ba81a97f8fafa2e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x2004000081800000000000000000000000000, 0x200000000000000000022020027e202220200000000000000000000) :=
  ⟨k 4 6 4 4 12 0x6ac17a3d960bfd78e36e2609e3c5a35e0bd1763151ab3c67abb9a8784d70724ac5358550fe9a2d19c540a7e34d406cd615438cc505197d9a43f91853eae13ccdbd0e94fc6d9bbecf27a2e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x8006000081800000000000000000000000000, 0x200000000000000000222020027e202220200000000000000000000) :=
  ⟨k 4 7 2 5 11 0xf1be72cb6d1a0b3dda54d06f172a0d736733bae136bd5177c73b5e8d7ac8d7ccd29d9ef7bccb9c95c12098e6db46fe6775e1f6ea3b8b322dd4dbf9d3369acb59abc59a0cf3e0eafbe08859c7341a97c836f037cf000a4904c19ccfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x6000081800000000000000000000000000, 0x200000000000000000a22020027e202220200000000000000000000) :=
  ⟨k 4 6 4 4 11 0x7ad727ad83f56db6bf2d28f252e7e29b4ee9086934abb73fdb47c24d71ccd468d5b8f46a3543c24d7a98262469acd32615fed03dd7686bf6bd6c4cd9f3399a8b6e7e178ad769afab9a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x8004000081800000000000000000000000000, 0x200000000000000000222220027e202220200000000000000000000) :=
  ⟨k 4 6 4 4 9 0x9939ab79cd020e7abe79266dfc6cd3cf8922802ccc994ddda05c0c5facc9b37ca5fe343999391e3c1df566b7a88253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x200000004000081800000000000000000000000000, 0x200000000000000000a22220027e202220200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x7fb678ef0ab99bdb87dd696362f1c2c77dc8520d9bc2b0762b3b5e9b986d0e4d71cfc6d96cf08e62cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x8000004000081800000000000000000000000000, 0x200000000000020000a22220027e202220200000000000000000000) :=
  ⟨k 4 7 5 5 11 0x32a1723c3264db68f7f27e44db66ad353046236f77e339b593e68087e2059ae4dbbcd62faa6df27e43beacd7ab731921d63dc9b2b243beacfbdeec59866dff5b93254f846dbffeab10f9ad1070eae152b29025311c7345bf4402c1ca0161af8d29f33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x4000081800000000000000000000000000, 0x200000000000020800a22220027e202220200000000000000000000) :=
  ⟨k 4 6 5 5 11 0x46828ce16fd36e0a278cd8e467cd680cd1b2469b79adc9b1eb3e7b348715169f56948e73b7af19a7cee768b666ad7a023225c9b74abc9530ba0d29f33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x181800402008000000000000000000, 0x200000000000000000000400007e000020000000000000000000000) :=
  ⟨k 4 7 3 5 10 0xf26caac6e4ddd6d2b933cd0cb9b262f0612d06393a1c5ee476d1dc823bdba78adf684d8e5d704e12f37bbb9c937cb1c33e22184d0e7abf3aa6cb9d531439fc630c864cfcb25b8a216b11b17e57d65b4ebf28e2cdf3e56e8c14a8eb7ac969d7d18ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x181800402400000000000000000000, 0x200000000000000000000400007e000020008000000000000000000) :=
  ⟨k 4 7 2 5 13 0x5936e8b6dfec7f2d52a4aacaebfb0463b8d9bf2bec9b312ef05e64dc36b97604b74efccaf800c465936e0cb5ae1ad86b98829f9331aebd2944694fcb04cb767299bc1d6e0a259b30426c13caf2c188a95cb8e5dd84dd17cb5e6d5fd78d5209eaa2762c1f8dadc0e01adf9e03406966dd999531298d74cb89c7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x181800402000100000000000000000, 0x200000000000000000000400007e000020408000000000000000000) :=
  ⟨k 4 7 3 5 13 0x38d758bf0b3a71ba79d2a5efbadd992de601dd6d556e32f957998de2dd6af5115826b7033f9b2b5d4a7714f59b399a8af793309b5b807e588cd3148b17f100d52cdfd5ebf2e18bdd6a3a37accb0678cb2e5f28d84dc36907cb803f56ee4b7c1b30638fa6e52aaf33adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x181800402000000000000000000000, 0x200000000000000000000400007e000020408100000000000000000) :=
  ⟨k 4 6 3 5 11 0x1ca4b7cbc499eeccd24dda6996d9f2c06f162369be4e76ad6688dfa3662362b03b568dc4a8dd98ed59be7bb36663b4920ddb26ce19825cc0fd9a1e262fe2d7814d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x20000081800406000000000000000000000, 0x200000000000000000000400017e000020000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x40d27eb52a98f73cb8dc3c5624c53e7b5314636036998902f01b1372365b5ebe0e2b820b315b65c065f24ec0be46b2e46c46f160e2b25aa75ab6623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x2081800406000000000000000000000, 0x200000000000000000002400017e000020000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x12bddcdbcac08ac469b72c8122bd2e1c4c5754e76b1e59d3e9bbd31e6294583e2679c56db6ab75f2c59fa8a94fd94dbd0c56c5ee596d307ce998a7cb82f44b97edc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x81a00406000000000000000000000, 0x200000000000000000002400217e000020000000000000000000000) :=
  ⟨k 4 7 4 4 10 0x73acb69934c0847aa348280d819f299c8de9a4c21dcc1446ca95b8cd992dccd5413acc175240d7bea84615e56092ffc177bcd2eb5c98f3752da7ccd82ccb3ddd16a9e0f127de26a8a6ed4030acf68f761a15f590e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x200000000081800406000000000000000000000, 0x200000000000000000002400217e200020000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x21c1a7b247bb57aa679920be069b38ac03b649a96cc4701926c1e491ed3c8e7c09f962cc542f11a046cc26c179209b05c0981797699ee0c0cb3838ac46b935e8a03f2caec6e1c79eb25db3c669b515cb571e7a5c2d0a15866300bf962ce940f6a2325e54cf566974ed354dac4643b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x81800406000000000000000000000, 0x200000000000000020002400217e200020000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x24689f0e03459db3d5d83ced2880d1e7a5c8da6ef46acf205fcf8bc59b6db63ed1ee190cf9319c038af2ab3e5bf00b19c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x140081800402000000000000000000000, 0x200000000000000000000400017e000024000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xd225e12e7256b0df6f059eec5b0fa9a609c3e2a2abb0cb415f6c53b9da0daae79e36bfc7d57d86a67ccb68b7621eff0d6e7c34293dc5bba6e7ef5c53b1eb45ebc1d9a0dd3a564fd8ae23f183648560b4b86371f8d26e27a293fc80b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x100040081800402000000000000000000000, 0x200000000000000000000410017e000024000000000000000000000) :=
  ⟨k 4 6 3 5 15 0x7356885ed3b65baaca36986e0d92d6b871440998a1596f416ef18c2911205331a95d102d53bdb5c79a15ed60cce6b676b6a91a57e6d0bd8b6b01b1307c6d1fc9b89e4b2c8258b0af5c180c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x100000040081800402000100000000000000000, 0x200000000000000000010410017e000024000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6ed824512ddbc1697ec464db84a99e9b8ff5d9ade193ccf99e76bb10674b03c3701bb7fac1762db9b8e53b5ff977acd1263b40efc86ec5b06a62903dde888c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x100000040081800402000000000000000000000, 0x200000000000000000010410017e000024000100000000000000000) :=
  ⟨k 4 7 3 5 11 0x1d40fd503bb02ad9a5c207c2d4c572bccddae7c6a74cc502f4b3da6342703629a5cd6b530be236e76f4c32035d8c4dd69f3a1b258aef03a3e302cab461be52ef461b96dae773ba5d1a293e75cfbb84dbbe017fd8b6b7a72b77d8c26a3e50cdb8236b9d0e12218fb6016e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x4000040081800402000000000000000000000, 0x200000000000000010010410017e000024000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x29da669fddf3b86dd2f9b6c62582d99b5b66bd165b6e88362fa7681762a9e245b8511e65bac4b71f0da9a3984f16660abccbf7c5ac5c6dd267b6ab6970ad96096cf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x40081800502000000000000000000000, 0x200000000000000010410410017e000024000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x123606f7d5ccd0eabc8d91bbcdb224d2614d8bf5d2f2344b79e0cf689e637dbe789feae47661c26d0ea98b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x40081800402000000000000000000000, 0x200000000000000010410410017e000124000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x366e9e2b0b4a81762576b06b374fc43b6efe634b9b1603459e0b611f67863ecad6574335b3368aa9ead2e096e9aae2571b5cef3727a981b0cd68979375c777cef7349b3812cd3bc12dafeb56c6db4df0e86cb818b36df781ba4c4bb9afdec827ef37272addc39e5994ad16f774da25ed057a525a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x100002081800402000000000000000000000, 0x200000000000000000000404017e000024000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x31dcb3395c0cdc55ebf6e86662ce2becd1e2b68fbbc630661b44fb9ba0cfe1b35c9f2344a2b6c89c19b9307b9dc9f0cb85bec570bb55b0684d26bceaba426f323e516d70a04c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x40102081800402000000000000000000000, 0x200000000000000000010404017e000024000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x19224a266289afac3a2b026e94ed9367f10a306e58672963f531a362f302cf970e59bcbb8f18288ce813afefb5a2e1ec553d278dae1dc2d773c4162b12ce8b3b582d8aa77db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x40002081800402000000000000000000000, 0x200000000000000000010414017e000024000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1eb4b73ed013b6f3fc373b733ee6259ce6a73a169d6f867cd497b9f2deb0da35b4b89f3b74b80a3d8ae6a917cf461e2f9f3cc06dad92ed9b596d2da04c4a69cb2dba54b25fed31e5bd6e30da7cdaffc2ac7b7bbd76d2f6412cb6fd390c8f98b406b3148979cd72274a7ad099edd6e259ddea368b72fd8d77d2ee754127194dbef47b0a9a3fb33cbb66d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x402081800402000000000000000000000, 0x200000000000000000014404017e000024000000000000000000000) :=
  ⟨k 4 7 2 5 11 0xb4cdefc6c91eafb0cfcbfda3dfce5347b9f332f73435a3648e3df14fbf83180dd68b7b7e98516cf26ccdc2c79d176368f56e14ba5f9af329ae7aa366c62c0de88fe6c0c87a35f9fb66ba1853c6d68faed6fdaecc59874e0c49caf97b7fd77493623ba2da1455b35da7658fca2c59b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x1002081800402000000000000000000000, 0x200000000000000000014444017e000024000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x8a64f48366a8ff89126d354d1146dcd934534e984f801fd6d954cd744bcdb2234799979b62975f9ef099ee18935a5bd7a311aa9ca2f37e6190c8e6e568ff02b406cd7a2718b3fae175eee3dc068b36271db049aaa972a51b2dacb1149cab8ec643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x2081800402000000000000000000000, 0x200000000000000000014544017e000024000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x42edec21d2e1874bfe60ba5ace3691f5cf9421cd18d72c3eb72c348c6a0cb95ad981358a966fbfe5dc557f0953a5ec10ed5b9cd60ead704ccf9b9315ba3e6e9c9980d23d1695924c2a6e76e56ff11ab4dd3347cca6fcdd2e93e6c27689d2bc665af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x100081800482000000000000000000000, 0x200000000000000000000404217e000024000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1ab4fbd9372e4dd82b0dc1bdacd7443cdc6f91dbd1357875af5d9b9011cdee34ce95ee819f965bd559e79463d94df0e1e0d93200cc49c247967df1c2d6e76fe327b5b84e4cf29447ce112f652b940659ffc71b45bf7dd1efa37214fdf68e6c5bba4e5c704764ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x1000081800482000000000000000000000, 0x200000000000000000000414217e000024000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xda237ef01c224d9265aaade435efb497ef5529d532ad06f9f39866d006835d5eb72656eafcf2faed985dc4b9615c2d06688f39c85f75dd3f4ef7db219b2dd6874b73cf999783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x400081800482000000000000000000000, 0x200000000000000000000514217e000024000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x353740731b0dc0093b9a17c26198295093a1a377fd485345a8a5312057558ad6485f7588d0bfc74b2344b70ae46e6040729b5564c46658254e43ce76cdfb7e9fb36a9b0b2c58e24c26de6d38f7b619643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x81800482000000000000000000000, 0x200000000000000000000554217e000024000000000000000000000) :=
  ⟨k 4 7 2 4 10 0x14b0c215d57526cbb7d57aa17b2d9af076b6e955c8e55c17bda0aecf97952980eaf94d5fa903e0e6bd4dcd03bd13311b877bea849c2dc3a92cbc2dde20066585795d6d41b35f2bf7823d6fb4f6d0c78fb61939ca0159332d09ded6cd52c999ea4c9692696a9b5a90cb21db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x200000081800402000040000000000000000, 0x200000000000000000000404217e0000a4000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6a7d5ef1e61b5c6bb71117eb3cefeb3590d89b75b663aedf97da7cb0ac1826f5e0eb6c4dbbef72d7a77e624185294df80ccabf54a5ed324ae3cd56e97bdb358f706e15b5e20dcab21c3a7728a4b741b8331bb7e082647ddbe5be0300ce469673be35faac436b0aeabadb27e5213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x200000081800402000000000000000000000, 0x200000000000000000000404217e0000a4000040000000000000000) :=
  ⟨k 4 6 3 5 12 0x90dabc3995ccdb2f37b8f2e46e16033833c483036f93a9a1b449d728b2cb138ac1cbf525c06f9555d025a5c92e5229f1d4d119968b17897fac536ffcae1fa90c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x81800402000000000000000000000, 0x200000000000000000020404217e0000a4000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x72973968b14e3759bb95e7e5933b5c526fe5b2db2a8cbf186d29fa5099bb6d3f5bb52638e6d349b97332766b9bbf93776620cc9697179b4dd1544de4be5b6623dc80d52f5bf33833e5faf72f78b179db1d264ec74f9615893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x80081800604000000000000000000000, 0x200000000000000000000400007e000022000000000000000000000) :=
  ⟨k 4 7 2 4 16 0x97b8c739a9f09bb5336e59416ceffae74575bdc146a7b5cf84cd5815a8d7bdf98a6a88ae4faaa5f351a8a25d5934cf8f5c56a51b4391b62b7e22d6a45701a6df59d31d6c53737ac69acd127aab3a9b495621634eab35affa0dd67dc72d1609a22f61a25d58a415d24d6cf5456755813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x200000081800604000000000000000000000, 0x200000000000000000000408007e000022000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x724dffc7c4479b46bd8e42d0f7699f9da5adc6b374bb250b6a7c971215bcf0098261824cda35da86ddb68549765b0496e7323717cf3b22ad41b82bd8a4c6a520e0ba6d4db65b367f99e3ad177e1056715c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x81800604000000000000000000000, 0x200000000000000000020408007e000022000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x1891e0baadf3d28d9c95ac3726637122ad566fc8af9314a592d3612d8aea6c324b1a2ad41f938c9ae76a04daa7e0d35ca9ed9e8dc489725ec33ea6eb3ce2bd5bc376b8261360b9ac56ace29873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x181800600004000000000000000000, 0x200000000000000000000400007e000026000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x7ab977613709b4345b7b41629aad33f3e15d7cb62be059b15de804cc253f2db3eb15fcfc10b6254e0cc4d00d66ab3acf64cfc04b54f00e7d9c51b85315fac06cc52f3205cc2a4c60d522c316354c728795fae641995f5b9853b2aca1a946d9ad7883⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x181800600020000000000000000000, 0x200000000000000000000400007e000026004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7da1b4af1a8977595436c95730b34dbd1597baa2627aa873849b34477cafcba5dbda99792f9614a5b7791e36e77810a9e25968925394977c2dae6b07d981b812998c8fb846b66f4a6792efb5a0c06db41957cd04d37d44ca12fd6f1c1659f5ed00d86a00e6aaec21fdee21af14b757e01dd6b73cbdd6df78dac49ad06a44b594a749d3f8715fae9f2f5e663608bc21ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x181800600800000000000000000000, 0x200000000000000000000400007e000026024000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1b689eec7db87ea39530fb87f44f8e0d479593721ac4270da6c319276e84b2f061b3060304daf6abfc8b2d3ffb429d5f34259ad364a7464007b973ea839a97f36199b54e41b73ea6e5eeaa5e0c145955ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x181800600000100000000000000000, 0x200000000000000000000400007e000026824000000000000000000) :=
  ⟨k 4 6 3 4 11 0x2f38dfeb0f0dad3419e345bb8330b91ba86669b75bde9c3cf6406fcceb54bd36dc25e735b95e45724d95ea436e93a3c25d73c2b80d72bfc23caf52bc5389da91cc4bd4fd00d89e863⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x181800600000000000000000000000, 0x200000000000000000000400007e000026824100000000000000000) :=
  ⟨k 4 7 4 5 12 0x29243feca908ccecb696870a7f948ceeaf6f9d8b91b64f267c2fad182cc8fb45f490e035a696dfe74ccacafa87b2d7660304ad38690ef2cd7cf18d896637c9be6a6b35b92a3589b62b374b20db9679821b348eb5cb8a65b6b365b565ee41aa99cc6a0c19e24391a6d1cc27e272b65b8912cc7ab7cfc6e27f8c59a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x180081800600000000000000000000000, 0x200000000000000000000400017e000026000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x51aede29bbf6592e4acdf9831f2eb547dca770d0b41a08559751a249e79199cd7ab44e4dcf98314623477edde2afba6df259ff18e43e4d6eb70f0a6a35868568426683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x100081800600000000000000000000000, 0x200000000000000000000408017e000026000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x14a67c22382f979bc54fbb965351bcdd233a8367bb4f9c74da630daab40699fc57329d0c21d2d561f391e8d9a39cf86cec6bf7722b752f251eede3fe6176992d37d8aab391a29f0d9e4d9bd5bf928eeb5494e867a9f3dcfad3e6add4bc9468a7c36625ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x40081800600004000000000000000000, 0x200000000000000000000410017e000026000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x57dc6e17dbad4848156806c962d96e30562bad21e4bddaeebfca53162e784812fc65901a972e579bb84deef14f2b15d4df7c189663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x800081800600004000000000000000000, 0x200000000000000000000414017e000026000000000000000000000) :=
  ⟨k 4 6 4 4 12 0x59be70da04eb257bd1b4412e5c0a8a8206d8a8a6a93057b0194d9bf030a73b857048a14a905e0ca26b925daf18ae161cc4b59b27da27e85283d74ae5f6508c659c2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x81800600004000000000000000000, 0x200000000000000000000494017e000026000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x2a7031667120393f32a5ead8aef47bf4edc20023691c791b48497e39512fbf8715ead11e765e1d5f628adc39db3ec98e13b4394392a9b7bf23fd96ba8da030e0910c19e2bd65685c6dc40821b23f9f959976295b3bdb393e6dde090acb7a9d821c578ad7c63b896477dae7d0c6c67cf101e22583c50b2b06723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x4000000081800600000000000000000000000, 0x200000000000000000000410017e000026004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x155d44ed4319ed24c87aa8b36a70de6d8d10e037255aecb7b84181bc500e6b04d241be97ce48c4b25d4f80db6351d5359a0c93813064fd1bd452d96d545685a7325c66f06e14030e36da5ab5d16c33258e60cc4b4da6c4666d9712ee819d53426d993b6d11c385a48566cb658eb367c2f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x81804600000000000000000000000, 0x200000000000000000400410017e000026004000000000000000000) :=
  ⟨k 4 7 3 5 9 0x9a832fbadcc9cfba0cbdf983c7078552c28d0057098651eaa14fb8280e8f0a0772723400cf1e02c6509a0a038e3d73ce126ff71a94f52236b9b118cd3c36a70993aaa50bf2d0c6aaa18bc7c0199b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x100000081800600000000000000000000000, 0x200000000000000000400410017e004026004000000000000000000) :=
  ⟨k 4 7 3 5 13 0xdb4ce754b630436a8cd88b48b09da80dcd885f0f191a0dd56a8cc1adaaaad8d68936a306a959019e507a5b666f3e0102f42d39ea4ce75eaa48372b0bedfb9dc0f94c5cd9faf003c2e560cd46db6ef0da6c41959ab1794dde4988375401e975b44fa5e1d518bc503e777cbf04be3a178304a00566817b1f8e015c2b51886cf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x81800600000000000000000000000, 0x200000000000000000410410017e004026004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6a0704e56a993a0dfbd4682145885c56295ae45a13dcc0fc3553a5e46c4258a7798a78e2c42c19db754f37db365f562ed4366eb4dbc537555bf78569b6eb9b3aaee777e1f1a86de2980d13e29d02105e6c356e451b229b6daafc9ec5d795bd787⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x200200181800400020000000000000000000, 0x200000000000000000000400007e000222000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x37314e7e2f7e77367e35ef86166199dcd9e5773b972ab0cc2b8cae8f4d604c36b47eac5802ba298c19e2acfafcb4b319c0829bf9ae9cbdba8177a0aec42b448c77db0cab73045b21dd9f6afaacef7643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x200000181802400020000000000000000000, 0x200000000000000000000420007e000222000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x93b94b92043badfba63bf32df15ed565377d21db78cedc3d33c9b1ce42868cd174f6dbb7ddfceb3023⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x200000181800400020000000000000000000, 0x200000000000000000000420007e002222000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x8c851cfaa31aac21e175ebd2511b2b9e1c02ae5bd15a1b5d9053300ccd5581982ef5d660bbdfecdb6c77e25656edc6e35ceebc477c8e917cb304cd7d944e6b74ab0c0ad33fb355adde8d29caa8dc3dc374159f022545372af4deb30e3357a75aace534463be74b55b1baa5f4744b9ba78ac38a36fbbf305c2feb8c927fbc83182d823deac81aaba5d118efb78ab2f990fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x4200400081800400020000000000000000000, 0x200000000000000000000400017e000222000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xa4491dcb933448040ede49a07637c63cc12d9e3c4964f56f92547f5185c02e053ecd66cbc0e3f6b74dde05d87d375b96e25ec0f4b2a77980c4a5aa72fb4b6920dcdf7db92fe62b4b3625fb5d8e48054ee663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x200400081800400020000000000000000000, 0x200000000000000000400400017e000222000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x31497b9972ea6b8a78f41b7e0dae615c244f85d2f2a49bbbba64657d8a6b34bce7bcc1b970993972544faa4972b7059205d673ecc94d684d942909f054c523df521485730c4e173be961545754321b45c7e32355b5b66aab6ab5cbd2dc9a93954af8ad324c0981751491b833678b56bdf3859384b660727c66099736b84a9331a8353b4b9e1a7302d2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x200040081800400020000000000000000000, 0x200000000000000000000440017e000222000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x426b9c7e224c3285c33b5e0eca17326d355a7cda98652bb29bebbe4b1492f50b92776a064352cb805c4dceeb5ab47b67708ed56d66b457bcdab575d4d31a514f0e0b9dc173b9f24baad8996f7c190177bacdbbdebdae32598183ee69360553122e5e4c6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x4240000081800400020000000000000000000, 0x200000000000000000000444017e000222000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x14fad1fdc9c5df7faa00e262b4014cb3aaa70e78b708cce48e40b739e67e9f5b4d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x240000081800400020000000000000000000, 0x200000000000000000400444017e000222000000000000000000000) :=
  ⟨k 4 7 3 5 18 0xd6e955711ba412e932407b1136dc7f9bd56d233093fa59ddcb35ab4f2d5a2ddee5506b764f49ebc19678ee7f640b6a21324efde04a7d258bb0f5207e96a4e12a5d8e04c174b92624ef1ec5d0dc2e1a5b8cafb74c5c0853c782d7adc70d9fc06b1302aae922451a4a4e94f9ed659e3b9f1351b927e548fe57b71b52925bf37c8dc09993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x201000081800400020000000000000000000, 0x200000000000000000004444017e000222000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1acd61e5bd619402d2dd67387b17a573e558981347f5b91498d774fd3db770f82e6b40b4fd1e0deb95b1acdf0714d3f4f44aac97a5b9c6c9f49ef82649d0ce97a371d670f91a6a04d39bad5645dd3c3384c5a071dff6b37ffbafc7cdd4fbf14f02ca8ec35a14cd669ab321ead73d96e9e3dd89c6d475208dc09993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x200000081800400020000000000000000000, 0x200000000000000000004544017e000222000000000000000000000) :=
  ⟨k 4 6 5 4 10 0x32644dba5f670fd9c3bd6a49beb3591265caaf2b84e93170cb176a69e8b7dbac99321bcd25726f7a2c77bef90e6bf2fb26b7cf1eefb321f66ab8ee83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x4000200081800400060000000000000000000, 0x200000000000000000020400007e000222000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xe484d4618f922b4c75cf9263098b81a31bfb99c08c385cbdaa34bedc8dd222da8c97b1c85cbd90d21a43fb610d8e64bba5b45df6e4b6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x4000200081800400020000000000000000000, 0x200000000000000000020400007e000222040000000000000000000) :=
  ⟨k 4 7 2 5 11 0x179d228db67eb894610eed86a6c65518d0af61cd968bcb93d5d59a8d93eaa8c1234c39d2d5cd72fb7c7a8d9186d0251ad3baed209024574b54f798eeb4b2e6311d664b04e64299ac56158969b77867b1ab433993f990d139be84a8e4609daf0681e0c53992a98a44e6712d16c5fbc026c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x200181800400020000000000000000000, 0x200000000000000000420400007e000222000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2166faaadbb4e3861666aba2799f2c4f0aacd9a8d04e5ec1ef86438788e6b51b17dfffeb6b85561cd1ba6855e63439dd033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x200081800400020000000000000000000, 0x200000000000000000420400017e000222000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb3178a76fbfa79bef3026ff2d3b8d799668b8562b5c819ddf43686dc2fc3860794c095596616c579966e15f8da0179662b24af3f1aa92bdf905f64e1805dedb25edb25560cd464935a1ce2b32c02b655e68345a3c932cb703da8840cb8deb75abcc176916a9f80333c9dea00baacd9b6d8a0ef396ae047195b281761993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x81a00400020000000000000000000, 0x200000000000000000020420007e000222000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xf36ddb2dc7e4560c69bea1ce884345e1a2b55b5e959ed912c19de628b5c4a2bb1b140cf512c2be2e56f16538d8e5128fe3f2819b51870c5e23408ca2ddc79599345423f026aae52126b73d5033ace13778ad73a597b03af0bccafb8c0ddaf4acb09a63c30c87334c9cad9bd53c414f33430ad078a0b68193f1a942f80cf0019865a9e2e5dd8158896e35e1b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x281800400020000000000000000000, 0x200000000000000000020420007e200222000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3d436ad75e6036880343984d0ce330cdd71cdb2236ebd9be514d5990dc6d9f1c24b9771af722e91d16bf324ad08f35833a5abdfc0103247f2eb2ace2b9db87f8a0da25857c584d42e1b42683229f89cc268336b21ceddbf03d6035b22588dbad6beaddf4565af3518aa10d6cded96ce3321c7359b149459b0cc39ae48bb0cfd78bb2d068bdde6917993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x8000000002081800400020000000000000000000, 0x200000000000000000020420027e200222000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xc37d6df72a57bf5b7911c7335dce93a20375c95e7db6fb8e2f32de8aea3d86e920e2b5659613d8ae256bfbcc011ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x2081800400020000000000000000000, 0x200000000000000800020420027e200222000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2cb473e2b2eba2f8911b938576a3685d765e7f70779ed34f9cde2368b856ace67b37920cf1f240957d679bf80acb7a4b75f97d37ef5e5af487548ade6b731377deef1d13c9bcdfd6a86b8300975c7361fae0f68ff5e7a27ea55e3989793d5645712dcb802024a80ceeb5a79b5482ddc6b1608bcd8ccf14a9824a6833b66eb7ef16f635c5b35e6acb2e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x20081800400020000000000000000000, 0x200000000000000000020420227e200222000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x425b699029c666691e4f0b79b9b3bac4fa874a693559f8fd6f9e16af0c90f19b652988d26f819ec1cdb90bae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x81802400020000000000000000000, 0x200000000000000000020422227e200222000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x514186ddd9c65dba0d86e5ec3507d3408e1d9d0cf21c16e35d02b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x81800400020000000000000000000, 0x200000000000000000020422227e202222000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x2ac5e35d02b7858aeba9b93f41a1445d93b0219b3f68d3bac131dc46d354fa95620e6f49a159b399ded49b05d78ace69f8ef235e3375f2506952ebddaf41aea392a085f3e60975916e61871cf13334d9873c59a477e4812690cf2bf5bc9b2c3809cad59bb32cab39377a8e6f0a0cd01ae0cfc69656894cb3406bb8bacd9babf06b929b35e70e3721fc66fbac71677590e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x81802401000200000000000000000, 0x200000000000000000000400007e000222020000000000000000000) :=
  ⟨k 4 6 2 4 9 0x276c119566a0f4b99a7c5ef23e55ee15c592402175e01eb96a66ce36893ad9ad1aad66a0c154b65bb47926e01299b375cbd684dd49798d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x81802400000200000000000000000, 0x200000000000000000000400007e000223020000000000000000000) :=
  ⟨k 4 7 2 5 13 0x272e7c115040543c144ba0d799ab1f02f712eb52385685984d7e1258e433c82b9ec30ae9397d90338202d62b3c499596af345a0cd86f4427b35f364d98ab2256a9eec6190c368514b8b4661b578ecca3c957568bce5419a9755d26f247aab1a70354bf2340ad1bed761642b4278a17e929213b2ab01d8d24b0d549b801ae94ef7a0760e336663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x20081802400008000000000000000000, 0x200000000000000000000400007e000222020200000000000000000) :=
  ⟨k 4 5 2 5 8 0xa694d3aaad014cd54b94a11935bb17f90ea2cf69f739a0cda919719b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x20000000081802400008000000000000000000, 0x200000000000000000000402007e000222020200000000000000000) :=
  ⟨k 4 7 3 5 12 0x11798792a22daae5154d6ab50f901b469eade39b3baff6e30481b4eb09d994eca6e301bdb74c70b6e2b485503342df6db2146e24218370ae2e768304ba11066b29660becd66b1a61b711a66cc977fb50bc28cca6db782030f69b3e1be70b1aea13369b35ab2d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x81802400008000000000000000000, 0x200000000000000002000402007e000222020200000000000000000) :=
  ⟨k 4 7 3 4 12 0x15796dffc5c2dd21b3a4e4d1df933a3c833c99613954869f138d0221fa4b5f24eba51a7577a1b3424d32dfba717a15dc9b2996e35c6e328b122f371ae7c3e2b8785b3f5c5c15f18e5cd9f2ab1d998d765bf42bbb0c78483ccc3c5de6142643c9ba43670f1cc0d329b85eabf9a8352d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x200000081802400800000000000000000000, 0x200000000000000000000400007e000222028200000000000000000) :=
  ⟨k 4 7 2 4 15 0x7ac11150f309b707cb76b067411b86dcabbe96a692ee08601b96f5998de86568cd172f46eb5c3365b779a54be4e012bbf19f26fbb15925a85bd9ef83700cd1984d8bc920cd6bd182dd2be23795f5065974b83bac57429755d246b9d70a3733a1385b7d8b354a7e1385a430af1bcbaa55d714c46d568acb46fb4ceeba19b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x81802400800000000000000000000, 0x200000000000000000020400007e000222028200000000000000000) :=
  ⟨k 4 7 2 5 12 0x124ebc96fd466d376f25afcaad0b64e9c69e4da1b7c284e1f20deaacf6b16cd52fa4254a62cb75bed199285321e0d0a7577ee637ab91e492baaa06cd4f95b0b4d996fc77adb4ab0e316c9621565a6ceeba1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x81802400400800000000000000000, 0x200000000000000000000400007e000222828200000000000000000) :=
  ⟨k 4 7 3 4 11 0xcb70a16a10d8a7c2d421b0075cc77a9403a0db25a4cd9a7f3499d43e50f298ad39b2cea8c5b81265b75baae6d21fd90fed0b1449b2dc254d76c9fa3fb52f29aa51629b1633d29f96dd6e9425daa58b01a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x81802400000800000000000000000, 0x200000000000000000000400007e000222c28200000000000000000) :=
  ⟨k 4 7 3 5 12 0x52fe4a8a58bd20f8371a15701bb2eb09aa5190192ffd54b29a33b1a8dc368e74698a579b161723fda2446525280f27ddeb340e6c46654c36af16680f0749aee4bf55ac5a0d1704541097a27b48c7d2729c921ef3506bcf0ba5b95154b41b9537491ed992f7295dd0604ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x81802400000000000000000000000, 0x200000000000000000000400007e000222828a00000000000000000) :=
  ⟨k 4 6 3 4 11 0x1de86fcaf23036dd76b74fc1b3b4b77a906e800685de48ee7c0adc48092369aa7e1ef2e745d2e40132db0463d0f2abc36655d96db46985f526dc071903c9675b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x81a00400080800000000000000000, 0x200000000000000000000400007e002222020000000000000000000) :=
  ⟨k 4 7 2 5 11 0x5fb83da2f2bc6f8d53f8a8b62cf22371ae5343c85ee7cd299a4dba597ed62cc38e69968fe2b4c10c1980c1fae33d9a5174371af54018490e69a0d8a0a9ac56da7d08ce47fc855560cf5337b25c7f9066bcfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x81a00404080000000000000000000, 0x200000000000000000000400007e002222020800000000000000000) :=
  ⟨k 4 4 3 3 7 0xac82b8c4fa47a0e7b4e9e04cb768a232b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x200000081a00400080000000000000000000, 0x200000000000000000000400007e002226020800000000000000000) :=
  ⟨k 4 7 2 5 11 0x212f5cf355c2d43c1b852d32ddf6494d49b6d250673484d36cd7a8179ab4833fabaca6e9f232b4e6a9bbc8e03609fa87f44fb7590c1992d3ce961592e916f6e89519b910b24b16f4c36a95a62f065d79564e586d1e18a1b8fa6a6dbcb93aa62fd685516ec93eb35281bd9783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x81a00400080000000000000000000, 0x200000000000000000020400007e002226020800000000000000000) :=
  ⟨k 4 7 3 5 12 0xa902b5791ae35e72a9495c1833c6dfa6fb109782cf754b8d798ae11bff5223067c5b8d63e96a539180dd4b97c1d005aacd982a36545ad45e6f95a0722bd4a9799067a99bc18a7d4a9d1694fd2843918ad06e0442fcb05a475a2774250f16ad3145ff2a8cf161bb93a4fd71ffb179685e2d175a39316e9fcbe2dc6cb34c5a0ce8ee736775eedc3bd2720be429fa526bc1aa40cd468b546cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x81a00404008000000000000000000, 0x200000000000000000000400007e0022220a0000000000000000000) :=
  ⟨k 4 6 3 5 10 0x1b6f3293434d982c5704326182d9a117c67a418b8bcab6db6b6b73d36d6db34c8b794fd5484b824bb31eb11e57334162b3ce359a65acd2a59a4bbc6013f2dd480f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x81a00500008000000000000000000, 0x200000000000000000000400007e0022260a0000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1b9e3f721441c2c7b5016a037dd96742b6b364431519c33d9bcc764c7e920cd657286315b2d860cc36a045218122b0da7c1531d91b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x81a00400008000000000000000000, 0x200000000000000000000400007e0023260a0000000000000000000) :=
  ⟨k 4 7 3 5 14 0x933ddf23bd21f130e4689797710fc4c5c27289df048d969a9f359ae33662b52bdadf2f65c632577025b2fd0a9b238a5ced06529bff2ba5239a0e09391ad3dc6bb64ccb99a2762f2d874b5a9337e6ab36543cd833ba4ce6395bb10d4f29ccd19de5e5663a5a0184ec743d6d9e4dfc59d60349549a57b1b09ca1bfc06c56859278b71813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x81a00408000800000000000000000, 0x200000000000000000000400007e0022220a8000000000000000000) :=
  ⟨k 4 7 2 5 14 0x5b7bfe5fae46c5eec5e1b016833523161b48e7c33f29966088a5791729933eb8bcd80c0180f547cdb272cd362ef6d6fe68018f95a0077767b4719a0c3681db6a0f2bc73fda87dce32f77b906473f2ea6e10cf761af1e8b6cc2b748f7ee8281982ddf2736743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x81a00408000000000000000000000, 0x200000000000000000000400007e0022220a8800000000000000000) :=
  ⟨k 4 7 4 5 14 0x126a6d1ea98377cdb305b3c36d535e7142b540dc2836af3aeed14d22be2ec6837022e6699cdaafdcc281436e1fc98aeb3f369beeee578955362e0689557b206f6c0a8a4a68384d9f5465ba3e66cc92498b754d0db6c0a9ee94c176fae5d7c5bcd37f85e036eb366e3c5b6e8b168c17e8063d520cbaf07ab6e9c723459117f770a3da1c6da1de29c9c5fa1c2aaa6c5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x81a00404000000000000000000000, 0x200000000000000000000400007e00222a0a8000000000000000000) :=
  ⟨k 4 6 3 5 9 0x958816787b748969b9d3d7ace56087b42b526c3b4fa9e4f9e53c736b0e99c39c5205f1465ed08cb6d322f36553⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x81a00400040000000000000000000, 0x200000000000000000000400007e00222e0a8000000000000000000) :=
  ⟨k 4 6 3 5 9 0xdb6caadbf941964b62e45bf243620d5315ecfa0dedf6c5af30ce89e6706edb41955d2c534e6c91a0cd79e0ed28dd888e0dc5498bccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x81a00401000000000000000000000, 0x200000000000000000000400007e00222e0e8000000000000000000) :=
  ⟨k 4 5 2 5 9 0x1ca5bd21d826b69a9dda6f926f54e5fe5d04ed3e665e0c468a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x81a00400000000000000000000000, 0x200000000000000000000400007e00222f0e8000000000000000000) :=
  ⟨k 4 7 4 4 12 0x79b559786d12ef3be5c271375f2dccbccb11b160c86eb79cc5337cdb41bba66b2dda2e7d1316e92fff2d21a97a5c1e5361d2a321ca11d51118ec53c1f4d0a12cd894ef3a52a2b74b618372af86db7639e6e84f636dbae48e8019b0cf24100374a6a4e96e2dde8ce12c3b1a8dff28129a934e7b98a9db14dcc173c19e0cd9091e6f323c8335e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x281800480000000200000000000000, 0x200000000000000000000400007e202222020000000000000000000) :=
  ⟨k 4 7 2 5 11 0x5a5ab5d7992d33d480f765974b696e0e467360bb4d03f045767ca652eccd6e1ebf7234678abcc390662c26c5746f794e48f954826d0f0623872366b26d1d3bd8d02f6b23e2837aaeb455de4af5e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x281800480000000000000000000000, 0x200000000000000000000400007e202222020000200000000000000) :=
  ⟨k 4 7 4 5 13 0xe6eed325615e242b1795e64cc5530daa4acaae57c0d96adf034060f87bb7555999292f3f521c33da3bd0cb69bc7dab7ee0d4bb2c9ba13787f3506abc0e836d9665f2c0d33d4819e3c02b426ca840e451ebc6c9e9c156445735aa565ed7994784538512d3990fd44695ee28073270a4701a7c05a67a91f229ad375a0b74b5ccdefc52ecb5e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x281800404000000000000000000000, 0x200000000000000000000400007e2022a2020000000000000000000) :=
  ⟨k 4 5 3 5 8 0x1035a9c3d629dc7443f9c8bcab9db0b158a614af057f924fc534fbc8ac0623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x281801400000000000000000000000, 0x200000000000000000000400007e2022a6020000000000000000000) :=
  ⟨k 4 7 2 4 11 0x13b7002d9117b988f335df738a83712d29de46f39d7383157e02d06f45a9253a488ecff55e29795a43445fa9238332aeaf371b4d69a94ff6807506716e37a775c0c32495e60c15edf6f642666d96bcf462a0dd73ddd174be5ddbacc77b14eebddb77c5129c33adaf44314803384c26cb5e7a3467c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x800281800400000000000000000000000, 0x200000000000000000000400007e2032a6020000000000000000000) :=
  ⟨k 4 6 2 5 10 0x69a14678bf71519c33a9a95e5f9e957305cabc6ea50de06b34efd5a2c0a5e06d8ee2780f2d669d7e324c0c4631d02eca75ae58aa6ad31fb5e59d78ed7a1b68987077f2901ae4ab81a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x200000281800400000000000000000000000, 0x200000000000000000000480007e2032a6020000000000000000000) :=
  ⟨k 4 7 3 4 11 0x15b485ff68f23c0f16a1213bcf860dc32478ae52cb2b0c2dfad457c4c964c33067c30da2b2515ca6158b24dacd928552e2971c560cbae07a58ac1e484fa0b4df6d74ae323a1019b67cf4645723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x2281800400000000000000000000000, 0x200000000000000000020480007e2032a6020000000000000000000) :=
  ⟨k 4 7 3 5 13 0x11446227ba5a7794bccacbb3ed9edcbbd8b72a4f946e6588d79bade5a2e69afda338ac554b26d0c198ad006f144fd5a3ae18b3059ae3dfb3e0699fe40de28abf50615f6494fd68823f1d7f52f2cc560c0db14477222b92d4e418b5a4e96ddf1cd79d965b5d62b15a00ccab818ac1e53c329bc70dbe312c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x281800400000000000000000000000, 0x200000000000000000020480207e2032a6020000000000000000000) :=
  ⟨k 4 5 2 4 9 0x4644f747b44e0798bcfad135cd970309b77a52cf42fbb589288cf877963fc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x200002081800400080200000000000000000, 0x200000000000000000000400027e202222020000000000000000000) :=
  ⟨k 4 6 2 4 14 0x3ad21e7d4d9efa7de2d77a922115c258057099af4dcd9a109bab5c83e630e53539ea4a815758a70f65b00670bb577d29bfceeb5cd97eb190666c662d36dae4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x200002081800400000200000000000000000, 0x200000000000000000000400027e2022220a0000000000000000000) :=
  ⟨k 4 7 2 5 12 0x150dadb519b9365cae946542d6bc814cafb7509c391eca6e47c4bec36da65c777f9e4fb3bfdb5e3544a6598be48cb49a9344b7a991a14d2aef774436da0350b30ebe580c11ed28c1c7e37da8dd16d918c1bde705e50ba4e9deb8ae9548d99d36453a14a8f6956ff7206d3e61582b8e4eb7dad54f6c50ab7c913f06b7daeab555aceae69b32a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x8000000002081800400000200000000000000000, 0x200000000000000000020400027e202222020000000000000000000) :=
  ⟨k 4 5 3 3 7 0x12946ed9166a7ce2c8e6b412cd52bd8d2fd838382a8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x800002081800400000200000000000000000, 0x200000000000000800020400027e202222020000000000000000000) :=
  ⟨k 4 5 3 5 10 0x10ad36aaf7b6b97b9b2398657ba0b7dd974479ab4d542b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x800000002081800400000200000000000000000, 0x2000000000000008000a0400027e202222020000000000000000000) :=
  ⟨k 4 6 2 4 8 0x3a8d7720db3589f41710f27b2b6830cbf70c06a572cdd7937cbb0e079361519ad01be4edffa344fbe4519bebaca6cd312cb81933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x20002081800400000200000000000000000, 0x2000000000000008800a0400027e202222020000000000000000000) :=
  ⟨k 4 5 2 5 8 0xc7e9f28ff5e7334c46ce74bc7269b0dd6cdf2b61690a2615897e7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x20000002081800400000200000000000000000, 0x2000000000000008800a2400027e202222020000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2922cb6ed7ffa9e7b6e8b3ae328d1c79c5934c33c14b61dad6c932f9fed26ea4436da0ce18776ab4d5dfe771b6601933e51395be7e49b099c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x80000002081800400000200000000000000000, 0x2000000000000008820a2400027e202222020000000000000000000) :=
  ⟨k 4 6 2 4 10 0x94cd729a297226fcc9cd132bee3239b0cafa2b44c77b1cc4bf1aad17f5b1cfcf2b6f74960db4f855566c267c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x80002081800400000200000000000000000, 0x20000000000000088a0a2400027e202222020000000000000000000) :=
  ⟨k 4 6 2 4 10 0xc9b34264ad264adbbce9962a6b93289fadb7ff5239b0f16c704bf187f58e0b95e6bf95964cf103⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x2081800400000200000000000000000, 0x20000000000000088a0aa400027e202222020000000000000000000) :=
  ⟨k 4 7 3 5 12 0x554afe785be482168d1b28cf2d05136cc65475216e93fdb44d4b61a8361f26ff1b20e95e76dfe360ce69a43b83e5353ecbc2619eafe7c34dd88a7f2419ad70e4647a01bd5ca73d2e6e861895130acd4535ff8db6fbce5441e93afed966aea35d791cec84b9af16bf369a154c758bc2a6b351a755933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x300081800480000200000000000000000, 0x200000000000000000000400227e202222020000000000000000000) :=
  ⟨k 4 5 2 4 11 0x54280f2db7ff7631c48a7e595ae94f0bcd6cba0cb9da07bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x4000200081800480000200000000000000000, 0x200000000000000000000410227e202222020000000000000000000) :=
  ⟨k 4 6 3 4 13 0x355cdb342e5a3bfe4c77cbc2bf0ad66c784a74d7d24e6630def910e35c5fafe590e61c0f17b5baff63e6510ed336386519ad327e89e57829bb0cb870810d7424cdbefed76586646cf3a6e653b629993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x20200081800480000200000000000000000, 0x200000000000000000400410227e202222020000000000000000000) :=
  ⟨k 4 6 2 4 10 0x7975ac375be5e73e40ac1964c936de29066b653b433f0d18d365b2e34326ca03f543e656beb80d1b9300b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x200081800480000200000000000000000, 0x200000000000000000402410227e202222020000000000000000000) :=
  ⟨k 4 7 3 4 13 0x22536c983749a6cf56cb8ad0e615ce78fb53580d03d92dbacded99ad055a0166cd978e07428adeb65b653188f94a73b76b41a4d0bcd80cd221a17ecdc198427a26d95f44fe3bb656da0c31be6ea0694c96ed61b71ba33d4ae15c53964fd5ae39c3aae14db83342730bdf756b9334f44f2eaf45b433573f0693347358d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x240081800400800200000000000000000, 0x200000000000000000000400227e2022a2020000000000000000000) :=
  ⟨k 4 6 2 4 9 0xc532e33d4bc69f250f45d2e644ad174bed32196da6eb5935d6896c776d3e49d6f5ca436b112baad16af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x200081800400800200000000000000000, 0x200000000000000000000404227e2022a2020000000000000000000) :=
  ⟨k 4 7 3 5 11 0x16b58f24a305721369ba7aa460aedaf7227b8455a6ecc6647d0af57e5f5cf32abc2b95abe2b85a55f28a6e4f70bb15561582e9f1b90d2bd55c56c301a28942bdc19b593f40f4313a21d12f1986ddaeab42e730b7431f282b758acc99e457a1b70e9b44bc67b5a3dce9ceb0da2bacd575b95f6d361fb7572cd3a715c8cb5de575cf4af6fdfafbc73e18e72cc075586dd0b58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x300081800400080200000000000000000, 0x200000000000000000000400227e2022a2820000000000000000000) :=
  ⟨k 4 5 2 4 8 0x950fee2e9cc7341d9f91dceeeb97df2f59baf9f85fe504de6ae5d57479f8c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x200081800400080200000000000000000, 0x200000000000000000000410227e2022a2820000000000000000000) :=
  ⟨k 4 7 2 5 13 0x10b41bc500d064530e41a70e85ea4b6d2e46eafa0cf6babc36a1336649b6ed6ef207e61a0d1cafb961eaa12ef458acbd5e9a85ced03e981cd864936e8441ed70a7321ea85f156b48ba07ed742a893657d369bb0cc9ba830d80701a8c5aec99c93661d9253aac36d50734e6a569a79ad016406a3279ed78f9e4398e9c218d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x200081800400000200000000000000000, 0x200000000000000000000400227e2022a28a0000000000000000000) :=
  ⟨k 4 6 3 5 12 0x193229596bdf2485c96d56495e66cf46dae37fb4d12d06f34061d00d33ac16438257114dd586eb49b9b70114f782b0aa795993dda03487879d0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x200000081800400000200000000000000000, 0x200000000000000000000420227e202222020000000000000000000) :=
  ⟨k 4 7 4 5 12 0x29938f1906e141902d2cc9b5ad69e66b64c38f52ea7c7af066436709f3e2c78556df217759e6effeb68f78dd882b052bec130647762d2f8719e147fbbe174b81d572b4d419a4df381400ad09c2d3264740f21fe309bdd250d9a4de3e370aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x81800400000200000000000000000, 0x200000000000000000020420227e202222020000000000000000000) :=
  ⟨k 4 7 3 5 15 0x42d0bc0692d63d72abfa635dbee8ba36393725a94c2f4a86dbabc26e1402c19559b331b57df3dd78c45b65f5f5459e7e801b5fa8f557e1864cc870cd7f3e33f2d36d3693429d5e4ccf9ae4322cf3ef9aa90e535b4c9def7cbc62c21ddcdadc5932679818b319937fc89ec3cfb926fe20694d06d962db25366bf9e126643fcf80226e7cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x20081800408000020000000000000000, 0x200000000000000000000400027e202222020200000000000000000) :=
  ⟨k 4 7 3 5 13 0xe5b7fca9562a47d24fd73cd8a2bb63a4280ce5224159a5949980f15ae001b8aaf301ae7c08ab5dd7eb54e40b57856404b42f131c26eca0c42c36fd762f942600df357b8bda2bb0db57ed64361acdb3d8b8b02aaf3485fe59d5b1070916510530dc18ad6daad8980d34c531fed8d62032b994d9e783a5b1483719b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x20081800400000020000000000000000, 0x200000000000000000000400027e20222a020200000000000000000) :=
  ⟨k 4 7 4 4 11 0x16fdf53659fe96fd3faf2893f7b018ea1e535cb8aedb6cf2dac3aaf079399a072a4cd61dd6a59ac367e536a1ae03659e55e4ca691cd8db7c9a7fed73e6ac6833ba21745d2cb76552e4b728e342c0775c0fd42aaf15bf5f9624d863c49b2cbc49b22f0ac4b0aac54d8a5b6d0a7c3453aa2ee915fdeda3c29c5b102a0ecb74d4d62cabca818b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x200000081800400000020000000000000000, 0x200000000000000000000402027e202222020200000000000000000) :=
  ⟨k 4 7 3 5 13 0x1f3ca0de2a46744924b02dde28cee6df6d3c5e6c0621eac7dbf40aeeb81d5f7ef3da64e78d3ef8bff20ccd975c20de28d88cf860b148bdefbcc5e65e2d70a3920cdcb5674db4f831cf21b6dceee90a8aff685e43f53613356557e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x81800400000020000000000000000, 0x200000000000000000020402027e202222020200000000000000000) :=
  ⟨k 4 7 4 5 12 0xd83e24cf23cf3dadb62a41beb2f76f9761c0c9249c268b70ba33cafc352c069509524a848c72b659ed9eec437d90a4b2e06fb70ba970c598af7ebd2da3d03a4285bb15a3c28c5e13bde9650a2be0a2cd24bd8e6db67ba82aecb92c3267e5f8ed6e07be4e0987f9bf14fe5afc52ef4a2e0759802cc1294cb68b8977365bd5d39f8eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x81800400008000000000000000000, 0x200000000000000000000400027e202222020220000000000000000) :=
  ⟨k 4 6 3 5 10 0x3654918b42fd83cade1b9dd38dd6986d9d5ab5a304ba272b7c1b0328cd6acb758bcb26ceafa29a2d4b19b6693c35acaba9ab457853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x81800400800000000000000000000, 0x200000000000000000000400027e202222028220000000000000000) :=
  ⟨k 4 6 3 5 10 0x18b77d9ed3457b75dc8ad7335c215cd314cd12fe66cb17e2833361edf536126c938437f25f190eebf5a9a0cd1980f16d1ecfa49f01fd7dda07b7dc27efb7d6fda3dcad562568cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x81800408000000000000000000000, 0x200000000000000000000400027e202222828220000000000000000) :=
  ⟨k 4 7 4 4 13 0xc53bc8c2064534635492796d6335cd375c6e3dd4af99c8d5a4ee27a4daa03314ef230a29458a799b0e898a552c384b136908b51413d148becc688eedf783b2e18bfc86bb6dda5ac3bd6294272358e64f14a6b0f1539f2993218a4337dfea2b91b47fb3c43aac061b76fc3b6d5e18d400cea9d2d5ac48ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x81800400000000000000000000000, 0x200000000000000000000400027e20222a828220000000000000000) :=
  ⟨k 4 6 4 4 8 0x69a203b0b1b6780dadf80f161f93a5a67fe52dcae23b0ee2cb46603684649355b9220fd55179b5f6a3369cf77da6fb5600eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x600081900000200000000000000000000, 0x200000000000000000000400007e000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x9da8c33ea885e4cf20a7c2ff3277cf56e314d1ee7bf30ec42c45b1781fa91a5530d0b5ae16f26a96fb1b6361badafc6796da5c2c874b55a3331ba6a8b6b9efc21953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x600081900080400000000000000000000, 0x200000000000000000000400007e000420200000000000000000000) :=
  ⟨k 4 6 4 5 13 0xb6b1e123b1659d9ef81298972509a598773d11c7ddb306b2d0f23723413ec7deee79e02e70a27ee4b3659d9cad269f731f5b11691323659dc2e799e68e34c188e9688c163⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x600081900080000000000000000000000, 0x200000000000000000000400007e000420600000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2556f2ef79aa2de5dd9224f878ab7b1247ab77a1e8c3af221a3f901790c4e5409c92dff0d6beacb3a8b598e58d61f2ab5b8d9ee39627c95ae46239cd116f7e6d7f42bb6016ecf9b87cae8f4ae5e14e86ca14aacc6db08763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x600081900040000000000000000000000, 0x200000000000000000000400007e0004a0200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x26705b471a2d625d09c702cda9dd8e178b33239adc14c3b10b28724b58e68e348610190cc763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x600081900000000000000000000000000, 0x200000000000000000000400007e0004e0200000000000000000000) :=
  ⟨k 4 7 4 5 15 0x179611412f6094e8b58cd01c40b56f1ad86c8d098cd12eab646cf1f9d5a1342c1eae889e79f26d6b1c6b2da0b0c180d1bdd91a7bf519bcd10ed6bbe9e4ae7466337abdae0c46b4cb9a24358f94b4ea6798a4f342cc73b58029add2e400e12b789d0b051a605c665bced5acc4367627a935bd5e978c274ba60931cadee0bb8b3026395bf8fb9e0392054e1d5de593d4c5998cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x400081b00100000000000000000000000, 0x200000000000000000000420007e000420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x29466c1ec5fa50684f9166e785a9c30f0553a331572e89ee0923304b97952dc83c1f513f48934d4c77ac382d3693747768b973ddd307a73d2f96e2a7395ca41ee5d0753166634cc25cb99316836fbe2b906b31de54e6741a102dd17ff082cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0xc00081b00040000000000000000000000, 0x200000000000000000000420007e000520000000000000000000000) :=
  ⟨k 4 4 3 4 6 0x282c30516fb1fc6e1540ec20b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x4000400081b00040000000000000000000000, 0x2000000000000000000004a0007e000520000000000000000000000) :=
  ⟨k 4 5 3 3 7 0x5cddee349d6c1d0bb5ee8fef819f814d3229deee59a5b90dd2d8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x400081b00040000000000000000000000, 0x2000000000000000004004a0007e000520000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x6c81d16e689f3a20e46d3e070c6d170cc3305630bb9782917b4ea5fbadd94d806376b8ac6f9b105c7016927c6863be60a47dd092add697c3acddfe922f29f225b8dc98261b8d714cd6522e8bf25e6eb6e839736cf00f28a698c3f242b22ccb64f1dc74d73980a8192774f03872c6b9ae0d14117f985be18c06856e18743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x400081b01000000000000000000000000, 0x200000000000000000000420007e000560000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x9bb542da25072aec8fa9c60a9474c50081a8e730b7365a8e0d28c16b82c06c06395f6294b7bbd4a371261030190d73e5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x400081b04000000000000000000000000, 0x200000000000000000000420007e001560000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xcd1f100ec21a24142ba1972edcc4645f0e2f15a63f1c0c31ae1138b326b1eb999ac3eafc68305b1cca0109a60b08be123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x400081b00080000000000000000000000, 0x200000000000000000000420007e005560000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x14a1790debd6b13ee044dfe05adde69a1c26995b37ce0d6b91f285eec3ee9933db9be7809dc9a0d21d502867df6defcb76033572104a4d744e99a03d5f0a0df74e6e4c840c574bb1c3203f2dd21534c78689867612ddcd00e8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x400081b00000000000000000000000000, 0x200000000000000000000420007e0055e0000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x39e08a375b064c12fbcb24116e30dee9f4b4b76f166e361a816b0268b63062f11916dee484a20c16e0c8988d864d32b2db7bfc0cba57bfc0cce56cd603359ef83d69e59bf3279e017d96d9ad8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x200400081900000600000000000000000000, 0x200000000000000000000420007e200420000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x7fa5bf31ab4dc6dcd23defc2bf93e521e344dc7dc9cbdcd21c0d474a47fbdf96f5f36ffcae94e0755d65384156c6e13104053a5eb30496d42d2992774edddf8b5d1335c53466894eee129a4c053035af925df0ee35cbb04661763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x200400081900000200400000000000000000, 0x200000000000000000000420007e200420400000000000000000000) :=
  ⟨k 4 6 2 5 9 0x4cd4e6319839662702993f52af7a94cce176f0a6c5aa6b21db44977021d31054e54291b429a1b9057ff5b2494df885acd8ee1444cd309e8d4a6e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x200400081900000200000000000000000000, 0x200000000000000000000420007e200420400400000000000000000) :=
  ⟨k 4 7 3 5 13 0x176812418d3af214e54d2fd4abf804047b79c897c0ce9ec199cf3056e61ddf6e6a279d08664fcef34561550e64a34e785ae708aa0170aba39322185970a995f51289867b5dcd466c5f667ba177986e83b0e903d0a46e3acc05dbacee6a542d20ccc28c5866affdb7dc28a341aa6964700b730c1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x420081900000200000000000000000000, 0x200000000000000000020420007e200420000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x636687dc386350eb4d9a95cad32db988d19a7dd6814cd6c6d4670dea90684b351bd831cd739e6eb5ec20420ad86db0c1cdb6364c62c3e64ae58b599b9cb689752d619c2e6342e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x400081900000200000000000000000000, 0x200000000000000000020422007e200420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xea2372b96ea2c28e97268216cd0d4299f78dae4ed5cb85719b95d29c966f8bb4cb931668b6cf7255fc2e4fd6045bcdb198dd6e57b054eafae595f0ba1745f16ca47a64473370be0d85a7dfc9b1645f9adcdcb9aa70ac47f4d66f97f054d11b6285746698668cee6de4a8dcc88b5de5e9e451cd399a39da26e4ca85337f245bbcd93f52b6b2dd34e32623be36bab70d466d8434ac8ba2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x200400081902000000000000000000000000, 0x200000000000000000000420007e200420200000000000000000000) :=
  ⟨k 4 7 3 5 17 0x3244fa95be4e1fd59ac7cf7d2ce9a8c96f243b538fb5195f6567ba332522e5342bbc952f254addc66efe5982b729e6135688bbad00ac8f623b17bb71ae394a6cf31a384a16d70ecf9259b11e0cc70a9cab6498aee4ae5d0bad5508c8ba523b90868f7f0f35ef7b808996dd2e10aec233e1a2813065528a3021d7918bab54c8b8cc371dce74270eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x200400081900002000000000000000000000, 0x200000000000000000000420007e202420200000000000000000000) :=
  ⟨k 4 7 2 4 15 0x6525bdfcf384aad54754e556f05ae3d5a53a1b980a61e175de338c86f67d32cc6e9f9729f9253f1dad8045c46cd3e3c1587210bea4cea365c2e08bb6efa649431e3236278a1729f84ee3d2864b588c52ddd280b9b92c3325b7ffed8250e570faa393c1f2614cf518571346854eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x200400081900000000000000000000000000, 0x200000000000000000000420007e202422200000000000000000000) :=
  ⟨k 4 7 2 5 11 0xf1a2bf63db31cccb19f9024cdfced233f1a5304fe6ebae5e636e1e611bc0d8b29ab5e4f946787bed33ea6f867c10351aa4abaa4c6fb547195af8623e2c32f404b3772f83301454d5d4b16140a305492e14ce6f9815f58426317eb9751812b995f70f466fb6eb2a71763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x402081900000000000000000000000000, 0x200000000000000000020420007e200420200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x29699e422bc9377bccd77bd72f408bc1f0f25239170e065c9d051a6d7a2829a5fb29ae5e0645aaf568461cd72e45e296b7da478958c598532dea50b90ad0bba118d55833009e17e6a96a94d4a17816b53fe60e55e13edb611775f64c064c15689660530b54b82572f8e53ea5aec1162ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x2400081900000000000000000000000000, 0x200000000000000000020420207e200420200000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd54215ed326e7198acd6f5f73f320acd50933779a6efb7db11b9e2d1e22fc8730af99c648f8cd8ed6b9cc21e151b507d59a951bb8519734e10e2a46b916ecf14668d319b60ce43c6e886b9cc78faf42e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x420081900000000000000000000000000, 0x200000000000000000020620207e200420200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x31a58e6946543d01ad02e544a45e8b18414c59de61bd5305cad7324af2b629ce63ab42d7295f10a6e7568335bb9ebd19c8cd6c9c6fb1fad35ac5e8fc66b7cf8f9e075e5c42e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x400081900000000000000000000000000, 0x200000000000000000020622207e200420200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x84ae446a7549f70bec698d4e3523c64a342cf5545166a134b758a3d19bed7da83166d35c8edc466ae4357208c2be2e7e05437ae4868067b63283854a364a16ecce6e97223b74cb93a2e864aa047e4c644edec6a371651665973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x600081800100004000000000000000000, 0x200000000000000000000400007e100420000000000000000000000) :=
  ⟨k 4 7 4 5 15 0xc691de68f7d11a17dd28d3d3a18164d86e4755a1455a2fb79a3dfba076e86055db8ccf743c6afba8412167f1fad40af14249e6431c9779ef5b68f4209139d0dcb01b87d2ae2cd4ddf5c2ae2cc2db0e088f190572c065368495d10bac8d3b2d53f992c69f9e2cc8d75db09a392ef4372d6b349009b69bfbed0898a74f2344b4b910877cfb2ecf20e78a359b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x600081800100080000000000000000000, 0x200000000000000000000400007e100420004000000000000000000) :=
  ⟨k 4 7 3 5 15 0x61a342490f123d55bfcf680d522b551596eff3758b18bf5b4784b1331c9a0b58ad525272cbead86b6db2d1853569b6d97d5c9775d23d370a18fc91e49c6b1785f2de3c969df3d5d5f091d0a8b23d7dddadf2a346596036eb755e6af4a6445ac79dedd04792c3e55eb91cd29caadd6afc125812cb04a6d7afa973ca76439215e2d15598e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x600081800100000010000000000000000, 0x200000000000000000000400007e100420084000000000000000000) :=
  ⟨k 4 6 2 4 11 0x768f705a54cebc27afd2c245bb4b5b570ed6e975eb5c784e374e2d616044a0b33cd7764e9e8cdf384d4d9365f09af120b3a56bd28c4b5c37ca8cc60bd78118bdd751be518f0a0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x600081800100000000000000000000000, 0x200000000000000000000400007e100420084010000000000000000) :=
  ⟨k 4 7 3 5 12 0x7ab50f15319ea6a289e7748cf650b1e2d674c0919d5ebd469449dfe01139e15972bd78118bd65281539d96eb85c168b9eebe9463b28b32dd6abf5a5dc76e17433da5bac873ad4c872ad7a8f2de680dbbda777e4d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x4000600081804080000000000000000000000, 0x200000000000000000000400007e100520000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x55138303b13b7db957c86d305b6d37e1575f814ce9a2d1ef3942e47b3494463debba6c42e2695fd1689614ea9aac1e06b9505a64431c2c25cfb3b94e7d598dea2e3170b9fa35e988e46eb7300b47fec425d8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x600081804080000000000000000000000, 0x200000000000000000400400007e100520000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x1eb56bd77c4f697e636579f2e6139a1ae1cedd2e835ebcd76b87da64674cf37c26d866e6d965c91b5b2a10f0725cc86ee44723f24db047775db5a799bcec0c92b40a7235086a6a5bc244bcaf87438562446a5b97325eaeabb84b3c0f7608ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x600081804000400000000000000000000, 0x200000000000000000000400007e1005a0000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1936c8473263c77d9bd5e811cc8898e72b05b9b48ec35a60b001f2d9ee336c9c070245bd120aee576e57be5a33b11b1c54caf6a37a600cd6e5689b2d8b81a3184f91f0cf20b6462cdb867416870348627b891b570342b9bea5b2dd2ba257f11b17570d1aa0a6cb12e907f6bce6aa492bea11bd20708b385cad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x600081804000080000000000000000000, 0x200000000000000000000400007e1005a0400000000000000000000) :=
  ⟨k 4 7 3 4 14 0x3344f0f5f75dab2bf1d68779a42f1fa1401a2d7035e550c9469d6dfec785345855729f908d0b1610f0b19b8ba558e25756453ba9ded34801a22106c94a76e5c90a776fb37e42b42275355b20a743c52498d12f09bf2abcab1c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x600081804000000000000000000000000, 0x200000000000000000000400007e1005a0480000000000000000000) :=
  ⟨k 4 7 3 5 15 0x226dab0d23b0c6b0b6a5c9d2a92de57fb8bf58f9e6e3e1e2f1f8f058fe38d63b50b5ac5362ef1079aee84d59d791a79aa3842d92c5f132587c3eacd691e15522591e39c2d960b57275f78fdfc887f932e4839c0d23a5192d355c3a100f172b9cb8e38d7f94686f9b221cd723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x600081801000004000000000000000000, 0x200000000000000000000400007e104520000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc9b2bbc5fbc1a8c50fd2d4b5e186986ef4cb6e77a3c060c322bf9650c69a2de487325d563ad300ccc26fb0abf1344aa9a2deaf40c66ce26a354d4c5604c4acb21ba71b891b6d1f25ba449b5f03a55ba1ea6285b096492489796604f26957f956bd178a24e47e9fa00c074ccc9655da1ad6aab544b5e1cefbc0198dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x600081800800004000000000000000000, 0x200000000000000000000400007e105520000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6e7d3a7a272eab1952c8a1da67b894670b0231d5255c7875ed220abd9705aa47bc8c860b0ded6e8dcfc3c6b21a15c28eb9b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x600081800200004000000000000000000, 0x200000000000000000000400007e105d20000000000000000000000) :=
  ⟨k 4 7 2 4 10 0x734b8a37b7d95006e7d562db7b91bee6336f2a600835d0d96dbfd10a6ec055a7991ee877c57a39b4e635d339b36650c6998da3d8b5b7e8708b89576d39f64e8042da6372d13a7f2cd3dcce6cc5fa75c09a9829057b66643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x600081800000004000000000000000000, 0x200000000000000000000400007e105f20000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xa9a5b4d9ad72de5d3a5f3cecb19a1bfea0570a96e3bd2a62c026ab556956c8df263b96da27d4d8e4b94c169aad2db7bbc003319775dab9fe0bfec2ed0a6c5ca97e0aef22cf00a74fe407068ee5c367801104432a7ca4342fc1432024f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x4000600081800040020000000000000000000, 0x200000000000000000000400007e104520004000000000000000000) :=
  ⟨k 4 5 2 3 9 0x4755a87990d621ac0ebd188797dfd185304bb8b344868e4bb89139a274eb77e463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x4000600081a00040000000000000000000000, 0x200000000000000000000400007e104520024000000000000000000) :=
  ⟨k 3 4 3 5 6 0x125cfda4db67a73c738349c89a87ed6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x4000600081800040000000000000000000000, 0x200000000000000000000400007e304520024000000000000000000) :=
  ⟨k 4 7 2 5 16 0x2a689e090f63fe40b21b57d66f79ab77eae5871688419aeeb97f9d3d6ee122455ba2fd34ac5c76cb3d198da2d19e29577a09d8aebcbecb5765a98b820a28c1fcc16c5659d355c6e3b519d1ec34abb5017974a04bb5e85cda8428d39865d5681cf2c562c79fe58ed42566ef4cb9eac65e981fda59ec4d18e5e8a311fe7a9ab55441534202e570715fd18f4e0b41afcb2b2ee82e6842cf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x600181800040000000000000000000000, 0x200000000000000000400400007e104520004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7481d2838b9ccdf37a70912e8503d1b2def84421ad5c29e9c0e9b6cabb057420e771d2fd5bfa2dcb95752fded2272304d1a22397ab4bf7b52cc143df36049c0d12ca59bb233026b977ce863b600e54f2b7f295e8fc846b4dc6b24479b44ef41275dd96e0a4dacb42ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x600081800040000000000000000000000, 0x200000000000000000400400017e104520004000000000000000000) :=
  ⟨k 4 7 3 5 11 0xea8b599d931e401cc6957c5af5d47190ae03a1a2a0cb74824bc04bb3e880391324e937f856d5a635badf621743e1b200f64e9ac72a3adce76442f53a01286b32dd2f9d277180e840b5d814a71da23a6812c660130c9180f3285d0c10a1e19674dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x600081801000400000000000000000000, 0x200000000000000000000400007e104560004000000000000000000) :=
  ⟨k 4 7 3 5 10 0x64da5b64db6f579e70cd26ffd0c318eaaaad11d931512e6ffb1a2381f8d8391c32d46fb1094c93bb45f09351d4c1a075a4b773cd255a39d57c31a70a2718ece6c9830327ecb710b4d86c91380c66b555f959d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x600081801000000000000000000000000, 0x200000000000000000000400007e104560404000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1c9ecc5fb58235c5607509cb9b5c160344e0b0d46334b6bd782fb2c7ea7a28ce9f660f05cf8a0225a8f065b58f2e280488f36d5e34dbf040e168d0138312f860991d9f5965a4d986ca27c1e94dd62f7e6de1926deafcdae2894fd317bf1875592fac909f05b560e724a04d4f4c66c548026a9676dd19ab4cc80fd4c162319aa20674d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x600081800200400000000000000000000, 0x200000000000000000000400007e105560004000000000000000000) :=
  ⟨k 4 7 2 5 10 0x8d15cd039d31c893d1d6df736f19019d3a1826084f9cb3006090074d16c11b2298b772f8a4ad2d21da2c7c151ec4b7a60eab85ba7a2b5a8df3a1c289e21698d371b3922005a092c9a2449e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x600081800000400000000000000000000, 0x200000000000000000000400007e105760004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2f275df307953b536757b222d63d81a74a2c3a6ab576c57aac8da0d3ae4394b3fa2ab95ab4e6ac99376fbecd22f6f886b4ea63973d1bb2a2e5d5763062361b472fc65734c869e0e5c5be755da96dea33321cd3d32e7c9d48675223ce649e1d56891086db44f87abd89aed2165f16798ade68664f4df36485a3972f06232e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x600081800010000000000000000000000, 0x200000000000000000000400007e105560404000000000000000000) :=
  ⟨k 4 6 3 5 9 0xa6823257903d0dcbcda178b2322c12fd4ab4b3aad123e85396e2c1a6190390da563a7781d5647d46eec80ab0795321b1385cb547b952abb503edba307953218d0591975dace85cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x600081800000040000000000000000000, 0x200000000000000000000400007e105570404000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1692a5a882e62b6dca9d582c66e9ad3e47820ab897a376f23c0de8ab8247ebac23953abca22e8d382d76e0e198da3977cdb6caae6b47bc8cb7a3dc11e0500b12e768f139ea15c0b89b63e1b5c4d4ee6f9f3e4ba2e674c86bb40fdceb7dbce86b4b814d8b0c80d4efb4058f3aae5469dac5f200f71ac4cb9e9abd5488e588f06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x600081800000000000000000000000000, 0x200000000000000000000400007e105570444000000000000000000) :=
  ⟨k 4 7 3 4 11 0x10b7876676c8dab25c38642b02e13a7d9c528dfab1495fdf827c17c9849b38c80c4607fa40e55fd3d5a8e05cd125be64fd0227ea8cb6c963f6d7603a182f40ffd56d5ad657d65b804f5dfcda45b39a8e1609ab65a380d13c100c26df7a3d50a6a806d59d384ab88f64e025b9502985f64ebb4a9c163367b98d919d7aa6ad068574efb591ddbd16ede3ce46a321b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x410081840000000000000000000000000, 0x200000000000000000000420007e100420000000000000000000000) :=
  ⟨k 4 5 4 4 8 0x1322772e82c6936befc1ab74a9f8879dbf7434de824fc52582a7410373bc8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x410081804200000000000000000000000, 0x200000000000000000000420007e140420000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x315c93368ee44beb98cd0e216a1f6aad2e19fc316a314481cd079992e56e91c847fad9a6a100e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x430081804000000000000000000000000, 0x200000000000000000000420007e140620000000000000000000000) :=
  ⟨k 4 5 2 5 10 0xe5f3b648b0bc66edffdd6ff3f00cf831a166941b8ff9ae46d93083⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x20410081804000000000000000000000000, 0x200000000000000000000422007e140620000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x2d2ee6755bc55b4471fd59a56bf1b647bd977670dd23dcb967db3c39823dcb8b4d460f01be89d46eb5cf0221cad7248c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x410081804000000000000000000000000, 0x200000000000000000002422007e140620000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1540996da80c7995a28c66a876fc3a1b2d90dba151c9244476572a1a562bd7d1db2846341893356531dad80e5e8117036f771c882fa3a0126c94efc17817e0d41f8da6d07ef0972745f160b73894cbc7a570e14898108d254e516bce19009227e25516d378b218f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x410081800200000000000000000000000, 0x200000000000000000000420007e144420000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1f5a44c48ebccd2209e2306671dea5f7df851f537c92ceb8a448bcd6bc4095921fab9f55ba6b9edc0e70b77b9e25a165b593778724f42d54c705e2ee689b2439a0fd240b68972e18d961219be6ecca39d3366e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x410081800080000000000000000000000, 0x200000000000000000000420007e144620000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x3a50af6d9ebdc10a21c8624dd28404ab40acf7ef4790c79fe798b4fcfe4e9e05aecfaf912e04f4c26af72023b2ccbadbd93a7ca82cf366970e10e878c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x410081a01000000000000000000000000, 0x200000000000000000000420007e1446a0000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x10a04b3f1a3a0ccc2d964371c249e1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x410081801000000000000000000000000, 0x200000000000000000000420007e3446a0000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5b6b3e28f09b99467a76cad70e5173cdd2b5d84b372eb28ddcf20dcfd3e9a2ce9d99bc78cb76b25a2e0f65ae7ed70d79aed5e5a76b86eb93a2ed5da55beced705d1643b2d16b9f640c5765ab5c49b8e33a233318ad56a0e972ee7f166ccb6dc77b9c814fea77c19f17c8d26ab91b87ce0c572571c16bcdd6e874c549fea3cd16b50cb76397536bbf1522ab674d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x410081800000000000000000000000000, 0x200000000000000000000420007e1456a0000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2d44f83fd37cb2f5227f1ee31489fc79959e43e512eec6dae3b3ed690dfe767e4df53670567e8c8b5db0a0e27181305160b46e2a8dd12f4c55c745ce4411dc0937602db7ce0e86ccc65cd06a720f7ccb08680d8cb0360f40658f16ba5b43d7d3e92e48e8b92c948a851e65a260f0cc1f20863ccd965c327f9c7804c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x20000400081a00000080000000000000000000, 0x200000000000000000000421007e100420000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x5ad67397ced2f93190e7217b8e140681731208ee3c085924c27701bc35398d3fcb1f1009cc6843a9ba5f06a34cb1dd3c5b912a159487169942f2d2b49c29b705a15873fce0b3e856600684cd3e38113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x80400081a00000080000000000000000000, 0x200000000000000002000421007e100420000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2abcb491dc68b9fc3f4de66f366178676782d5e25aaf1dcf9c90c0685b65b3a4c883922d8f6db450cc0213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x400081a00000080000000000000000000, 0x200000000000000002008421007e100420000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x505b2c095b5cbe2e58d70579d562e721a17d36ce0350f61f26f8e5cb690dc70bdc125e785ba4b6b805a8a1633bfc8d7937268d5739f66d00f6a071aa2c8684c72010bfe42b0f3ce1e84ec2f384027733ded4ef65a1212ab44c61ea09387a80a63cc529a5ecf008590e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x20000400281800000080000000000000000000, 0x200000000000000000000421007e300420000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x91f0fcca9c135592e11d3c0c4e668ae52eb02e168a985a3a7810bbdb7781f7b43ba16e374957afd192adb5c5c2b1d064dafc43919c219f15d66905a35d1eb36abfc8de94b5a3102a8cf50744a3eacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x400281800000080000000000000000000, 0x200000000000000002000421007e300420000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x21275c096407f8955523b8d76b831a164943d88a305a8006f530fee2fce8434ee6b4ebdc637dc540da3e4ba5bb5956637879368f5bf4af8beafdcd90870cef6d1fed695fc3d4afcefe9827f4eabb3ec9426cfb7fa1f9c867c4430182df3c2b0fc9a1fd22ea99671cc872545e8e36a1ee79500d2bd07937cf868b8ef0443acccd238a8d66b6ca0b2ac3bbb7e0b3d690baad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x400081800000280000000000000000000, 0x200000000000000000000421027e300420000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x2d551e81c6e0a3f466a579aa9c87ea49352ad899882556a911eb85041a66b62f825560b4a884d986715f6f46df321e8f5606c33bca1e54e5a2ef78620db6d114fe1daf0472cd4dbd1473d5866434ac068a6bd5a1e8b70691bc6deacab3ca37ea21546a8dc9387a2cb6dbfccf559563340b9ac930b6e6d941306605855e8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x200400081800000080000000000000000000, 0x200000000000000000000421027e300420200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ab0a13d5439526b85bbe3b98d86ec7a17b1f0d43d088df81cdd5a84e6bd094e4b5c957958678ddb68d129e2d55bf619aed423139b8571b5f6f3381ac4867397a43723a573454eeb29b6b42f26eed71cbaf550894c46458a6325443c6ab21ae5eb692477755a1f5b6aa4909ea6ef2ad884349b33771b65953101b054c876b5bbd1e1f42bdd2a5421233c1f8254f856d0aee4eb750f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x420081800000080000000000000000000, 0x200000000000000000020421027e300420200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x54d43aae1e45c5ee5051f475fc46beb687a0298b305a8455a92bd2fa054ff217fbbf73a129f972a53bafe2c59bc29072269a2da1bb519e50a6813145bf70abb2eac29f8d9477ba5e87c7c821aa9b2e6fa085baf5e9463e56ff14ffaf42c06b0dba9af32bcd1f1655815167359bb1e84c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x402081800000080000000000000000000, 0x200000000000000000020423027e300420200000000000000000000) :=
  ⟨k 4 7 3 5 13 0xbdbe76db337997bb2213b9395b187c54cdf3f0845608745aa4d5d2e4d1a833a6c4da6d5216b916e035078cab9ae54e6aa50b63c2aebc1e92fd3f3c77a8ce134b58ff24ef9ce5685087d5c2688296322f18af5b375ce68f0a11fab2216799ebca99942e54beff4fce2bedc3bd10a69530f227644414c4743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x400081800000080000000000000000000, 0x200000000000000000020423227e300420200000000000000000000) :=
  ⟨k 4 6 4 4 13 0x23377f9ef6cdffb639f9eaf77e4e866ca95034821e6b9a757da3f27aba771147bda9585ecd669f33f1f8d9a5d6334f1e3f4a7f8ac38e7cca2fab25f3d5f68a8f342cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x20000400081a00000004000000000000000000, 0x200000000000000000000421007e100420080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x21a9de1245e68df7d782d3069eaf191f0c1486d773662bd5ecb30e411699b3c9409e477a8c73197325c3ee9480260e4748b891b3aee8cde44129198dabbcedfa405e13b7ad60a34d222cd479779148ed2c359b7de95cb12f0b05a99ae6c348b4b4cb0cb6f9c085ffc03ceae96d7760632afb3d345bf00270b85239c8be419dce6cd663a5a87763570ead0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x20000400081802200004000000000000000000, 0x200000000000000000000421007e300420080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x5e689768d729a0ba3a21ad8b29b6152b48ccbf48ebfb448a33b0834b4441d73499d0673648d760586cdd4e6cb24516cb4586ce8881690b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x20000400081802000004000000000000000000, 0x200000000000000000000421007e300620080000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6077298f41990adf6fe42b86796180c66b928baee850df89b3adb3535c290b9509bccba61d8a2fe6e5e549af44150495c0c15c359b87d8c068cc939462122e32a96e69c9af6a37b6d3a6841580c9fb87a3946322b20a623f5b834d463eece564a2934db99edbcb1e31b0a72b5cb88f120c734382bbaffa042d7361326cd09658b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x20000400081800200006000000000000000000, 0x200000000000000000000421007e302420080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x19446fd3a2c4e879ae634ed6da98d76cb3748f3c123c5e917ca95a3436483a6c5bcd02fa5aeddaf4b27e3dccabb5be712f290b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x20000400081800200004000000000000000000, 0x200000000000000000000421007e302420082000000000000000000) :=
  ⟨k 4 7 3 5 14 0x5656b9254f93879560c78c923d0b3dc8f596f0216bb6c2ae1e63609b1e7b4599166ac7ad647dd3c09f8e0a9aca33549d18b91aa950710b8668b1f792db8dfc6831e366bf1f1890bb5a0521698fb53a78938110655dda1d7422d0102b64d664685f333db271cad687bcd1e71ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x20000400081800000006000000000000000000, 0x200000000000000000000421007e302620080000000000000000000) :=
  ⟨k 4 6 3 4 13 0x11355fdbe79c7bcde3c576b41e2c3f3da7cfc36cd149fe405952f2492fff1e0b4d95cca68f761f8c9245a59560b4af0201b399ae0492e26dd1bee410d3610c0688fc6d9e21e70d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x20000400081800000004000000000000000000, 0x200000000000000000000421007e302620082000000000000000000) :=
  ⟨k 4 7 3 4 11 0x12f1e140986dd71f8b62e66e37ba5bc7be2b5c7c7142ca9e3e2c472b0b2330e9865d0160b4a9d8e33e524034d3255dcaba10070cd7284a2f201b4433b2db19c2f063332d869b79029e6ec7b372ac0aeb31be5c4f8f8d193f08abe2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x1000c00081800000004000000000000000000, 0x200000000000000002000421007e100420080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2b260069a7b844867d5c8c2f38cd02eb38407a12c6635b919dae1bd882ff3a916fe9eac0855dac9f0b1271b5088c9f4ac7fb64ec4ddc87978b1e8b77eef23127e9d293d29a6a104923aee896ab85c336aed5aa1baad425801973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x1000402081800000004000000000000000000, 0x2000000000000000020004a1007e100420080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x24e97fc810068023956992e1508fd9727a4fb373b7a673404b1b8736cbc1e3645dc949449e1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x1200400081800000004000000000000000000, 0x2000000000000000020004a1207e100420080000000000000000000) :=
  ⟨k 4 6 3 4 11 0x5b7cb887af82f7b8582965985329b87bdd278231950e6a110b55da86f8c9ec77ded64e8484e4bc1ab46ef8c1fa3628b9c6d89bede2829e937a6a993f660bb1a66dbb1ceef41b1de0b2e01643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x1002400081800000004000000000000000000, 0x2000000000000000020204a1207e100420080000000000000000000) :=
  ⟨k 4 5 2 4 9 0xb49823e66dbfebb41066bd38a0130c52e4c9a0443ccb5fd50cc490b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x1000400081800000004000000000000000000, 0x2000000000000000020206a1207e100420080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x550a5580deb34082b9f7d5cbc4391924a6cf390d3428c6041242c14587dc8028b080d3330a8db6485baa37b06382e4b45b0de13aa85e0d82cf98d49fe9f4853c1fe0f61f66498a6537a981126c71cf096beb616925d2fe58abb7b37d9d170cc863ccb6f548c1ad34aa19b93b9a7cc66bd7b10a15c784491da5864350b21893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x400081a00000004000000000000000000, 0x200000000000000002100421007e100420080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3b6fbd95ed426834abecb2d30558d3b1b3966614e5cc8f9cadc23975e46da232fc90b1e7261b9f095f68eec243029b1689318f0928590f6684dfce937a75b778e591c06a946ea92af1972c6c3007935683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x400281800000004000000000000000000, 0x200000000000000002100421007e300420080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x5cf50f73ef91b5cf1ad7695fa5fd2e59f732e56c94e5e6b0eadd375c738db35ccb44bd28f82f410ca6c15e7c35683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x400081800200004000000000000000000, 0x200000000000000002100421027e300420080000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1792bd69199afccf494d42db9ba85745258aa0dbeee4cdba179733618e7bcdbe78e37fbdaeeab37d9ce40b69ef3c76bdf32180f069131cb77f5b0ca272b5bb80c88838a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x400081800000004000000000000000000, 0x200000000000000002100421027e300620080000000000000000000) :=
  ⟨k 4 7 5 4 13 0xf5be7bbcc9d40894db255f023250cef6f9fe74a7aa34e4c372ae4303ead0261157f2eeb3222e56f9d96ef9a517279cde9a85f9c0bcbeaff2edc297992dd6fbd674e6119ded1a783747f7367b95742da660860395a5b8cb40e42e6bb42bd13a927d38ddc8935e3261c6d9e85d1665eae041399af7790b39a6392db2942ad5be7d9b9d81d30cc69ecd73f17a7f902c877bd36edc4180e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x80400081a00000000200000000000000000, 0x200000000000000000000421007e100420084000000000000000000) :=
  ⟨k 4 6 2 3 10 0x6a156f88b99f16adc6b5016cf2223382ff3e5cfb99d52b5f0c73b78edf2e334bf783b5a7df8645a24ce6fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x80400081804000000200000000000000000, 0x200000000000000000000421007e300420084000000000000000000) :=
  ⟨k 4 6 2 5 9 0x12829176901cdf4691c0f1cd29fe7cef348bb560b2722f8756ead4ec85dbd0f54979b87609bcdc6f74340032e6ebe722b2e3dccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x80400081800000000200000000000000000, 0x200000000000000000000421007e304420084000000000000000000) :=
  ⟨k 4 7 3 4 12 0x72e4d21d53a91e66c1153c2c66a66c829b6dd1749401816bb642e7ca4755966cbcfa529f52ed1ee6598da6c2d1a253f481595d00d23a6b5a160a2bd36e67d014dd97bd338d1b7d003c489d4074324ea70cbaa2e78c775a93b136d3af1ddcbc4069b23b970e990fb2bcdb6c5557c1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x80400081a00000000000000000000000000, 0x200000000000000000000421007e100420084200000000000000000) :=
  ⟨k 4 6 3 5 12 0x85a67b5a0a9c5e785e28b1eb5d5e36db208be1a1098cf58fc4d980418e161719d059569b4ce34ce6c1f696a0049a1f0d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x80400081800000200000000000000000000, 0x200000000000000000000421007e300420084200000000000000000) :=
  ⟨k 4 7 4 5 14 0x16d3a5dab02d9a6c038f106eb4cbd4eac97f902def8432f94a86ab46ace9b966b40a1855dc6517a0d95961bb4a99a81685b5c64abfb5479b13990e72026b4fb923fad32e8b19a6001b35db15956c964a16db4ab5db6405dbf68f2219634dd3aa5525af3c4d8c943e8bbc99ff2b5d90f364d971ee7340a7285d1665d56e4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x80400081800200000000000000000000000, 0x200000000000000000000421007e300420284200000000000000000) :=
  ⟨k 4 7 3 5 13 0x114ae677dba5f4af80e9f56e61baedeaef6f551c00d719f3e1bc27a8af4a733366c5b6d3ae8df85e679ead9722c67750ddb69118e67d5a5de71867510c8bae59d7d4b960d780b8de1b9ed4a7d484e46c9d498c09c10b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x80400081800000000000000000000000000, 0x200000000000000000000421007e300620284200000000000000000) :=
  ⟨k 4 7 3 5 11 0x14d8542eb2158cef3aa6f6e374a00ebb8df646f734ae65e339a35d6f6db65957baf811719463294d0a9a6db5082a8b93cd42bcbf1bb3ab54f82ae337c6e587a437ba406558cd23c84263ddebf56a53f3f2f55d70d0b29a334ab418f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x400081804000000000000000000000000, 0x200000000000000000008421007e100420084000000000000000000) :=
  ⟨k 4 7 4 4 11 0x94211a5c122f3c59a10edfacdd094f8bd48ee4bd8e09321f962345546ab50b726ab4668f71217087997afa3639fb341fad12e5c1af1ebd0f84b17665948f33edd0725a2d8e7adfcb08e694c933de5646fb4c6b42e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x500081800000000000000000000000000, 0x200000000000000000008421007e104420084000000000000000000) :=
  ⟨k 4 5 3 5 8 0x7e70b8977cc973348bcb2aeb37abfb36305b85d47f9f2cc63350f848b6b491ec0bf4e172e6a2cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x100400081800000000000000000000000000, 0x200000000000000000008431007e104420084000000000000000000) :=
  ⟨k 4 6 3 5 8 0x267a98b8cd6ad5a4b84ba8fd3879e229ccb998d33d40a07982e6b9c0f451d9609b7fd768bd9698d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x400081800000000000000000000000000, 0x200000000000000000018431007e104420084000000000000000000) :=
  ⟨k 4 7 4 5 13 0x59d7e5a50f04cbc5da5578bc2da70970b6f359a59f7e7b3b1aa50fc5e5c2890eda08189ba8ce2ef67f231d56f5753c7a8e16c29fd3d923d81765c285705ba72a6abedd07e424c2e56e4e8becf42c97a0029c7a660b8cc64b3785b0d93c776ac66b17a9b75d4c5f1b7648ee059250b59b672e674ecba89f665dfc892a3248934e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x4000050081800200000000000000000000000, 0x200000000000000000000440007e000420000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x6abb66bcadb24334bc49fab9791a2788d226236fbe1cd064ccd5cf7b66bfd0f9d0c08d293723bd7b8c39c0d12d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x20000050081800200004000000000000000000, 0x200000000000000000400440007e000420000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x425960ba563349a57b62b51ce56690e625e28923651218cf2246b4d6e3390ecc29e6ddfff8612beade6a5ef352f19a35e46c668504d62e74e78d63973d2b6e5d63fd6219ae79f06b0a8da95e0c8bfcbb709a9534ff391f5da8575e2d9e6e5973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x20000050081800200000000000000000000000, 0x200000000000000000400440007e000420004000000000000000000) :=
  ⟨k 4 7 2 4 11 0x6b7cc45fee58bf49baf4c976bc78684f122f958334d24b264c179ba542eccdcbca6094c8b2460c8d4ae548fd648cc9e349eac8ba4dcaf06c4c73273c8d05254a97efab8e1a609b7f5eb9ebe47eccd39932605acd39445e65fbb92477cc0b1de973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x50081800a00000000000000000000000, 0x200000000000000002400440007e000420000000000000000000000) :=
  ⟨l0 3 2 4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x250081800200000000000000000000000, 0x200000000000000002400440007e000c20000000000000000000000) :=
  ⟨k 4 4 2 3 6 0x268777e7a72838fde89eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x50081800200000000000000000000000, 0x200000000000000002400460007e000c20000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1a50e6972755d35a743cc1193be68985cadcbc747e42b8da67253a425531b8dcbf5ad4be3306ac8fc4270a0b13453eea013958c74a69f76260ec844f19faf082cc9fab2d77e1a46482f10be29c674dc996f4cec43cb5742739ea82be70326741cbb1c7679eb11a1df06aedf2eb7dcd72c4f95b93c5b73439a5683266693ca1709a6372ca6df3c1b0c76ef588dc7c256ec41893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x50081a00000004000000000000000000, 0x200000000000000000000440007e000620000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x79bd7c037fa562f5e6095d99252be1e2178670256459a6cfa4ba8e74eca131911739cf728f39868680818cb6c082d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x50081a00000000000000000000000000, 0x200000000000000000000440007e000620004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x31c551e67e8d3f99aee54ce8674fb2ec3aef582536c159e85e25dfc28223a7f9dac864995b4cd550b6576256652fa66d473cd2ec19a95999e66976533a1d83e7c3c416f955a8e25e32a68cd314ce1a3e5372fc78cb7121cbb129cbbdeb2dd78299bad05af59a486d4c8b15ca81a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x50081802000000000000000000000000, 0x200000000000000000000440007e200620000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3141a098cd365a1322ed92173a2edbbc8b24964669174e6742198c8bb642a6342e7472e99aed72f8350bbd653576b97c309a208b6a6691129349d7b2d4b02c126e6b84dcbc8d12b3c9304dae174f844acb3a64385d3cebbd705e65dbc518d4cc774a104cc26856137260b52f853097a97f421e0d349d66106e902c93490a72f8e7913d91d64b978918c7fae962f8aef22e86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x250081800000000000000000000000000, 0x200000000000000000000440007e202620000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd6d1c1b3951c6d9e99a26ca0b2192d37b3a29d63973c97af6274721c3426192a63d5ae6cbe8a54d56f70feba61a2c0e0b23e28b438e7f0e868584d42e4a85d0a69f0d420df5432f828eeb6d5d9bd6c4cb305a8cd35bf0eeeb5ebc9ac9c1dab81eaccba81ac2a872365bb832ebb543f7a1e5376a0ebe49bb7af3a66350efc5188c1b3c19aee382c1b3dc58f410c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x50081800000000000000000000000000, 0x200000000000000000000460007e202620000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1d36724f976027e1d9748f05e2e243cc9971cb8e8ef4c4fc7ea0f832e9342b8a626a375a47b97c3edd6a1e4da385313c268bccf1febd11308a8fe30cf00c853138aba687e34ad15cbd04572f409989e89334773f8c6b4260b125f2b70945b2b936cf0c5a158d50d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x20010040081800000004000000000000000000, 0x200000000000000000000441007e000420000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x4b95e03df4ac37876a6fb8ff2f1a0dd3c14eb03b8d464b99bd08fc0b2888b42633489ef4cd24c99d60d880b6cf013ccd73cf9d5a17798382df1f5e29d8211655f2df16240f771227d796ec150988c2d62c9c81fe91c058672a4b7f994f5855d629d3e975645b569946cfa05f7bcbf675a64ab2ca17797db91af74f755c8fdee23db967c3191776859973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x10240081800000004000000000000000000, 0x200000000000000002000441007e000420000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x557496ad74af4bdfa006935ef0e7448592da2ccd6fed406f59643925973c9af79a6ab1674f616b72f15e6646aeaba0957c0648cc1702c3d729422f302c88f9ccc97e944c65ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x12040081800000004000000000000000000, 0x200000000000000002000461007e000420000000000000000000000) :=
  ⟨k 4 2 2 3 2 0x1abab03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x10060081800000004000000000000000000, 0x200000000000000002000661007e000420000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xf5a7c9c80c46b9133aae82c53b5dbc8b35af7d562ac29e8d6bc28390a0b4b34160b4b32132a9cbaad36aec00d10a1f3fad1681f440da6d296759463625ece88e780f46adedc73c29ddf74b43576992b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x10040081800000004000000000000000000, 0x200000000000000002000663007e000420000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x7f2e44ac6fa17f05be1488e4d2f6ae1753045c0a701f6955edba23eb6b370a73d29b560b9e87d9f4ab82febada434b996dc014ed7a85fd6c31c8f8d5c6d6a2a82feb7581bd6038da07a2fbd290fada47872140f45f5c6d4ad099a4b9910b207222af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x240081800000404000000000000000000, 0x200000000000000000001441007e000420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x64d404765f27ac556817b01abdd17af8b45a87970df7d9b191026e176ac37b3c34f7048d2bcd6b552da879707b769bc5c4c2474cd2d7913d195f5efa3f2dd1a85a118773576bd60366669639a7c969e54668f41e03a177d1a0ab968957bcbb12bd19e7abbcdc1d8dabb5a00c77ca013ccd4d463745d8f95d4cb9e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x40081802000404000000000000000000, 0x200000000000000000001461007e000420000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x2c84dce7e9ea68ed6cac16972dec5717ce582f4c8bf5a5bba84784b09b5b7797bb01e4751982c34af06b095a5b7a8f585333653aedcbefbc34f53d19659b82edc0733ce743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x42081800000404000000000000000000, 0x200000000000000000001461007e002420000000000000000000000) :=
  ⟨k 4 5 3 4 7 0xc1a075e7df1b578ca44d2b0511242fd22c2af47f9653a68bd673579b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x40081800000604000000000000000000, 0x200000000000000000001461207e002420000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x6940f94625e55e25d5a6ef3ba57789ac47a695b56fb4b31f70be966ce7f792dfae485695f252f11a334b8d8190ec00cd287a2d0501b5654d922e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x40081800000406000000000000000000, 0x200000000000000000001461207e002420200000000000000000000) :=
  ⟨k 4 6 2 4 11 0x13284542b0dd2f354bc99b6518979a856ec42caa1b572ad352b4125aad8611db86b6878ad94ae068fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x40081800000404000000000000000000, 0x200000000000000000001461207e002420202000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3f284f38b233a1c9f79280d95aee85a37ca148f2727b4dd648039695b57892beb9f5de435e95916536c6fb485ef4769560c06f3626b56c37821615c8d09b9cdf6c9d11fd913570a2c42caa872a87c0c16a11fc246aaed75572eb9bed91dedca57746316d5b2d03ba89685a6deeed795695893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x40481802000004000000000000000000, 0x200000000000000000001441007e000420400000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2696dea0535c8776e33709a41067350e147a01de74eb85743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x40481800000004000000000000000000, 0x200000000000000000001441007e002420400000000000000000000) :=
  ⟨k 4 7 3 4 12 0x557a4c9a70e820b01f96a6bbb0f3c125ef358aef4a11e0a820f0580f148f6cf57e595729801dc2f07af461d74af528cf1e5816335682f26f3352905299e791f2c97e2a315d603fbe368aef0880326157c9a1ddb9758820c56fb8569587f61bc72f71cd3a5a913cdd4ebd82c85116bb4ea47759e50ef4892aeadf77bfe057d5d0dab34a34128e9893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x400000000040081800000014000000000000000000, 0x200000000000000000001441047e000420400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x296b8d4271b4ebbbef5e6fb148f427193ac836f7d29bea3c260297497be290649d03e5ee5cdf51e154b7bf16abe839674b696d1d49eb8a62ce9ba69680dd829722567937fc281393a1d2d52d0b5dae49796d23dc9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x40081800000014000000000000000000, 0x200000000000040000001441047e000420400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7a81feb3dee9ab2e6ab51710693715ebd50a6c59648f3231306e347b65623fed3acc854ee7a2b14958aa974b78a86e485b6408b8d514fb6290659ecb51d3327eda38ed52c2975b5dac421cb319b47a8ea4aa1972e6fa86a483ec85362db3497bc887582d32654c556bb53550390b6b9629d21a570980a5aae3ff2837bd59728685873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x40081800000004010000000000000000, 0x200000000000000000001441047e000420410000000000000000000) :=
  ⟨k 4 7 2 5 12 0xf35826509e2f9db254d32c59ad1d4859d260b2ac6695176e46e556f43952eb19a54ea6d5c26fbbd4d4a55850cb986519243c51c85307f06ad2b24a1e2934e237ca58edf14342c3bdcd5bca8447422e9bef1b1722ef8800b7df4be816df1c14533a156ca2c3af645ccb7a0b159532d03c37be0d334c0727e97ae3df8a10fc8e6f8a1a17a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x10000040081800000004400000000000000000, 0x200000000000000000001441047e000420410010000000000000000) :=
  ⟨k 4 7 2 5 12 0x356a5f43ab99779a55e59dc3ae92f365996506b96c59d36be52642fd2c27ec73a9036b357227117231229ebf572ce981669ea4a5aaeb3ae5cde697e1db2cdf2d7a318b2acd22014e35e74dd5af17ef17e3d5a3344895c0c96880bc015752b82c76c117349b8aa57ddc8df77378b92f86a51674f038ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x40081800000004400000000000000000, 0x200000000000000001001441047e000420410010000000000000000) :=
  ⟨k 4 7 4 5 13 0x5fb474a221d11371d7af6f8cf7321b5dceb2cede64e54e9aedfbe2b6af15786f996d6ef8201c96cb2c2a08fd3012b628a02cb221db8fca8e6ce997334e8d22f9beaeec1e6a5e2c24fb16bccd6b1f2c3a655ae716957fb986493fb437d8b7b9a5621109bb5d76e26d2bd1b038afd25cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x40081800000004000000000000000000, 0x200000000000000000001441047e000420410410000000000000000) :=
  ⟨k 4 6 4 5 11 0x176a1e84b502e93935ab3dac4d08cb528d7b10eb7cb5e0474d1287b2db2694105c51910beac6fb2dc8fb9594d21a05dd65360645e2baa5ff9a19d5d6eb40eba9973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x40081800001600000000000000000000, 0x200000000000000000000441007e000420004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x5ab5c4f877526f25894a92e6789d15de49b9be6aacbef35e9f7a5306036adf2f95e65cc13d94bf0ba8e6779ee357666170a6096e6cb596fdfa0677d951ba893d6130195724⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x200040081800001200000000000000000000, 0x200000000000000000000441007e000420404000000000000000000) :=
  ⟨k 4 6 3 4 11 0x166e66f874ee6857aae16c976a326b36cb6aa8bdd91fcb3549c9e66903d440c876cb40f49b24c2beac2993d1a57d153adbc352691fe7991b8014d26a568375a34b78e6ebad0166b547830ce1cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x40081800001200000000000000000000, 0x200000000000000000020441007e000420404000000000000000000) :=
  ⟨k 4 7 2 4 11 0x1895bf0e80b3beb42f11b74d2b64c13475ce2698d4da4dfe095ad60e970ab783a5e132e6c92ef0b649957171964be4c9da853ae657d2bed73467675ba0ca9ab8311a9693447679bd77d50a643be9a4781f83042f0ee83162cd2ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x40181802001000000000000000000000, 0x200000000000000000000441007e000420204000000000000000000) :=
  ⟨k 4 7 2 5 12 0x18b6f7ae368afbd0c6bba3ba65b40e4a235cc1712d1aac84ad4ad6ed50cab4b4cd77754ac9b6589bd00a6a42caa11e2bf78cd97eeb46035ae9269e67790a70b48be52771ae8577cdd1a899a5311c4daee47f39a31d22d96eb2dcf00663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x40081802001000000000000000000000, 0x200000000000000000000441017e000420204000000000000000000) :=
  ⟨k 4 7 3 4 14 0xed19bccdb80b6bba650b9821d8b70a6ab7416f83683b3b2d76bd7249bee180d72bca57a6d2132cd6d41df0e988f15280f77a3226d7753da6a33b198d4a03a5379aa1d6a173a20ca96b4290b9d1ebd0bc118168bcd14a17d2c2b61b256b769062965c8d3dec87ce95cbaad1b9a8711ae788599d319b0374b5a7ac46d77e24c8dfa595614e7275c7255e9e6ba7d96a59674f26e85e2c3a6bcd1b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x40081800201400000000000000000000, 0x200000000000000000000441007e002420204000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2526ee36bbc8eae16a9fa09799baf8cb6a7096fdebcead296b70e94ba4852c46ca95ca93965fd4c64df69ccef83018d379b227375f10eb406a592d0388d1b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x40081800201000000000000000000000, 0x200000000000000000000441007e002420604000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2e4af29ab583b6ed6d72d7815b6613cdc0724f5bed9209b34a1a0e96960823aa11e0acd3ae2014a2966af43543ae6bb6bb88d2d6b29af7a02cd0d2a4605daf5f21f2640bd04137c9280f36ae609894811e9634c66e0049bade158cd5e1569ec9327a32525d2e26dd61480c42d6a5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x40081800003000000000000000000000, 0x200000000000000000000441007e002620204000000000000000000) :=
  ⟨k 4 7 3 5 12 0x445355ae46b450e9f9d8bf240e0a95c92de695be29b0d6ae3431bcd92d2cab25a2725a27f17403d1bc5a525966a80e3992ed44f108b0ce9b5437da17984ad89ae45bc9ee34e8230aeca274ada9a133482f8dd6eff1aeb429e875b9cc478a95c801b66efba415c14a9a326e2325a17b2e8d2aeb92c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x40081800801000000000000000000000, 0x200000000000000000000441007e002622204000000000000000000) :=
  ⟨k 4 6 3 5 14 0x13371815e33a326e0ba74abae964f795af76c9725aa3755bd9264ea869acef325cd2b597ec2b64a372526683c0b9d26120a9a962731acba36cd0f2f2685f25e429763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x40081800001000000000000000000000, 0x200000000000000000000441007e002e22204000000000000000000) :=
  ⟨k 4 7 3 4 15 0x1a6431752a394d6a1cd1bd2aabcec4e4bc54af3b176a7969b4964f6485e75f8b7cbadd19df860d4fe2518df53817e061a57bc702ebc8326c4d72618baed13d816f78f6a70305aa5c342629e262e54c470af95389c96c803d13dfc58cdda61e792e93e5b91d8c4c11a694e9229426c3500a49648298a7829684c731985bd5c892fcbc6c4c6963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x240081800100400000000000000000000, 0x200000000000000000000441007e000421004000000000000000000) :=
  ⟨k 4 7 3 5 13 0xecf52adea6a649a2b2e4b5abbf345eb2dad5c53ad4a667b70ba2441b727a5a6c87b4cd2b7c2c04bc69f25af164b77a0940926a7a34514a72c6ba5aac552fa3d89c5a24bccb6da7c8843aaecbd6fcf66a81ac9fbadc92f5c89e8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x240081800000600000000000000000000, 0x200000000000000000000441007e000521004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2cee932d0469a160c8519244e8b579d51244e245cd8779ca2ee796aec7cb48fab44645db9b64c4b2ee8b5609fda31fea4f046492cff13d31242d39e5f7f689ef46af07895ae018e0e5687a272a49993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x240181800000400000000000000000000, 0x200000000000000000000441007e000521204000000000000000000) :=
  ⟨k 4 7 3 5 10 0x6ed22c79eaf17cfea11c1dd40e23a9cf554bc6b7c3554a311ad42fcdd39023b0a37585b1de8825b2b2896445a78b9cabf2b6575b2d92e0c06d5aa8aa04bea889c297d5473ca7501973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x240081840000400000000000000000000, 0x200000000000000000000441017e000521204000000000000000000) :=
  ⟨k 4 6 2 4 14 0x34b1f22e692740e4391a37a133264b803385deef21e68c6e0193aad1b83e023d1bac13d72c6a3c5aae5bbdde6bd3c5d0232260b945401a2fdf3914dd48b8021b57934ebbadc18e50ba8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x240081800000400000000000000000000, 0x200000000000000000000441017e040521204000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4b6812da0fcd26af108ab547934b9bd6f953f0b2f9acf3d5b69b8e2cea7f9510304de463f23c48c7e0613b190c73578f6e3c2dcbd96dffd69a0d5a61c06d5ccd13b2d91f7048b9ccdb3f46ad32db00062485a2d3769fe4925cf39a2d1ac15eb29b95d3372d124775fbc1ea21af2b6bd6cc99a195a60c001b964b48277da685bcd154e78266e50af569be7eb957ca01b96d5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x240081800100000000000000000000000, 0x200000000000000000000441007e000421404000000000000000000) :=
  ⟨k 4 7 3 5 11 0x35a47d24202917debf5f03474ba2eb21295093cc6b8573e9b8cd8382c16c4e32c360b3a696259adaafaaf1f4b35bc78035c2d2ac1cc92496210d80f7b531a2f386196ae3b40b1a2566b48681725e8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x400000240081800004000000000000000000000, 0x200000000000000000000441007e000521404000000000000000000) :=
  ⟨k 4 6 2 5 10 0x491af4fa40944d3d9ac4dfb8d5d30712e7b56a20689c1cad8016fc5ac1b3e09d691c56f9cd362493⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x10240081800004000000000000000000000, 0x200000000000000040000441007e000521404000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1190a7a64916b8ffcdaed89c0bfca2d02d8905c29375bebba45f9648dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x240081810004000000000000000000000, 0x200000000000000040001441007e000521404000000000000000000) :=
  ⟨k 4 6 2 4 10 0x3518f92760647e1a1ce5466a33f27e453c3b023166535319a1905e188ec206274b2dc5365e5ba33468f24404605de48e7981fe6af65a442188e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x240081800004000000000000000000000, 0x200000000000000040001441007e010521404000000000000000000) :=
  ⟨k 4 7 4 4 11 0x2375e88f78ed21ead5ca17e48f7d5eaeaa1189ed7e60b6a40ecba5344ff5954788b72c91c4d8a01f8b547ab45c8b6b5873e5ac5f33fcebcf323471bfdf05b57cb432d4cf305a16c911edaec4e4a27827beab2b0505c4ddaee9bfcd68191f56058cdae48fe3170251bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x240081804000000000000000000000000, 0x200000000000000000000441007e000525404000000000000000000) :=
  ⟨k 4 6 3 5 10 0x12f1f36d9ed64674ea550eee5da77b9c7c861a27b97c3a676a35801646a725e1b13a51390d920d60b182c97b2d96a1f804f2319b6296b823cccb78174c1463f7de4674da80b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x240081800000040000000000000000000, 0x200000000000000000000441007e004525404000000000000000000) :=
  ⟨k 4 7 2 5 10 0x42daad75c96fb8910c1bbee07c5f10feb46bb586896aa475583dcb4685f0d54b8e782a05563cb98281cc6f9780fce26c52ab42e0bccad6650b1a6a315d02743f339c41e005caf6fdcae030592ec6f566dbee832a12e0c46eb81e9c160ba7212dd36b2d5ac4674c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x240081800000000000000000000000000, 0x200000000000000000000441007e004525444000000000000000000) :=
  ⟨k 4 7 4 5 11 0x43641a5a94096bb60f6596683ae05c9304816af083eab22ec572bc27074e35ea84b83f931341d1c170342d554ff9c6e228689705b5076bd73cdaad3ec80d9439cb391a17967d974a59c272b46238202ce9ad62b15d809df3820755cf32331a27ea823c89e096b9074c94978601d0bc53bb7f932e8c38b5c83a6d5c26cfc226e81a6cb57904e782ab9a8d7c12351b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x40081a00000080000000000000000000, 0x200000000000000000000461007e000421004000000000000000000) :=
  ⟨k 4 6 3 5 10 0xf49a4d2e59a60b326fb5798749be78d37c85f35c4fbd5dc9e78d3a1a8e122c2dee1d841eb5c36439d197d941679a6664f520358659ff4b1cc9c39474cc685a22fde38291695a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x40081800000280000000000000000000, 0x200000000000000000000461007e200421004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x13347cac5ee4d1aadd21e7b72bcd7222ad2b84cb9843d415696287810d7c4dcd419932db637131de1854d26bd2df77cd322590c68551294a618cab4ae33f7e2f5fe40869d0ddbc87897a7256db3d810e0864d2692d31957a301e6468a926c97052ac150f2ce9568cc543935e26df7f145f5695a4d6502f163ea855e8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x42081800000080000000000000000000, 0x200000000000000000000461007e200421204000000000000000000) :=
  ⟨k 4 6 2 5 10 0x24e81ee90f2ab5b501d7750f11926eb1602927c0f7487e255d3372d268297a13c74e2dcab6a68913dd24d3491627ba4269359260e996707e38caaa53078c5855b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x40081800000080000000000000000000, 0x200000000000000000000461207e200421204000000000000000000) :=
  ⟨k 4 7 4 5 11 0x10903f8a073732c4c09b2d9626054374f84afab852489d1864e734cea689ccb9535324ed1d1d528aaeb02f530942e55088594fc7259cd02d3b658b8150f5389426595bcebd90aded62d8b9576368e84eeb01a75d8ba13c60324dde07eaa1392c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x40881800100200000000000000000000, 0x200000000000000000000461007e000421084000000000000000000) :=
  ⟨k 4 5 2 5 8 0x31b83b02101c5380144f62fab61ba7917ab40350cf6cffbc5059b23e9a4990492c189663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x40881800000200000000000000000000, 0x200000000000000000000461007e000521084000000000000000000) :=
  ⟨k 4 7 4 5 12 0x17d6856aa6379ab7c83ae7932719aef87e6e2798c9982c8223af1922326aa8c4cbd33180f113e4f25b1a6301f8f1918703fcd72e4aaab5043a6f93180dab5192d9e31dba25c1dd73cd908c496b55556ae1abc67ec525b2db223f95754167c11a46d218c6c56af4ef234c991eecb73c0198d0b3cd909c496fb1b2b5e6f77266231231893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x40881800200400000000000000000000, 0x200000000000000000000461007e000421284000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4568343e4e72ba2b41a7635168d32cdb2cd7a013469e504624d8692f5c96847194222fdad37cf4e668910a9b8ccf92b4ca764cdf259a58f485b94eca384d26634e26937923c9324a59bd189f560a2cb5b209b88e59835cb917ca26e4356b916018d307c1372c80d89a5355a94adbccc8bf8b7bba8b4c6bbade66b749799917d9733685a634c7ba4b8884b93329e0c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x40881800200000000000000000000000, 0x200000000000000000000461007e000421684000000000000000000) :=
  ⟨k 4 7 3 5 12 0x26ce336a884c14868b37a69e47950aba51afc951b2d9ee43539acd4ee25fad95dad6835ee9f5674d0933540be0b82eb0e8447e76a1cbaec4cc9b2d7bef875ce6e538585aa79b44fb5b82fae7a4c474d89ad62bc9621d332215cd13c105cbca6fb74840931342723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x40881800002000000000000000000000, 0x200000000000000000000461007e000621284000000000000000000) :=
  ⟨k 4 7 3 5 12 0x54be43b349544bdd596ab7c45bb48b4b7397887269d3341b67b8f120577635311bed12e2cc134cf1a171ca4d16782ada38489053178b3f114d6f4238d04fcb0495680f54a72c6b3489700347e7a59ed121618cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x60881800000000000000000000000000, 0x200000000000000000000461007e000623284000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5af5125944e2c31f1d0b34929801a132dee324d950992deaca6bb59275de8b360b4ceb5d4235da610825e323627e36cc2f8eacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x40881800000000000000000000000000, 0x200000000000000000000463007e000623284000000000000000000) :=
  ⟨k 4 7 3 5 13 0x42d861b25e459e081c48c7c742f192026701a1331ae4a50a13d8cae0b676532f804774c4ec6e0ff84d301a8f1d4a16ca84d932beab59d390898d89f8e156f30d9eacab844e2464f52ad967220498f20c753729d599d7626d2cd89657319560d373269b4c859d6aecccaf0d171198c938c1291a17c3c55509951cd03c3228794cd3a7ea1a7e318e997b1893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x40081800200000010000000000000000, 0x200000000000000000000461087e000421084000000000000000000) :=
  ⟨k 4 6 4 4 8 0xd9653a7f90bf070d725b9569316bb9794ca6891c92b99da9a6496b250780e998626fb52ba70ce6b5c9e5d96a332ad95683f9146674e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x40081800000200010000000000000000, 0x200000000000000000000461087e000621084000000000000000000) :=
  ⟨k 4 6 3 5 9 0x119b3e32b5d0de3b4d2af5dd818cb99a90038ef581d7c125f9d89cad265df44eb445ac8ba3d86b91e31a163358b9ae968b57d2f2e39d61a6d5a233872998cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x40081800000000010000000000000000, 0x200000000000000000000461087e000621284000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3d6d8d4ee942ddd909cce5dd3681cbb93f78f11d2c12eb21ad350b8567350863c523f99ec90b127c335a6b42ac6a779145f5e9492c93f9ebcb6dd3974cf105eaf1152fdb011b13e2ca6951aa10a9cb1a093f1d28bf6999431e365baca9534b55b4c31957e37cb8be63cf698f10af003e5dcff1a131beb2936ceb9ed33aed0ad098a4ab956c4c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x40081800000400000000000000000000, 0x200000000000000000000461087e000421084010000000000000000) :=
  ⟨k 4 7 4 4 12 0x148031a8935a85acfc7c38bd4e52192e868abe4a87cb2fcd342c0705e912df2e14b2a1a65c89fe60b0ee97fe9bb508b1266b7298b243bd626d4eac9fb473ef94126946ac8ba5ba1697fc26af3209dd2874227a9b2c57a1bfcae57abbd7fca84ddd8c38cf24e965b1c85fe92277bb01973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x40081800000000000000000000000000, 0x200000000000000000000461087e000421484010000000000000000) :=
  ⟨k 4 7 3 5 13 0x17247b5727048d93e72e4937ca0dd222c06b176bc53e5e9018169b74e5cd6ba59195f42f5bd39e95ad20bf0017c2499d32521b15ce991762bc16858281cd4e9f240f250581fc05307f0ba42ecb19be5e90181f8b35f984c1205e4b448836ac542f9270be4a5b0be4e69ce47241bda3f02b92e31d8afe901ad68599389a93488b835a664631d3a703749b275cc81580df3e0e49a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x800481902000000000000000000000000, 0x200000000000000000000444007e000420000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x968a7296370b93327ee10981414e0b65e485e357bbde1df4ae4aac9fba931a8c9bca59b872f7b64f2f5fd2fde1364a8a185311c2d33a8c50274a75bb384f2b83bc46a1f6c7781be5c29c1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x800481900080000000000000000000000, 0x200000000000000000000444007e002420000000000000000000000) :=
  ⟨k 4 5 2 5 9 0xf5bb535c9833d13e33cf017691e39ded0e6702980e0f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x800481900000000000000000000000000, 0x200000000000000000000444007e0024a0000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x35b0b7ce2ceae169de4dfc01e2335ae26840af0cb24e9c240992d90b50e95d7090eefc4a6758175995ebc0855f8c79926383dd97cfd581e3fd238f79283c0debc09e32afcbd4d5050f725ed7ffc23732c540605e16a2b730a45dbe1b9d49c72fcaa5ac79d2ef746e7527a5a2ee16b32c0bbc99c088b1b52f16c6385a431e7290e554968b0716e98c06559520b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x810481800000000000000000000000000, 0x200000000000000000000444007e100420000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x4add52135c898ac972a133bda75b36184ce4bd505468ae79d68b632e75fdbef55aebe91851af7ca8d77b4eb8739cef7cadc63922feab98a7b355bb8c399930490dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x80800481800200000000000000000000000, 0x200000000000000000000445007e100420000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x1094a42d266d982dac5b79f2be779d72ce9a8ddee8dc862a57872ab12ce6b27a8e9b27a8c9f89075a4d828a6594ef7bdcdcc89a2496c5331b9bcfd6bf6836198738dbbdd0687786603d2c1eab087e4e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x80800481800000000000000000000000000, 0x200000000000000000000445007e100620000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x8dbe78dba901c969358893612c5956334c8c457f8c79c2d5a1ee0176f2ecd6a1568cc530dcaf1a6d7550b48625aa6bfb240595046635b98414c3346e29e1b2b62bde7c9afdad6e30a95b25436169563ceb254033ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x20000800481800000000000000000000000000, 0x200000000000000000008445007e100420000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x5da4932e7403c463df54c963ea16529d7651a1a65cc7235c099207df3f6357085e04e56dd7c2305584df26bcc8b6ab0435e2c49a04b1e33acc2207b816bb64e8dc96c6d5dd7cb39ce424f9ab3925596d2cf9d1769d76039e5357e5d5ca5db800ef085640b9b8ed552e0c690eb2c4d138de66fd03f5d605d7f43bc71f681e4ceefea2ac79eaf9703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x800481800000000000000000000000000, 0x200000000000000002008445007e100420000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2dec9749a55ea9333254e20bd5f05494c79dc76bf0731be120facf84a725a3a903d9744a77ea755fa4c9da568e99552a5725a3cbdde138dab5ce93575c8b35db59ee724d5b24cad172705812ed1a00bffc0dc1dcc46b90eee32e6cb27a295e3cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x10481800004000000000000000000000, 0x2000000000000000000004c4007e000420000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x232edd2a8fea47d949008499238f841e4c726ca9443d50be4b65f5b2d683dc0959820904f57aaa4118f3f50aebe15ad96ab4ad8aa28664921c930241759c61b8c6ef681f8322ccb3c937fa4513e9ddbbf287244b68f453976e44c6b25b65e4f450ee44ebe86159648bbae56acd9685e7b429288b2210dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x4000010481800000000000000000000000000, 0x2000000000000000000004c4007e000424000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x7a776dd74e4178e4ba8d83e148ab33c6199689d3d80171acb9ee48b237da33fa685675ed60f3ae044e755de50a926f34e9c1e22d7c6ac71f65d4abbb545c1720cfb2c0b1499301a31a8d33b9f16e27f16ef3f2ebf060e9da55905e215aa811ce35b57694c8f772057994ce966332f912e05b5b8dfa3a765996a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x10481800080000000000000000000000, 0x2000000000000000004004c4007e000424000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x25afdf2f15a74d9ba4c8838ede95dbb565743a5a3fd78ae4ee69d77a6205c54991775d074b7c83a5e332cc548e121ccf9e38774a931accbb2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x10481800000000000000000000000000, 0x2000000000000000004004c4007e0004a4000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x18e53ed0adb2c5c1aad75d71817ab71bd17bae634bd5c6d59a5efa1eae3126ea67aac93e552f4af492604f16c9eea448aa20a32c0b14b2b8dab82cf9f66f360e80f024a48f2235782525cdc6cb74f0aa222b1714b9e0b020171b5ce621bf2d165cf13e312293d5a5022e013ec98d4bf657347fd596eab692d6cbf55886c700bc5669b2fdbe8e37322d68e37ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x2000481900080000000000000000000000, 0x2000000000000000000004c5007e000420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xe57ef4b37b3371b6788fc4d1756cb6abe4a4a74ba7a443966ea3535837acd681def7ccdeccd8b99ba463812531cca0135994094b8d1a60bd0cb625ad62e6494c972991760c68b46bdc7d168d79a64da25af95acc323fb667595ae0309a3631cc28b759b33ead26aadf2ee346998e52c4f56d15530222cc82b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x2000481800081000000000000000000000, 0x2000000000000000000004c5007e100420000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x156b1372c402c1a2d61899a22c2bd5dc8f34ccdf42f86415ee4c755a644b816e40999800bc7874f54c9da4ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x2000481800080000000000000000000000, 0x2000000000000000000004c5007e100421000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1f682eb74ae6467aad529432c39add6e95eab7ad5699e410cb2cb40e83645d6137ab6264b7ab7275deba59be68f41475d8b475b91257319665bc8d94c9b56334abfaf9342d33589735ba7b5a1aa4e9804bcd68f2739e9ed68649c29aee364b53bb371e3126fa183bba7699bfea4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x202000481800000000000000000000000000, 0x2000000000000000000004c5007e0004a0000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x194c0d791c99163f3ee69927f3d4d83b9cc9c93b57bd46dd452cf097bdce45b130c865ef4acb335893c2c56b9d8e64838ad73b1cb234cc8459562a99d3deb41b0dd8b554ae478d7718463454af65f33bd48fef156619d59336d5c7f597bd735a65e89749b29934adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x2000481800100000000000000000000000, 0x2000000000000000000204c5007e0004a0000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x66b383d4afc68b1ddb3f5d0c4f0da1b1635e28a05e7eae468f7f5166458e68e94e76ad36f5e7599374c1e57c6d9f5166458ab9e8e74d58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x2000481800004000000000000000000000, 0x2000000000000000000204c5007e0005a0000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xe46bd92d4788ac7acd9643b2493a9a3dcea8067af224ac0b454bfead6c716947738314cdc2beb22f29ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x4002000481800000000000000000000000000, 0x2000000000000000000204c5007e0005a4000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x66d5dae08bb035c56aad8e47e7659bd8e04926ca8c95259a7b9267e32589aa5dc59117b9dcb0ce98f302f5247bb784933fbc1711cee11f35cad67ebc409358d6abf7ea48f129bc46698ae47d33b1116a344b71c8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x2000481800000000000000000000000000, 0x2000000000000000004204c5007e0005a4000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x4aa5f23109a4c4a6e08b2cd8df6a2b0fc6e58f034cb13c2d32c9b223fabc63368b02f06bdf93da1b29d73c8132218e89e446375b3523fade6a8db4c259119f148b156985675cafd32f09bdc22e6f0a71b56fb79476e9374ad3aa4cb9deba1a2da3bd557d6f37191b179e06c9c8f600f27c64cdb345816a4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x10020481800100000000000000000000000, 0x2000000000000000000006c5007e000420000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x226d57cc266031e6482310cc96d7ed9345ec8dcb3ecb3c43701a563b617a87b8061c0d11a031631743c526fd78cda3db76a92b61a2d760523fd96d2f8d829a541675f4dbaff883c76c100feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x10020481800000000000000000000000000, 0x2000000000000000000006c5007e000520000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x3337b639ad076c10f158dcc76971b38454e000d924ce940814e5207973077b73202864b04d7fd6e77ad152a8365ce635cd2b8c0990f54d6813a502fb5c530172abc5cf3e01f1245b5e8a75474a02cc9fa48a13bec5578fd275e08a5305e3e9a644f05e029984cf33f35c11614c0b85a2726e143bca9a645857d82cb9a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x4000020481800000000000000000000000000, 0x2000000000000000000016c5007e000420000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x4963c855706961c8627e7655cb0d63e92305fd6c4c09e26734219ab12faa85bf7e295c16bb74969a2a1c8dab24d1e75fc0111576d9257020b95b0de6fa24be460586528cb4f69dd5de6044bcb215b8cc9aae2991c6c7557105a5e6455b2973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x40020481800000000000000000000000000, 0x2000000000000000004016c5007e000420000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x94e17d52e2937a15a636cf784d526e23f0b4327c34cb9ad6afbe8253d6d935ad5952b6872abf67dd38528f675c0aad32c7349a587e3c52e65452603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x100020481800000000000000000000000000, 0x2000000000000000004056c5007e000420000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x1b9cbf13956facbafe937a3da72ac769518c384b41b2de9e492acad18edbef592acc764cd6888a69dd6e998c4b98edb2fda4dd22db13d3e2476e8ee9c4d6a333c4031c178b5f24fbf7383f6ae4475a92069603baedd228598e68edebc9bfde7ce195dbf4d57e2bd64df18caf5270347680ce68cd3ee03eb44affab3fb940c99e8ce680c1b3c2bd8137a1ad403d1da7069675993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x20481800000000000000000000000000, 0x2000000000000000004156c5007e000420000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x1d2dc8215b272c8ed72e0b01db760f2bec9d4d2aeaca23263b649f7a4da192b9eadceb52656e93ef197a019962b5eb37ae1e9488aa47a82cf9ba96d8afeddc781c6fdf02e7b79fa72dc699c1bd6a401ccd0e4ae06678956759fbcc6e7aa7193c139dab2e291ebcacf3f45250dcbdeb32e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x1000481802000000000000000000000000, 0x2000000000000000000006c7007e000420000000000000000000000) :=
  ⟨k 4 5 4 4 7 0x76d5fb56296945983e49d3c2ec9768d71ae4a2d7ac06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x1000c81800000000000000000000000000, 0x2000000000000000000006c7007e002420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x13343957d63faf505595392e91acaf22c1383ab3acc97a6c9f0b518325f3b160a55aab9f873215383fd2e7991b20b059564580d86a2d24e81cf8e33a5281c68bf76b5efb591d2d142e2590dc033334df740634f59178395a4c49ab5cd2f580eb27cd546b0af0b1277b4f2ec749e459851f386282677b786bd6e5607235d3937c8eb30ddef2562dc6ca64d76955de236cb755965ca3980dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x1001000481800000000000000000000000000, 0x2000000000000000000006c7087e002420000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xb491e24c26a04f1d28452ad581f5479cadc3d3824d17bccb11fa40ea346be1e24c790341aac6261e35e130465e18bd664980c95880ef7b56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x1000481800000000000000000000000000, 0x2000000000000000001006c7087e002420000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x24d55b2cd06a5303da6dfac486607aadb31982c0fcb40f878931a6eaeb0370f7cacd1c0832e73392bd16fb2d189bd68af79501469990cb22f66e8f4d567df6680c79a2fb48f4c96406e31cdd5ed01c0c4b0b126bb6e6ab1b8c7b8d56ab6ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x200080481900000000000000000000000000, 0x2000000000000000000007c7007e000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xbb58f967cd31f2e46d2f0097a5539d70262d3ae96cb41a63ccb8cb99cd81b025814f01ed7ae155a0a23aa28ca8c645d66cf052269833c8bb14ac0285cc12c4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x1200080481800000000000000000000000000, 0x2000000000000000000007c7007e100420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xeb428ac0cab71da5c31ca6039281d3f5bf7a9d8b8935277973c1d0d66f43716afebc686e3ec91e65b97fb74f65dd3f2bba366729fa5660951ad5f289cb998eab95b87897f4b578c776bd76f298cb988e02a64be2ddf43958a1739abd4930b9b8deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x200080481800000000000000000000000000, 0x2000000000000000001007c7007e100420000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2a589fb7986485b0df070795693617bcc817e1625eb2c4e06871d6ab83cab657bd72f7b30c052ab6afeb85b5b8d6b33e957856835afabd59a8d7ee158bd4a41e2422b155c93ebe49add4e963482f4993aac299d709abdf8d79902badaa319d6937b3bc263d6140eee38143⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x80481800000000000000000000000000, 0x2000000000000000000207c7007e000420000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x31a77cd09c6bbd025cb856ec26f1b5fb82834c4de1c766a3a1977dc8704e4df1733342326f69d7664582546cde5ccaa0bc4c1e7cfd2997670cccb49be93ee134c9e17034b9ba931d8fdeaa971119f70af96b385ccaab3aeb30385b0b5eb0bcd19992d3e735a8c49a29d4dedca3aad2cfd7b5d643e137faf92adefba35cc675bf311a4dfef0ae66851ea8f0360fc469ab3aadab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x481800000000000000000000000000, 0x2000000000000000000007cf007e000420000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x25a3e1e0432464ab50935c80921ee4e6812872911559cdf6e4315afcc0645ce64f990a739d19325f6fd431b0cd0958266b21ca44aab6ae169046724146a4c1275973655391e99a182479accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x12081844000000000000000000000000, 0x200000000000000000000444047e000420000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x9370309749989ccee935a266bb7ad038fce466b65b2b1dc84a75dcd5a193b19a9375213d9224c9ea441d7037daf49785728e7142b0a6eb56b8de8a1593311b2d1645d6d7bc6ab6b97a0b297bad1ae8b4cc9fa5c6926e73c01596533a5f6f0af5235a0267e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x810081844000000000000000000000000, 0x200000000000000000000444247e000420000000000000000000000) :=
  ⟨k 4 4 2 4 6 0x19953dad81a9fbb4cf45df8d5cad11cf63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x10010081844000000000000000000000000, 0x2000000000000000000004c4247e000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x9944a26c64a2318ef1c4254e646d5ab287098573de899ab1af726caa55b5cf9388db2c64c99caf8e4b8553e113f8a222ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x10081844000000000000000000000000, 0x2000000000000000000014c4247e000420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x44dabf7e50afab75a47ba845829a4399ed52fb4fced54bc968e19badebe7b9819bfcec9b656fea26e3c563b705af1e0562b6699bbd29799c60f7a9a27b2e45996a3c0ed3786efdf333544a4e50edb17dbc8d4dc32b5bf3b9af4a7bf7666eb48f33ec9a8c5264e43b728cb1429d93f33e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x10081840006000000000000000000000, 0x200000000000000000000444047e004420000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x69a9bd4b23932525b9788d28894319aedd2b57d204dc98f30409c59a5976f16704b91bf4f44d5ae4fb8dfa7a202e4b74c37e27586fc431b6565026fb49b89d4764ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x10081840204000000000000000000000, 0x200000000000000000000444047e004422000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x18bcc6a1375611759799b5229d64968e4b558e4d460a9c2f7e137a1f5e56691a72a4d57dc9f9913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x10081840004000200000000000000000, 0x200000000000000000000444047e004622000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x18db3b2931cba8dd6917f1f1e390a02f1258e6498afdc2946a5d278816a9f4f30e5e0db2fc415c8db2ca0e2968ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x10081840004000000000000000000000, 0x200000000000000000000444047e004622000200000000000000000) :=
  ⟨k 4 7 3 5 11 0x21b2f3eaa81e78a4b4762f18b072eaf58ad15a8ceb94352d86c0d15ac3f1c96492ae0425518f3ead869242b9642f1f28bf19246829449079c36525babad040a39229763c716e615242cf8dd5ef52e1755c98f31c87376f0523f3b4a93470b29b27c415bac5665d668699ff4b4618cdd3e97b7d65d672b92e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x10081940000000000000000000000000, 0x200000000000000000000444047e004424000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x251bf16d5750265886b718e6c9a30a82de6a94906686c7d21be12cb68bd5622e268df1563e2f14be153325b906b14a9639a2fa0cb553015c17496e41e830264a6066e364c6905ac8fea4b74fa74e65917e351ae91ae29d6bde4a6286a5cadc446c507f119639c41aa665916a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x100000010081840000004000000000000000000, 0x200000000000000000000444047e104424000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xf590e923eb6c176ff80358a40ff07a0f173e4e4a610739d0478d6d5e2d34c17b9e1b15a571617d07ff14111e0b586358a4cb7ba0fc769403507c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x10081840000004000000000000000000, 0x200000000000000010000444047e104424000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x286e9ccf8a8db23c532f3f164ad7f137741ba47924e483d1307a0d326a55ed227ff18b82c6b8db27e1beba466126cd323e2d06c9fc4831eedaf572782c541c5ca49b996ac1afc6aa44552248c94f205d91e949605d93bab17431ad12b7d883cc20dab44c1f24dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x10081840000000000000000000000000, 0x200000000000000000000444047e104424004000000000000000000) :=
  ⟨k 4 6 2 5 12 0x4a6ca0f075be9f67e6d123acc28c93a67f1b559766fd6e79e094d4e0bd37294cc723c74826e8c12ebe38e6a35af4a04ceb4fcdc826e8c89fae9d69bd787⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x4000200081840000440000000000000000000, 0x200000000000000000000445047e000420000000000000000000000) :=
  ⟨k 4 3 2 2 5 0x7542ea7025a8d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x4200200081840000400000000000000000000, 0x200000000000000000000445047e000420040000000000000000000) :=
  ⟨k 4 5 3 4 9 0x42d66f55dce7b434f1c4ef36c7056b596d97f0beb6aca844eb6b50d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x4000200081840000400000000000000000000, 0x200000000000000000020445047e000420040000000000000000000) :=
  ⟨k 4 7 3 5 16 0x155dcef5b4698244ee06b49bc0a8ebcb646f3a5b4ce55e9bab8dabc2520ed6251d2de74829ecd18f8e559d3396e3b463597e97a9bd3adba1af9238f36c0f0ac75fdfa2a6f20bb59518dd49e3576b858659b997e084e469292dd675cbbd94d251dd8c76795cebb7c14623227a356b8c7c06ab36bd76e1631d4aea3a5b27c235e195606509a91476312eb2a37bc2d774b371f214799dbac75c16a93c2c46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x4000200081840010000000000000000000000, 0x200000000000000000000445047e000420400000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7522e137ab8df6b078ac6692bd2c67346b7aebfb7991bf91d37dd9ba265ecb7a0898cd04a532ca3781631ac29cb3cca4d21b7c9a66773439913dcd9c87f85d9ab3cb31ad06834c90409823a192fba9039aad13adaa7aabeea401a5056336cbaccb18ad554a10ed06c32cecd2c6a7781ae477a073a625c1f4a27c1f5490d5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x4000200081850000000000000000000000000, 0x200000000000000000000445047e000430400000000000000000000) :=
  ⟨k 4 7 4 4 13 0x7aa2f6513ee6ede7491c082c976f1ca7351e26cf6bc2d60b41996666348bc568dc659d9a66f674e785e65c6f8d13c3cd1628c5eb2ce8a8dfab82227e901d2d22f8b67af9b64113b2d94c6a9ec0f7622272a45ecb11993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x4000200081840000010000000000000000000, 0x200000000000000000000445047e010430400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2111c98bc669133a77b46f1ee392a6ac82fd203735dd716bba5a65e086b56113b54af5b4e9896d5830744a3710d5cac37fa82d26a4da63337e0deacb1e1659b9aaced6957c1966a4d13e443559d5f781177e7b9c2c5ae5d696635ed645d41ac3326b91a597a55b46f4e6a354a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x4000200081840000000000000000000000000, 0x200000000000000000000445047e010430410000000000000000000) :=
  ⟨k 4 7 2 5 13 0x5c9559f8445d06a9ca80a9ca905ecda622d8a6c0c9927516eb3da65d9bbf1870984e56df9a0ab81b8d71ac5be4cbf56f984c9d5066d372ad29039e635c275ec80fb4a37610795708cda5227a391a3796daa1178ad1c1799b2ca9c275c0697efa13a2e5c794e7a31704830b75a7b658358d0ab818adb495784f9aaf2a3c2ae0765dd9a35e8b18245c6965a8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x10200081840100000000000000000000000, 0x200000000000000000400445047e000420000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1db235c293ab32e334eb848f76ad3bf25bb27af3af876fd470f2dddd31f193db145bbc519c8cfab85aa972cc6ef3463ce07eaadf66ce4298f319a6b550362e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x10200081844000000000000000000000000, 0x200000000000000000400445047e000520000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x231b8f6a750911c3eac76ff7b0a90eeb7f0d47094675f60d58aef60242381825afb16bac4ae182d0ca562331f281cd4d7498f755275a91eba276a230f15ab5b9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x110200081840000000000000000000000000, 0x200000000000000000400445047e004520000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xd40b98d32577d1f284e508d73633aeb2a4dd69de6b77ab1471902714e1259faefd6549e9744e534346b4a4084dbb4952f37b3dad163993d1ea5483b5470d1b18258663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x10200081940000000000000000000000000, 0x200000000000000000410445047e004520000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x94ef657e51d8baf35bae17c38464e408d4659a005cb205d6b0b3258cc698d13db270f900782519eb354b1705d2817f6f69c3dc3f2890cf868de6c7c018218fd97d58a38513a9e0ac61663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x10200081840004000000000000000000000, 0x200000000000000000410445047e104520000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x164392961e57cd86192d00724cb49929318ef5d137e6661de75ddc646371ba5aedcb32cca3c6191d8ce9cb65c5321ddf2453ea0099df0987a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x10200081840000000000000000000000000, 0x200000000000000000410445047e104524000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x96a53141f60d58b4a8bc8ed415ae43289f38a33acd44ed4c94e64a278261bad6eb1e172a6ad5a57b06306c61e4a21abe18d73c95392f46325e190d93890f7d568e65a5c436c99034ef6d17d1e960816b26ec37f27291bd7858650e5f954a99a864bf619bae57da2f232a6f5816e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x200181840000000000000000000000000, 0x200000000000000000401445047e000420000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x9aa37ef66f37ee439c8f0fd28566ea364e2537d5073a264b5455e735c3de748ad6fb8e9127335897a304e875ef0201ae5ef3a30d16d050d425c362094e6981aed5184b5eadad5370258730ac92cddcf4489f460e9dab95b97b9ecdcb3a31380c2f3689c56d8e732af41bbd4e9f06ac6aeab4553a36605663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x40200081840004000000000000000000000, 0x200000000000000000401445057e000420000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x15963a0e215b9cfe039b62994d5c2a8cc6cb72a49a6daa41ea36058c0980d1d272905af5a2814ea4eeba324cd60fea0270d535a073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x40200081840000000000000000000000000, 0x200000000000000000401445057e000424000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x18ad14b9275cbadb5930a4e2aab8456873a1ea89f06d1eb1c66ab1d7e1a67fd3974375707ab84e37ad06ca601533005eb681755e2a4e0bb5ec571df38339d5e84adbb5436ebfa4c1a11eb85310ddf5c1adb563d582d49a8c0759c501e92d476b162b4efafd5505ca44ea5d461cd064dda1f539fbe0bc5b1e1e535e94799ddac33ae04f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x201081840000000000000000000000000, 0x200000000000000000405445057e000420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5b750e9796f50e65eadd20ff9aa8ae735d6456a1d06c31461ceab41a0493b2409596675b5cf87c8cabb273261cea9cb0c89c56e0b1e1e0b276af949738f5aac804c6a4d47c571dc2d2dd482b796b73d7524337adc8c982d15a07ba63b56b2ae1626e933353d56fcc96e3879bea999ce6ebf89ab69a5eb9acd21cea807c5a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x200081840000000000000000000000000, 0x200000000000000000405445157e000420000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x465e8129594cce4f65d21a75d49858132ce1fd364e24e30e6736aba1cc288d1f990af0ce9709cbfaeabb55bf38c8ed4a58badd6599cae0052a705dae1e046182a255a8d76e1e54f5c5d0d0260327a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x1000881840200000000000000000000000, 0x200000000000000000000465047e000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x126955d77efc36bb81e0f50b5de76bf1d72a0e12d1a757e95ad40976b40fa90bc0f8cce6c1ea04b026790e24d26e8370e64c3cb2e320db960ba7e13f3c9eca8b08360343bd7ec8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x201000881840000000000000000000000000, 0x200000000000000000000465047e000620000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6ca5731bbb68695ec37133f2dda1bff226e94f07a15fc8b3340a0bfeb76c5f9c970e9451f1719d3c779ce6dd19f24b31a57ff265c2d9546647a3cd027c5d8dd6893ad0e28d7696d55c3e16a3461c5ad54a982d1be93785be78cc56eb375802454c09f4dc3b148e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x1000881840000000000000000000000000, 0x200000000000000000020465047e000620000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1337482b35c39a2de1ac383ec50d9af2b336c745ccd4afc619f3ba91cebed4933276366b8a8551f63026c9d3cd763cab51c59649bf9cd21dd6823348772a9afe762d2690faf9fde3c99f9d97e9e77628fab09b34b1f97337ce042a45b07e9dc8f9d664193f492f8cc84363bad00990e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x1000081940000000000000000000000000, 0x2000000000000000000004650c7e000420000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x265008d6e051cd5a326d6ade24c3b5ab7e96033268d156f3586ec971b73b50ac46857f0c3499e6dc3d6808038e68c6b92df257ae9858154103b50aec7c4d21c2cc8b61b7501d44f82caba573cf6e17a7c9d2fb3f4c532181339ba76e3dea34860a0cc947c5f0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x1000081840000000000000000000000000, 0x2000000000000000000004650c7e100420000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x66d656aab4618b41c80d63f7874c8673533e37af8b19b7b568a9253a7478021bd7176bc7a0c95cf7e59f92f4a32ce8dd5d4e9a724fb5c3c89471643322cf1f95e58a6ab119676e837d4d23c9247f569c38c5e0562012c069e5cb548de4391fa64f05b9585c9371cd7592a01a6aca25b16590388fc7992c80d68ea55c17937ce047bcc88be3d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x10020081940008000000000000000000000, 0x200000000000000000000565047e000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1bda43f26e47ccdf225361cab0ead723fd46705c305a737ce355b1e2e76ef13538f3619d8a2723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x10020081940000000000000000000000000, 0x200000000000000000000565047e000428000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x95549d30e4189571f8d26e57b4e849502c46434fbdad6ef4c7a704cce6bd3826e14c5991fa90a58cd2335bb9f35622ead9ef437751a239935fd3c458c7022668a9423d6899ead3d10ab0a7881702b6ef574a5a68ec057059edc29505ac3c3eb998d42e0423ba23d140857d4a2d6624416534fb81052c603f2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x10020081840001000000000000000000000, 0x200000000000000000000565047e100420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4cc1167f56bf432822dafc14f43d6e734f9faf37c0066b9f959668686199307178f3278c030d49be34cd8e014c94c803d27c364ee5a1331a6109a2ab2cd525e33569ebd31348775585345639920bd294f470c175eb4dccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x10020081840000000000000000000000000, 0x200000000000000000000565047e100421000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcf666fd3f5be30a22dca13f8163d430998f028f3698671c11b9575f100f95c88197d3ad55264021329ba0b3a10815ecd5bf97463cfd6e9c16ab10980f16be19b8c542964755621720159677d9b473d0b80c4b4af948ed942699312742e2371b7b6899ac735a052b6baa335530a922ec6e5de7655b9e12135518dedd0855b8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x22081840000000000000000000000000, 0x200000000000000000001565047e000420000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x18902e59d66f8ba3f1aa4c2d5d0abae73ce84c4ba277370f2da43f31f79d013c6497ddeb3804f1e2606bd50ec60329a404f29a75b64ebcd6eb9c719908b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x20081840000000000000000000000000, 0x200000000000000000001565247e000420000000000000000000000) :=
  ⟨k 4 7 4 5 14 0xf277c970228daca8d0a677cd6a34c293adab5e8877a57537582c02ff5c8d30b469e1be30a29712e49a382cd3f529aad32044dee949d851b9b7468b87620202b831fd76fdda350ebca5c77ddd2f5a57537c6b1c099a4c6a4e0b51ad783e331a95424992d83fef02664c074340959fbdd295c17b9dce13c1ed1f07a56c321fa61da7290266372f92683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x10002081940000000000000000000000000, 0x200000000000000000000567047e000420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7ada65176e7ada608a2fcb41b9e16ea7b689cd1563dc06d376e41cb30309f6a8c46a360b3da205993304f32d399c2166ac6e745ba7d385a813ed569beda2e42538ab58939ec616a31509a508b15815b68f23c598265303b4b9382cab0a77fd83851168d375a15e86534b344f93a3727899603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x10002081840100000000000000000000000, 0x200000000000000000000567047e100420000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x995059d3b25cbadaac21c0c7bc270f4ce2b92eb818654603a5bd7a5066a51399920ef93ade6991c7e354d1d93a364b8d52758b365a2ae49ce5307c2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x10002081844000000000000000000000000, 0x200000000000000000000567047e100520000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x2652f8686994bce9168614c4e195145c24fd2fc47966840d408c3342eb018a8cd12ed48e9481a342038cd748436eb8c74c6f59d7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x4010002081840000000000000000000000000, 0x200000000000000000000567047e104520000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x32e1ea032a7863e60e39df3dc74301ba3266a9f14754a8f147d1035549be781a5745a4d7c8970741b87f871a2d1d2b408cd24a25e1c645853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x10002081840000000000000000000000000, 0x200000000000000000400567047e104520000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x18a652bb03acc6c0f3689f20c996ad2533bf952863f1b25d277c061d8c2c163c1c13e116e933acc9ea7ce194646eb74114d81d664debc54a25a3daadf2069dac339746e5e166933c32f580d1af37a520d966b73008f8e070998668b79b1b48987029d6d01d0fc6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x2081840000000000000000000000000, 0x200000000000000000001567047e000420000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x6287739afce6f04a974a51aa5d2a8bb90730478a9a26e4a754d8e6bdcee44609fee745260492337c50e64322759d1a04a1965176b8966749a04e8996726d8c3284d40730af12a7b7ef8c9b802499fce555b71c2e899674735e2f9c9bdaf9e8b004329ab7813149bc0d4267b7384312f9496fde94f5d5749bd0d16683c2187345a3a579fe6d1c840c8b349001e00afcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x800081840200000000000000000000000, 0x200000000000000000000567247e000420000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x8a5113944cd2689de84dc564f75e245f2959c6d22426d305f81ae4fa9938831cd6e3451bd54a68a8d661c644d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x800081840000000000000000000000000, 0x200000000000000000000567247e000620000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x44929de35c2dacc270b326a937bcb16642ac6b85ab4c7320570384c1e8f3437ee42b51e64e6cd77e78b4825ea4227958cd326a92b5573df9f342bd17e586553735262b4aa6b64e115373e6b969582486358ad4a0ac79badaa64a974a720490c89f27282b01c1689448d4df99151ac2a863cdb22c1af37f9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x80081840200000000000000000000000, 0x2000000000000000000005e7247e000420000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x41a8a57ea318d7751ae1474f535583f72bee79379cdf02bdcd66660068d57134e905d780d9180d9bc53ae7c13f3318d3f4824c993749b0b0580c2bfad06853979bd12237afba1ae86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x80081840000000000000000000000000, 0x2000000000000000000005e7247e000620000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x61a4ddd90b5869371ac2a36a9c4f2b68f65d704dc462cd2685665b246aaf4509b5bf1ac6863bda2029f2c26ab52e140ac0645b2cdfb951bf79130a9a789bbc6781a1593333ec69cd66663ef3231a60698d60d80934cb49a05d47d6140af93c94e6ca343bf875580e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x81840000000000000000000000000, 0x2000000000000000000005ef247e000420000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x492f8c969266bf3ee4abeae322784d13ef680cc78599c5b04391b578a83228d95bcc51a2d32763ac93753c4d8ae64c3bf27eb82499ab169f5615a656f1bc7335c2d6bfebb487752789e53124718248fb0675279dca6a8aa0e79929ad79151e69c63590f948f1e5ed03b5ff5da52b7e708e5c77352b84b1c0ea5ce68dee31e68a9dabd1e66b76264900375a4cd99913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x400010081804002000000000000000000000, 0x200000000000000000000444047e040420000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1f69e4f842462a64cf34349aa080f309a13699cd1f7938932e6e49be297325b40498d6ab6c817a831d848c69a6bcd542ba66d3496a564b57815bb446e4da9f164b4cbd2c9cc87cf8b149b90c26dbf497b7db5ade60976f658900813e5f29e3b27340b91a956b139371accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x400010081804200000000000000000000000, 0x200000000000000000000444047e040422000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x3f2354941e2d4cd7eaeb34a132c573274951971052498430e6d36f708dadd9371c9f28683142b890fba12012e14fba03af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x400090081804000000000000000000000000, 0x200000000000000000000444047e040622000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x169d1be194724c3292ec0a0d680b9fcdd5a1a9f6394893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x400010081806000000000000000000000000, 0x20000000000000000000044c047e040622000000000000000000000) :=
  ⟨k 4 6 2 4 10 0xe521437283025da618729bae5225d568509bcd08d69825869d33a0e64aabc0eb8b2510a3bfeb95be15a1ce69066aececb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x400010081a04000000000000000000000000, 0x20000000000000000000044c047e042622000000000000000000000) :=
  ⟨k 4 6 2 4 15 0x7b4784c23bd39e2a3465e649bbb04e7cc46d1711a1ce8703150f1a9ae96c7c7351a259270e01ad8ceb35b51bd0513a5a740b56b801cd69e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x400010081804000020000000000000000000, 0x20000000000000000000044c047e242622000000000000000000000) :=
  ⟨k 4 5 2 4 6 0x28d5eeec9cd376a717b342808b08e1ce56d3702b2d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x400010081804000000000000000000000000, 0x20000000000000000000044c047e242622020000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa1a75cc867850cd73e821e64e1aed33d788b4c9e64cf5e10fc6d35d8f5c66b119eecc678b64e4fd0a0e66788d466b4c73cc995a9039c9f20699ecae58f3e19aade6b4cccb961e0616fa6744f96cbf1f16935440e1cb342b48f3465c33a0529271fc743a02e89e2f5e75e56f5fc527fc9d325b65a8c968cd03f2823e281ee786741cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x20010081804004000000000000000000000, 0x200000000000000000040444047e040420000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x364548b8f3850289a45f8a4bc7ab65f560b48b82d1ac16873b4e8f08bc2a3829609f04cc868b6cb47fb7383ded324b4ebbb3dc398562304632ed96ecbb589f4acac98e740560c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x10081804004000000000000000000000, 0x200000000000000000042444047e040420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x315dba074a652badfda6f6b5eacddbf0deb09b6377b910998d64b4923dd58ecf460b476c9133c1b35c09f3390a69b6c98f3d5ebe8b4ac4685723d80d643149e7288973cf94cd92458cdabb4eac97d5da7122e1c6ad59b6781f72388d72645c38091685c58560c0b0c7221a6cbca09acab59264661cfa66cb5aff5a8cecbafc1b0a563447d0142302d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x4000010081804000040000000000000000000, 0x200000000000000000040444047e040424000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2aefe5e9d802859cd3717ff1fe3b4f8904588024afb209f6784148926b19be72668315b410ad22b68133e18cd31c7f8f145fe8147240927ed324645ee47bf648a8b02ccb850856a5f35c3c57cd33afeeb79135ead7e32d4689a618d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x10081804000040000000000000000000, 0x200000000000000000440444047e040424000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x254a52e3d76a0edba45c26fb7ce67451f0d3a29d0bada673a5ef44ffa86e4b6c999ea3a4aed7192d1cbb996839ac46d90cf5608dbaec0da2ccbe2ed3c467bb372a5a17a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x40010081804000000400000000000000000, 0x200000000000000000040444047e040424040000000000000000000) :=
  ⟨k 4 7 3 5 10 0x7289df693323c39aa47d930ced01e29333a5451191f3955121f3e18d75c972e3c9bc1787cfc6d9a232ce9c582d3449aad064b22d330ac5b578b5e6b072f8f73f8d442058d60e2debd28743125e2a7745f3c0a27c589176986ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x10081804000000400000000000000000, 0x200000000000000000044444047e040424040000000000000000000) :=
  ⟨k 4 7 5 5 12 0x2580d7e4212254885ecd13e7e15df4e69b4cf4aa276b752a376e990e03c582d919964bca2341b2d600b48b4adebc5b025cb3a7b108f8ea026f8d578e94caee1a894d5bcd1208d2fd0047e09baad76645810d7f94491e2b7db987aa1d10d623496b5e35bb1c9d8d23ecbc309691e35b65f6d93a2e2db285997a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x4000010081804000000004000000000000000, 0x200000000000000000040444047e040424040400000000000000000) :=
  ⟨k 4 6 2 5 10 0x3f245d126aa3cff22fff667b599b9ea6c0bbc48592304b884c71231fe51be949d470f10f6c6eb1d09cb8599f5e0b673c7ce7b9a130c48c7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x10081804000000004000000000000000, 0x200000000000000000440444047e040424040400000000000000000) :=
  ⟨k 4 7 4 4 12 0x44f5fe790754a77f814f5fe155818d0bbca149cc28e6b6c89116d97a213381a6a24dd9a8d948f6f736493f15f6c8d14f58a5829d79c898d6d963db34761a29de5b7cf83ab81c358e4431eb38b05be773b2d85cb05b15fd9f1fc18d0bb6ead7d261cc28c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x400000000010081804000000000000000000000000, 0x200000000000000000040444047e040424040404000000000000000) :=
  ⟨k 4 7 4 5 12 0x44af02f4c871c9a0aaec4da6ec1b2833a643e5b2473a2a65a99d635da917ff9d369b811d351aed7085cb7b489de685e4190f6ae9752d5a8c122b7af1630c1b8f182a3c40e93a7d1083e097acebf64ebc91c7c385a6b902fe2d01d78ddcbc38f782785df0aa1864391cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x4000000010081804000000000000400000000000, 0x200000000000040000040444047e040424040404000000000000000) :=
  ⟨k 4 7 3 5 11 0x217c1d71fe92752b6a18f19bd48b277e97d961a0f36d7fd2b169df034b34b518635b65368940cc217693af00768f0ebc0c661c51de4bbb1cce9b46f139371e0ad052f863ddebc3274d13831c98fc7c5b0d60c37abc5bc73024c66a528b9892dd39de2994e938dfc4737db3a593118f762b8904dbacd72bada35b5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x4000000010081804000000000000000000000000, 0x200000000000040000040444047e040424040404000400000000000) :=
  ⟨k 4 7 4 4 12 0x2d05a0b0b045a8f2ba2194fc5a3487cba59d3a1ae33a22e993526a86df7e86e8ffbb8c43b6ac33ac6b05a6a0b50126ec9c275d76d308b856990f72b46a5278baafa6d63b14931acc69b736896d7858ae696198d698710b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x10081804000000000000000000000000, 0x200000000000040400040444047e040424040404000000000000000) :=
  ⟨k 4 6 5 4 10 0x3cd33c8f0e7132dea0121689e3c2b4c82456d33b90348373cc16907c335d37ac1245d36913a6a9169b0e14bd49608b31964ebe9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x10200081804800000000000000000000000, 0x200000000000000000000445047e040420000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xa52ee0374f615fdd1e585be54627ea81865e6885182b0ec63b4ef0ca735a73cf201f9c8d1680223013993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x30200081804000000000000000000000000, 0x200000000000000000000445047e040c20000000000000000000000) :=
  ⟨k 4 5 2 4 8 0xa9973a9497375b27156230856fbcae19292b975fd13993fda27f26a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x1010200081804000000000000000000000000, 0x200000000000000000002445047e040c20000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x3f21543745adc3d8e4421b33aae99d158f42aae98e15d955f91a734492e173cdcb09b0c44aa8681f9be44ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x10200081804000000000000000000000000, 0x200000000000000000102445047e040c20000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x12a07a5b5c9424c471cb7a2cec2de7356f12e3d8eaf56cb7c5aa4dd68968dd0bb3c128475fd1666349b8509c242c58f95a85e3c4b11c0d16837433e45949be5f379b5a0972315b6152619b90d938b85b3725af5ecc86d354f530d878654b5fe708aa0629d85281e2d6b31c2adf3c91b96e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x1010020081804000000000000000000000000, 0x200000000000000000000465047e040420000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x50d0aa1a67c263f4b530731a274a01f86d4cb4158bf1914f3fcfe6e80f2be31659ec84a88d39b97095cb9feb2bc3fa6b2d0ec70c17c73993e0c3c8b44c755d2055b337c9d5894c0c897345c8b33252443db94a7391b0d4c8f7d39236231b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x1010000081804000000000000000000000000, 0x200000000000000000000467047e040420000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x21f3e64163b178c033722f186ecb853ce36b8dabc526e27125861bb4a1ab9c8eda1ab1d991354b370a01e7299267e4e4ef7aeb7cb4192d9497704b56e5e2e7fa6bcb844dce87f932f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x30000081804000000000000000000000000, 0x200000000000000000100465047e040420000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x1895202d2271a4d85a1e2a4fe9d9f54bfd250936ee79a53af4e3372fa1a513345f3f1ebc6eff9e3feb4745f6673a7e87bcc116099087c6d73cb1eb31f7e275dbf4ebebd17df39726a4f8b94a140d3a31c9603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x10000081804800000000000000000000000, 0x200000000000000000102465047e040420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x59139776a26eac51a5c4cb735522138cd5adbcc9e3267258ed2278b95864efb5d3dd293fcd0c56929d74a479d5deac71c2607624bc522603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x10002081804000004000000000000000000, 0x200000000000000000102465047e040c20000000000000000000000) :=
  ⟨k 4 7 3 4 9 0xa8ae16cdcd49bf2c66f6b40fa9f1e4d24e91ef008cc699a3cea46dcdd4c688d97d8b7aa4d70ac2d617b33f1d9edd456e1fc2fb789b3d81d93c7657a22ec43c7b5a45933b5a47d80a62325b09b7da3f7a8d03a57402b2278dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x10000081804000004000000000000000000, 0x200000000000000000102465247e040c20000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x46d666534d22684a6acd6977bb9e7ccaf46b77d05ce863b559c6dfbd78992659efcb3516e202be8f76bc7a916eb990d5c4d31b5e36e62b596cf3950f413392f52c93cb7246d5d28a5cf6e4338e26d95c1a9129929e488f3619b17759178c9c06b1763c5a8dc2b9f094ef94b550f2b2e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x80010000081804000000000000000000000000, 0x200000000000000000102465047e040c20004000000000000000000) :=
  ⟨k 4 6 3 5 11 0x895bf4e29119e532dddca4b5267999a0792feb748ed2265133c4d0d59eb61dac8fe19780fc28dd04c92e79a4d3caf0f255259105344a325a56295268c9ff5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x4000010000081804000000000000000000000000, 0x200000000000000008102465047e040c20004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x352646d264976dda24770c93399aa48195910076b6b44c0e4c93d02b364a8db3df1c8bef04892bd4b142db7f88edfb75c0c0e1975b7df50998ad5581fd111511029f179b6df01f8f65864965960643ca664bd3cd72f918533ad113ef7a4dc008c768865a27d40af25a578bd13937e3c96c96a4d56c7703f1c103b708be3e578e440792dd9f5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x10000081804000000000000000000000000, 0x200000000000000408102465047e040c20004000000000000000000) :=
  ⟨k 4 5 4 5 10 0x6240e5925b4441a640a7d4ce256ab7eb0aef7b5fadbb27e975eb4ad5680facc693149b7325a43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x40000081804000004400000000000000000, 0x200000000000000000001445047e040420000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1d953f14e38d5e6f569a3d80e644e2c7699ebbacca38777ce744ac39a0da6ed72c8b6e57a5e18f46d9dbc5bf8bf5e74e61cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x40000081804000000400000000000000000, 0x200000000000000000001445047e040420004000000000000000000) :=
  ⟨k 4 7 2 4 12 0xd35327dd7bf97168348b99c388301bc7a11edf39841897ca7c9cb5e859670fe14b25f900f36871afe522d469b4cae6e9c3925af38bfacd733f904493cc5375bfced372d1aad23d8256d4cd32789c0b81aae30716216eb439adf178fc5b9533b6e8775a59742ec9e70980ccb0cb370cd80ef244199332273af090ee274a40d0b1497129680302d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x40000081814000000000000000000000000, 0x200000000000000000001445047e040420000400000000000000000) :=
  ⟨k 4 7 2 5 12 0x18da0e207652b84ef8137e56d9c54a61db7483376e6d61cd0eeac7c59ef493bd99d25f9e960345fbb4d03cf335b3353d467b7ce97b4d66e8cb1b99d68354be2c26eab53a8eb44c0c103f562be53d6a5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x440000081804000000000000000000000000, 0x200000000000000000001445047e050420000400000000000000000) :=
  ⟨k 4 7 3 5 11 0x23c447ca759ae4efb2f49326f59e50be5cbc78f49b53b873526bce534cf73aea5f901f3394bc2ee0bd582014f81a0f3287b5bed445e6d34ef32f8b54e053c178b42c4b4c88d3267941c0dbe08d526754c0189527290b69a4780d01f1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x40002081804000400000000000000000000, 0x200000000000000000041445047e050420000400000000000000000) :=
  ⟨k 4 6 2 4 11 0xc5550391496a58be7a93d78b4eac991179cb3952e16d924b5e1f3462952bef6471b54271e62d61af3c5b54c97a23698bcc89a1333⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x40000081804000400000000000000000000, 0x200000000000000000041445247e050420000400000000000000000) :=
  ⟨k 4 7 3 5 12 0x470ba29b72b76972c66bd36ac66f8f868f716ff9ed4b9a2ff7aa40d227ce93da6696eee59cc872372fe552cf803618ed9e0feb5d6644d344e4799740788b66f41b4cd4b51aa8093dc6e56835280f94a5a163350e7b5a899527032b51ae7ed33bd54960a47c0d4da459cd499973966ea5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x40000081804000000000000000000000000, 0x200000000000000000041445047e050420400400000000000000000) :=
  ⟨k 4 5 3 5 11 0xacf2fba45f9e7e70fe1a410b0f8a056bed967679fb34e629c0fe77aafeff916fa24437b4e7bb9fa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x400100081804000000000000000000000000, 0x200000000000000000005445047e040420000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x56a1e634799a89716297c9b07522513331a743cd93c7f04bc445d852f4ce698ad3a51b4582d13b50b158844cc16d111fe0b69d63ccf9f6669e5d3375d5f68b52e74940588d256e6095bc99a974a32f068f041e4330ccf3e7ab199a8ed3e4ab6062344685ca604376ee143e4a6065eacd0735c2a1e4aa341c44b85d0e6a0790e178ba27b92ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x40000100081804000000000000000000000000, 0x200000000000000000045445047e040420000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x12b7968f7e3d084bee149c081a49e3da90b09bf7d8d3eee1498ad2a8125359d333b3ea9743e73319a865466a77f163c92765d9bf26fd60b6cba45932635629309bf5e73c9a235cbab1499a987a9adc6a1ceb7cc779bdab9266723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x400000100081804000000000000000000000000, 0x200000000000000004045445047e040420000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3736799c489227924c74344b9312f9a6e9c432f4d56a934ad54c39371ca47ba5551f364d9288cbe2c46992dfd344f313799596a30cc772a63e54b7e5bc7078f02ab75565cad70a366967a1225a7964fe805da4f9d24cb5ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x100081804000000000000000000000000, 0x200000000000000044045445047e040420000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x132a5ecf84da45845a7056a89522ecb6667365bc0db4d4c15b7dbb2e5690da21f33dae321b642dda826913d1b85d4b9ad99a6db3d4bb8ce6630489c4814dce8daedee6e888ccd39ea907e895df9ee29c2254deccf554f4abede73b2cdcc765c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x400000000081804000000000000000000000000, 0x200000000000000000005455047e040420000000000000000000000) :=
  ⟨k 4 6 5 5 10 0xad81d961e901d171999ef8901c26721cd70b54f13406058b1a94bdcb929f7b4969169b4b9aaad6960341a67129ee45dcce5efc9cde7c51bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x40000000081804000000000000000000000000, 0x200000000000000040005455047e040420000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x4c99d132326a246ff19845d1afbd33999f97735dbbff9a59b91eb73d333a0d33ad623b563f6b89c6e35ca4b983ad160683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x81804000000000000000000000000, 0x200000000000000044005455047e040420000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x106a7703be581df0106935db865062b4568d6c43f249ef8953d059312c1387f03f670f01d4b04991d9daa9e835ac39e2d52e5b44baac12934c6f5f012b19b02868345b2df1681ecccf699352e15872a8d4fbeea9f030f0ca9ea3f16012d5a0c4bb4970328335e251c356bb19352e499ad96ecd9e6424992ef6935d9e73c1b5dfa6f23678d452e873e61943a94d6cccc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x40000081800006000000000000000000000, 0x200000000000000000000444047e044420000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x47aa4f44a2446959a44e07c0d2afe9c0f82c4903e4808bc88234a7e2bbab826bc530799617f5a844a375df9bad1092086b1c89f2ffa5181149e290d92c46e970e69e89af3dad7a8c998a5af14817058a81ea0cbb664346ff2c3f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x40010081800204000000000000000000000, 0x200000000000000000000444047e044422000000000000000000000) :=
  ⟨k 4 6 3 5 9 0xe5b55a8f7c41ad4218ac5311ab7e371393794d5681b7cdcbeb1cc2d9326f25e575fda3fd0b756fdaee79f3a9ae5d460921913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x40010081800004000000000000000000000, 0x200000000000000000000444047e044622000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xd925a6423448101079eab1e48cb4e74a5c0d11b6432ef32590fa19b279921fca0588d4233c87d2d361b2408a983757abd0c31495ec39c0d26eacaaffde8781567457e43e4865a9657cb25c89c172992ee92bfa17c582db4a930b49085a1f1e44f2a49d8c16194a78ad2569e5493e587284ea5816a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x40000081900004000000000000000000000, 0x200000000000000000000445047e044422000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x42d93d4a0f33aad82818a58f95d5ca8a5cf1a4f7638df03c2d1287e5b943ef4ccaf1235fcb1cb1e7237d3352c66877bae60cb51da616a96820fa9aa7d4d467d7d851813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x40001081800004000000000000000000000, 0x200000000000000000000445047e144422000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x44d566375bfa849c4ab466c90eb80871dae776743afedf71a1de0b5e24d0e3b5d9a575b54e4de160f03e27c504cf2b6bfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x40880081800004000000000000000000000, 0x200000000000000000000445147e144422000000000000000000000) :=
  ⟨k 3 3 2 5 4 0x66a8f489314c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x40080881800004000000000000000000000, 0x2000000000000000000004c5147e144422000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x644eeab787774bd54adf331be7b84baebc9013e03505a1f2b5c89ba9537bcdcdc667439eacc4179926eb7f538df375e26cb37004dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x40080081800004000000000000000000000, 0x2000000000000000000004c51c7e144422000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x3f2a95024ee3b7caec396bec7fb467b6ff4609e6b80eb364fcbf5038d09395bab35c0773d1af460dd6c5af72c86813a1b5dd5ac4fd4f9caed50581755eaadf2413cb2cb822401996a5e6dea50d7825a849fa5cbd20525c6886e73800deb5db25c4eab40665a96234057e55ba355a276a5155fa4b354d5c8772ccdbd4d5c9614ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x40000881800004000000000000000000000, 0x20000000000000000000044d147e144422000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x211cad6c9039532bee678f3165dbdc07e1d2498c20623860e24dd56f318b25c714d1c6f0aa5aa4b3496c382d0b51b442ca4c54165bd843be292cdc16858134511a63cee23746fcf4817b2e98df9735f8b7d6dc0632da04c9374b4a7f8c26e57b018a967f92e3961d1f298037af1215efd224d034030e6d5d259687300a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x40200081800004000800000000000000000, 0x20000000000000000000044d1c7e144422000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x119cc8d0c760ffcd1698dc6ead71ad685ba8e4465bdeac0b1cce6999910d0efabaeb89c0b51fa409d8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x40200081800004000000004000000000000, 0x20000000000000000000044d1c7e144422000800000000000000000) :=
  ⟨k 4 7 3 5 14 0xe5b25e73a7e1b55853acb5f0454c12278202e144fc9f2b06a41849c67ab71b2649ca59b139577cbff16fafc4c20ce3d1aed1a024b354cd0ca0a8686744f04b581675c8d13d665992d13f519e75a8c39ead54fb7fe57eed241b261675c6892f9b4996b6bf6b5fa5a873a8598c476b478b7f51d70b25cc4b3b5b2f817312ddd46b382351ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x40200081800004000000000000000000000, 0x20000000000000000000044d1c7e144422000800004000000000000) :=
  ⟨k 4 6 3 5 10 0x143732d7a17a46955b270f641daa119824bf7a30a6eb5009e7387dcd42c49ba8120a49c0d3681153243bdc41654c192ea00b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x40000081800005000000000000000000000, 0x20000000000000000000046d1c7e144422000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x111a0243bc67cba1aa06be2d1466c166544395a60c971a61c4d92f4356b6483679cf92649bb56180e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x40000081800004000000000000000000000, 0x20000000000000000000046d1c7e144423000000000000000000000) :=
  ⟨k 4 7 2 5 11 0xa90ee006b8e7c83b80e2d11be468a7ff6d536b95bd7bd64039c968b58e13439f5e296afd466b17e6e9e134649dba6134e49d0dedd3afdad7058ed3505a1cd6914c49e6473c7eab5497a30dea1e04d5e5e644988d2b55a212ff5e3cb325e4bd182d5da045492c11250dd416d1707884ad8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x40000081800002400000000000000000000, 0x200000000000000000000444047e044424000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x76739e95095daff4b9e42d49b7294a8a65cd798394d204cded44a7d4297af05aa772a31273b60f3bed6b011bb0b9e0d16a9daa33a6d3406936c16f65799d7395e1774ada6b5ea3eb1a7c987d3416b2daf5e0f3ac26893b05cdc7c994af79282cf225cc85305e170e5f6c12e4372f71be4f283432e0a06af351a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x40000081900000600000000000000000000, 0x200000000000000000000444047e044426000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4ede4d76f06c9edcdf983472e5ba46ff669dc121c39b130f6fc936df98e693ecc535db4eefc5a6259aba64b524eff92e49e5b54b5a6a99ee6ae992d39e9361f2db3b384cdd0644ecfae9070b2e33375a83bc95e60cdd14a9a529603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x40000081900080400000000000000000000, 0x200000000000000000000444047e044426200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2251b96e76e8b49bd041a344de86b3c208c00d2170f02768d26b28c3050af0129c6d3c911998e46844ba7ab72fc26231260ac01580932da349da6588d4bec8d00963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x40000081900000400000000000000000000, 0x200000000000000000000444047e0444a6200000000000000000000) :=
  ⟨k 4 7 2 5 10 0x14a95d86b01a066dfa95c3126ab58b44893920752ec785d2529068a52b1ae9225ce9072965ab5d4b1a659d13a2d8d16b0cf944032e6abe71612dada65c01608cabad3519d5f7963d165cd48f3d5aab0b6ea57fd7ee359586407e424d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x40000081801000404000000000000000000, 0x200000000000000000000444047e144426000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2f33ddb849d4ae6f9a8b5dcd5bee6a739c9a4a8b5ad312c67b278c7e032da127a9192d3d230f52978e739f5c9f8952c0682123f1293b016a0c49c345c52a4b4c0796f95aeac06b2629a6d7a6832b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x40000081800000404000000000000000000, 0x200000000000000000000444047e145426000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x852b9e44bf92244121adc6a26bb69dd9834cd506a0d46795259e48b8927382dab8649a3c539cab5a3a500d8be4a3745a25bed46e0389b95c16436796591a2c93bdc125ad1bd26809361973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x240000181800000400000000000000000000, 0x200000000000000000000444047e144426004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3b3c78afdfe5e8db2e4306d1e21af485a34da35b97f9c3e1c21735ad4bb9a0350b2a4e54f405cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x40000181800000400000000000000000000, 0x200000000000000000020444047e144426004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2b36b15ea8ef80831dabccd4a84b44ebdc96d066e63681d7e94ad065cd06ab725aac767834ef41b5644fb224ecb9ed34e92a02d639e5a1a5273d2789c5418d51361f65af325a60b40884ab7129dc4ba263b569f960b5cfdae349dc4fe5b2c73d6b4e9b5cf1af53a71a8a6a9048b7f592ccda232e6c942d86b4d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x40000081801000400000000000000000000, 0x200000000000000000000444057e144426004000000000000000000) :=
  ⟨k 4 7 4 5 14 0x42bde145cfa08fb321d648bb9ceab4e6741dabb6d9ced4eeb4a5c97970d419b59bd569dd369d3cadb275fef4da75d2b01c2d26fc65284f6266f82f66bcaa4e6c311fa6dbfd03a4f12bdf12136ab4e674cadd6aff4fd694037a64dd63c39474e07d9139663af14e2d1fbdcfc4f97b3d4936a4d77739a73aac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x40000081800080400000000000000000000, 0x200000000000000000000444057e145426004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x22689de99b5cf3ccd64dd29ab1f279faed9058e616bd65683569d660807835984352e733dc16a7385a6366a0fc513997834a1d74b6b215c075fdb7c8dcdf2d341b57bd6560cdec352c15ee44616ccb983a7adbb9023334e757be59bb72b6ad72da27cac79adf89cbdcb9edc7af071378a2689700e9ee4180a590cf244d6fc594c56d9893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x40000081800000600000000000000000000, 0x200000000000000000000444057e1454a6004000000000000000000) :=
  ⟨k 4 7 4 4 14 0x55bb91233cb9d0df1aabd1ab9dad7fd62946ef42ee796acef812945ba352cb3b5dde8d7fd6f5e1d46e5f2477c2a5977f07b67baaa9ff4b5b72298337b2477e64b452cbba0d24fe93569ceab846a796913b1ca9e1f294ee94cb4efcbec9d250634d59a79b8e723b75b25bccc46dc1cd92d99735e71b61225f7ecb54d78912d56d9a73c4d0d025e53bb56a5d5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x40000081800000400000000000000000000, 0x200000000000000000000444057e1454a6204000000000000000000) :=
  ⟨k 4 7 2 5 12 0x5a75d86d82a749b3e05da5b58e2cc54572d70ca9d8d53c7baf7e1eb274ec76a07e253f28ebc0c49e16199489d8f24ca9e39569b544b44e256c1a227c582c5a56b54749444f2906abccaeedc85b49b188c727952ec6db3126c39cc265c204dd295f289ceb019739ce1d780b3477a0d76897bb52805cf875e5249fc180cd227e52246b5da9c40340362dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x40000181800000000400000000000000000, 0x200000000000000000000444047e044424400000000000000000000) :=
  ⟨k 4 6 3 5 12 0x73a1d4080346f12e5c61ad31aecf28f5f66e10dfada7a1d16cf7ff14f45f6ee4878122bd1966cfa5c0272db83580ebbb477a016575efb1f053df2f48368694830e639e2755e625c8b94913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x40100081800000000400000000000000000, 0x200000000000000000000444057e044424400000000000000000000) :=
  ⟨k 4 6 4 4 10 0x3d746e27416a1715e8d726983f890626d09f9b8da6ee7a2e59b26d3d57bf4576db939da7e70937924bd49589cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x40000081800000000400000000000000000, 0x200000000000000000000454057e044424400000000000000000000) :=
  ⟨k 4 7 4 5 11 0x7e44f22227463b516e5296994ac63bb47e1d635c91b237bf336e37963d14b75be91aceb7af0eea04c5b5fffafe50d8ac6b1c913452f43d17cc5216a5f0d16c036d409a738ae2c897cfd2790ee836cbac16c47b45b6b9c0dc728ad0b7573cd457a49f10fa1533960b6ff835bd6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x440000081800000000000000000000000000, 0x200000000000000000000444047e044424400400000000000000000) :=
  ⟨k 4 7 5 5 13 0x132d7ee6146b4212e49999bc7bf2cccdf31deb1013529e730973f3b60b6f964cb989674eabba7a10d025affe72465a74deb4c9dff425d9927f34effa51f644b8b400b7ea7277c57d18d71352a02163952d79c4d45a35a27fb8b77029f49e1d271b86e82c472912ec3a4dd2c6a369a25c788fdebc82d040e72378012f046445a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x40000081810000000000000000000000000, 0x200000000000000000040444047e044424400400000000000000000) :=
  ⟨k 4 6 3 4 12 0x1096d754a61d872db8bdf3244753a2e72ba7e19edbbe06d378e8c0c49d73a6a5fa048c53994cf3fe705f4d46fd352fa024c4be5a59d6e64dfb1b8cd28b2cdb983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x40000081800000000010000000000000000, 0x200000000000000000040444047e054424400400000000000000000) :=
  ⟨k 4 7 4 4 12 0x396f2e77da557576f9e430e779d527a768bcc6b04a9711a4315da7cab921cf483f96bb546741cfd9a737cc54f710ecf773a6d3a7b4cd44b866f7656fad3b916c5bb40ef82a7f896626c96af7126f93ae798d60910eaf11422cda23441b52e9b60ee33a4560952ffcc1659e8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x40000081800010000004000000000000000, 0x200000000000000000040444047e054424400410000000000000000) :=
  ⟨k 4 6 3 5 14 0xf4b531275634da9b5af719af154df6fb7a853c16fd6035a58caf7e9b490d1270355b6b44bc0dabc38ea681d4f8ae2b1dd62b89a252707a314a7a97b1971866a6bc4359135db6aa4f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x40000081800010000000000000000000000, 0x200000000000000000040444047e054424400414000000000000000) :=
  ⟨k 4 7 4 5 14 0xf49718e2c23fab511173f241a8fc5fe449aad41b8fd27b60f61a97d3d56e9f7362b3a63dd26e4403a0752ee44c34255bc5b8dcb448d7e9ae73a7162dd25fd9d1bb5136dd69b456b9ce857b45beea415a43bac068e9e345a7c922644cced377a2aad81e9f6116b8d4c07cb4898add3f2ba522dcb9672963dad12e5c46fab7797186e33cede87e273a908a59b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x50000081800000000000400000000000000, 0x200000000000000000040444047e054434400410000000000000000) :=
  ⟨k 4 5 4 4 7 0xad5e4b3d659e93a53c246bc0d39b337ceaa73f875f179373⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x50000081800000000000000000000000000, 0x200000000000000000040444047e054434400410400000000000000) :=
  ⟨k 4 7 5 4 14 0x17ddecdf7e29c96e64dfecb9f2cf47b443699ba8e6d2e368b6bef9e45b15f54bb331cdfa54bb37dad39fa54b9d6592cc53969913d72d58b967d966e9cdc629bdda0effaf200e9f262f55094ffcc9e8901c168a89d7443cda6a17160b6bfe83a489f8bcb3c8021a4c6190d53f8a8624e06ab5d22cc76ff112d4ceb2e78b7f915a42dd639d7d97ac0dfde29c645cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x40000081800000000000000000000000000, 0x200000000000000000041444047e054434400410000000000000000) :=
  ⟨k 4 4 4 4 9 0x1eb299489d828f9242d2a4e069ce58dc7a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x400300081800040000000000000000000000, 0x200000000000000000004444047e044420000000000000000000000) :=
  ⟨k 4 7 2 5 16 0x2133981c25cc588991a26c89894239cc1c29da7768d5dd5cb5210f95c95695635fcd81c3b2242ad0becc0bef8ad13b7c8315b45c06e2dc27359928d36912733941956d5aae25874def9f933df7699032adc6df7c8e44d726a8ce86a8da8b5f522cb82fd68fd04741194145c6b15402a828991146ac02cd412c32250d23ed59763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x400100881800040000000000000000000000, 0x200000000000000000004464047e044420000000000000000000000) :=
  ⟨k 4 5 2 3 9 0xf9a23429ab132559538ff2f9a143ee43c9ab3c85796e7372959893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x480100081800040000000000000000000000, 0x2000000000000000000044640c7e044420000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x31e3cc9d78fc24d71507db760fadfe3c5a1133ecf1516734299a97725266d5c4d8621e808093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x1400100081800040000000000000000000000, 0x20000000000000000000c4640c7e044420000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x6ce44b9721885dab5e77ab73e7193be73038c88f06d1eac0a7d9b1f160b6c4d7054824c28a34435683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x400100081800041000000000000000000000, 0x20000000000000000010c4640c7e044420000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1ca3792d878b13d9eef91348b9479059f7ecda499c322bb90d63983ccaabe5b629f16e91eef424f47aa5ff1bed2ac3e769418ad2a3efc5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x400100081800040000000000000000000000, 0x20000000000000000010c4640c7e044421000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x39aab0cd3dadabc12276f1ee05a24730744c1ca8b5dd62216145bb1708246365b847c5e27dce6ab3d3a88db35e8b5531a376f9e0d2d63cf164b7322130cb82dc6c1f0d1789df9b7bff2ec3e1b79f731b45f17696afe592d9a196458ab250b5628d26edcaedb250fbe6a372829b260fa2d009395a0b7133a8d6b598b1a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x401000081800040000000000000000000000, 0x200000000000000000004454047e044420000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2e68514b8f7b8ee66565cd3ae5535d247895fa458b7823cca819e5462452683b4825c49a030e156077231d374e676f37441ad4b049109f35f5fa2ce89f6dbff035de2c83925abc169c28458f3b553a96a4c877b52ad68b8cddfc7dbfc7255e0fa2c0624dc8e402872c84314bdcf97e9dc98d12dcfada07f2be78315b2f8b36afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x410000081900040000000000000000000000, 0x200000000000000000004554047e044420000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2efa6fa88003397c2a9624c788b9f8a826b83e345d69ca03e1c2542cf8b39bf340fe340eb4dd2e4d1690ed2e79032f8b4105c36fd5205b43a4bd603c4b77e3d69ce426b5302cacf963c48973da037532f2f31b5c6af4cbeead02bd76266e5e86adb21d7de03a232e2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x4410000081800040000000000000000000000, 0x200000000000000000004554047e144420000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x16e9cc6aad13bdb4415c4855a96aaaa9cef3b5dfd064feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x410000081800040000000000000000000000, 0x200000000000000000404554047e144420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x7a7ef2544896f01d78a07ba996a5e2f1fca7c23daa0bebf4c0f16bbba732d4b2aee3b91f75fbd6979b7cf2e5e80ebf9a67a052e927b40ea7b5724faf06e340f3447a3c5bb014c8c2cbb05e5e80eb95e3d040c8bad40a205618d3ae1449a9655b978901a2df13a160f42990daaee8ed3a7580d4b55a15e81df97fa556996014b3268d2c57321d7032fd52e26d12705014b2adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x408000081800040000000000000000000000, 0x200000000000000000005554047e044420000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x26d15ad5c79a6d3e35e4cd589b6724350a582a440b98ad5251aa79accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x400000081800040000000000000000000000, 0x200000000000000000005d54047e044420000000000000000000000) :=
  ⟨k 4 7 5 5 15 0x126a9733c94ef2e760124dd58d5c0e51dbf59640f39567a382c1f4b5761cf6498fae9567df4fd3fac14e9f5d2b47e9b10cc0f7b4cba80a6f58672937fcddbca80b03d0c1227d5957bcc416092e60332ed44009bf8becd9c96d689ed4dcb750fd7df51aeb9cc3965824d2f4c4705824cbf4e9c10aea3b00590d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x400010081800004000000000000000000000, 0x200000000000000000004444047e044460000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x9e50c8129089f2faf56b4c79a247b86648a2f25bf02fab15d0078e48fa00f5188d4b049391f8a1e5a9a9725ec62aa7d248865e23514e922e4740a5c2a5103065c93857365e521705f2d10f703c8b7da59266fb776f1def2677dbfcab7a059fcf0fe899e5647d23ec53aaf87321a67b1b5bfbafe931d56dc8899575ea2bfafadbec7bd022f54980952d288990dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x400200081800004000000000000000000000, 0x200000000000000000004445047e044460000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6a8b7540cd539963b60bc502c96f9795e25af328202c5a2db0481453048130c07b3696898cd32c0b18105f91575dd23b5705e39962a650582d5a810a24eaec8abb586e3c23d2b970bde607865a8ec69bfdcf6ae5354437028c4ed44a15e5bc4dc1f5605913b4ec972aa1b4cc8f8b6332421d0d2abad9cd23cd382ce6a152a8dcbe5b579248680c38544302e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x400000081900004000000000000000000000, 0x200000000000000000004465047e044460000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xb426a1f2869b26aaeb908aebbb97e2de2c89136abab5c5655f24c6913e4f964b72ffa139168946e25cd44635ed6a0a67c584d25a006b22196a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x400000081800004000000000000000000000, 0x200000000000000000004465047e144460000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb4f145e44a50274801a644c5b179112bf524f81d0ff48de55f1fe91af95e8e07eaec12fe5eac78e56fea127e40b766c569445c2f144d8ae0b2ad3257a8c7fa75e9691326f9792db9a5b5e8230fa301c571925a63f2dabface6e7719ad79502d7af599ab5e74d76ad79b5ea4789c50a5d7a204daffeab53d1e57e92bf8b1ac12ade8bdae9755d767c444ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x400000181800200000000000000000000000, 0x200000000000000000004444047e044464000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x139cbd78ab506a342bb2d1eca349b7870539d8dcb9e3494d182f2bdcd2d801a0c19a51a14d799d6d99bfcf126a4af07f489895a7ca955e995099c16e72f25be580e8beb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x400000181800000000000000000000000000, 0x200000000000000000004444047e044664000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x9a67f111f6209d2378ad9bd06441270a2df8f227cfd25093550ae77a3f5a774a82cab74930079e838f749e54988ead143e5416410bb561a4c4c80d49fa7166bf1bac917413c1133fda2b66ae9c8019d6883608bf978eb04ea6be2ce6c0db53ac0683949a49b88d79973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x400100081800100000000000000000000000, 0x200000000000000000004444057e044464000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x765190073c79d70bc7fd62df72f494c57983f0eaff234b7a84617352d32d5eb985e92a3e5a552d19ecd8dbca7defb16ef09f64c88b3ae548beb82dd2c5b9d3d074a7dc68ef82d09ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x400000081800100000000000000000000000, 0x200000000000000000004454057e044464000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x6254fa40794c082e5342ab8fe551c0d01059ed9af04436a52c7681c83b3a48b18b17aa7d1e070eae9255e933465c597389bc414852e4b71252ce856f0fad1b2fbd50c4982d52e778adfac8ba5ba4f96afac73e26cd6a59d3574a778ed23d934b8c5a732155daae3d029382c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x400000081901000000000000000000000000, 0x200000000000000000004444057e044564000000000000000000000) :=
  ⟨k 4 6 4 5 8 0x2d6e5e13f8f52e5cac926bc789745c5468c969aed5acaed9c2eb72cd6ff64d13bceb72cd44ecad361e52f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x400000081900000000000000000000000000, 0x200000000000000000004444057e045564000000000000000000000) :=
  ⟨k 4 7 5 5 14 0xd35a6cd297c7f290d16a373adca9391d8231ae76a0e56b0e222e0324b4d11d8e56b7099451b70b9915325bf4666ac5eefb5196cc122ed36cb52d568ba0d120382f52d3512bc9ac97ac9127c465a3355aa5d95efb922774d13379971623f08913f862d5693772bcf3c6d367ba2d9a32c4645d841b2b692b412e9244f946f01a0e2f528c5391f2db7e55e645b1416a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x400000081801000000000000000000000000, 0x200000000000000000004444057e144564000000000000000000000) :=
  ⟨k 4 5 4 4 8 0x72b52f9979d7b6e59d06589cf810d64f538031d13da60744c32b4d877964db38195af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x400100081800000000000000000000000000, 0x200000000000000000004444057e145564000000000000000000000) :=
  ⟨k 4 7 4 4 9 0x128f7825510a34f99e46b414a7dd05aa704b4cbd382dab41a4dd4e09e22474ae41e137f222d465b656c1f29266e368bb666b277cc9cebbc896c8f96611cd7b96a11a4cc568b4ac5fb07cd71e415689aaa0d56113bcb0b7dd96a5973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x400000081800000000000000000000000000, 0x200000000000000000004454057e145564000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x196d30f2d5c91325dcf2d5bd7873512f60bbaac012ea39cc9e9937cf1ab3a69b59361ab26d87a4051d0d1daa5d0dfaeebba79ee238089f0bba83af06f5d260fe2aacf69f0c846b549396c9e7139c653907a9f5590c89a2d1da44fb31941a759778cb56d4f24e755b658e035af2a117d94c9ded5926fb2a229824cfaad16a65985dcf69376af2be2403b54697701a96e5e0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x4000010081800006000000000000000000000, 0x200000000000000000044444047e044420000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1f6fd35faa47f81258664fa28aed295d641364ccbe2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x4000010081800204000000000000000000000, 0x200000000000000000044444047e044422000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x295645f49267ad93d54ff67b5c537db49afde0dda4be19fd3ed51913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x4000210081800004000000000000000000000, 0x200000000000000000044444047e044622000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x227d7afb2e868150d93e8756c48cd7335dc868cb4719c6fcb74c730330b9a9ac343f140bead8a8b24fb71a8ab1f2f2c932defcd21f9177ab11816a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x4000010081800004000000000000000000000, 0x200000000000000000044464047e044622000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1ab0d0afe95a209a7158e5013324e9745a4bd5d88ae8b95b91f8bd041e49225ed9a6b98bd013324ad22f1aa2e4982d9926a3e2dd31df1022264a09c5f9334f16597abc4c38ae66d921e958f324cadf668cf4937227d7899af17a6db2f3cbefd76267a3514b25c8969ebeb32482ecba2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x4010001081800004000000000000000000000, 0x200000000000000000044445047e044420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x159110286d17e513c031956268b955d72cdeaef04923446a7d0d53feb9cc0c8b75db9553caf11b39f663c6ae5984dacb5e44edf8a87897eb3f994e5ab2a0252c32a7b57d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x4000001081800004000000000000000000000, 0x200000000000000000045445047e044420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x169a1a24c440b50eee7814321b9ccce5732a609751e129319bcaa3d550b495526731db5d948cce4669c9b2dc137cdc20c768b31daa1598137cbd3e406946404c351bc082e49e37463116aec49d915b699b8fd28b9ccabc9b337076ccadaf4c0b9a73bb8dabe55198d4b4daccce49cc697409b5e834cf9dcab4da04959ae0471d9d429f4932e49bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x4010200081800004000000000000000000000, 0x200000000000000000044445147e044420000000000000000000000) :=
  ⟨k 4 7 4 4 12 0xa92a42893acb928ff22702f970959b36b7705d8b3ec97aca8c0956a16b4cb6a378bde6a160962f66c90f20b354203c476048c3e57241e9267e95275922ec57eadc7396be59de7c805cc849c2a395c2edfac7f540cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x4010000081800004000000000000000000000, 0x200000000000000000044465147e044420000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x22c02bd32a5e2b8daa98cc91430f169563cef6fb1ca7225c4576df6c73acb8a1ce7464ccd5ce6b5d856d0c0db971b54ba50130a6734a8e032734a8e382da78aa432e8be2c9685066ed7f3c9b851c70b47ba573983a568e4b55a2364f0a6d912112d1b98cdf3dd9cab1c8b8fa2ff317f0d8a93fc88b6afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x4000000081800004000000000000000000000, 0x200000000000000000045445147e044420000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x7a4af39a85d58ed22c46a8d86b3722ed9ca9a852fe94c953509916ed5fd649604960ab55bc53a60732ce876ab3a68d4b02699626bd5254f566bb1ec95849aed2dd46b8c39a9723d5a3188b577d86b8e56b3ecdcf5d83bc572ce80d42c0965a975fd265e76d3216f4a7de50f7a5dac3fcd9703d1c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x4010000081900000000000000000000000000, 0x200000000000000000044444047e044424000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x26efcd62e0f21b4932faf408c326258cde133b96dc126e98db0355a631e767d1ee246e4f783e5f4c7e5e2ddda6da429c598de3fb9d76c1a65d19b8476fb531b9dbff135dbbadd459c32c66edca2c8bc5a691e1c45da6678b972ce138cb36e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x4010000081800000004000000000000000000, 0x200000000000000000044444047e144424000000000000000000000) :=
  ⟨k 4 7 4 4 17 0x186c1fe992d86a26dfaa7912b76b992e0be262ff3a711d0ddad3a0d6e5163cd12299ad06a96d5ba796ed79664d9d59bd76aad928f6e4943a5a27556afeb418b53bbe4430f6667cb476e7e5ba52f05b35ce5affadd506ddfd4fcb1205bb5e369574322e13272e4b71da2cc76a9fa079c6d022e3164563⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x4010000081800000000000000000000000000, 0x200000000000000000044444047e144424004000000000000000000) :=
  ⟨k 4 7 4 5 14 0x2dadc5e6268b9863e244d39953e40be64885434d13084620c9cc23a679e2f32a72f93f7a537341af972fef31a95e66f32441af994e788b201575db96739256676a639c9569622d227d74350b5bd3047aa2481a732599b1b689b0e1b0459119bed60b58f2283957359cd5e2e65bb3339a3c3233b97a339a2354fe49ce937b54f4665782d1dbf5a7372c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x4000100081800000000000000000000000000, 0x200000000000000000045444047e044424000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x5a248ca0c1bedecb7b49aff283385b769a575ddf6e8bc2cb52c92a7d8dead6cf1e725f1297d1e41e46ac722596e6fe1b631297b96e3549615557d9aaa92c076efb799d46e97b9765ed3a4897a58acf6e293ce663a5f5da597a3746e16d86866d76ecd9a61cb373e86973b2a3d1b05d9625d0d76f5b54b062ba1e55adefbb75e26cb04659b12b2cc7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x404001000081800000000000000000000000000, 0x200000000000000000045454047e044424000000000000000000000) :=
  ⟨k 4 6 4 4 12 0xa5480bdf76f8a7c90179668a2180b524ebc666b05a55c78a4f7275e598972472fb33c5da844b4af2102d1e416a4e925cdc6ede879d14f9202c4b14daa9604f728524caacb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x4001000081800000000000000000000000000, 0x200000000000000040045454047e044424000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x76fdf6bf7966fba97e5925599267bd56c4c4d52ee0f9ab2cb63b78ad7cbfbd568edf2c86b8566a5a281c0baac3e4176016916a4d998135cf1e24b00b7c806a739af72ac66e494efe5a9724eb22567b90f154b329cb3b6314d0dbae099e7ecc13136c77dbb2f13b59dad3943408e3a1a59bbee817526ccd141225c872ca8a5873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x4000001081800000000000000000000000000, 0x200000000000000000045554047e044424000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x5692b8c7ba2d893a86acc8d25cca826a9c9255ff6fa313edbb44026834abf4441af5c8d1649a2cdc380b649a731da83549a2099e6cdce9a0d09b3789673adc4c4e6632a52fd367b952492cdd4f3a6a451e37dff6ea14f7ce77e29aec683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x4000000081800000000000000000000000000, 0x200000000000000000045554147e044424000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x9963d852e5467160ed42fad06d926d5a097012dfd2858b2d65b8b2cb027934e6ed305b79a24ae69cbfced7c6ee17dcb39a73959a4a2fd55dd6f2dd397cd99db744f04ab59bcd60461aa4ecb46cac663cca2aad0a4b3667b972ecac48d4bfcaad33c8b534df3a619e46322df765964c80bc80e654a5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x10100081800000000000000000000000000, 0x200000000000000000444444047e044420000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x14daf49824f8959e9b2fd1e93dd9e5447c567d6ab4af31192bc7fb75f9e16d8a7558c675b26eba342acc40f47e973ba60e9cc5bb779151755b697661d8ab5ae3327f13648f2a32e89d8acf231a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x100081800000000000000000000000000, 0x200000000000000000445444047e044420000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x72ab20f52ff43b679f7c8c1708b237ce93e1b091626d71c042d16477db2cb9c3bb99a59fa9acf3424e765b9bc1689705b63fae49ee5cf17d1316864150f52715f64abe51a6b5b0de3e5267c1765c56d57c56c5342cc7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x1000081800000000000000000000000000, 0x200000000000000000444454047e044420000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x1db6b727e20cfe2d144ba0ce69664f871c8d311dc76e3a3582db8c04e49b471cd7c99be068e869538f4593950aa0b84889af4424f946f21b5b9e8499508b0512f634cd8f2d568deab48f0516657236afeb61b44e99e76b64f0cf2d7fe196f85982da2c6b09bc42ce526ea36f98b016d7e14933e5be775cd309b45e8d6be52fcc36fb7c7dbf506a009a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x10000081900000000000000000000000000, 0x200000000000000000444554047e044420000000000000000000000) :=
  ⟨k 4 7 4 4 15 0x99acd6796fd79e69c24da8db21d0cee0bc5d2e4df97eb49ba311ded62e1a0c56351aa36dfb6403ad3867d7e945a23bda4cca925d7776bd0c96d01663c44cb21a344c99745f17cbf5fcfcbc5dadde74e703f8fafcb04f2d7ec523ce2867e9f024ce6f9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x10000081800100000000000000000000000, 0x200000000000000000444554047e144420000000000000000000000) :=
  ⟨k 4 6 5 4 8 0x38d23f17b2c92d33e5f2de4ad77430892d92f141c1675da4d60b81d2da5a64dd5392c18dfa4837d922a5a64e79a65a863212d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x10000081800000000000000000000000000, 0x200000000000000000444554047e144520000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1f3f9fbcea29f4dfbe8987396da9174ab641a4fcaa266926e578ef4e7a4f33a3b44e95fe78b2beb3a05b253790db7ff1e3b42be57f5e24ce75e0e16cf2798dcaf8adfbc7e57d6e372c86c664bf2fbc52295ac76dd6ba6759e4c984daffc332fa3a57e536d892e96f97f5b8deb4cc83bc0ba77d0cbba2d1c03578a20eb169df4424f8b071459977125ff5cf5b9ab418d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x81800000000000000000000000000, 0x200000000000000000445554047e044420000000000000000000000) :=
  ⟨k 4 5 5 4 7 0x9a838a044d24b330600730ce26ebe7366657c523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x4000081800000200000000000000000000, 0x200000000000000000000000007e000020000000000000000000000) :=
  (s 74 (s 100 c0.h (s 76 c1.h (s 70 c2.h (s 64 c3.h (s 136 c4.h c5.h))))) (s 90 (s 64 (s 131 c6.h (s 117 c7.h (s 145 c8.h (s 103 c9.h (s 138 c10.h c11.h))))) (s 76 c12.h (s 100 c13.h (s 88 c14.h (s 70 c15.h (s 118 c16.h (s 130 c17.h (s 58 c18.h c19.h)))))))) (s 86 (s 100 c20.h (s 105 c21.h (s 88 c22.h (s 70 c23.h c24.h)))) (s 78 (s 117 c25.h (s 103 c26.h (s 145 c27.h (s 131 c28.h c29.h)))) (s 70 c30.h (s 126 c31.h (s 102 (s 100 c32.h (s 76 c33.h (s 88 c34.h c35.h))) (s 66 c36.h c37.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4000081a00000000000000000000000000, 0x200000000000000000000000007e000020200000000000000000000) :=
  (s 86 (s 88 c38.h (s 100 c39.h (s 94 c40.h (s 136 c41.h c42.h)))) (s 91 (s 78 (s 68 c43.h c44.h) (s 90 c45.h c46.h)) (s 88 (s 131 c47.h c48.h) (s 94 (s 126 c49.h c50.h) (s 90 (s 131 c51.h (s 116 c52.h (s 136 c53.h c54.h))) (s 100 c55.h (s 92 c56.h (s 93 c57.h c58.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x4000081802000000000000000000000000, 0x200000000000000000000000007e200020200000000000000000000) :=
  (s 141 (s 74 c59.h (s 78 c60.h (s 83 c61.h (s 84 c62.h (s 76 c63.h c64.h))))) (s 91 (s 78 c65.h c66.h) (s 131 (s 93 c67.h c68.h) (s 126 c69.h (s 116 c70.h (s 136 c71.h c72.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x4000081800200000000000000000000000, 0x200000000000000000000000007e202020200000000000000000000) :=
  (s 76 (s 145 (s 98 c73.h (s 74 c74.h (s 90 c75.h c76.h))) (s 129 (s 130 c77.h (s 74 c78.h c79.h)) (s 73 c80.h (s 65 c81.h (s 169 c82.h c83.h))))) (s 91 (s 88 c84.h c85.h) (s 86 (s 73 (s 88 c86.h c87.h) (s 129 c88.h (s 145 c89.h c90.h))) (s 88 c91.h (s 73 c92.h (s 70 c93.h (s 85 c94.h c95.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4000081800000000000000000000000000, 0x200000000000000000000000007e202220200000000000000000000) :=
  (s 129 (s 91 (s 69 (s 130 c96.h (s 76 c97.h (s 136 c98.h (s 70 c99.h c100.h)))) (s 73 c101.h (s 77 (s 78 c102.h c103.h) c104.h))) (s 73 (s 88 c105.h c106.h) (s 77 (s 88 c107.h (s 95 c108.h (s 94 c109.h c110.h))) (s 69 (s 83 c111.h c112.h) c113.h)))) (s 117 (s 91 (s 137 c114.h c115.h) (s 131 c116.h (s 136 (s 90 c117.h c118.h) (s 146 (s 86 c119.h c120.h) (s 141 (s 76 c121.h (s 86 c122.h c123.h)) c124.h))))) (s 141 (s 85 (s 137 c125.h (s 65 c126.h c127.h)) (s 125 (s 65 c128.h c129.h) c130.h)) (s 137 (s 85 (s 147 c131.h c132.h) c133.h) (s 145 c134.h (s 133 (s 147 c135.h c136.h) (s 147 c137.h (s 165 c138.h (s 159 c139.h c140.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x81800402000000000000000000000, 0x200000000000000000000400007e000020000000000000000000000) :=
  (s 116 (s 75 c141.h (s 82 c142.h (s 68 c143.h c144.h))) (s 86 (s 137 c145.h (s 121 c146.h (s 105 c147.h (s 153 c148.h c149.h)))) (s 126 (s 128 c150.h (s 140 c151.h (s 152 (s 68 c152.h c153.h) (s 146 c154.h (s 92 c155.h c156.h))))) (s 121 (s 140 c157.h (s 138 (s 128 c158.h c159.h) (s 130 c160.h (s 132 c161.h c162.h)))) (s 91 (s 128 c163.h (s 132 c164.h (s 130 c165.h c166.h))) (s 141 (s 66 c167.h c168.h) c169.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x81800600000000000000000000000, 0x200000000000000000000400007e000022000000000000000000000) :=
  (s 86 (s 127 c170.h (s 141 c171.h c172.h)) (s 116 (s 74 c173.h (s 77 c174.h (s 83 c175.h (s 68 c176.h c177.h)))) (s 128 (s 127 c178.h c179.h) (s 74 (s 126 c180.h (s 131 c181.h c182.h)) (s 146 c183.h (s 98 c184.h (s 140 c185.h c186.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x81800400020000000000000000000, 0x200000000000000000000400007e000222000000000000000000000) :=
  (s 141 (s 116 (s 129 c187.h (s 97 c188.h c189.h)) (s 130 (s 146 c190.h c191.h) (s 126 c192.h (s 138 (s 146 c193.h c194.h) (s 132 c195.h c196.h))))) (s 129 (s 146 (s 78 c197.h c198.h) (s 116 c199.h c200.h)) (s 105 c201.h (s 117 c202.h (s 121 (s 159 c203.h c204.h) (s 125 c205.h (s 97 c206.h c207.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x81802400000000000000000000000, 0x200000000000000000000400007e000222020000000000000000000) :=
  (s 69 (s 84 c208.h c209.h) (s 75 (s 125 c210.h (s 149 c211.h c212.h)) (s 83 (s 141 c213.h c214.h) (s 71 (s 82 c215.h c216.h) c217.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x81800400000000000000000000000, 0x200000000000000000000400007e002222020000000000000000000) :=
  (s 105 (s 79 (s 71 c218.h (s 86 c219.h (s 141 c220.h c221.h))) (s 75 (s 86 c222.h (s 92 c223.h c224.h)) (s 87 (s 71 c225.h c226.h) (s 86 c227.h (s 78 c228.h (s 84 c229.h c230.h)))))) (s 117 (s 91 (s 57 c231.h c232.h) (s 86 c233.h (s 96 c234.h (s 131 c235.h (s 141 c236.h (s 121 c237.h c238.h)))))) (s 69 (s 121 (s 141 (s 79 c239.h c240.h) (s 159 c241.h (s 143 c242.h (s 155 c243.h (s 137 c244.h (s 149 c245.h (s 151 c246.h (s 139 c247.h c248.h)))))))) (s 129 (s 91 (s 128 c249.h (s 146 c250.h (s 137 c251.h c252.h))) (s 83 (s 126 c253.h c254.h) (s 79 (s 128 c255.h c256.h) c257.h))) (s 141 c258.h c259.h))) (s 65 (s 125 (s 87 c260.h c261.h) (s 141 c262.h c263.h)) (s 75 c264.h (s 83 c265.h (s 87 c266.h c267.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x400081900000000000000000000000000, 0x200000000000000000000400007e000420000000000000000000000) :=
  (s 129 (s 81 c268.h (s 91 (s 82 c269.h c270.h) (s 90 c271.h c272.h))) (s 105 (s 92 c273.h (s 90 (s 131 c274.h (s 146 c275.h c276.h)) (s 96 c277.h (s 98 c278.h (s 91 c279.h c280.h))))) (s 81 (s 141 (s 82 c281.h (s 70 c282.h c283.h)) (s 125 c284.h c285.h)) (s 141 (s 97 c286.h (s 85 c287.h c288.h)) (s 121 c289.h (s 133 c290.h (s 125 c291.h c292.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x600081800000000000000000000000000, 0x200000000000000000000400007e100420000000000000000000000) :=
  (s 92 (s 74 c293.h (s 79 c294.h (s 64 c295.h c296.h))) (s 98 (s 91 (s 146 c297.h c298.h) (s 82 c299.h (s 79 c300.h c301.h))) (s 74 (s 96 c302.h (s 95 c303.h (s 93 c304.h c305.h))) (s 90 (s 146 (s 77 c306.h (s 105 c307.h c308.h)) (s 116 c309.h c310.h)) (s 96 (s 82 c311.h c312.h) (s 82 (s 93 c313.h c314.h) (s 88 c315.h (s 78 c316.h c317.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x400081800000000000000000000000000, 0x200000000000000000000420007e100420000000000000000000000) :=
  (s 124 (s 102 c318.h (s 98 (s 93 c319.h (s 125 c320.h (s 137 c321.h c322.h))) (s 93 c323.h (s 91 c324.h (s 96 (s 105 c325.h c326.h) c327.h))))) (s 79 (s 105 (s 149 c328.h (s 139 c329.h c330.h)) (s 117 (s 149 c331.h c332.h) (s 81 c333.h (s 141 c334.h (s 125 c335.h (s 121 c336.h c337.h)))))) (s 74 (s 149 (s 105 c338.h (s 97 (s 93 c339.h c340.h) (s 93 (s 73 c341.h c342.h) (s 73 c343.h c344.h)))) (s 144 (s 131 c345.h (s 121 c346.h (s 141 c347.h (s 133 c348.h c349.h)))) (s 105 c350.h (s 117 c351.h (s 93 c352.h c353.h))))) (s 139 (s 69 (s 105 c354.h (s 98 c355.h c356.h)) (s 105 c357.h (s 81 c358.h (s 93 c359.h c360.h)))) (s 98 c361.h (s 128 c362.h (s 140 c363.h c364.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x50081800000000000000000000000000, 0x200000000000000000000440007e000420000000000000000000000) :=
  (s 93 (s 146 c365.h (s 149 (s 74 c366.h c367.h) (s 95 c368.h (s 129 c369.h c370.h)))) (s 105 (s 74 c371.h c372.h) (s 97 c373.h (s 129 c374.h c375.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x40081800000004000000000000000000, 0x200000000000000000000441007e000420000000000000000000000) :=
  (s 136 (s 149 c376.h (s 129 c377.h (s 133 c378.h (s 125 c379.h c380.h)))) (s 82 (s 129 c381.h (s 97 c382.h (s 121 c383.h (s 81 c384.h (s 73 c385.h c386.h))))) (s 118 (s 97 c387.h c388.h) (s 76 (s 166 c389.h c390.h) (s 64 c391.h (s 70 (s 148 c392.h c393.h) c394.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x40081800000000000000000000000000, 0x200000000000000000000441007e000420004000000000000000000) :=
  (s 84 (s 81 (s 82 c395.h (s 141 c396.h c397.h)) (s 97 (s 116 c398.h c399.h) (s 93 (s 82 c400.h c401.h) (s 85 c402.h (s 95 c403.h c404.h))))) (s 129 (s 82 (s 92 c405.h (s 81 c406.h (s 116 c407.h (s 102 c408.h c409.h)))) (s 92 c410.h (s 86 (s 154 c411.h (s 136 c412.h (s 100 c413.h c414.h))) (s 98 c415.h (s 78 c416.h c417.h))))) (s 79 (s 105 c418.h (s 81 c419.h (s 121 c420.h c421.h))) (s 119 (s 81 (s 92 c422.h c423.h) (s 93 (s 82 c424.h c425.h) (s 85 c426.h (s 125 c427.h c428.h)))) (s 64 (s 93 c429.h (s 81 c430.h c431.h)) (s 82 c432.h c433.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x481800000000000000000000000000, 0x200000000000000000000444007e000420000000000000000000000) :=
  (s 131 (s 104 (s 97 c434.h (s 91 c435.h c436.h)) (s 124 c437.h (s 139 (s 93 c438.h c439.h) (s 149 c440.h c441.h)))) (s 124 (s 86 c442.h (s 146 c443.h (s 91 c444.h c445.h))) (s 133 (s 91 (s 104 c446.h (s 84 c447.h c448.h)) (s 141 c449.h (s 92 c450.h (s 86 c451.h (s 146 c452.h c453.h))))) (s 125 (s 136 (s 92 c454.h c455.h) (s 146 c456.h (s 138 c457.h (s 140 c458.h c459.h)))) (s 132 (s 97 c460.h (s 119 c461.h (s 144 c462.h c463.h))) (s 127 (s 141 (s 104 c464.h (s 144 c465.h c466.h)) c467.h) c468.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x81840000000000000000000000000, 0x200000000000000000000444047e000420000000000000000000000) :=
  (s 124 (s 98 (s 121 c469.h (s 131 c470.h (s 136 c471.h c472.h))) (s 86 (s 85 c473.h (s 93 c474.h (s 69 c475.h c476.h))) (s 104 c477.h (s 74 (s 152 c478.h c479.h) c480.h)))) (s 129 (s 146 (s 82 (s 78 c481.h (s 141 c482.h c483.h)) (s 88 c484.h (s 100 c485.h (s 76 c486.h c487.h)))) (s 136 (s 92 c488.h (s 98 c489.h (s 140 c490.h (s 104 c491.h (s 86 c492.h c493.h))))) (s 116 c494.h (s 138 (s 86 c495.h c496.h) (s 120 c497.h c498.h))))) (s 132 (s 119 (s 93 c499.h (s 141 c500.h c501.h)) (s 104 c502.h c503.h)) (s 125 (s 136 (s 104 (s 87 c504.h c505.h) (s 84 c506.h c507.h)) (s 121 c508.h c509.h)) (s 121 (s 136 (s 104 c510.h (s 92 c511.h (s 98 c512.h (s 146 c513.h c514.h)))) c515.h) (s 131 (s 93 c516.h c517.h) (s 127 (s 93 c518.h c519.h) c520.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x81804000000000000000000000000, 0x200000000000000000000444047e040420000000000000000000000) :=
  (s 124 (s 142 (s 85 c521.h (s 93 c522.h (s 127 c523.h (s 97 c524.h (s 105 c525.h (s 77 c526.h c527.h)))))) (s 86 (s 137 c528.h c529.h) (s 78 (s 146 c530.h c531.h) (s 70 (s 138 c532.h c533.h) (s 62 (s 146 c534.h c535.h) (s 166 c536.h (s 158 (s 46 c537.h c538.h) c539.h))))))) (s 136 (s 129 (s 95 c540.h (s 137 c541.h (s 144 c542.h c543.h))) (s 144 (s 125 c544.h c545.h) (s 137 c546.h (s 95 c547.h (s 74 (s 121 c548.h c549.h) (s 151 c550.h (s 158 c551.h c552.h))))))) (s 138 (s 70 (s 74 c553.h c554.h) (s 100 c555.h (s 142 c556.h (s 82 (s 121 c557.h c558.h) c559.h)))) (s 128 (s 142 c560.h (s 150 c561.h (s 154 c562.h c563.h))) (s 154 c564.h (s 150 c565.h c566.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x40000081800000000000000000000000000, 0x200000000000000000000444047e044420000000000000000000000) :=
  (s 86 (s 85 c567.h (s 124 (s 93 c568.h c569.h) (s 104 c570.h (s 120 c571.h (s 127 (s 131 c572.h (s 119 c573.h c574.h)) (s 119 c575.h (s 129 (s 71 c576.h (s 50 c577.h c578.h)) (s 84 c579.h c580.h)))))))) (s 82 (s 85 c581.h (s 104 (s 81 c582.h (s 91 c583.h c584.h)) (s 74 (s 96 c585.h c586.h) (s 116 (s 141 c587.h c588.h) (s 96 c589.h (s 91 c590.h (s 81 c591.h c592.h))))))) (s 70 (s 116 c593.h (s 128 c594.h c595.h)) (s 142 c596.h (s 100 c597.h (s 64 c598.h (s 88 (s 62 c599.h c600.h) (s 136 (s 58 c601.h c602.h) c603.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x81800000000000000000000000000, 0x200000000000000000004444047e044420000000000000000000000) :=
  (s 142 (s 90 (s 128 (s 129 c604.h (s 119 c605.h (s 139 c606.h (s 144 c607.h (s 84 c608.h c609.h))))) (s 132 c610.h (s 136 (s 104 c611.h (s 146 c612.h c613.h)) (s 135 c614.h c615.h)))) (s 86 (s 124 c616.h (s 129 c617.h (s 104 c618.h c619.h))) (s 116 (s 93 c620.h c621.h) (s 92 (s 128 c622.h c623.h) (s 104 (s 96 c624.h c625.h) (s 96 c626.h (s 128 c627.h c628.h))))))) (s 146 (s 86 (s 124 (s 85 c629.h (s 93 c630.h (s 129 c631.h c632.h))) (s 120 (s 136 c633.h c634.h) (s 136 (s 129 c635.h c636.h) c637.h))) (s 136 (s 104 c638.h (s 74 c639.h c640.h)) (s 128 c641.h (s 132 (s 154 c642.h c643.h) (s 120 c644.h c645.h))))) (s 128 (s 136 c646.h c647.h) (s 132 c648.h (s 136 (s 104 c649.h (s 92 c650.h c651.h)) c652.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 81 u0 (s 105 u1 (s 97 u2 (s 93 u3 u4)))) (s 94 (s 85 u5 (s 93 u6 (s 77 u7 (s 97 u8 u9)))) (s 130 (s 104 u10 (s 129 u11 u12)) (s 126 (s 124 u13 (s 74 u14 u15)) (s 118 u16 (s 102 u17 (s 98 u18 (s 138 u19 u20))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
