import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x81000020000000000000000000000
private def initB : Nat := 0x200000000000000000000000007e000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro r hp0 hp1 hp2 hp3 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 115 ∨ i.val = 89 := by decide +kernel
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
      rw [hc_ofNat 89 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 115) ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xb5b87eb72f30aaa9282a34a6aead352bb0a836a3ac3b56a7a17632a4534174a07533549b587c8a50526b60624ba52e828f3944998c5c88949e98849c9f9a4e9083963755a23a383d8e9d63643c7857495a79674a7b87918b42433e69614f517d5e685b489789407780934c4745955d5f814d9285
private def palNc0 : Nat := 0x1ebe35adb67e3baaa9b02a41a834ae5336a732a37ca133aca0a676a46b582e62743d8a603799509c395a56388f3c643aa56782447552949b4b9049639f4f84549d9a43618b9679557d425e98885b9ea2914e5c8368787b3e698e4597514a4077578748805f474c5d898c958593814d92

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
private def c0 : Box (0x50000814000a0000000000000000000000, 0x200000000000000000000000007e000000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xb3646a17e0326590a1ef88d72da45d9699205c1af1b3cf68d6e36ac925ba66b1d89afc50bfae12879562911fe42bfa58f61c32e714f14db4a5588f18aee0b9ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x5000281400020000000000000000000000, 0x200000000000000000000000007e000080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x2c6cb1b6853e473f6c20dccd42703bcb702a96e72882969b51d795d6bdb6877739d52061b53814c9bcae771a19623f4c57c6afbb5f03e6a9aa3aa27e9aae01c7e5827cf8afe90bc33e5ed356c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x25000081400020000000000000000000000, 0x200000000000000000000000027e000080000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6225d96d1e8dc826693458d30675dad1f6be5f0a49e1f17b65d7b931486388fbacc733484ed71b2422feb06eb8d537531ab321a991a76bf5199677545c511988c17af10b5ed2d5e1db6c225a339cf2d20ff56ace96d89678f8796caadf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x80005020081400020000000000000000000000, 0x200000000000000000002000027e000080000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x3244fac3a0cda39d1abb1b7189bf5256d51e4bf6ab6331e474cf7dd0e6c3f2c240ee7b8bbc80f0d5ed565e02f731e0e72b5f181b499f64a341c68c7d4f264b0d198974998c33f92b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x5020081400020000000000000000000000, 0x200000000000000008002000027e000080000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1236c6ed28b7bd26a978a1330c873b9dcd8af4445ef6e968da2debea7834fbe8dea1330cc27cdd99178489e1227badbd7e5b6db14784d238d7d61c6190d0a52da5b55ded5a0d233460744c56e6dc6ff6d577fd0e4d7da133fa3e6aa41ff2eda4cc3364ea1bbfaec663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x80005200081400020000000000000000000000, 0x200000000000000000002002027e000080000000000000000000000) :=
  ⟨k 4 6 3 4 9 0xa4856d721b14f050d31d8f707aecb2d74c8875da748907b5c93486da6c59c26c985fd55385aae943579d53cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x5200081400020000000000000000000000, 0x200000000000000008002002027e000080000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x10debdf2d5a4d0e5026e65691a754e2693e0ae258575fef6214d0226ac3aef241f01a85af02b9d3b3430571a84e4d0fabb4af36ad66aa47febd6bb56a629a3158a4cc6e3796d0d220d77e59314b2d6a927c40af96a33facc9b6dc7fcb6194dabfd5132fdc399cdf3c869964749955b8d1be061cdb98aad054570f61bbada7c8a7730a709b1a67ab2e9fe7bb853a186706c1c6bf27aa0ae29ab48be0ec623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x2005000081400020020000000000000000000, 0x200000000000000000002022027e000080000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x3cd8387048eb578f375622258d96fd4ba61c6e7336769108fc197ee9217cb7a4d5657c3d83f1b289f0785b2dce6e0d8b7985364be7969f3bac359161e589cdd6cbecb87a222ff234e66c9d58359d38cd5e8c6ccb77e3e70619b2ef841bf5b57a32f376315462acb314bf258c5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x2005000081400020000000000000000000000, 0x200000000000000000002022027e000080020000000000000000000) :=
  ⟨k 4 7 4 5 11 0x19277a6d2dfa12ab910c6db4562b9d74b4efaa72ccb6d17537535b2ded6abd8c1ad3cc9e659a6d62e298674bf5799ac514e86d52e70d4b7466258af6d6a6cb36220dd4d31d57a9bd4e46bce122912e36c1e66fb3e6fa5641e6db68a59806b6ae76b8df249aa4ce959d82dbe52ced69235d8ea7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x5000081400020000000000000000000000, 0x200000000000000000202022027e000080000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x86f936d1adac26e6d8a744fc44cb322cc10d96f75e3244ef2fdd8b21b07464ed33f072c4e67cc26a31b6f0d38936eb91193c36caf292234e72cd536b74945d39e0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x40002814000a0000000000000000000000, 0x200000000000000000000100007e000000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1393a65e01c84a57b8f90d51e4eff6493e66cc339c0e76681ad0e68362967d94236ec34698f7148d603b1a2ce3ead02f14426db484b299c250f10accab3c9571e121dca808c5e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x4000281400028000000000000000000000, 0x200000000000000000000100007e000080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xed6777cb17da03b59cc2b9da8b54418d3a59ae5599aaad1aa59a0d26ff344b39a9799a7de1549f312ee6ccdaa715d16ccbca24a1cd36c1f4bce615da6586c61a8d13d1c2356049530fc1e46c19834dd6fa42f0459b56b49ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x4000281400020080000000000000000000, 0x200000000000000000000100007e000088000000000000000000000) :=
  ⟨k 4 6 4 5 12 0xcbf9526f3528a5c1295d0b8a6834cf335b82391a6d5a297601933dd75fd33ced619b31563b17d95a08d36ad139b5627d63df3ac21e66eb326ccc663dbbfcbec88d3955be4eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0xc000281400020000000000000000000000, 0x200000000000000000000100007e000088080000000000000000000) :=
  ⟨k 4 6 2 5 11 0x333b5c768ed0af39fab50d38a30663e6ab3bded8da43f45f2edcf39857636ebd8daa634c562995330d9d0d962a8015c2704f66a1159b3607096ac09de49875b6d1a30d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x4000281400020000800000000000000000, 0x200000000000000000000900007e000088080000000000000000000) :=
  ⟨k 4 6 3 5 9 0x296992a90d973b8d25589ca8b1466ce66b112d9631213562d3d9a74c5e12a364c5058a744dbb13a6733447e17d906569b172489c494684dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x804000281400020000000000000000000000, 0x200000000000000000000900007e000088080800000000000000000) :=
  ⟨k 4 5 2 3 11 0x12dfda4cb6ed93a20737c8aab36b26696ec65bf5994b18f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x4000281400020000000080000000000000, 0x200000000000000000080900007e000088080800000000000000000) :=
  ⟨k 4 7 3 5 12 0x64f6cb9b76da3dc44816313b6eb55514d8a550b243137cdfea6e6dd4684de6c2469a4d5ecd2a1aaaf49dcd65a60a7e95e26db7421aeeb1fe90e06caccc5752c45404de6dd5afdd69042ec588f52556505f66cad29de4dc6f6bbabd0391aa8b309c4d3cb5ea312f668883e26caaedbfa9d6cd24daaa13bce80d0b121ade6d9f1342b75a2cd99873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x4000281400020000000000000000000000, 0x200000000000000000080900007e000088080800080000000000000) :=
  ⟨k 4 7 3 4 11 0x1f916f5522668df22268b39a55018a896cceacd30763f09fac815a6e2ce1a6e3f88fa936683506a369b8b31e78421e85e61b4ce129d7b6998ced76c36a99b704db8d3841304d68e348f2c79a3faeb81f57840e65fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x24000081400028000000000000000000000, 0x200000000000000000000100027e000000000000000000000000000) :=
  ⟨k 4 7 3 4 15 0xc9bdc4af93d3a5866727b5656513da2af7aa19f87f36522f0f6099f832df278cd698bf7098ed11aa3b1b58ed5651ed3acaecfe7d7b3316ed50b75ebd8cfb89246937d8804b07cb8b395b95c48ab01a03e68d318c901c8cb22c5a6c92acc84605da76d3a74e192e4e4496bacd7f3c3ddc6c2dbad12229169b319b32cc2f5d268b1ae936ceecf127deaf0cd46fa9b18d341cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x8006000081400028000000000000000000000, 0x200000000000000000002100027e000000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x186cd59effb93a9b9a55ba8b0f4cd2adfcba254743cdbe5c6b5e2aa576601e96ed625e0e86a1f2bb5e67fbe1ffb34dc684b91eadc3fc2d53dc6d699b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x6000081400028000000000000000000000, 0x200000000000000000802100027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x42dea7ad66eedc140fea6961b44f60c96005e1771bad3074993892d1992cc69fd7eb51364f5b45cebf4c0edf73b44996f52c743469b0df5a85895264635873555a3d796f8186d9ed3af4e968d72ddd9d274b3e745da676fd653b8fd0d61b63112cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x2004000081400028000000000000000000000, 0x200000000000000000002300027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x11b458278b77cbd981f7fd8be8b06f9b49f2f3272ac6787d5a693709816c9daf7ff24d53fbcca598d3c494d13feb35938128bd2e36a15cdc6f748bc6beb2cfa646ab8cc43addfcb09d17d4dd5d9c2934328cb18ce47937eaab8d2d354d8edaca6ed48ea6d91543c15098ad57da16ee478dd26d8daf0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x4000081400028000000000000000000000, 0x200000000000000000202300027e000000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x2f3bc7a41c410d7533bb36b623e71b659c7f5b77d3e617769baf96158aa33966d7f5d27ef47cbc3ba99fe8d9b2da4c5e7cb0a344b3182f5331ecd1b3dafd69951316a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x4000081600120000000000000000000000, 0x200000000000000000000100027e000008000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x44d62e334cbe0f52a473628cf884348f206a9c9a3ce07662bcd1b3b5a65d984a259d0cf0fd783bcb174403851ef39660963587ec9d0d98aa849a443dfabebea62a08f751e96696e78d667c3dae16f37058bff7420bfab75d4cd787d0ea6b8c399f486b0aecdf4745b27a78b6f335b73ab11c05a689eaec52bd5d4c1da997693250e19e4c98580dea0f7ea81e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x4000081400320000000000000000000000, 0x200000000000000000000100027e200008000000000000000000000) :=
  ⟨k 4 7 3 5 16 0xf354beb1e6f533da67e18721ec23494f5843d9a4762e896992dc4e99cca6f8a36d23f051bd07321a4762ce7a544031db83d69841fa7abb64ce646cd47b592d33599ddb69d7ea2188d27fa827ea8ce7a5a2dcac0bd6d69745e0dea1cea86e6f34682998eeb0ca17954232d1ebce9f591e59a6d0daf5dd613⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0xc000081400120000000000000000000000, 0x200000000000000000000100027e200208000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x17996f87d27fa570e2d3848f701b0d5b9bacc261376b0da43fc2e03687981186a0d62527f9026b4ed32cd468914ad34481384e96eddaf6f4cd1294c799cdd6fa584deba1a87ce59be1169bcdd2026e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x4200081400120000000000000000000000, 0x200000000000000000000900027e200208000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x84dd74394dd283cde68d613588a7c1ebd6db4d967d8d1e6991acf9f588dc014a2e234d998c86b8d86e0baea530e117758a4a7f9dc39734399b7382cd00f3019cd66f0d37d60d699b5fa66e990f6c9ecfae9ba4dceff78731e72cce68b76f84bf33d090a14dea55487344787b148825e937d79d8ed2988752be0759992d4ae4a65fd60c39ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x4000081400120000000000000000000000, 0x200000000000000000000920027e200208000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x26a6b37a1b79a6ebb2cd222802429ad31db35455b48beb8db37d1697f97a53a01a76904d17d10eb4a530a70b4cb3e68936fd453bd28db529fc90248761cc139dfa894c12094a61c17d826afaf5d33c1baede59f6ef594f6eb0a6631e6f933e96256b99f071b7a9fa6156bed58ff48c6e3755ae03a863490629fbc3b88dd26a4f98734b2c93f5e9d9b2684f06e0e722ff0a663bac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x24000081400020020200000000000000000, 0x200000000000000000000100027e000108000000000000000000000) :=
  ⟨k 4 5 2 5 10 0x7abac2d97b1dd5ece86f751270b6ff85abd9d09069d2dba364534b34d879b25917de43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x40024000081400020020000000000000000000, 0x200000000000000000000100027e000108000200000000000000000) :=
  ⟨k 4 4 2 4 5 0x8da6ef36b28cd5805d66999912eaceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x24000081600020020000000000000000000, 0x200000000000000004000100027e000108000200000000000000000) :=
  ⟨k 4 5 2 4 9 0x12d32623e7cbdf0af18dd9436590bd7d05a7835b990ef2234c66cf26d1d3983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x24000081400020020000000000000000000, 0x200000000000000004000100027e200108000200000000000000000) :=
  ⟨k 4 7 3 5 10 0x85b53483f61f2635e7eb65c6fa7ce96d7f7e990da3d0982b33318d06b55ba126ea8de49dbeadbbc6824ed5d6cb324ec8c328590d46b2825198d62499a05f536590ec774ce168de6721baaccc2b36e0e284385c5bf790c6990dabfeab3704e0e68288759d5b24431a775ba4d26c968bcc1224ccf99938975a10d32f921810d3b1da53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x24000081400020000004000000000000000, 0x200000000000000000000100027e000108020000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2b2791a21f040c364bac8f74890bb306b338240b6ca300a99d8ed544acfd5e195d93b3069893751ac0681e824aeb689ba5163b4a78d81201f4b506e1e8a725956eacb35ccd91b5f8c7ea34c6b8536453098f7686ff702e59db7db95e3a367eb21e245ed333c0ee268bd1241b12ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x24000081400020000000000000000000000, 0x200000000000000000000100027e000108020004000000000000000) :=
  ⟨k 4 7 3 4 15 0xd4e046232193234f4531dd624de6d8f57bd300b8db83e1f257b9e40f21a04f1363ba66aaa5ec89fab4d2990e56d37c4e9d5317c519990383f4824c640c9598d7ea33b0fc9a75e66a0fe86b45c26f9f6e74baf6de9264cf32df12b4c878106d1f199c6d02f64259d63fd664256b89332d9d8c5a644785e1ab3a1a3375974b6763d5080456649b61b615914cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x404000081400020020000000000000000000, 0x200000000000000000002100027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x20d967cdc2c1a1c36a1ec6870e9eb02fe6e7743da4384a8340e75a737ac1def5ef02cc6ab75e599c2c907d54b2b4e498d3b4ef33b371fce2f3aa1a97fc0b19dcdeef252cd9980dbaf2c5278946773128407abf2735db76dbb692ae4633c1be6cf69f0ee9344690dc8de00e6cce66a1766f22a91559e73755af049ac0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x8004020081400020020000000000000000000, 0x200000000000000000042100027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 16 0xe690c657ef665978aec69f34a7d40adc5ee3cf5a1d9736757d39a832bc25c505fabdc298b0369b7f2ddaa40db83a66f36af703552ca1debd332cd0d86937c36e0db98bf48759702de6bab730212c6bc1edb073b6b473e25bb1a4cf5fa837b9e330e699d2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x8004000081400060020000000000000000000, 0x200000000000000000042102027e000108000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x149b49f73ac579be120f86e1e7af0f69dae299a6167dc5229a2d18f5817690c8739c8f3af1a467934ef1a7a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x8004000081400020020000000000000000000, 0x200000000000000000042102027e000148000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x21a4b8dc994cc87b542607305412d8ee768734a7a9dae4388e04758299ea641d0513d0bca10cf2197ac0b05fee37d379db57929e0c968b41beb493b9dd298341b0da62530e04f5daeed48f9b48e6c4186752bc21f51ebba72351b6b5b9dcdd291a8d51adce4653a5acc6e14f50e7b60e3544f2923d66eb24151e11c39e0dc3e2486d95e01675a174403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x4000081400020020000000000000000000, 0x200000000000000000842100027e000108000000000000000000000) :=
  ⟨k 4 7 4 5 16 0xb4cd077f9a37bb7d222645e922e8b64d78034abf5b0301b6343391fbae8fed7965c88ecfa855d240fea6967ceb6b1776e193a0d3b1a8c76f75f53007341c27abe90265915c06f704b62c128351aaad25963d3e016f34970157d4e86d8fc54684f92677417581696f5fadd27bd88eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x4000081400020000000000000000000000, 0x200000000000000000002100027e000108020000000000000000000) :=
  ⟨k 4 7 5 4 14 0x326a3f581e67c9b021681ff5f0e86de6ca6150d9661dc165bfd61b4eb07a1dceb066341a375ed277810d0f0323cb66642c8571e2935a6f92a0503e6b4da2c526acee6e155f506f351b95634f46cd9f2de14772d320dfe7034d014f9f24c36f46084d99fed27e8b3466650bcc8f39180d661246bcd2d391535e685316a5d5855b002643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x140002810000a4000000000000000000000, 0x200000000000000000000000007e400000000000000000000000000) :=
  ⟨k 4 5 2 2 7 0x262bf51c28abcdca9cf8b64140686592ac0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x14000281000024000000000000000000000, 0x200000000000000000000000007e400080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xf9a5a2d570b07ec5d398a52f69b14dc21731e284e22d147a54acbe5eaf74aa3f2c5263a722305b275c853aa7e94192f963403c519b35d0a4f145ce1f22d9f26468c7368aadb305a342dd03a9669c198db6f9663bc8eb0f53a4348978009d8cd257fedac92bda9453648b605f00b57b27c3bb04a0d0943057b91c0d66ea4039619a185799b85ee50be51152f49b830a6b4ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x40002810000a4000000000000000000000, 0x200000000000000000001000007e400000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x28dcaf555c4da97a2e3a5aac66b32c72cd86e8b3e2cb306db00755a172b5d83dd36da74704e76a57d38128e0cd7d3f33b1c8f1b3e2d560cf158f1dee03c80ee883b3ea5012fe292b0febcdbffb13719566a6b638a62c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x4000281000024002000000000000000000, 0x200000000000000000001000007e400080000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x4cdae1e4aa29c31c1952f961b6881365ba57197180db6b17f90dbc228f9d5f6de0c514e0719a0e709bd5d280d16232d369f769ae391c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x4000281000034000000000000000000000, 0x200000000000000000001000007e400080002000000000000000000) :=
  ⟨k 4 7 3 5 13 0x19581a479ea5d89dc3835d8d0428352cecbf5b1a334d82ae66c3073a8723d63a1e7396ef797e571f965952e225345feb2da83f54eea20816897993a6165cb3a55bf978e0cfcbaa7e9fbcf6fdf2dd862113eaece8f4e6920ce98b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x4000281000024010000000000000000000, 0x200000000000000000001000007e400090002000000000000000000) :=
  ⟨k 4 7 3 5 12 0x53671265aad165b8dcedb3a53e44b9a6837573a55832ff375d40cbb4c35067cd2a69a4da3f45739dac4b9b3b821da28f3987cc18227332d96abfdea3594fba73eb61a839a62aea9403756282665d1365b35fa699629c6700398cf6e3603d53fc81349a5ffd64131489764e19827af8413e6cb50f634a627d34cf4e28d154cd3cb62dbf371530da0c5446033db540025cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x400004000281000424000000000000000000000, 0x200000000000000000001000007e400090012000000000000000000) :=
  ⟨k 4 5 2 4 8 0x3d3bb74fb4d0cdd52fa26eb67ead06126ed9cb47f64b57fe180c66adeeb6780d524019d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x4000281000424000000000000000000000, 0x200000000000000040001000007e400090012000000000000000000) :=
  ⟨k 4 7 3 5 12 0x7b547dea34cbc5b0430c5f6bba9da45f9da2590f6d9baa77abef5053b2c06692ad120cea6c7079e1133d5f50614cab5254b962312d774a9d0eb6785310036503d504b060e6ec9ca4cf04b2c899e095cc6681f9404d3418cd039ed28fe5269a8dae76bb51bca67827d6b9623104dae89c33f9b47a1c66a0118cd4e21e5688f29d8d121a0a29332324d2a5e670bd1cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x4000281000024000000000000000000000, 0x200000000000000000001000007e400490012000000000000000000) :=
  ⟨k 4 7 3 5 11 0xea0bd4200e95947e7355ee378d570505a27640182c33ca69b5ca0bd8abe8fe62553cbae68e674e3cead680d518963966f952212de0ab484e11e0d1a6cb725a60f473e87b1cb3cceadd26a549d539db793180d150ae81263b33d8eb9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x5200081010024000000000000000000000, 0x200000000000000000000000027e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x3f244d903c248b02c931c1125a2631afcb0d134917e5de7c8c79384be4798505223f1ba183394f49d5d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x5000081010024000000000000000000000, 0x200000000000000000000020027e400000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3f227b5a649dd8b6928f9fadb5b14d0ff1f5b252bad0e8b7ad36587ccebc6a9f6e47c53d69f742fd59a528258f389aca277a7563584d96f5c23cd24ff3efea3cfa9c9156f5a6d30c77811824f0f2c3fbe7c9be7ccf9c68f9986cc7a8f3aa63354bc52d3acc8a0160371da81eb681c99d4dc6b83efe5e6d7630e3377ff3c33e0079b4984598eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x50000810000a4000000000000000000000, 0x200000000000000000000000027e410000000000000000000000000) :=
  ⟨k 4 7 2 4 9 0xb4a1e6a7dfeb46db4b7e273e4e44ff455d87acf2e497f2449ccdc075e0d1661e84b9125508c79acd25ff31f959d222cab71ce528cf9cb30999652bd570b8b1cb1d548d7295e19aec38a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x5000081200024000000000000000000000, 0x200000000000000000000000027e410080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8c9d7c2e4e5333c66f2e97fce5d3ff994e323350b4a7eb7ce8464d8726a6eb72bff96f5a3aaf179354c66e67c2288ce99172cd32141ab3c4b5257a0f54578908f526a35f4db6f3360e57b118510ba9ab92bd98eaac1b03d1c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x5200081000024000000000000000000000, 0x200000000000000000000000027e610080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x545b85196b7765a45bd3291f07853a76099c8e14c257c5b66b49da479f109be7150b1e48ccb34e803eb2239674b6dcd30a2129cd3b1a2c03c54464ce29d8d4af6c451aefd2d988cc556db66bea7efaa196c39dbab48986d5332f5355c998cdc1a2ab9dab340bccd5761f5f7374301fa31114fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x25000081000024000000000000000000000, 0x200000000000000000000020027e610080000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x12ee33819c8faa366cb81f593045ea6a9933472bbf4a26d903c0f5426714e580b5de58d36c0b399a4c3a78afce5aa6ca45c53f2e151fa70b55d73f4d122c8da53754a022ad2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x2005000081000034000000000000000000000, 0x200000000000000000002020027e610080000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x6c96ffd6d5e3cc49eb658a5cc7537b24a75feb50bfc9168e071350f23ea9093aa5d2885641c81f66ebeaf40d69b6c0a6d3d9894eaf77d61f5f837a9a32aed5bba7380718a0e49d61db7afe65b3aace823⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x2005000081000024000000000000000000000, 0x200000000000000000002020027e610090000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x6a6bb9f77e5869a09eadf8cb7ced348be84eae66bf3819076bb917f29631661342688e5b930e9f4d83c2d63e0e6983d53118ad82675304ad71231bb246eab5e9fe6cab5d7a125361396049bf4fad30dd1eb56ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x5000081000024000000000000000000000, 0x200000000000000000202020027e610080000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x24df27d572f6d1f65fd6c7d6630390dae3168b65c0f30075a41116936b6937318ab6d3180ed6b022fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x1402008100002c000000000000000000000, 0x200000000000000000000100027e400000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2d60f0c93744d1601c7cb64e74550a13f5e885c0646c55e83844bbdc169350f45e96b9e2e1442f07f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x402008101002c000000000000000000000, 0x200000000000000000001100027e400000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x8b29bad0ce946932693d691310672cb1783cc257f37e6d1395ac5d8b036ecd9984db4e99d441793608ce03f1b07c578d83e284b63f88bc1a2d960ffc162c008d4ac93a356ff23f32c36df6140198e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x402008100002c000000000000000000000, 0x200000000000000000001100027e410000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1cb47a8d718b7c9ac5df24599c5bd7365e5beb7d6db3a2ef4ecd68b901a2da3c4b266cb45bb2d7aeb9c8f1369510cf72dce8bbd7932d17b147e8ea633743174b91bd6fada26ddc9991699f261d565b432c4c574ecc018cd7095cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x2400048100002c000000000000000000000, 0x200000000000000000000102027e400000000000000000000000000) :=
  ⟨k 4 5 3 3 10 0x3d526eb349a61f1e08ee68134c9941e7caae014b9da0386335a6fd607766cb48b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x3400008100002c000000000000000000000, 0x200000000000000000000102067e400000000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x72e3086e4d918b00bcdb9c7ce263aacfb34264913816f9b2d8deb998c15b38cd696801dbafb48dc13a624526c90276b5285b8eb88d36c134acd28d276b1672b4072ddae64b1857449c8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x2400008100002c000000000000000000000, 0x200000000000000000001102067e400000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x17909ba9ea62602b9de50bf2ed3e78845ca528075cc59b247689702ebfacb58980ae608d7cc329f08112b32e468b47bb0585f9dbe4fcb2c81f680b452bd73c1cb6486e897ad4b7551ac5d4b6e7558cde04c6cfa40bae04d02ae333f4f052ee9bcda2ff52951a958fec99b5ba81295a754f265d321a3354b31b5d5344e1f56be0c8bcced703efbad36cb747e4d32e094b01a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x600048100002c000000000000000000000, 0x200000000000000000002102027e400000000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x2dbd43425694cc160a1dcf9b91ffb1361a03a2dd9d24cfc1ee8ac987c6b5bbd3a2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x600008100002c000000000000000000000, 0x200000000000000000002102067e400000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x5e597a9e897bf26b7c927cc8930cf5b0464e5a94d614d1ebc998b6785ab5e539bd2682a5684c59be5d84a37db3ef0e945a566172dc65a2166f44cf72a7b652b32f960966a13055a7b994dd35a0970a5e04039ae470b52f8139d22d68b407eb402d3d78a0580c3eea55f9755baf0d52f731c449f0c0b375a1b331255d8d97a9873552c6b55c9a2dff2ba779bcc17937cbdad6895a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x2000400008100002c000000000000000000000, 0x200000000000000000002302027e400000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3d7db95efcd73edb436fe18344a37ae652a9f323b612dc6feb76b5a2538ad538b707499049daafdbf5322fd6f643be2bdf663785bc0dae52b37a9b176309aecdbdd64fc37e68d7719bd4d97a935b0f59a52f4097eb4140fd431d770503bf0cbb5864adb0b42ce470409b3b4c783d32eabc9bb7f910daae4545be4c6648cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x200400008100022c000000000000000000000, 0x200000000000000002002302027e400000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x10d86e84aee2dff3b780aac93b0d5752d96e0f722316d86e7d4e4729764b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x200400008100002c000000000000000000000, 0x200000000000000002002302027e400200000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x168bfc58a37abcd45f3b6afe606bf533927ed845f57b365aa583707aed71229754cb28deabdfe8bd1421afa9e9f5bbb17f5a6d4ae1b50f3ae9a94c8b1295a878955e8c1ac478b4af42c257bf648e93c2af42c1f7bb1678b6ab2af1699fc88f008f6daa6a58a6537fbbc97fea9e0d92a7b1619b2e5780b2ded5753ed9559f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x400008100002c000000000000000000000, 0x200000000000000002202302027e400000000000000000000000000) :=
  ⟨k 4 4 3 3 6 0x1575ea71db3eb03dafeb7cd2429b5b11f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x14200081800024000000000000000000000, 0x200000000000000000000100027e400008000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x3cde48341684f9f6ec993c0ec82c16dd2a33169d78b6c6190ff838bb3a764b6659010741d91190d526e0f2f4c161ba6d4262dc86c8cab3a35024963bb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x4200081800024000000000000000000000, 0x200000000000000000001100027e400008000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x728b724c968b66c687adf28319ba16a9406b42672384c26d9b9028b70a01c164b4263b508792332e15218614e89eaa3cc777cb23b325642ad0ad9d57b944c62d3eef5992974a61820a2d19aa4323bd24d47e83e6cae30188d14dd7e8b5a7e5d2adfa9b6e2523b9b054433466d96d19f59e52ba31078bf7d113301e17519e5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x6000081800024000000000000000000000, 0x200000000000000000000120027e400008000000000000000000000) :=
  ⟨k 4 5 2 3 8 0xabec1c532dcebd2f5c5123eefc3ae923cfa998⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x24000081800024000000000000000000000, 0x200000000000000000000320027e400008000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x26b138e9347bd246b31aa4c2374db559d00b65025811a0119a3b47b64b5a3ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x4000081800024000000000000000000000, 0x200000000000000000002320027e400008000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5ed52fb7e95cd0398c8690dce297d1b5f5315dbd4bbcb17448ad0cf49d2f1227d5e8cea6236f2034eea5fd7ca27b1fea89c58d9c5d8ee2ddfe5190ac5558f3a4852bb81290d6a9aa5a6aad296c475a30b74f62cb6c57349a409c8d4b81bd6894e31295aa718ba9b0458f4e0f3444fda94a732adb28cd552d5ea7e4e5203e1faa33ab9ed80b4a59d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x24000481000024001000000000000000000, 0x200000000000000000000100027ec00008000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x286a5e9353bd052f818e21b81ab68f37e10daa273d5e1826db95e22e896bdca9e008aab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x24000081000424001000000000000000000, 0x200000000000000000000100067ec00008000000000000000000000) :=
  ⟨k 4 6 2 5 13 0x22df2dbfd2b5a26868e653ec9c32174fe279663989f6deab1e986593c8af6aa54428603f4c379dbe59168d1d4b878370a42122d2ae4b2de87fdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x24000081000024001000000000000000000, 0x200000000000000000000100067ec00408000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1595a35f2ebb9ad89ac96d72cf0416659e5422aebb90f4cb29c97534efc5a4c03a168a955cdad9681e55b2d03eebe4d125ea46a05d8c73ba580f092ae4b8a77903c12297d8f9327f4d8a0cd9ae0bb6f0a0bdaa444e73b67ac01bb0498248197a68ba09ae09d646b15723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x24000081000024000280000000000000000, 0x200000000000000000000100027ec00008001000000000000000000) :=
  ⟨k 4 6 3 4 12 0x66d5283f09b975c86a5fe93e3ac1784c4c9faa347ff8c52e6b4e69340b51b6384d8e05a6643abebb712f8b487b8569ba22191659def8c25ff22e2bb5e67c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x24000081000024200080000000000000000, 0x200000000000000000000100027ec00008001200000000000000000) :=
  ⟨k 4 6 2 5 9 0x3c826c77ca3dd8a7559cdf3759902f4b49b63f85d2dd9b2dabfb29dd19a9749d4fd1d321fed17c595a20e6688ceba712b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x24200081000024000080000000000000000, 0x200000000000000000000100027ec00008201200000000000000000) :=
  ⟨k 4 6 2 5 9 0x4dab44a5cd26f45f5ced6209ec7a05996095a797c9b3f1363ba6ed94a645e271354fc812f402e92239ae936b7588dd26729bfd749d20efde9813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x24000081000024000080000000000000000, 0x200000000000000000000120027ec00008201200000000000000000) :=
  ⟨k 4 7 3 5 16 0xb5b0b6cb609266cb6b9c2c4008ce174f31e5b66ef02d3d4a6bb1e917c932e14575efec769eec15ee9edb70697ff0bbab1dd0d94e9f7bbb1c43b31fedd3dd87cc79c2db1fc243b6cd977bd7a01309becc2126c9aae45e9f67843cf860f922a539490ff536de80be4215fc2de1bfcec7667b1ea974cf924ff4a6b4d94cac710e3af550c13b2c127ea731dbc31e749623f30fbe4129af12fcf2f569974996604d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x240000810000a4000004000000000000000, 0x200000000000000000000100027ec00008001080000000000000000) :=
  ⟨k 4 6 3 4 10 0x1960ae34d34d62eb99aef773347bfad9ee5ea3cc48959f3afecde97e03aed36417fa50b08775dba2d6204458251f79bbb72b733799ef22980cf6e92e6bfe439acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x24000081200024000004000000000000000, 0x200000000000000000000100027ec00088001080000000000000000) :=
  ⟨k 4 6 2 4 9 0x22c326f54cb399b81d32aae8b05cd684df3f368e3fd1e6dce66e06b2ecd5082d09a33c4a139773b5b13004555b65cf0cb32cb948de9411dafede6655c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x24000081000424000004000000000000000, 0x200000000000000000000100027ee00088001080000000000000000) :=
  ⟨k 4 5 2 3 6 0xd9b4727e889cd0c6bc4ea509c0879ea446a0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x24000081000024000004000000000000000, 0x200000000000000000000100027ee00488001080000000000000000) :=
  ⟨k 4 7 3 5 14 0x36518d34eba3299c2b4b295af472d29535eb9d773c9f7893ae2faafb55d8975b6cfb24ee5d953321b2a00548b4ecb532009884a2564a05c5957d5085e72034663ce9285e17ef8562f75a81eea504694890fcf8644c41c8c49bad400485c5855b2d05a674a7a635ee473f95d22f80d08e7ca5d90bc3209565ced06fdb1d825d969d31ae5225c0fd48b10655c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x24000081000024000200000000000000000, 0x200000000000000000000100027ec00008001084000000000000000) :=
  ⟨k 4 6 4 5 8 0x7a6c13ebdca2d1684d469379ca1392f5235a66c1f3368b46635d46f25c5354a3711a4545c1452476a5fac69248b4e373d4d0f86bd70ecaab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x24000081000024000000000000000000000, 0x200000000000000000000100027ec00008001284000000000000000) :=
  ⟨k 4 7 5 5 15 0xe51672c977ddd6c74df2b465e257347d93e5167cb25c26488e94659256bad490b01274c6a6b427095bd68dc7a0d573848f16fc0ed9f0497f03a72cd522dc7819a1d66156bdd50c7894d19c24668aebe2df754129c534dba995b94e5261bb2eab51b4df8e95396e42d17a22dc8cd69d4dd54a74712723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x404200081000024000080000000000000000, 0x200000000000000000002100027ec00008000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xd5ac475badfe716aaa9e46f76c37bdc75c2885e00d68b7336dd49992ce56c8c56c2d35ae57afa2ae2be5ca08d27c8dea9498656f0dac4d07234099f3fc89cc493f6ad557c181117590393f6db84d9bceba30c7e4d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x404000081000024000080000000000000000, 0x200000000000000000002120027ec00008000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x1b666ccdaae673434614b6c86d09a63f26d91a2a22645dcafa4820926f9660ef160bd55ced2babe8ad52882983df987344f9baa95ad8ec3302abe7331dcdaaec404a573439033a70deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x404000081000024001000000000000000000, 0x200000000000000000002100027ec00008000080000000000000000) :=
  ⟨k 4 7 3 5 11 0xeaa5db6d3432c8beba643e0cac361baa89711e494c8645ee64e8931f07e7ea87ac98f56d64f95942e4643b1e25789f6cdb1ccdc3e66d7099c9659dadda9401d576b2b7d4070451cadc8fa920e47aaa7402cd2b9492fc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x404000081000024000000000000000000000, 0x200000000000000000002100027ec00008001080000000000000000) :=
  ⟨k 4 7 3 5 16 0xb48967dcdc482dc2ba7e4c88a4f005f68f9a924edc191c8b54a814c8219d1240f6b93be1cf2a586d0392d5392fa21e25eb86c500f9eaaad97c2c8fc08b4a79923a922b777a233249d31ae52fcd1786240efc539d345687982614eb325d5156337c9210be918b12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x8004020081000024020000000000000000000, 0x200000000000000000042100027ec00008000000000000000000000) :=
  ⟨k 4 4 3 5 7 0xd35fdacd16056b70743151a6e614⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x8004000081000024020000000000000000000, 0x200000000000000000042102027ec00008000000000000000000000) :=
  ⟨k 4 7 3 4 15 0xe55cc1316e1e759d0483429924af89d116d93bd0256fc1a1242735b278ed94ac52f5d732cdb7be15e83c901c14bc82d714e76a9702c524d9fa149ea913b5c1ad6c9b251b032ce8eb83403aaea6e235ead29fb7129a289750b082d3c5b294e2885a334c8af4b73de9350624fd74e8ba7a677344990db6e9fd91210cf6d560eb9a00a060d1d39a75a25723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x4008081000024020000000000000000000, 0x200000000000000000842100027ec00008000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x19348bc24bf61423ced4589f8da3852c9a0f96eb249d3c8bff83d68975a096a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0xc000081000024020000000000000000000, 0x200000000000000000842100827ec00008000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x3b5e9842a2cf13a0d355c50e8f5fad2ffe01251da7088f15ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x4000081000024020000000000000000000, 0x200000000000000000842900827ec00008000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x10d22ed922db245dd9e90aa6d6e5d74da35433e6eb495a80dcdd4e987341baa06251eaef1bbe4d3ef5788b3a027d697edd456eb3a7a5d8f755b9a96f5ca5ef3ac286aaa29466299ad298a5b995c4bf50ee5ff7ce0c4a2b71b57dba7402914c93a1de80d72b7dba8db273b647ca2b646e74229cada155cedf661725535b9405991643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x4000081000024000000000000000000000, 0x200000000000000000042100027ec00008020000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1aa07e4c33157abaae643673ccea5cda9de24e0186da6cd0a3f13687d68580d32a7897c1b03dad112ec9b1dd714eb6c370c8f7e6186f6f45af5cc72178d57c1b8403225aeefa0722bad72d34afe85c96a9aae1f9ebaae13c74ab4f2dc2cd3ecfd66bbd321a8d2bf897e0f5fb68f7e1ecdebc41699c2d1e68a1c4af4691f063365a4cd06d340f736b84ceeb04e974e75f0a57b69b8d5329c456ce0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x40002810040a0000000000000000000000, 0x200000000000000000000000007e400004000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x9521ff37edb4373f72d7990f39529d8ff78f40cbf6d161cda1b97c5a28869a3cccba28b112edcb2ad53828fea65658561301a9b5736599f994ceffa1fb98734bf0f3b2427a36a97ff2abda3cef3f591fb2f0723e1b472fc95c6758d7ea570bc79f1223358bc9a43f3f5b4ed36fb066cdd52b9b26bd8fc69b73c99695a0d1e18e71c8e95c906a54d36055aaaa9374670566cdc5e52bc27a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x40000810060a0000000000000000000000, 0x200000000000000000000000027e400004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xa682873468b549862947cd9b9647b6ec9cf2640a72e136fa3e1a2d1aef3497e0b446e344cf238b09539dbe3663cff2a41dc97b91f52b6e4b493f34938f119b0f210ed4469138cc9870f2699e47fa36655f6db0a9a6e3c1392764e55b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x40000810041a0000000000000000000000, 0x200000000000000000000000027e402004000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x76d4af3919c47b13e9d16df079ca4d8dcf154ee17bbac4db2f410ef2a77095e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x40000810040a0001000000000000000000, 0x200000000000000000000000027e402104000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2538e022f1b1a554d9af27aa2284a0b1dcdb4c4bb9837d5a1cdcadc6cd991c18da002964a34accbb4e0f52f41a6d10a31eebcd53bd16ed287953bd0f341aa77a0a6b592d3629de81543d08c86a573620d52942fb41a5bf1e723318bf5723cd28275498e13c8f0805d13da709956e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x40000810040a0000000000000000000000, 0x200000000000000000000000027e402104001000000000000000000) :=
  ⟨k 4 6 3 4 9 0xcae0a994f265856a923983c997ca54e341ae741a035cd9f368071f2996558eecc9ca99f792adcb45d48bea3a53a5a6fd41eea577043dda95e4770765fa50ba32926592d7195723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x40002810004a0001000000000000000000, 0x200000000000000000000000007e404004000000000000000000000) :=
  ⟨k 4 6 2 5 13 0xb90e17ff85831ea97918650bc307bb845b949e0d3272cf069b739a6deb963704306a5399a9597eb242c1688524d108abb1a0ac5f069a0771833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x40002810004a0000000000000000000000, 0x200000000000000000000000007e404004001000000000000000000) :=
  ⟨k 4 7 2 5 14 0x454bb9e7439de6f2755118d0a46a5bf6d4a0ed19c4f8298d6135272973f0bb57658ef5d7d9e124ed50ae709d96794a68591758805f75d6e3779c2f15d971b529993b4ee910654ead16f9974228d9061a6a4f350815e01e6ab2ac5c05b7fc89e419342b1ea58f70dccb233589b13ad100f8655ba87735ad4c5b8b4ecaa53d2e1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x50000810004a0000000000000000000000, 0x200000000000000000000000027e404004000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xbca77623eff50955718a117dd246f2a3acbcca756fbf66ea9ced237956137ac93be3407cb65ce50fd1acd03b56fcc1bf78843e469b6cbfba52d3e64dc996fdfe4c37a954ae95678d524abc264324a57d24cc281df9f4f14ac8da57b261374fc1b4d03a1e8cd5489f80386e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x40080810004a0001000000000000000000, 0x200000000000000000000100027e404004000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x72e0d01a4d2bfa9c9483a4cd0774f325792dd74ab39e00196646658e74f203d4d7e11a4d94b4da3457b5af068853c2839198e1e590c4f12aaa311857fd2ac06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x40000810004a0001000000000000000000, 0x200000000000000000000100827e404004000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x41ba79df1dcf6b09622d622de034bea3568364151976af47b547c329b79b4ec771add8d26b5e081ccb1ad16bd129fdc632cd9f8db210e22c86d366bb0c689d9cf93969ba5a5fb2019b3c48b41b6a6dee99ed49a8301a178bd60d21c2341a839198d5703a0b57bc498c6b554aeaba58f33da44852c3ad1698fd3baf7f48f3e1966cba2f93219ad5221156e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x40000810005a0000000000000000000000, 0x200000000000000000000100027e404004001000000000000000000) :=
  ⟨k 4 6 3 4 13 0x2c8dfab52985e5843dc2f2c326e5967d69977222d81f940e036ebad2172c3663cd4b95d7d9a13e692ffef21fbad33d9ade843cdc89fa5b868d6bd721a5613c279a43d2dd88ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x240000810004a0000000000000000000000, 0x200000000000000000000100027e404104001000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4fd2bf8f335cbc646b9fef335cb5ee79b5fe64b96fc3a106bf4adf2c1e68ceca28cf76d8c04987884cab11ba8c7c7bba85590f73ac4680c42b15eb1722b2cab3c9e589ded01a5749220094d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x40000810004a0000000000000000000000, 0x200000000000000000002100027e404104001000000000000000000) :=
  ⟨k 4 7 3 5 10 0x35acbc2463bd23e13b3c83aa7e3c6d21b960cb0060db211d048c2baa7c2655bcd6ee0735a41fc6c7ecb2c16bde81f92a646cc79e2815240cba22af15233c1318d7437c8873cb928ee7b93b27aa32065a5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x50000810000a0040000000000000000000, 0x200000000000000000000000007e404404000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x5365be001bc7ba893abe89c6f2ab1bd6a98e2cd4276903d979781c6b933f9323967e453643644b0a364340fe5676a85b6703e46d29d291fc7b6db1b333cc53c9864347f2438bc1a6b40f04c5b8b1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x40002810020a0040000000000000000000, 0x200000000000000000000100007e404404000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x32a2c374db4cccb95a67a2c4614684ef325e8fa35ce0e36a9d36d0aa7334d864c5ced206dd2807c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x40080810020a0040000000000000000000, 0x200000000000000000000100027e404404000000000000000000000) :=
  ⟨k 4 4 3 4 7 0xb697fec76d1e634cc4ef4054e156e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x42000810020a0040000000000000000000, 0x200000000000000000000100827e404404000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x18a51f1fc3fd25fdfedaa5b855df5ce59b1d292dfedab1263666c109f933391fb6ecc03acdb2ca3fe347f65b509c53355123c501b34dd6473580d6db7fb85abb9a630db790ee2ccd6bff4784873f26c4c162b06e4d22de645998e6991610154e45d6db6cf47359b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x40000810020a0040000000000000000000, 0x200000000000000000000120827e404404000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x14a6deb834ea0973daf41cfd6e0504a3c71d0d27fd87acc6d34fb94d9636d1a29783eb29b2cae6051b4d5271a4dbcc5f8b44357f59cdf6f593ee542cf08a3367c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x40002810000a0040000000000000000000, 0x200000000000000000000100007e406404000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4c3146d165900d9436b8d41c8db2c639a60e10aa6ba1a1c3ca1e670e7335ca8f9264d98036275aa7fa319b6588554e36dbe62d9407c33acb31c25ec90bfe878533cd579a96f2b50a4665e2e088a33c9511752864c73b35db40b0568582679650992e6660359a400e87964abd1aacd31bae4c957f6600f0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x40000818000a0040000000000000000000, 0x200000000000000000000100027e406404000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1d7326dfa989bcd960342f520dd300ddcab4cd770ab54ee4bc3206cf09b6dae1ad1a6a52cd323795026a0a16030412ae4643b1b2c571a01751d6c8580343f76e5309cb1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x40000810008a0040000000000000000000, 0x200000000000000000000100027ec06404000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x2e572a37ae490d868b74047a1aa74af478a101c1dda870196f70a47a331ae484b7c4ab5cdb7c0f95fa30be95eca42ca4596f76c8d3ae497e4fd25f95684cf9a16e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x40000810000a0040000000000000000000, 0x200000000000000000000100027ec06c04000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3afad7abae85929096733496ccd42ca846aa47d199609003a1e2bdc29198d06b1715cb91aef6a4d6275c36e4c01a1f0a87e4e8e47ab50b4156e3c4f97516925df1c06b10966b4278266da90c4ba4b59885e04aea6da6b8fe7387537125543a1a97a7322a9bc371e65a6a106bb14c0663d1aa6a6e0cf3cdcc8c58a6dfa974d0b01b0dcdbe136aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x40004810000a0000040000000000000000, 0x200000000000000000000000007e404404040000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6aa2396bc37392712f34afd1f59a9b751f1619e11cd52a46ddc60ba95cf16a4c9ba859730266becfbcd546198e6f35369d6592ac14adc60b1da6a8f178bb05ccb2c706714d73a15354c89ceb901342ef7921d377da14ec6fb4781dec690fd53ece99a5716b954b8f4f299a064065cceb9da45c7c51dbf7b8e1997176019b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x40004810000a0000000400000000000000, 0x200000000000000000000000007e404404040040000000000000000) :=
  ⟨k 4 7 3 5 12 0x2968866907d48194a0c8ad0222c038f468cf86fdf8360f23a8e1639ae74e658650fd0ec1a20d02e1a538c72a5c969932e604e268e57b8adc1bccc8609d65cb55ef85bc0ffa57a3a586e393eefcdf6880fde2d24c3324bf325d8ad25fc3bcc12bdda87ff1692ed79da6c798ad7da0dd0dbfcc0865a32c67435b3385a9425f08b709c29a7c4aa6269b12b16604c6b124ffc699af34eccdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x40004810000a0000000000000000000000, 0x200000000000000000000000007e404404040040400000000000000) :=
  ⟨k 4 7 4 4 13 0x61a07c4b9c0d99177160af86cf15996cd54996dd66df7823674cc33897347acc39d250f4951972c273974e34e37da04d2bc583edbcad66f1401e2c5736675a0d8aedb44fe6dc09956390ee548a2dbefae103add994d76033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x40000810000a0000000000000000000000, 0x200000000000000000000000047e404404040000000000000000000) :=
  ⟨k 4 6 3 4 10 0x5ca171f2b68fb12713828774ae2d99e8d600a1ca6e94ccf8f8a65945b85fb2859d788729ba571715c727415b56db53bfdfc5f9e2b0f5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x4040081010020000000000000000000000, 0x200000000000000000000000007e400084000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x4929c7354b926898d60922e7257f520a90ab6ce0b7593991195a45a46239dbb5de6dde999aec36b00a4f466334ed70bf010d5e297d1c7309a17a640fb5ed98339cda9cdb1827abb5bbd4257a30520c05d145b2e76988d1a6716dfe14bacd20331a641245c57d7e3cc8b7dd48372aa441fa27692bf0f35238c9a9afd775d5a363b54af47c5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x5040081000420000000000000000000000, 0x200000000000000000000000007e410084000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x325f8db68ac7679f0db7eb09bc5d4dcee17d132629bd7c33cd8fcf3c365b1ffe787a3529b012c6692ff8193d19ad09bf54dde825fa60f0bedbb6df4b00ac4bc499364e9795a6491af3458f46f7f2ba5c8c472be3d0f596debf536ff30f7f910742b12f144f32775c0d328d1146ed3e6b50bd97fe6f97a5e0cf6d9473⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x4040081000520000000000000000000000, 0x200000000000000000000100007e410084000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x44ddda64d168574dc7ba17992876a47e0a913ed384454dc79ed7e901e23cbaf468b5e8b690e36f0d1689e3cce8d6b7372c134ddd439e7083adb4537c4c97a6f9e9b60bdaf08a5dab0c9965acd3bc784a14bac94078e136da9b709dcd01f0d29cac17ec88a6e25bf28bbab771045f8f72c5f01e486fd653d10c339dd78489b5b498c4f000c6b25c07b76f9a74424a3c2d728cf2830ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x4040081000420001000000000000000000, 0x200000000000000000000100007e410184000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2d4ef800a82522d98d14a7fe39c94659be0a77bb494818e88c3603adb81df2c2a3bddf7ea39b780f195799a9b60ce21eb0a9184d09b674be0493a26114e9be7d15a987ed344c2a49b05e65b6c7f009999d1695ef27a750afc7759edd3e98c91e6540b408898434da9df87e36ce45e3754af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x4040081800420000000000000000000000, 0x200000000000000000000100007e410184001000000000000000000) :=
  ⟨k 4 6 2 5 12 0x79a3e36b9fd49374fada41fd65b32ac4f85be78e48513b2d498b776b0864f1b5fb7719bf56921d134a633495b9c8ee6a4dcefb4b4dda946d5405b320e89f6c4a6c02b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x4040081002420000000000000000000000, 0x200000000000000000000100007ec10184001000000000000000000) :=
  ⟨k 4 6 3 4 11 0x11775b90673f92a29bb6da6ea7c0e590c97008d501ccab19af35462343be9319b831e70d9e55d7c6dada9cc4b19b14f870b7e69161790f647e34a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x4040081000420000000000000000000000, 0x200000000000000000000100007ec12184001000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa85e1bdf3f4b071401b368904dcdcbd72364992c826f1c5b00fa6c1d41286ef78c46db07c175802af1502a5587f15156e7bcdeb91d16091bf4ba97ecf5fd92ad5294c4bb9b8083b45d17326334530ca262b6ddbb9ad11bd72324a26eb2bf2359bad17f3d8657e4106c96418c130b60f230105857e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x4040081000030004000000000000000000, 0x200000000000000000000000007e410484000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x17347a659fd3073a6a60e74d3e8b1192d21acdf4bcbada4c01dd2e4d214a67410b4768ef6e6d5a2951ab287147a4cd68f65a329bc4ccd0d2d870d2b8bc5d262a6787c5a678e24ec4af976deac284fd09bc4c9fba5b0d0f5b0d52f22eb81833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x4040081000030000040000000000000000, 0x200000000000000000000000007e410484004000000000000000000) :=
  ⟨k 4 7 3 4 14 0xe6a159cc7a2dd53e9299a254f83b868b58bcd4af13b561f244680d0a999647fe639b9a4e5743970ceb54e97a074ca7bcdcef476a99b374cedf7565ffa30e06d5a4d4da14819d152143af8ba5f7200898b81c2d6641c39637af160f75833fcfdf740b413a4f93f9fae99b1315b8d33d1a6dd2f8a43bccfb71653384d37d21578451e665344fcbef8daf5c2708a3e1c4d4af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x4040081000030000000000000000000000, 0x200000000000000000000000007e410484004040000000000000000) :=
  ⟨k 4 5 3 4 7 0xd9a6fbb528a4d36cbe87ca5ab22d80c9433e9942d99c7d678819a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x4040081000020010000000000000000000, 0x200000000000000000000000007e410494000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x146886cd5666f26073a6649db6efc2ad2aeba4c9a51f835287cd625d65d498f7897f18e476dd6f8935c19a6552f7f169983f1033b2d999e73ba96a669da740f659dc99c6796c15b7e2e6b72d52a09bbae926b9a12d4acd77337e025a2fb9a18da6fd7b6eb9d2fb241f4a7fb6e9fce8b118cd1e19e7334c1348f33388d3e6bd1c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x14040081000020000000000000000000000, 0x200000000000000000000000007e410494010000000000000000000) :=
  ⟨k 4 7 2 5 11 0x422990b1508258cd31e7111b429e14136ca1fa1126372c1265d468cf70b63887529d962972f1377a169ec04b1a6582e5a45acb44e773209615b56790572d66897bb4f994d13ecb476a95c3775ba2cad7dbb965344bc5c522d2b0af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x4040081000020000000000000000000000, 0x200000000000000000001000007e410494010000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2dbc7e9e324fd7a3f38b5cdad337a71ee5f2616f9ef5c5d96cce138564e404c522cd3c131566250035e041cb3712d15cf16e5e282236eb31e1050d74fd78971704c56b37020ab0d4a35625ca776a939c8962b59ba9716e5f96159aa55a778f3a667421312e3215e0eb97a717bb4d4f9a571f02cb6660a7461a2782a8d9361ebe2dcb14bd2d5462dc540e23257212e2e09d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x6000181000420000000000000000000000, 0x200000000000000000000004007e400084000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2a81f0d8dd57b853847991dc6c158db4e47d68c2598d34af192f525ee3bda4bf8cf55dec26f9c97f0c5e679f195c32e5acc86c8c36c8d1cd9077cb5a7dce570368f855008e16d7989682cc6135ea54d6d77238cf9ea7ed60026a9e6c5accb94c50a7116e9ab929d80d732cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x4000181000620000000000000000000000, 0x200000000000000000000204007e400084000000000000000000000) :=
  ⟨k 4 6 2 3 11 0x551e03004770db57f62304bdfa06623756235a63fc399ff2c306664134848d91bdc3760c56b062c47b952deb2daca6423f0a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x20004000181000420000000000000000000000, 0x200000000000000000000204007e400284000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x137f257f6639b86a11b023a2e1797b523872c989c79d6d21f89cb69d3e184d6a3213a565b4b72f384295f65af72d06d2f9627e25a779138f331daa5f13497adc11e65aa44ad52e64c48018e89aa404355d13c42463a27640ad93acdbc5295f96c5e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x2004000181000420000000000000000000000, 0x200000000000000002000204007e400284000000000000000000000) :=
  ⟨k 4 7 2 4 13 0xd3ede9b9f1e8ab07c77063542ad329a7363bb518d8396438da795a01ef931fd67ce1ba8a5ab8daf4eac6b653e01fedc79be70e045bdf2e2ff3c9d3e1e2d0dd6782b964379b3b41bb8c1ca50800cb1acf235d93cd330ca13c6c98bef94cff663cc470f9ec0ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x24000181000420000000000000000000000, 0x200000000000000002200204007e400284000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x555ee474ac2cb9f26a9c64e6354a5684b2ea6bd7abc678ef535ab72cd6dd00f1e6537a86bc4e0c0ebd78e67df0beebede1639a4c0f4fc9f8eefb142aefbbe7a5f534734349adcc568f3b262b7cf15be7fd6963422c1da4018457a21099da74b22e188d53d1e19119623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x4000181000420000000000000000000000, 0x200000000000000002202204007e400284000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x32a97f38718826acd02f96e1fefe10b8722c476bc26bb109c69c2c7714eb564cf2bb1dfe6f9e0cd86391cb512e15b1c6af67f5dacedfad541803c9bd39dbf793086d7fec992fc73e59cd1a720ace68d393731e08cc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x4000181000060010000000000000000000, 0x200000000000000000000004007e400484000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x63a348f1cdd54fe30626706db3afb2a27dc657bd002042df4ca020dd13ee4734c83381bada57a31883521a50338b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x4000181000060000000000000000000000, 0x200000000000000000000004007e400484010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x266cd1df6bab703f6a2fbeadd7afa02394ad6e345123bdab25a09b3d4b57ab7f2dcfc8db926cf129ae591ce66f8c29c67a8b7a2733d8c86a1721a2da5885dab818b3d4e02bc8e6b6cbdbe1ef0f91561cd157bc2a07998e96cba174afc716297bf13accc93006869833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x5000181000020040000000000000000000, 0x200000000000000000000004007e4004c4000000000000000000000) :=
  ⟨k 4 4 2 5 5 0x4cd2da5b659de706f5ccd9043⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x4000181000120040000000000000000000, 0x200000000000000000000104007e4004c4000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xc9a67e080dba654b85402decbaa79b229d0d9ad068973ee2dc280c5325ea9c2935b73daf08d98e4b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x4000181000020040000000000000000000, 0x200000000000000000000104007e4005c4000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x2ab168d21fe506455b78ea77a4074f66e204e13adc0863c507639503db1942f67df46ccd31dc9c282c21dc2b9f1698c49acd064e63b1e8f56e91eb929b70acebe0d622922dcd6859b657355ce6d0f97d9bd0cf2b5eb81351bcd16505a3a20e4603659f8c102523ae544b79243525ac16c99ee12b5cb11d75ae19096623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x5000181000020004000000000000000000, 0x200000000000000000000004007e4004c4040000000000000000000) :=
  ⟨k 4 6 2 3 10 0x5342f96f33646cdfd38bd7140f4b2d81dd3b67e911fa60ec5a243bf4dd2701278b2bd70361c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x4000181002020004000000000000000000, 0x200000000000000000000104007e4004c4040000000000000000000) :=
  ⟨k 4 6 3 4 10 0x6502ecc6566356734ce1d8b4beda05f584fab691de863e3cc481cdb68674099574b13409f8dd4d6b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x4000181000020004000000000000000000, 0x200000000000000000000104007e4024c4040000000000000000000) :=
  ⟨k 4 7 4 4 13 0xd1badc3349e59996ef6c938e641bacc2bb279be0b3a6d924f8e5698e071b42f257123d6fe7d0cce56e9ce959c581c8c5dacc73360f1ce29ca61bff046e4578bd9385d3c5e90d3ad00335140a3183f5c128ca76a9406dd52a5b731484d7530d9cd6e7593a29da8d8b6b154786952cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x4000181000020000000000000000000000, 0x200000000000000000000004007e4004c4044000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1083cb4d8477641fa38b1c9d1c7cb7c8cb026aa74348d732f11e716737441f8819b33acf1147f084fa7e4f0bca5604db381d23a6419c0d998d3565b62b8d217870e866e65d4d13a0938b25689d2f023a6e3d4e823bb1280be291c694a95b33e2c26bdec783f10a4ebf5fa38a4528e7799248fee6236660cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x14000081004028000000000000000000000, 0x200000000000000000000004017e400084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x84c1ef7a8c50a463245b213d2ef30c45a84c5b85069dad65426542212eb45b853f9a0dec8532a86664dd45bfb7d2dd1b316e140ae269b789a65c5ae4d814dcba4a1356b97a37a78a85fa9f3f9da51a0167c543⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x14000081006020000000000000000000000, 0x200000000000000000000004017e40008c000000000000000000000) :=
  ⟨k 4 7 2 4 10 0x2548a83bf25ce89519ed5e66345a246c8dbbb4d8dcf57b4dd93a3a1dd3c5b4de115c55917d9ec88c5707395b2a16321f25c6911548de91b5d48f28d8d23691ef4e26d9775b8d89b67aa8915687a7638daf5d39b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x14000081004120000000000000000000000, 0x200000000000000000000004017e40208c000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x764f3416992ed789baf0869367e60e414f754ddc9e9c6d23d0c29e2b5f52b5f0943d5ab9a38b109a946d4bc53ec3b2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x14000081004020001000000000000000000, 0x200000000000000000000004017e40218c000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xb903daed4a31068b11853b05a2a1fb7af40588cdac125d3ec81fe75b4130b6c799e669c8cc6ab6723c6ddda87b4fc8d189599789167a52f1200d5a978120cc7128f391b8d3698e93a32eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x14000081004020000000000000000000000, 0x200000000000000000000004017e40218c001000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7c9970a20f82d0ab1ca8b028734e969c27fb9975aee4037a7ab4a7a0379ae42cc1483b95cc82495853b2cf20441b5c12615db3e9be70875b7d305e35ca2cca07792af16bd795a67a0ed3ac5f94c80109e071a57235cd93d2eb949d7a70ea4f599d5459c95aec3e4c82c5cd37d248d89bad323d7908cdc7594ca031be48ba2e1ef374945c048dc6293591a0d2b32fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x14000081200060000000000000000000000, 0x200000000000000000000004017e404084000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1a90ce130664a0aa03a91ca9ebb2e1d286bfc8d0f689cc69482868cf1c215f53446698e15393d386cf9674d0ae9bfa588a2ebb8782cf2d356fb625332d09d0f0be565f2ea138b95be2945150f338000d65cd06bd06a39a4d24ef566cfda95ae68739b5a33f42de988fc053⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x8014000081000260000000000000000000000, 0x200000000000000000000004017e604084000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x20dae664c929ba9b014a61c855ed1a2e64a39188f46b55ea41ad5bd302⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x28014000081000060000000000000000000000, 0x200000000000000000000004017e604284000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x20da3adf7378ba546629a0aa23021775e58dd696fce9a2a2a9339af5e1a1b8c15b98794907e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x8014000081000060000000000000000000000, 0x200000000000000002000004017e604284000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5290c21c973451a418285f81f33db2b484df690028e7889d02330542e0bc47b589bed32e99c24bbe15938cc9c6a399650e8cc9f6c9100a49a69238c88d2ee829982a134650c73783b49a0b5484729b0b427c271a4d29ae35241fa56f0dec9fd9632e642af7395ee4dd1acb2e74af107ab7074f15cb8f8b1c82d218d356b95e39d058c66e1f3221c7494bc170683f1bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x14000281000060000000000000000000000, 0x200000000000000000800004017e604084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3f215d73c5ea6b6c8e07c9649ed71c9ec6d57982939ed81b567364d9c298554c46299db578c7629c21192d8e2a18d79639b3c178a474068098ad5fc2be15571513ed999f15abdd9346049c289cc522c5581d80e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x14008081000060000000000000000000000, 0x200000000000000000800004037e604084000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x1d6da88ef205e76912ce23218e76ce335391b60ff2f07193a57f7cac665ea733e5865eb95013466e3a1b738cf3aeaba9907432c296335be746683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x14200081000060000000000000000000000, 0x200000000000000000800004837e604084000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ca6921da503b955df414a6aa43b0ef89e5b1dc02ac6babde05d7dc8a83321e81cc782332f93c9b3c8767903d4875d06c0d29b935659ea3af600f10d972cb28dec156e30cf9705c3c831aed8eabf88c183c2a13939570a267bd0166be58738e749f3f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x40014000081000060000000000000000000000, 0x200000000000000000800024837e604084000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x29bc545840503f01f76c8de04deb87cbceea1cd470b171e4357bf3baa30f9b8c320b0a8ccf9bad524107341a664f1dd068571635703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x14000081000060000000000000000000000, 0x200000000000000004800024837e604084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2afb8b44a4ef41593d130e62bc47cd26d8f48b277620e6a30cd833da906195546f1cf1b8c731ca48e6cf901cc79825b2834229a7cd668731ac151955f382729a05ee707a43b6e14d118280261f3dc87341f8c83b052759b09bbd06c171c426d5ca408cb818d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x14000081002020040000000000000000000, 0x200000000000000000000004017e4040c4000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x28d3b6a57056dd23fbd0868368fdc85e9b8e568886cf7a48ba6135c647f05cc71a265c0e70903d70c6a319ee26b6d8ef4f126090e73b5ce95cedba63fd21c5184db265ce954ef45c31e933cd73130cceb98ec2c5b608ee2d6171a565b4b9d33a553d892b499969923d06f8debb4d33b254988a1e0e56a9793c65e9d64c36d2e64287a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x14000281000020040000000000000000000, 0x200000000000000000000004017e4060c4000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xb933ed51cb6e929d174bf138a7db6b96780ccd30ca8f6484c29a2593da9580c76632c9920db6c3009c8ef25ffc2d6f20ee97a05b6cf1a31f964bf77741853d4e161b653a943cbf18cc77a9c004e4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x14000081000120040000000000000000000, 0x200000000000000000000004037e4060c4000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x23205d4e4931ea9e19cb349a265966590bd7f1a54cd1268b56b166cb74a0c4a7e53a41d0dbae66ade74a67a229834709af4e6691603ad614fb2b5a5d912e2dc08b2dc36663e5fca16439607f7fbb05bc15bd0a86958d213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x14000081000028040000000000000000000, 0x200000000000000000000004037e4061c4000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x99b797a6c4b7d8f4ae4cb1bee9e3471a26e80731bd7046b3a643d5cc1e616b0a779e2fa2d5b3a79832e2699ba0541b141684d26b9d42e702841dd00cd923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x14000081000020040000000000000000000, 0x200000000000000000000004037e4061cc000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x558a5b7b4da4792de8d10919a8b3b1820435af5d418c93b89e2e84c010c13ace99a91fd8bae4862546d9c2bafdf189a13e4e0c96eb9d743db6907d0bd90d2d663e59cbd75ca133a7cb859962327e8bf64fa59073e25049cc6591a6532653241c8ec7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x14000081010020004000000000000000000, 0x200000000000000000000004017e4040c4040000000000000000000) :=
  ⟨k 4 7 3 4 12 0x540a72be6db1ddcc870c9c4bc235bad45d1d0dc20d1e9210b4acd46b43d72cc8c86e3c4b111e123bd0d71cf1603d7c512501a01ed66d0e42c2f130a696279198fd38af5d2b452af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x14000081000120004000000000000000000, 0x200000000000000000000004017e4140c4040000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1122dc4bf162c51d6890e994c2873a5d2beca10b7250ad29d96391c90e66c4d3a7e9e2c49ce606f4cf6c1c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x14000081000020004000000000000000000, 0x200000000000000000000004017e4141c4040000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7999a31fd260d5230ca3c12319a85c4e4b6c93f8ce9ea70fe97145279608cd395e8a4fe3127193c89cb963d249ce9038c951093fe6d9e73034aa6b74c8674cb36527d216e81c73d4893466af5cd5e965a4f1365a31fec731e717cb58b4e558ea4ab91bcdb2e14505dd73a3b2e13a6cba71266b2702e63b471647db3ecfc51ccb25b866d372e693b23563c7ba9381c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x14000081000020000000000000000000000, 0x200000000000000000000004017e4040c4044000000000000000000) :=
  ⟨k 4 7 4 4 10 0x6da2a05ce9140bc8be6b923d39059b36db6cc11175d33d2b925ccd8fb4690581345e4d3721b668e95b5684e1eefca7781647edb8a9de6cd66b17ce5d7ecb30e29ee6d339cc88fb9362cd3ae245266452d56cfc5a92fc0a558733a2e7297dac394a9742b2d8e4d9a5604ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x4800081014020000000000000000000000, 0x200000000000000000001004017e400084000000000000000000000) :=
  ⟨k 4 6 2 3 9 0x558dad36e3e44a4e83e76ae3f5c4552e8bf1aa7175bbd70db2321da54fbaf1e971781dd38823d70cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x4800081010020004000000000000000000, 0x200000000000000000001004017e404084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x20e9d7eeed9527c012a5e410c3695fc1a67679cb731ac32a5c79b6601d76923f774c91c09a0ecbd71a4e203ae398cd96302c92ebffda603d2681ed3e342360f443ecf511f5c0cb0eeb49a2b84ae72b7f9e8433ac199cdd6e05c411f323cf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x4800081010020000000000000000000000, 0x200000000000000000001004017e404084004000000000000000000) :=
  ⟨k 4 7 3 5 17 0x18a080c56c6411145831d9c6438034272b54b691c3214c64ea870f9ce94999365b234732ecf472b419d5733485e5ef2125c568ade221ccdeac529929f31aa2d4a5234f4bb9e23c1aafd88f1a3faf52e8404c66fa54949e6486058ed54906a3eb9c2433ae669f73aa3ccbcf1c41ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x4800081200020000000000000000000000, 0x200000000000000000001004017e410084000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2642b734425ea429cb25e13b68bbd41e2a278f28bf1864cbc526d957080963c8e78de42fc489699b2dd885a6569aa40fae51e8346980c46a913dca523b93bf0b2e558b990d65cd932ab565d01a0678f2dd7f4fae699b5da79001955015e19e42f7a067a3aae16dbb53ed060d79911b4d02839d056b542837819d2cb12f96e883653658d4730cb772e6e5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x4800081004020010000000000000000000, 0x200000000000000000001004017e610084000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xc9015c9c8f08fd420cbb1ead7fe5a748b80a67a08f1b6b86ce1f162a61f627de8046fdfb534e568ace342662b7352b9f3b139b2647c699964b87fd9a35c284b3668e102f548b3d1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x404800081004020000000000000000000000, 0x200000000000000000001004017e610084010000000000000000000) :=
  ⟨k 4 6 2 4 8 0x13279421b0f355cad9e4b431665ce12335881dc8bf50ace4568d8c8683429c46bc414b5dbe50bbe636d9335b5d8562ce15eba20d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x4800081004020000000000000000000000, 0x200000000000000000041004017e610084010000000000000000000) :=
  ⟨k 4 7 3 5 13 0xe51a5142d1773ca688d89c644f1e2134da14c668cd8bfebecd1e45f0e56bd3ce22077b4ab85a51a1bf792eec994d7ae8b05626c2eb47d94aec27365d6d7a72e3295f468a29771678b69bf16144588fb6870b65fb2f46159e5e85348ff57422df68d34264cc1fdaeb58b8b32e6a9d15b446d12d7373e2e73e76e0e77884b221660913fef0a6a4e53f7f9e03d33662a3b547e7e21dbc788e1d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x6800081000420000000000000000000000, 0x200000000000000000001004017e614084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xda236c9a7b2dd24c8d30105ccd3ef45f8e66c73b4c6511e634e1f089a03cf4b6acc815dbe96476a925c36b13d24e7e9a3e333376b9b362603e53cc81cda0d94d1fa565b86765cf685634f947300d0accb0559bf4c99973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x4800881000420000000000000000000000, 0x200000000000000000001204017e614084000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x5a75247931800067690bec6e8ccb21ad5a4d49a43c5a7df4bb1e9f30bf0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x104800081000420000000000000000000000, 0x200000000000000000001204097e614084000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x1b6d23c0db65dd7197ae1b2f8d7b0448aa1adb707f1545913ebabe9332190d96e43efe1da633758ad827ae06646c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x4800081000420020000000000000000000, 0x200000000000000000011204097e614084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5693340507bb65790e69c2e629b3cbbe928fe993d5c38c864f9b8d26f7588d2605f6451c0df6a9791db4c3447993e499e0d6ac869959321b678f63dc1ca3ba5493796e7b6ce3c0acb9acdc1d642bf8a7d990ebf619960a6c9977b1a4354be659459954d0670394ccd2e6a3c7c43fd6ab3c6879d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x4800081000420000000000000000000000, 0x200000000000000000011204097e614084020000000000000000000) :=
  ⟨k 4 6 3 4 10 0x316736791dab89bccfdb2ceae73a463db2e49b6a0a7a9d18a783965ccb7bc7e2eb6d91269b3b1bf7a97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x4800881000060000000000000000000000, 0x200000000000000000001004017e614484000000000000000000000) :=
  ⟨k 4 4 2 3 6 0x6c99f2c25ede7ef3a76344ed50321b65eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x6800081000060000000000000000000000, 0x200000000000000000001004097e614484000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x94829736cf8f4973553a473506cdf68a9b32661b6130717ec9ec65cccb65a2c0a0a6f21ce062ad5cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x4800081000060000000000000000000000, 0x200000000000000000001204097e614484000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x325dc96d71d3958bcf92dc2bbed91c0c069b38bc773442ccd48364d825f7d170f8b348d0d7afb04332c5506c8162132e66a2475ed54b9a897238e604fb27b6c9f7bd70ec6d7e2bc7843c489f6c64b3036997129a69924dd3335b6c4276754cd796e1bdb3f07ae0723c5a5dc56d51ef61b2ce06d414c97be2cf836c8290316623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x4800281000020040000000000000000000, 0x200000000000000000001004017e6144c4000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x4acab0f53a4b2027a9c7ea77c230ca6ccd5ad0614c06b1f8f5a1668aa9a38d5b306892c95a4ccc7b65bb2ff6866c9a131cb51b3d114e66ca6c687e589b6302723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x4800081000020040000000000000000000, 0x200000000000000000001004037e6144c4000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x26d8da6c8a36d4efa405db223a2764e1bad61e3055a4dadb7872cd92014b7ad53e2532759a559cda2fc7f1d26f8de981379bc7b571c79e0c846a3e5f39f06803418c31c88eeb0502db20de12798a1d36ac86b1e39b6decd96f421a64c3e2dd68148f9683701b6d123c8d58da8464304acdd2ca6a9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x4800081002020004000000000000000000, 0x200000000000000000001004017e6144c4040000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1ab6d66013092de36817106cfef4db8402ea3e193f5b6fdfc73ca9346c3ececdb2e36c8c09973d9a5405c14150b26ec321ea744802fe3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x4800081000020004000000000000000000, 0x200000000000000000001004017e6164c4040000000000000000000) :=
  ⟨k 4 7 4 4 12 0x1cd31c870293c1c1b183391a43c9c59032e7a999b23160df50f02d841c19b4d0ca137a4663819d2e842e64266e8d767046c81cad828ee696efe33a72369b8b73662ad72586c818b3026092ef134af91bed2165825cd4db0460c047fe2cebd9908feebca879a937da0963810332ab2e07e98ee74e298ad27d57852f4eca0edb6cfa074dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x4800081000020000000000000000000000, 0x200000000000000000001004017e6144c4044000000000000000000) :=
  ⟨k 4 7 4 5 13 0x106808524c080c55498d33365a6c7aecb4d874c09c2db766ed35d86c027230c8c611a6c018a34edd526cec76190e74ce36d1c68ab8a6cb628d40cc1b552fd78d7177daecb4d05bed36604c322a479b03375b54e73a66390e6cb7c639066ccf76b3000ada7866cdab4278a31cf1a3d9b88e76b3741bc72004f8b14b37bfec816013b6eb1e9b96d0215714cb982b1c0a161ce70ac36660cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x80004000081010020200000000000000000000, 0x200000000000000000001084017e400084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb3676a970678da7419b8c06ed2dbbaa938746a9391a2e8eab55b6eb357b99395bd799166f80ad784dd26e8fd2f331c6685535277952fd78135c9d72b633d9f145a9302caaa439b543278311ad32da2b514c7a320ea3a342ef97a653d0ae96584246a4b1a476e783706b73bac468bde751cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x80004000081000030200000000000000000000, 0x200000000000000000001084017e410084000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x5341303a5b2fd37798fde91285d89d4dfa015350bd1c2fa480bf5eb11e881d57ab6af3a42c4d0bfa9d68d32751cdcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x80004000081000020210000000000000000000, 0x200000000000000000001084017e410094000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1f2e7656ca1e3c21b832c16bad12c1569951ed7bc471904d5e8b31eb6e08ff9c22b436d5eb411bd6734ce24718bef060b5982b5ef2074c16f6658242365f1d8d09ecdb2a5866cabc7af186ecaf5b972b56f967a321a671398f4f2dcc19e2b8dead97ef1190f144f55c14c6f5c0d94090af5c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x80004000081000420200000000000000000000, 0x200000000000000000001084017e410094010000000000000000000) :=
  ⟨k 4 7 3 5 15 0x4c9084e989e66ef65f0e3206acb75b8200fb8c80d96794da6ed7b8ce7626b90bc6865a1301a2b4c08da9b257aeb02996437c89fcf06e536cbfb396a998debabec8d31b8da6a1196ebe5b5430f5f8f074a3ddf3fd3e55faef2015a0d966234caf3a6c309998d16cb128a4da6cb128eb34d8ae62d4e00c0bb4bd5d30f46cbd911e86586eb664f5e2f2d20dc375b95a07fa32c8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x80004000081000020200000000000000000000, 0x200000000000000000001084017e410494010000000000000000000) :=
  ⟨k 4 5 3 3 11 0x16933ff685ef5fe96bfed11f4e5cb1c7081f81eba5b483321e303⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x1000004000081010020200000000000000000000, 0x200000000000000008001084017e400084000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3a3cf29d1b2344cb268639868fe6a97970e6e54f2082476ceabecf51549cf6f5e0f8c2bc7af2a93c642b5264dd53dce80668d0c5d640c9ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x1000024000081000420200000000000000000000, 0x200000000000000008001084017e410084000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x5abef57f3abef97202fb8cad730b3ac31e2d65f26744e1d6ea830245ebc0bcbd2645dd8ca7903ef8970d9f64dbe9332da6de6af77b40b34dc62c81642e9bab4deaef205ad30569bccf6b4265929a0391cc41b079043ec6b5a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x1000004200081000420200000000000000000000, 0x200000000000000008003084017e410084000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x14e7722ed7fd081ccbb90d339174cbd1c6d15e84628de9078d5ae4898066fd77650f12058cd22cec6e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x1000004000081000420200000000000000000000, 0x2000000000000000080030a4017e410084000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1296af10b55cc7696bed2a7811969ced277d7f44e63d4bfcb753acc370d7301f3f4fd6e4f345ec84bb0aaa74349998c5375d396921aa4eebf96636b2e729c183dd1dd5a4dda1e69df154ba162ad614e86cb208a7f71ac76ddf9b74c86fd65b5496c82fc683707b75c88bccc7636e306d118be396745a0d0bfc9068149322c65c4d09bb5c64db80e26d9eb5ae659b5683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x1000004000081000020240000000000000000000, 0x200000000000000008001084017e410484000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x31c2cb8c403e7a5a6613498478e615c284d73a7f0b79d2f217adfa1a906534865356fbac29acdb49d7ca23d6bc8f6d18d07134f8010fda5a71e2ad5d65514d96f24cd23621fc759c0840541adcd0bd0e3858e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x1000004000081000020200000000000000000000, 0x200000000000000008001084017e410484040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x12b5f6c724e04da8b6d66d98036453856f938a601778a765b65a909824106a1fc66b1cf192e6b7c664e3eca975a3bdf6f842ea5f9447ed5857ab5b80a67931a6d5edd8f441a7585685853c4d959e05b76d8836cffcc2b8514f5ef452f033a4b391ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x4000081010020200000000000000000000, 0x200000000000000108001084017e400084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x31859834d949ba1d88ea4cd265f1527459a6454d10a4e3264f0649d4a0c69e2a5ad39506c834f1f4cd28b5279965aa40af0755b4d29fdd19d976bd88e78342fd0ea9ce6695fce980d521870dcfb395e094b11e20b75e0d902db31e9ed11d560cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x4000081000030200000000000000000000, 0x200000000000000108001084017e410084000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x9ce47f490b8277285e8fd3935c66389f2d13e881ee44fb948582ec9f2c7372e94447084b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x4000081000620200000000000000000000, 0x200000000000000108001084017e410094000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x56dd715bd7a15b327ea979541f33d8ee1cc3fd95268378980c82bd023⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x4000081000420200000000000000000000, 0x200000000000000108001084017e410294000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x394bbb25ab01b6dc4fa5dd6bb1a4ee6c125f2374bddb9dc877b5d998d186dc5aa18e56af7abc675274b4a62eb7a04b87a5268c46b982319ddf6bb069ccda2d06cacb9cdf2e740f54581764f26cd0c75cfd4bb5677c5548b62b73894d6bc523d16659edfaf7581a89e920fb6eb767d6d356be909ec5160c5ca289ec5d641054d72efbb54cc68a27b051b41a1799783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x4000081000020210000000000000000000, 0x200000000000000108001084017e410494000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x4ad154258e26f4d1399217b1c3039660acdd676739bd5038cea4476785439081b7321b2b44f1cb1c3037ad699174d67698d3283b189f74e24dcb17ee9c6bb9dccf4a663d4045b73d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x4000081000020200000000000000000000, 0x200000000000000108001084017e410494010000000000000000000) :=
  ⟨k 4 7 3 4 11 0x89a879e4a3e1484d0699f1c92e51fc9a40cf8e3b3298ad70cb1cc2b5a74a17b304b94ad6929867c70b36486491cc2b2499ec84e84dcbddbd5a9ca597d97a42d975b94f5694981780ae150fb3a24e8d464e739924c2f82b5aee9cb7da0c8e59e142fb3ad36a12e5245f5bdcfe56ae59853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x80004000081004020010000000000000000000, 0x200000000000000000001084017e400084200000000000000000000) :=
  ⟨k 4 7 3 5 15 0xda6bc71238de6d266991e970fd4e0bac79cadafe91e24ff371e233239b0aba5e1baa738da44449fe034bf775a57c5d4d5af64bdd06893d49373654d46649f41a836999aa339a64321ef9141a8cdca5d6fc6d8edc74b4dc59e970c86dde674c90a2e06090a4ac4779c3d2a8366836c7e1cc5a3cc864a959cd33b8baf7267a5736157a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x80004000881000020010000000000000000000, 0x200000000000000000001084017e404084200000000000000000000) :=
  ⟨k 4 6 2 5 15 0x8486fd8847761e57b890c7a1dfbde8bdfab6bbe6c9a3723833056208d3024466e335ebc411c16a1ee332c15cf65b6555e8e11e3df1cdf2036ce25837d189c2592b363d167a1dfac47a08703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x88004000081000020010000000000000000000, 0x200000000000000000001084097e404084200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1f30f1fcbdaeaac16ad5885b9be459c32b9fed13e172ed7b4df90d9ee56869139f2aff1a7ce2e9b569d53c5ec77e5b54c4eb34f9af3c1bd7f5b3416d57c621639d185e2dd26bbd3e6ab17623fa21e6daa256f962e0b747cb56ba334c892d33365d7383aadf28cd79dd72ab5df3c4aaf8341bd7ad75489c4b21c67a84f8569a6579dd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x20080004000081000020010000000000000000000, 0x200000000000000000801084097e404084200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x5a6d75a579d65683ce66f2df39928cf9baf049a6582d1aea3306643c523837f10375e3d150f54bd3c271a0df1a568026f939ab5f074a0de59929b3e3badacbdf2ccd9e3bcd66b98ad32c1bdf03e5a3d2b05125a5554d4668345bc0c8623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x80004000081000020030000000000000000000, 0x200000000000002000801084097e404084200000000000000000000) :=
  ⟨k 4 7 2 5 11 0xa4a12c9d569acd8aeb34698ff69284bce0fc1da612d06d714fc7a4bcd96f5cfd4d9f1dc61b4f9e7bafd4cad3ae3218252bafdbaf1d4f63d45defebccd9274f86247180dd20e1f3ce3fd5e51e35df3e36c84b06703bac86d976272d1fe14695f73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x80004000081000020010000000000000000000, 0x200000000000002000801084097e404084220000000000000000000) :=
  ⟨k 4 7 3 4 13 0x26ee345dcb17e8b7c52ae919897c7ccdf1baed78a1a69285f0fc38e3959d1cadc783966bc04bd0ea171af07ddfe399b07a9799b14d69a689eb4c1b8e389483702d196db7477bb59aa719b444bd93e3bad06f1dc6b9d1f73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x4000081004020011000000000000000000, 0x200000000000000008001084017e400084200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x17fdb5c53fc40aa9bd216860902a9ab544fab152e5248f34ec6e1133932c2f4add597698bf4d3a44df1e6158f74599b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x404000081004020010000000000000000000, 0x200000000000000008001084017e400084201000000000000000000) :=
  ⟨k 4 6 5 5 12 0xc9ee7782c3d731ae08fa8fbee4ceeb4534cc758f92433b9b3708b5f307d134daa5c2b39a2da2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x4000081004020010000000000000000000, 0x200000000000000008041084017e400084201000000000000000000) :=
  ⟨k 4 7 4 5 17 0xb9a95e6bd502702112bad2c9b10d36781e8d5af69947c366cd71a7a42a55e36e96289e50d9d0d43ba90c86a73a1b34dba8f84a876d6e6deb84dd4af5dc73a2aa3d6e6cc5f64bc26998da6b7769a2cf1d27ae8b11cac20b6c69cc18e756be95931ced9c38a37a25d6fdde8b87c590dadb059cda69328b1a38c0691ee8133d108dc233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x4000881000020010000000000000000000, 0x200000000000000008001084017e404084200000000000000000000) :=
  ⟨k 4 7 3 4 14 0x39385f1391744fd0aaf3318ad8e4ad3221755ed8e795d317423d15fbeb21e3691a6947399a8dc6bbb3c683bfef9e8f8e3d73374e0a243164c86ad2a989c64c2657b8938c9563c466f946f55c37cd51d239b8e66b0d43c8ef56399a61f3a38ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x6008081000020010000000000000000000, 0x200000000000000008001084097e404084200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x106b6d966436ab61a6c1205123973b727187155ad266e80a78c7964f14cf8be351be6599de88cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x6000081000028010000000000000000000, 0x200000000000000008001084897e404084200000000000000000000) :=
  ⟨k 4 6 3 4 8 0x149d1abcccfea34f4af3578960c56cbd5eb4662d1b305ac42ceb28f11abcdd9f4df5367d3463233660f069cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x6000081000020010000000000000000000, 0x200000000000000008001084897e40408c200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1e9b7fc1ed3b7421a0dd283ee54ef9a2ff5da7489d0da2c871cd0689771d0dd0e7d52162a90799962b642713e15a78ae5d644ee04f27ee8c4e9c498f1cbc6787db2f0ddb215d5e09aa3a2d341b834213968c5e6631ee8502a7169baad77212d16742743416cb3c105d6d0a5aee567a1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x8004000081010020010000000000000000000, 0x200000000000000008001284097e404084200000000000000000000) :=
  ⟨k 4 4 3 3 6 0x7c8962691a2d37ce30312feb32⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x8404000081000020010000000000000000000, 0x200000000000000008001284097e414084200000000000000000000) :=
  ⟨k 4 5 4 4 8 0x58d3a0ad819ad31fcd2c65917ed53b3a502977e55198ee726c526e5a4d20a33ba0d5aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x8004000081000020010000000000000000000, 0x200000000000000008041284097e414084200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x192b99a6b9c1559a5129582db1ee6cbb11c6736eb051e24d4ac13e3f5e25e769daa6a36da279ed15b635a703ae6935f6d93c5b6896e565b04a71f6d97fa42bcf18dcd930ce6982617a4343aa55714a271cfaf3263a768b75cb8da26b5dc986d53b189359828935ba9352cdc4b3cd56859374b36cbda63b52397a33ca1e5912c73a5df3bda6a22d381e674eb59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x4000081000020030000000000000000000, 0x200000000000000008801284097e404084200000000000000000000) :=
  ⟨k 4 7 4 4 12 0x2520a2435be64a986f8ae6d7e99b85babed0ce55f7bbd7ef1f128eebe5aa45b230d3e609abdf8c48e369a0dd4b538706edb54bce6f5ced3253f00aa9f86da6719b3e1b6dbbf99eac94674b2cdf22cebf74bf79965641b69be655321faf1eebd49bea744b3b2ee38c90d662d2c6b45ddc28c84cd32d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x4000081000020010000000000000000000, 0x200000000000000008801284097e404084220000000000000000000) :=
  ⟨k 4 6 4 5 10 0xa9a7453fd54da9b74cd2b5b8f132df20ce95d5ebbcde4fb90ef67793ee2d9e9a8fc76366ba155e0b659336698f16b2e6fb7c193edba75703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x4000081010020000000000000000000000, 0x200000000000000000001084017e400084210000000000000000000) :=
  ⟨k 4 7 3 5 12 0x8c990242b4da210bed3468b4cbca74704e5653a396719e243c6b964ef84294cc77abcfabada091af810b16ea15166494d69e2de52b852d3066248a4294fee815a6e9d46e3e2ace90af5b7b00cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x4000081000030000000000000000000000, 0x200000000000000000001084017e410084210000000000000000000) :=
  ⟨k 4 7 4 5 14 0x246db773f1d4a568f75ce175fd1e6812cb7b7b5abc85975b966395aa08e940c54fd11dc35fc40c42aa6936d24bb14dd6e79a44b31a93ac89ee5a973c5887d6746e399a51b8b82d36694d26ad072b40b95a85f32b455967475786f6d8b42b4090bf03e7837170749352b2db9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x4000081000428000000000000000000000, 0x200000000000000000001084017e410094210000000000000000000) :=
  ⟨k 4 6 3 5 10 0x3addea01e2b2777d51c216c9c33e533f07cad19c56e4fd2be04bb54c33f2f26d5f5461fd41a5e4a1fd41e0e940b25ccc2e4ef0760eeb0ac93a65d521588dd1cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x4000081200420000000000000000000000, 0x200000000000000000001084017e41009c210000000000000000000) :=
  ⟨k 4 5 3 3 9 0x196884e79a2fe4dc6ac1869ccdaefc8cb34df77637970cc1f294d29fad0e6cd4aff0ce59a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x4000081000420000000000000000000000, 0x200000000000000000001084017e61009c210000000000000000000) :=
  ⟨k 4 7 5 5 14 0x1a6f91650604221700e50b6bdce50b422ef64b54c734b25f4965eeb505941f6446bccc72aa3549f1f87db3fabcca0b3d06b96d5e0f548046a83d183d423841990e170bde499e4d46dd7b9a6dc46e329a85e451f0e6694f60bc92e9ea74f05cd377f43c93318264904abdd59373bf0c7ba3584a4bc1346e3a5c4460ce5473a53440567929fe8f39be6d4677614f8332d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x4000481000020000000000000000000000, 0x200000000000000000001084017e410494210000000000000000000) :=
  ⟨k 4 5 3 4 11 0x4a5b359aae2073fc5851498e42864f76f1fa373f522352f5bf954bce39625e1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x4000081000020004000000000000000000, 0x200000000000000000001084057e410494210000000000000000000) :=
  ⟨k 4 6 3 4 11 0x14d82666d6d8ddaf6212a3827434a7ed5e531ceb9e21dc3b5684cd9baf1e7405c3ca548a3826b4ae6393a6cd5afa42df8641351bc41345bf05f88a7ea36ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x4000081000020040000000000000000000, 0x200000000000000000001084057e410494214000000000000000000) :=
  ⟨k 4 7 4 5 9 0xeab451f05c4dc24e994c56b9f8f7c9770a70a121895df6e531675ce13c485d16a97ca64cf322ddb9fb4590cf52143a0a72ba51b9eed52e47ca0b3be72b5b98e5289e674797c78c7573b4ce29329aa58b31cd9b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x4000081000020000000000000000000000, 0x200000000000000000001084057e410494254000000000000000000) :=
  ⟨k 4 7 4 4 14 0x9c99e8b70fb2f015b4de1734a8cbe29494ee2f3e10b30a1931ee9b34afba5f92f239d053d19a50856d33019315be7924298b1298a78a7215c47a946a118b336627dfef758cba5212270eedf30b1e7245895946cb2eab4231e0e6e7339a2d7360bb9d2d75cc9baa5da909284cc43a65da94939b25acd9d8d1a684cd26cc3c87a14dd469c92e799c3cbbd33ab826b93a7c4f36c7b9049162dfc615ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x80100020281400020000000000000000000000, 0x200000000000000000000400007e000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xe1b2df96cb76a60c0dad5c198ddee0334b81bad2ce8fe17d03822b309a1cedadb5ab9666c62662669b1af62ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x100020281400020000000000000000000000, 0x200000000000000008000400007e000000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x86f8dc1b0256b6d6272ccd974f6beccf7260a67b93249d0d0a796d4ca6a30285342847bfcd7ee92ac44853b7dfd62a29dadd86365a0cfbc985365bed65365bd2608ecfcb4e7e9b3fbad46f57dc240e2bb6ee068a75ac4bad865ab44b52072ced3e40cd111b6bb21a359b30e6ab4a6b92eb6cb6af66cb3ca3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x1020281400020000000000000000000000, 0x200000000000000000010400007e000000000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x95a87d2a15567b5ab462b269ca9247d5f48981d399cc545263b84d2d8188fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x20281400020000000000000000000000, 0x200000000000000000010500007e000000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xa6c92aabfad467b56efe90bd89a8827b5da43b86d11b1f73588a0cfb580ca6c002fe42be780e59d8f4d347993001fd222b37cc504d5147ab3008ccd6e9e67f2aacf6bad262939cb77baff364bcf13985704ebfa0430ccdd986da5ac953f73afd0325f48736ad1468c7e337d2a4d111c0f96e9ed5f96c934ab721d877b5a248cc36b5604e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x400281404020000000000000000000000, 0x200000000000000000000402007e000000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x6499710eb589bad92f9790dbafdfe00a3e124c452cd6aad979228d89f7cb9291615cf33590a7da7268f1e1214a7a2d9762b8645e279a8f549be9202cf77fa81bddd470350980e36e779e1961cef2a36bd4e07f2b12fc3f05f8dc16e07e69a1f44e5a65ca81113b4c92036ac69b16598bdc9942f73e5409996c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x281404020000000000000000000000, 0x200000000000000000000442007e000000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x10362f26f49e034cd32b15a27e84b1a130061dd422aee535c6bd0d11a032384de1c56c34489e69c261b46803f48d73e6de83b1bf4f209a03e1a738ca9fd28301aa09bb001c34487e9204340ec5ed6e38cf95565ee781be7ed229ddc297c354da498a798da2d47034987c81b15ed62a05ef3d796770934ca9d264634d8316034868d771aed1aec321bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x1100800281400020000000000000000000000, 0x200000000000000000000402007e004000000000000000000000000) :=
  ⟨k 4 4 2 4 7 0x19694d1514c968c42e69ba6d68f352d2f55cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x100800281400020004000000000000000000, 0x200000000000000000100402007e004000000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x10931bf376bdcc375645e2ba58739ac55c86cc7ba891e7a78aa3269833abe8e66a14c0c530792743429070e72cf08834ab72⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x100800281400020000000000000000000000, 0x200000000000000000100402007e004000004000000000000000000) :=
  ⟨k 4 7 3 5 15 0xf6c970e46d93dc9aae425dda6e92e4de7e99ad13a4eefc3649e130762bb790c749dccc6ef249d9ecd3390ae3c8a65996f3454c09840da1b785d7f4a59bb119b2d92e1c92e5685ee4e2bf4b50386374b56d3bcc81833926458ad9210725e64bc96e314f054fa629b8066db5c4b36aca6c0daf9a04b5a17cd40c399b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x800281400120000000000000000000000, 0x200000000000000000010402007e004000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1035a9a4499efc3840649bee8b309c6d1ef24c00d381b5636020c092b70bad1769de63d16e04e19a2506f1c2927c578c42ef91b7e6891cd45b8ce062ef68a3a1a4ff3ef1b6061cf6b4b9ac922248f365e003fd09ea880a65916795daa670e84b066892f071c50102096db699cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x800281400020004000000000000000000, 0x200000000000000000010402007e004100000000000000000000000) :=
  ⟨k 4 6 4 4 12 0xf4a1c4013d20119ced86e14dcd3e1b2133aac8692e9029849260017271943812066cd183cb375a54c26d43a40119b926b91beadc0da9c0a623a5b57a33689875833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x800281400024000000000000000000000, 0x200000000000000000010402007e004100004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x113aa0334877e10368a075fd23dc4963b755049301cb35555aad69ea3362903b9fa9d623a592fb5e741fa47b8347e055c9723629cfd404dd9c8d23e8999a2cc31ed92f4514f6819d2d7fe7371b89b7ff001ce7690f68d204e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x800281400020100000000000000000000, 0x200000000000000000010402007e004104004000000000000000000) :=
  ⟨k 4 6 2 5 9 0x246af30b8025eb9f6485c9e6def35fd8ae46ad3bc8f7b24af25bb306f204c6693103936dae78107925cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x4000800281400020000000000000000000000, 0x200000000000000000010402007e004104104000000000000000000) :=
  ⟨k 4 7 2 5 10 0x149aaf55ae4b519b9148eb4dbbb529b9f5525c6683b7364d20d06f644e94c2a932ab4e464bd94a5393c92e4dcb0648d955a93f515ce60b4a80d816b9392d56dba1df6b19aad9262b6ab3ad06c97aa41993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x800281400020000000000000000000000, 0x200000000000000000410402007e004104104000000000000000000) :=
  ⟨k 4 7 3 5 12 0x765c9ea270a0b169fafab903f6ab799da6919249365c02a8a66b15e4b99bd34081cf79eb44e46ed5bea3f071fabb715b2cc8b91b85e128dc4e74b4c9254e5327b970cf7d513bb3aaf6916c9f1b607a402715993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x281400020000000000000000000000, 0x200000000000000000000482007e004000000000000000000000000) :=
  ⟨k 4 6 4 4 13 0x1136afd26522dbb8edd2a1ea9d29eab87a96205f55e311a7962fc442d860436e79f17df550bc6f0c4db27c2ab0668a4dc044de00cd04b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x400001100081400024000000000000000000000, 0x200000000000000000000400027e000000000000000000000000000) :=
  ⟨k 4 6 3 3 10 0xe9a9407878f129411de761254492dfc24836e3f1ced11bd60a2495d4814cd23fd2ae1bee94d6998f67be5083fd7993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x1100081400024000000000000000000000, 0x200000000000000040000400027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xacc260777d23f95714f56e9f1e8d13e06c937af72e36196d9a38da4fd665e2032cbd6e2a9074a35796177fdcd5365af7ad36bf19d69b6ab46d57926cb48f71b75a085a3ffaa3d6140e68db7696a9916291ffbd64311e4771f9b9cedbb44e76c9346197880cc699dbd14ae8381a63f3200630c8c7529a1647d43f5749cae1b51902f82a25a5311e332cd288e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x1140081400020004000000000000000000, 0x200000000000000000000400027e000004000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x40d6af91d4af07a735db67d22c7d8aaf2cff608ad76c381a9378998f46e27d7686dde5eefd4a9b4e79d13d66b60c80a6335a67c2fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x1100081400020004000000000000000000, 0x200000000000000000000404027e000004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x272537cb35b492a30c4428cf1ac3c5d8a48982fed5ef6ff39a436188bdd82e1734ed21c4ef45f9018a5c6bd677ce507493bd8bb5c6d6588d20b61aa96d4662301af79de809367f2261d935dbf7c1c831eb223bddcd342cd6b920689e570979d8dcb840e3dd10f7c38dff9e5cf31cee918b2bb559ffc20fb926baad9afe5b0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x1100081400020060000000000000000000, 0x200000000000000000000400027e000004004000000000000000000) :=
  ⟨k 4 6 2 5 12 0x1d9cca1731cddc32ddeab12116ca2439a64aae87d931c6a63d3275592f6cb0bd6e8de2a1be957d67346fe63b0ac59c9527630c890789cc16abc699c5a64f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x1100081400020040000000000000000000, 0x200000000000000000000400027e000004024000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6b4ce9971a34cb90cc496297a48d5bfdcc7a64e94b3ec3aac3247fea292d483f40c99ae1399a2a6d6a7c18b92ed2f798df3eeb2a2da6364b21825c52f9fd420d825c50cc7635e7891616d3209314d1312c7621a644e24b42c83beddc64761699d69bd20ecfd9338f187e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x1100081400420000000000000000000000, 0x200000000000000000000400027e000004044000000000000000000) :=
  ⟨k 4 7 3 5 16 0x74d2cfa6d0efc1ab2ce8a758651c81dbee7bb4d269a059b619674e6f9fbb67b876fb99cd2cdfc9ee5189b76b40754119ae13dda4df45f9f50f35a056cbd4227bad09bf2305f5b84c223d91764b3a26cbdd1b6ebe406fccf247b19af9ee3118575684df7cd0d09d59930c8576a6881ac8a79fe53685669326b4f5bba3483e458d187234838d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x1001100081400020000004000000000000000, 0x200000000000000000000400027e000404044000000000000000000) :=
  ⟨k 4 6 3 3 8 0xb50e31fab64847494a0373fe66bb5a98bc4c9e55d8789abc09de60d48c4734c53ccdae8b1759802393b5633⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x1100081400020000004000000000000000, 0x200000000000000000100400027e000404044000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2eddbecba1cc8bb27c662b272a493c72fe4962df22335ab4da6093a2055ccdc699f880df29cf85e6818e89f57395a1ed5da74df2edc06d3d59afd4cbd9935db25e43e64bc8da61b6e77cce468ae9591ad0461dd6a725d6618d66b7abdedf25d18ca68e74a9b0fd6c8d121091ad0461923c9645aad941fb9c66e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x1140081400020000000000000000000000, 0x200000000000000000000400027e000404044004000000000000000) :=
  ⟨k 4 5 3 4 7 0x1ce9f722b3dafb5b6b6c84e4db3248c326b43b7f03385b1ad953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x1100081400020000000000000000000000, 0x200000000000000000000404027e000404044004000000000000000) :=
  ⟨k 4 7 3 5 12 0x534d6dcff5335fe5bb333d7990d273613435267346b66491b522967c6bb1ca688ca9cd314d9fd9cb7ab3226dbeff9c8c195e67b49bfc47aecb3cdf0c9b570a5735abdc1eaf56937cc823be63dd26c64b2e4645d5ee45deaccb94d24b166934a52e76c464cd6d8e727560477ccd36793ff35a6036327dcd3c5c69966df973d306443ead4e08e489b73946093f24db6abe654ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x1020081400024000000000000000000000, 0x200000000000000000000410027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x11838f03b92da2127599bc86c9aa83db6f654980f399ed057bcc98ceabd337a91f9e99a71385b458f039a0cb21b486534a06d2055cc376a1dc809e93d5a9361da804cb7720dea25233da25c797cc399076112e42f9e33318add7a0143a11067d6f72d0ab1e12d8198d31b648beacd274458e60c373454fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x400001020081400020000000000000000000000, 0x200000000000000000000410027e000004000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1ea17a91b6e9e2933b8aadf9b27abf4d3499312aae8b95abc792b4c9a4cd68f71a0a701ab4644dc636d83d5603acc576db71fd2c53958344fd503aad86295ee21cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x101020081400020000000000000000000000, 0x200000000000000040000410027e000004000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x55ae4472dea1e55fa8f30da358f74b2e4158b0a96b976b9fd47ac32d5eaf49720bde94d837eb784c5752685952c9e930db6bbf2d40043448e3c31b2b2d0e7b34863585365a25cc6f32bc8ec51c8c99eef7d1189a7d4d219af3501b1a99cd10f58365c061b64863aae0663433954373364edf7ad28fdbe31c0e49e8d46abf5d2e0e1cc8bb5b67f0c9161ded6cd721a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x1060081400020000000000000000000000, 0x200000000000000040010410027e000004000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x14e50d07705de5524db01ce8b150a69e25d9a2e1307caa3c544b31c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x8001020081400020000000000000000000000, 0x200000000000000040010414027e000004000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7880f5654f52bd8bfbe35799321f77e40db26974587729a4319a595afc474ea6073cdd934f36b2d5e7d44dd3275b727abcfa84bcc8a769886aca9a5c93bdb9cb9f877b9eed249e64c726d92f64fef0a7236af126572376bcad7e7f395aec2dfdab2d6e614426858325c85570301e2f643500e87a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x1020081400020000000000000000000000, 0x200000000000000040810414027e000004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xa66bee506a739501d5759ca72d3681dc55e246a20c94ee1c1216740e2485a355c0ff3077607703b8cadb687743ea88053acb268b467dcd36d1eaf65b474e493c6072a6dd32f693b2ecb68f265668e03cac968776be8b6bcad13ff33db25c3885a2fc0bcc6bd755c0c7ba2764d1e010bb1a225d0f46683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x21000081400020000000000000000000000, 0x200000000000000000000412027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x16d56a891cfaa11bf7c65bb566be1ab9d4b785b25c486cca6bf0867364bced6ae75e7cb362d5c6eaabdd4bb972c21f13d26937ce9370bb4463f3d562441a67abe1c678dab62cae66b123327ee3712e6ddf32cd8826b57c3f58ae61826c92d2599a628618861935ea21d8dd27cc6497e9bb582dbaf15d19ac86c5ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x1800081600020000000000000000000000, 0x200000000000000000002412027e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x3260ec983b57b79cd3205f448394d32e49d2d327644d555a696936a8658d3da7e7eb6bf83dd09ff63d6e6478cf6cbd0d76d03a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x1a00081400020000000000000000000000, 0x200000000000000000002412027e200000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x316c2debdaa06f4fa465e60e8c4db64d5cadabcf401de60ef348fbdde24f9f73a5a678d2a988e926afccb22159c4d1eee46ae4bd546326d37310b9ae0a578f159c3f366b85392d36d555b91930c54b257c531a1d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x1800081400020000000000000000000000, 0x200000000000000000002432027e200000000000000000000000000) :=
  ⟨k 4 7 3 4 9 0x4cdf4bb1b691493f4ed72dd871b72be29b1fb57f35af927d4cb6ee73b89c558724ca6b0f592e46c1c46fcdb6d863edfd4debd5b07ebf46ca996d5aac1cb30712fc7415363d92e59aa1a70361a6d6dbd5cc3a61f43814e06036d21ce0eecf188f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x1000181400024000000000000000000000, 0x200000000000000000002492027e000000000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x6b4d33b5808e298cd30d9ad649926b872bc5330d2ccb6f5ee366b30c43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x1000181400020020000000000000000000, 0x200000000000000000002492027e000004000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6dbfe0e65236441c2947f6db014aa6f5cb70db6faaf838abb3c62a83f1b079da1cdebf5be51ec13696f7c754cc795b2b26698d741a1797feaf7261cad5f97aac0c0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x101000181400020000000000000000000000, 0x200000000000000000002492027e000004020000000000000000000) :=
  ⟨k 4 5 3 4 8 0x54cb764cb720bce26d975ee47caaacf21df6a5b902a66a475ee0f8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x1000181400020000000000000000000000, 0x200000000000000000012492027e000004020000000000000000000) :=
  ⟨k 4 7 2 5 14 0x2a699258e373be5ecb4a8d5978a90f5998d36e2c97be06bceb6daecbe6690fabf13342f8a1e569f9789ebe86f8f2f20635276b55ca9b4ab07e1cb725a4496e433aca6e3006dd783f12a8cb76889cb344dbe5557334d9f342f22600cb7271a8b75f686c7ccb3b67e315d20b2844d96fe3b1a0f76a1e5bda910010e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x1000081400020000000000000000000000, 0x200000000000000000002492037e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x79808739a79b7dbb0f2ec41e4f5eb6a2b86559c0e59b276f150e3d7d4d14168e6dd823aa19af15ed215cc9cbaa42e14233c28e7d5193a4d26f7f35e07a412f562ba933315fab56643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x20000481400028000000000000000000000, 0x200000000000000000000500027e000000000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x31eb65eb950139488cb687f7ef266d5d56bb302e96996d6536f2ac7252d466d47ce26bd71bcc316d91acded36cb46b4677966ee4f1365cc9ab7e4d3533a41aad3e1531fc3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x30400081400028000000000000000000000, 0x200000000000000000000500067e000000000000000000000000000) :=
  ⟨k 4 5 2 3 8 0x11bb7c6d84886ae12f43a313971b6f73cdba62dfd215897a9026a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x20400081400029000000000000000000000, 0x200000000000000000001500067e000000000000000000000000000) :=
  ⟨k 4 5 2 3 9 0x91b97bd765b25f12a3c26a59bb536e6c36d7fb59548⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x20400081400028000000000000000000000, 0x200000000000000000001500067e000001000000000000000000000) :=
  ⟨k 4 7 2 4 15 0xea37ba88ed64ba8c3bf169c6d1017865538c32920b342dab94e0f584e0f29bac13d283108b54fb4a9b8d14032be16ce8630afd27dd491d20bef863527d92c98d86e5fe5e6e6786fcf56e1ffd62f62c322362f1198766e4c1c8fb2bddd4f99ac174197c129693526e57a5aadb4c74de556d2ad5198c83b05f795509c2127d99528f862598ddcc977668765ac3d4bb7118ed31b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x400020100081400028000000000000000000000, 0x200000000000000000000540067e000000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x14b4aba269695169e1286534cf560b3b48dea931b2f937a72e96f5f2ae5b3365c2eaf76a6937c93ccb7b84c4b84ad711be4cfc65518de0accab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x20100081400028020000000000000000000, 0x200000000000000040000540067e000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x46c5ea711ac14f244cf90f925d4456636c993d186125d541446c566169a8dd98bf51917996e70fe1ddca6c4c6727a48b1698d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x20100081400028000000000000000000000, 0x200000000000000040000540067e000000020000000000000000000) :=
  ⟨k 4 7 3 5 13 0x66d25ae5e6d62eacf36b268f60acd4b05a34c951357d3a60a782d4bf9ae422030451d81a66580d7cff726e9cd42f73e47a723d200d7ae41d27ca3a1e27ab4cfb712ceb4ce161aec38adf2e364bcf3fab5b89f7ae96c1331b3c61bb3c9b25f1bab7517fd3a6314e4ac1cb91b65d12c58ace0bbeecf791a247aecbbfb4bfef5fd9f4d99b59145663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x20001081400028000000000000000000000, 0x200000000000000000000550067e000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x4953a319357fc1da255ba32df7edc9586bd32ac263b5468120b01a1bfc209764d46fa5198b3b1eef7abd87d346aaa138de86ed2b3aa2664bb7b0d5546e337cc8566f92aaadd98cd62dbd12ade47a5a4db3bf0cb4192a32c6ab3bce920e6bc9aadeaab2079a71bdd209a8d767ea278d38ac955905c063b558079963bdbae25ea987c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x20000081400028000000000000000000000, 0x200000000000000000000550167e000000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x2f20194f835f2f4190daa44e9635efbb07dc61ae65b16a34fba8dfafd6cb8299759b7fb37566ab6a9f8ab609e5683f49f743c12c7bc1865b599b0d92ea208b47e6088f9ae49ef65cf9816c5bb3f492ed2357fb1c7cda84087cd2c0b62e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x28000081400020000200000000000000000, 0x200000000000000000000500027e000008000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x206a8d76e0087950a073252dd24aa5d17f951b67b8a0d3a5aedd96a972c61f97258fab17b535a60d46aad1a4173a62f98eaa5179930eaa932cfd50804566eb2cf2fab51b8b4fbf900b45ca6245ee901c1774c170261a97ea845a1f0d2c006fdf5525c5783b5a4c6127b1f2cd9305c16c966cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x28000481400020000000000000000000000, 0x200000000000000000000500027e000008000200000000000000000) :=
  ⟨k 4 5 2 5 7 0x2adebca8f97e6eb5ab21a64435d843fbdd6a8d8b52⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x400028000081400020000000000000000000000, 0x200000000000000000000500067e000008000200000000000000000) :=
  ⟨k 4 5 3 5 8 0x51b6ac349b77caa24be54692ef1777b589f59f3ab3cb575a58f49b6e4ac2a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x40028000081400020000000000000000000000, 0x200000000000000040000500067e000008000200000000000000000) :=
  ⟨k 4 3 2 3 4 0x8358906b5654⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x28000081400020040000000000000000000, 0x200000000000000044000500067e000008000200000000000000000) :=
  ⟨k 4 5 3 5 8 0x12903c53e6b2bc7a92d899b70f45d4e40d9aed52d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x28000081400020000000000000000000000, 0x200000000000000044000500067e000008040200000000000000000) :=
  ⟨k 4 7 4 5 14 0xb28350f917ce53822fc9a07b032cd965ad1b6b5150093df13850b708a35e659ea126aab4c3d06c5e5431a7442d474cec77c925a664a87950b76c370a4f0282095b758775b451a7df29761b14687f26abc3da4d8bf0fd4ea54c499cdc9af36c7663025a694d46bb725aa55e01bf5d650f7ae2fc196480ed51a85a8cd990da2fc44ccf362cebc608050b04eaca69b31db1b7ab6ac1b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x20200081480020000000000000000000000, 0x200000000000000000000d00027e000008000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x251a0ed9ad12d7dd1b31daecdf24ac443dcb019265b9b19bccd6ac01960b5d8097a01ea49aed207b115379a94ead59825a892f5dcf1a43dab26996a26b0ca1ff92a6ecd86f93bd8026bff893191756f359759a2a9ceb42ca983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x20200081400120000000000000000000000, 0x200000000000000000000d00027e080008000000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd219b4fb172799f513eed6ed5d61cc3ebb518bcca6b249b342c7692d32d69aad967431dbd52537cb00b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x20200081400020400000000000000000000, 0x200000000000000000000d00027e080108000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xa358a8e05f7cf14f89b2cd153ccb7ccf725927aafce0680e08ecd15b82465b04d688c1a7ab335a8037cc57c9da827aa578d6aa5356735a8d455b92d1268c02d4689287496e74956fb5fe66f32d1305df8c4d862fddbe0b98daffc974731b27c5e64c4a35d991783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x20200081400020020000000000000000000, 0x200000000000000000000d00027e080108400000000000000000000) :=
  ⟨k 4 7 3 5 15 0x62debcaf01f83672edcd987ba1e0db1d27ef7a5332541a0aecfeb7a0b2e9c26ce6df33a7535b9e694a6030cfcd7a0b279c26df39e34036e6134cf4982551330139baf91775a8d43e2aa9588ca9a8367980c49de85d9e32e468adc25bd5e25bbf555760b28cdd6ce2cd69c2d3cd8e3aa6f0a4560e9cb66624cb51bc92b3bcd9dcf01cb325c1bd562c6f924bfacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x20200081400020000080000000000000000, 0x200000000000000000000d00027e080108420000000000000000000) :=
  ⟨k 4 7 3 4 11 0x20d72e35b99bc13e7a23402cea59a330c966a9099649315d334631304da6df74723ec37aac658e76f929722f06c349fb54d868002e1703373ad06b371a61997492bcd4576db598a46a34c331ace9354c764f9657a93566097e2d2b2add852dbad8919813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x20200081400020002000000000000000000, 0x200000000000000000000d00027e080108420080000000000000000) :=
  ⟨k 4 6 3 4 8 0xab477cb73d5caf205ba6c9094d924de439327da8dc05b94fd9f6624ed54e4b4b3f65f5a0b6e968913fd099b0ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x20200081400020000000000000000000000, 0x200000000000000000000d00027e080108422080000000000000000) :=
  ⟨k 4 7 3 4 12 0x36da9a159e417985415b976982f672a12c0fb95c4f64ecd56714c2a870a4bf1ac33f7d4d19dce68fcc2bdc8c5fb7b4b315ee8ef4f13eb75edf30f120582d25fdd51e96e073de998f124b432289a0592b1780ebc481e35b730505b5da2fd64bf65b3407c2b9f437a7834a3ee786f46b2ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x8020000081400020002000000000000000000, 0x200000000000000000000d20027e000008000000000000000000000) :=
  ⟨k 4 4 2 5 7 0x3b7c69b39a1dbaccb2e4cb221cbd2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x8020400081400020000000000000000000000, 0x200000000000000000000d20027e000008002000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2caa886ce1d0bc66eb55ee556b0d42daa2bc4a0ba51b6bf7ae810b51ad5b13dad55688a75893b6d7ea39d0e6d8c16a5209a168a21d6d1d79b56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x8020000081400020000000000000000000000, 0x200000000000000000000d60027e000008002000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1e97e5853fd7698fe9a4af309b6296d57a4e41add9dd735aa595a717c0d7e0d76ab4f51ac32adc3355f96c36492bb0dd6ec36cb61ab4d79b0d1ae2bb1d92ea4eba71b9d7f538d4c269a7cff26598a82d170b5a6593afb5ce6cb1bd510f83c67acc8ae4675dadebd96d1d3885b93dc84d5ee24bad6969df25ac5685eaaf068a9b9783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x40020000081408020000000000000000000000, 0x200000000000000000800d20027e000008000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x1536cea7cd21d46b10c8d9bad9cab7d4fd0131acaad685f2302eab79bcd825dd6aaaa6cd565509a8d9bd59dd62325a07a1e56293575953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x20000081408020000000000000000000000, 0x200000000000000004800d20027e000008000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x66d05025660a65a9f79552af64eeb6a55be1ecaf7201f61d9a1f54d6df763729cc76965cb19c9f6869a295f9b50f6e1d73de16de50bea3be09237676a9c06cf40c7a45f574b53b91216d4f06eb34bb44fbe4e26e179485a5b74d86db6cbdd1d5483b599dd6c6fbdb40f4195ec3d956aacc726eceeb61ac5e1bd0db17cc171bc90cb25000b746279348b3a28d52d86bb342cb30935bdfb33023b3119b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x20100081400020200000000000000000000, 0x200000000000000000800d20027e008008000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xd79aecd76a1c1692ecb708076f1a3b1098244ee92a655dbefb2276a7cbb0687cd92ac6a69cc46c924813e5b5722c269de343a6036aff63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x20000081400020200000000000000000000, 0x200000000000000000800d30027e008008000000000000000000000) :=
  ⟨k 4 7 3 4 16 0xa6b5701a7c9ae86faa1790e5d0fb2664ecfd4fb81eedf2b8549a87d8d4bf9b6743da9abc29f7b3886a4260afc6a01e961a9197237cb494b89cb37c8102d6af635668c43d258f4901cb734b54d64b659a5dd750fb1eab2ab45726bb4b24fbcfc0d91eaaf769b2e87951a9c93f2767758298d626536f395a7a91f30543f36b56c5c1b3a1f64da9c93de1b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x20000481600020000000000000000000000, 0x200000000000000000800d20027e008008200000000000000000000) :=
  ⟨l0 3 3 3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x20000881600020000000000000000000000, 0x200000000000000000800d20067e008008200000000000000000000) :=
  ⟨k 4 5 3 3 9 0x9cd9237aa53e168d789ba5cd70cf7263cd9ee4cb26ecda806fedc5cecccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x20000081600020000000000000000000000, 0x200000000000000000800d200e7e008008200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x25b07e9417dcd972619ed421a27d2df2793ae54fa9d9d2559ab25d768851d0d4b62ec69978da605f71f82ed4c4fe6bb75265aab04d0b7cb901a3b536ad466350f9499653589ed66ccb2f9abf87e1a6ec2543c43b7056bcac8f0834c143d4fe4d4ebf77960edda8637cbb7dd1c46b52a6c931a21ecb468234e6f99ca1ea3f27c8d33a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x20000081400020000000000000000000000, 0x200000000000000000800d20027e208008200000000000000000000) :=
  ⟨k 4 7 4 5 11 0x2d7f3acd9a8349b6504e876979a5f90639d2dc27b31e99293fc59d8c16c97966092d141507a962c162423b3fca9605babad0e56d37565aed6dcfb2c7418746769b5c1b149654c46e0da6f63bcb94cb1066c39ac4b388d63ab08bc1c8dc0c588da6f63aef6202fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0xa000100081400028000000000000000000000, 0x200000000000000000002500027e000000000000000000000000000) :=
  ⟨k 4 6 2 4 14 0xb7b248be16d3c18107f3681f240e16ee2b224a72b791394e918d7792dec9d69542245634eb3c78bc4b5533d5443b38ab1be679e5e276bc5f7b4f9e4d8bcbf7636b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x102000100081400028000000000000000000000, 0x200000000000000000802500027e000000000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1d913f8e74a96ee246a762e68d733c002f5314dca696b579a714004593055dbfdfd6a9625c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x2000100081400028000000000000000000000, 0x200000000000000010802500027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x634394494b1ecfe35deddbe158b6ae89f239096f7fe4727b39db7f84be1c572963f81f323e98e63d9fe28f8ece54a98eacb3fd1189a27c698fceacff54dbd8735dd88976301087965aaab728ac69ecdc0fb1dabbb2c6ab67eaf63729636082cca693c9b908bc9d9fedfdb94c18228dc66e4d46dafc8b1a6003335678af56184d1a116d4ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x102100081400028000000000000000000000, 0x200000000000000000202500027e000000000000000000000000000) :=
  ⟨k 4 4 2 4 6 0x346b90d73600d6a416634cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x8002100081400028000000000000000000000, 0x200000000000000000212500027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8d93f53d7bc8e6bcbd355aac4bc984dc1d5444c46c9f269f16988d57a9eb86dc6e25078024a4dc67e5f930db0780f2226acef7ac45a42f5f76fd50ec7b9321a6c3466c17e425e477a9ee71bd56e4cbb1a03b4b13366a3abeda7d983aff6c9afdaf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x2100081400028000000000000000000000, 0x200000000000000000a12500027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 9 0xc6a904db1b16e5abd5ee134a36481f4b40f5105d17001def5f2a2c11771bd52b352df34b6f7e6c51a4db1b5332f36ad04ef9a2e8c51c335dc90f82e1c621f5545de743bb1f62afb73f83d46658d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x28000100081400028000000000000000000000, 0x200000000000000000202700027e000000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x3d6d6daae6cedba17d20c538d9d27587515f5279fd24d4ae9342f097e58a606dc7dc8a50b5af16fdb4e9c1665d8df53666434c06b0ed6c8606dc4bcac87b83dc8edaffcbd990e8ae55b86ccbfe5bdaa6afe4a1d26bf58f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x20000100081400028000000000000000000000, 0x200000000000000000a02700027e000000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xa5b37cf1969b79e416734d8a34f9c1e4424c11d99961b7bb89ddbfd654f512313041bf92bcf81c4a6ece16034f2bdcf4d33cf9a8db1e9f0eb766735684405fdadce0b05a2da9ed63b468bb5f9dedbdb44fcbebe1d26690f7294fde94ff29422d1363ea6034a88d1374d93f274d2d53da99ff94dafca9b5d79d96dae0b94c0d5282764a2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x102081400028000000000000000000000, 0x200000000000000002202700027e000000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x680dbc9f0061cfebd6f93b7fc81ef2b4c699168ad196ded1a67dc46c0fc8c20b11b45ed7fb7e9e87c6cd5ee427a5af91a4904665b0daaa663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x100081400028000000000000000000000, 0x200000000000000002202700227e000000000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x59f596a9ded55aa6bcef6d9fc88c70a7b7e7f42bedf7b58f25c39f5d1317eb47148f30a2dbd5ca99f23120daf96a629fda4bb7a55781864c6ddfef6a1e61b1bb8430d6bb4630c2b1da43f8dab4da7e5fd641d29c43f6517c4b4a76acda67cf6b9dbe48da136a986df27f5f0c069f7c4ad76a64b68b85ea7edda1ae7cccb62ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x400800081400028000000000000000000000, 0x200000000000000000002510027e000000000000000000000000000) :=
  ⟨k 4 7 2 4 14 0xa68d7d2858a260d77e6a3409d9be44e03598fdcf99d60a07c91eb41b62b6b5ec159a582da7ce845fea4bb3785b628b9a766c360f72077a2d2ce20d7e35634d06c34db924d469e93f361aedec7f57ba9a0d7e07321a47e739a5180⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x2000000800081400028000000000000000000000, 0x200000000000000000042510027e000000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x448ed7be584ce151304da9328099c2bde828bea7eb6c9f441b46cc1b1deb5048ddaf036a7c317a835061cd877b78be94b77486d51a960325ea9f94a70218d5125db2fde8b0083ea6654f7e010a88902e540ae0998d61bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x100000800081400028000000000000000000000, 0x200000000000000200042510027e000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x74ed68d41a2daa6a697061a2468c2069f0eba4fafb3adb0cc6b96750f2a12deb449371a28efba35c985b669aae968352c93634fbc01195a8d51aa813a7ab7e0d2a906ecc1f4a8f681d3f80173598d03d83dec36869296f56fcc1ee9e25a0e59fed80436445fa3739bdea331b4441f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x40020000800081400028000000000000000000000, 0x200000000000000210042510027e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x71b81203e6c9dcdda74a08a1a69985b44c99b255905d54eb01a97235a86bfa6d7fb59b321a0753df86ca5a87666ecc15989940845412d32d5f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x40000000800081400028000000000000000000000, 0x200000000000000212042510027e000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x48d0db71fdac4fa8925dbd20eacd4ded81b5325afc64bf0d9c1e52accf99d65b769abfcd83cd30d2d56e86a24d133e5a1df486980419a8d775a2780927072cec1c29a4c969f7566a792d6aea52cc57a9bd70343bdafc578bc55937ef3b4494b1afb56aecec6b0c13ee1c0daa580c06c6d0ffc937af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x800081400028000000000000000000000, 0x200000000000004210042510027e000000000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x266f520f397bc47a96afeb60683ca⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x2000881400028000000000000000000000, 0x200000000000000000002590027e000000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x336cfa5c0668cd46fc199890d329a35c98fcf723364834f494bf5b38862f94c343ba1349eb64fd21df2ba1bc3a2dd9a307aa68b9ae168d3d5fb8d48ca923b2e9b0d72351a901ccb3a37b53b1a357f0c873119970b586a93b7d2f4cd705d259ba93e546d530135996ace66ab712bafd9f2bb452ddd834c16b577e754c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x881400028000000000000000000000, 0x200000000000000000002790027e000000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xb5ae912c0954c77bc46bdf95b5aad100a6552b354f4e733b44bea7398bc4ad27c2a2a3f311b479f776795da4ebe1d249bed3dfd5e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x100000081400028000000000000000000000, 0x2000000000000000000025900a7e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2dbae87a4ede2424f569425dbde88b2515dac66c5113d625f5335ea4a11fb9e1b1591096cb54be8ab86832bc4d9eba1de63546cb95b2d419b33515e9b04aadad07c3769154ed683cacc6a1ef2d5f6b367737efa2966fcf12a764bd66ca4b328b23a65cb7bcb17806cd0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x2000081400028000000000000000000000, 0x2000000000000000000125900a7e000000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xdf56a1aec34cb51b0d5380c06802af591d163349957aaa9e8a568b099cd2b372051522ea0ab25a2d1a1cda2272332d4b44ead82b3b26d991344952d196c8ef824a3006ce5404d30d9aa200ecf80aad069cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x81400028000000000000000000000, 0x2000000000000000000127900a7e000000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x12da2fa9498ccfd7a245e67d53b9a05ea81dc69b545b249314e821801e57c7651daa3257664933fe83bf0dcbeab1daec33fd28f864b6d315aa407696bcc947b59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x8000020081400120000000000000000000000, 0x200000000000000000002500027e000008000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xb555a87601b6af5173e21d80f3cac28a24697ed3dc9f5e06fcf549a45b586df5be7870c9a83e27361833dbac51a1ce1294d0fb59a4113036b13ea629c5e95fde6c130eea35298f381a4cb2eab021edda82fa59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x220081400120000000000000000000000, 0x200000000000000000802500027e000008000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x59ea11fb4897ac0129b761dcdcbcc46c6da8a143678187f584dda9c9d7721173792d7ac46a87aeae836ab61dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x20081400120200000000000000000000, 0x200000000000000000802520027e000008000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x41b34ea13766fd7452cea9861b589e413499bd21cd97b71375e098986dbae4cf6be5b75e8a6b91a43586c936a6c35d429f587361f5345b67ad27e91e02014d66cba6836eba27eb327a94393765975f9ac462b6ba5629f5452cf7289ba735b0f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x20081400320000000000000000000000, 0x200000000000000000802520027e000008200000000000000000000) :=
  ⟨k 4 7 2 4 11 0x2ccb28836f94dec2e9ccdada1dfca6b21a6cc968977dd4e64360bb240986d11cdedb44ad66b61dd325ac28bd2d569b7951ee7412c26f5689f28ae9b42825cafa6dbed7e5d5dd321ac7a7789b9dd460f9745f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x20081400120000000000000000000000, 0x200000000000000000802520027e000208200000000000000000000) :=
  ⟨k 4 7 4 4 11 0x21a29b9dbcba68362843ffae88b6ed116f4ab728287cd179af37a9b0d56a0cb6fdf45830da29ba74535a2b1c1cbdf588da6e14ba66cda9da43ba9e8692a731fefa8b09f78bd2fd873d2663d79a9dc577f96a7f93e614f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x481400120000000000000000000000, 0x200000000000000000002502027e000008000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1d68845b4dc6341737ed2269baed5ccf0e6832dbc7f48defc32c33d4c87b07cde81e686488399964302c97a214e69d220c97869b598fcea124dab411c50872aa9d3c4beaf6a2dc480998d6180f4a9c808d040d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x80040081400120000000000000000000000, 0x200000000000000000002502067e000008000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb533dcdb2f0ec473482a5d5888765fe409d33649a599d912d29de40f626499307659d7934ead546f41ca1a99fafa939a6716e560592a4d92ec02f6e196c5da59379f24a67cf122d97ea2bc18f3c4b0d7affb5e8ebeb31b67907831ac1ebcd824e9ebc88d824c3bc9262b28fda7d962f6522d87831ce8a6d7e7963c8dd2fe9856698da459537ab1ee3663c532631703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x40081400120800000000000000000000, 0x20000000000000000000a502067e000008000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5a54fb354e045e68abddd68193a8d9659d6db53bbab128db6bd7943cd46a6d51f940c36e1c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x40081400120000000000000000000000, 0x20000000000000000000a502067e000008800000000000000000000) :=
  ⟨k 4 7 2 5 11 0x4e6481c41aa741a430e30d33947cc5a37bd3afe89efac0bc7805246c0d8b19ac4e381fa5d4ae65e2b0699414783f7d113362ff2a3fdad97ac7686529dd7dc843bc9d3d07350c325bc73612c0f5e1bd30d3205fabde82028c1aa478c5b7341a1c9231cb6bde05aad4a11c10e783b4f1c285b606c592d6181894685b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x100081400120020000000000000000000, 0x200000000000000000002506067e000008000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x7ae6d4ae65df3d4937cf36e5e80cedcc06037f84b49b68ce43bbddc863432ef9ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x8000100081400520000000000000000000000, 0x200000000000000000002506067e000008020000000000000000000) :=
  ⟨k 4 5 3 4 10 0x1369827a38b47737395dac53b7cb2a6e1442de836a0c79924cfe6ec06b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x8000100081400120000000000000000000000, 0x200000000000000000002506067e000408020000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1adb6ea8d92a73200c321dec705f7c01b39538d288030c98fe49368d1d66cf19a1663dcbf13ade90616cdb69868f86c2231ea0cbda0d2201616cc9a2edf95035d203823661b6c73f31a28dd217a673b916c332dd3c153fb4cb5a70b3cf1384e5f390a75c06a7896ae77a29066ae6554c33adc8fe4f6b09bb7f6db9f857660a599b58d359b669bf9f640a3acc6f1e4b51ead86e41fc9bb7b53327ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x300081400120000000000000000000000, 0x200000000000000000802506067e000008020000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5edbe637aaf5f2f551da726893aec76716915fcd0bc921cc668b53689b1240ed4da42e2b82c930424a29de47d02e485894e2b24ad7da1a69b681dfab62f02fab31b05e488b45024ae447c1accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x8100081400120000000000000000000000, 0x200000000000000000802526067e000008020000000000000000000) :=
  ⟨k 4 6 3 4 11 0x935ef81bb6a8ef81a51a4b519ad508311a3443f36890d3a9090358834617cd36d5734c96018d13f08b384ceb3e4563b4f9b7927afc268b4efbe2d3f2feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x100081400120000000000000000000000, 0x200000000000000000802d26067e000008020000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1328ad1064a82f3f5877bca1de941f31e63b5ea097941dad61c0f46a1fefbcb7186daed92ccf2f6b4db002fc27695e03d5ad37a3aed207872f24bdfbcc9a73c4b16896d32c5237fe6f37e4b7757df663cfeb7ad15b8c963c4d327eac58f3bcfd31cc835a0c53a63ff3d806d226e7b796d0ee8351a7467b1d39ee7eac76d0d18b818399d36e9cccf649f13b82c41ce0b51b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x400081400120000000000000000000000, 0x200000000000000000002516067e000008000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1648fb595841225ea9eebe254f94639ee3b6e99b4cb6a62a036798dff83cd0bf4ed68b57817e10f7c27aaa7ca9ee234e6caa70e437aa9a71e06e10019763d53bcd62f24fa61788d3390b5ded7356953d57ed9a53ed7a5bf36488d1b7421b079149732c79a8d33e064dd5af79ba1f3d51ef020ffa51be4020f4b49a3df46927f46a1381dd3e9a9ba5a9f7f0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x81400120000000000000000000000, 0x200000000000000000002556067e000008000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5a62f24bd4378bd6ba662fdac870a65a934eeb9a618b5eaa6905b17f9aa41c0d157bda974e8b4bf5e3a253374f8e3401b7cca7a3deab2180c86877bac1b6ebb5703d0649e0e9c2649d2dad8b32c9ba89d2fd39dc6bbdf74c543bc1664a93bc0bbcbf2090360fba31f935eb9f126bd2e981685ee60ec7ed7436f8ab62f823262c927cf6ee344605ad3bdafcc2c870ac467e920e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x8000420081400020020000000000000000000, 0x200000000000000000002500027e000108000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x28d9582585e6f3606f3609fb6e7ef94eeeccae990365a57abf0d61ccf6bb3b6a70398e76ff17ffb6bd305b4351893cc8963f4064322⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x88000020081400020020000000000000000000, 0x200000000000000000002540027e000108000000000000000000000) :=
  ⟨k 4 3 2 5 4 0x1b5f81b62f0183⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x8000220081400020020000000000000000000, 0x200000000000000008002540027e000108000000000000000000000) :=
  ⟨k 4 5 3 3 8 0x3315c4691f7bb894d38ad9bf4037e783d4cc5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x8100020081400020020000000000000000000, 0x200000000000000008002560027e000108000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x12354597f9a0b24d442e7331ebf70e6eafc72e79c2d25c1b6d73a5dba2bf3b261595036a330a7d74926783483b65c3982bb7926f5928b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x8000020081400020020000000000000000000, 0x200000000000000008012560027e000108000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2d6e37f3ee680fa9037cf0155d173e06da3c36d1e25c12af5064ab7cee4a1cd14f990f607a8d763c1a2f9e0b406fcd067b43b84d9e45e7c81ca8f3d4c1d29d8f568245eeaa64a6f57a076395c6fa57dd58fcc26e52d2bdcc8940bee360b947cb377ce0e0b23ee47f1817dc6c39e90d6eb5281cd2150261ef0a29bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x8000100081400060020000000000000000000, 0x200000000000000000002502027e000108000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2653387b9e08d7bd453339a8774a8c96bd62cf5f5aa791a0e995e7acf399a6c30d1aea6df7839646bd668376bf3017eb01074c8d74cc39de46fc4d975e76dd33c5be4dac66b4cf26cacb4a17034a67348197abdcbb4c2d1a213aa4ca645f649a478b493257c2ef33447eafb3346cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x8000100081400020030000000000000000000, 0x200000000000000000002502027e000148000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x223676ca991889cf2bcdb9dd28838182658de784323ea535842738dc020c6bb1ee7087aa8cee835e6cb40f11a734c887ab0e6d5362633148a519b70069cceb49a67bb279536cfa9a35d37bcde4b76844a78cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x8000100081400020020000000000000000000, 0x200000000000000000002502027e000148010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a4a8e49b6af2a39057aa746668c05a17897490ae8a2cdd243abc64b4a6491be01ed8064eaf349539cab3c50b8decce968f7a5a85f38358978bcd5ee74a7ca4e644e5b7351a3dd0e67467df1e6eb3121cce928ace5395cc8943b9ad4a703bc8d69b7d4860af372cd6a7720a0eb6e69b46b2f20293eff49dc81d78c9ee5e21dc89bb9ada18500bb394d29a1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x8000000081400020020000000000000000000, 0x200000000000000000002512027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4a40e2b54d19e7d7d913d466dd06c9c020d06e5779cbd19af540adddcb466b7a218cd39aa752eb4c87b07cef7ddc88e0341bf371b2491bd913ee9a164b48e037489f75fb24701bf3148b743db8477ab1b0dd33dd8f4932605b5f9b6d6e4f763f5321a2479ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x100000020081400020020000000000000000000, 0x200000000000000000802500027e000108000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x3aa864d8fe9baac5339c0c87a3ccd25966453122add24c7a43cd30121ae86a7741d7bf03bb8d3da44a6763fadafc8a5861141ce062bd7c503b8f30dac444ebde6cadee3326906c56323ec532aec7b436d243b7c992998738500833c91f4fbe0eca6c36e370444c6b7660d6d32e877aea7995621c09d9e640a66896c3a5b03f274ec028d6149af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x100002000081400020020000000000000000000, 0x200000000000000000802502027e000108000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x9481eab83b9b0ba5af30c92ec0c0abd4bacb339d8d2ac6bf53f2c34b81bac1d4fea4a7a843bfcfadc1ca5d805957f9a4817a59f3648f71afda4383fbbdce903751ae465b5880a52fdf009332298ce159699646bbd6bbbcb6d7678ce4655de615f8ecf5699e34f4969873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x100000000081400020020000000000000000000, 0x200000000000000000802702027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x25a9dc153205b0e0692dfa1be0689675a7749b9b7aba739a7af066bab46bc0e66e9e54db69b857758bec6741be8f0f992d3a55ee061bd0a0fe839507351c2d2bf983ca5aeb6bb6cfb228247cc369d146dce8365f394de1f3eaceb62db21483b24af3487765b04f990365a35e0cf692bb361d4f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x400200081400020020000000000000000000, 0x200000000000000010802500027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x12d8bfb8c349bacde59f524982dd4cd60324dffc33d4f56c71d4b366f25e46a5735baf2c99b99b7a1938af0bb178d5acb3066b01816c3546d9cd8356f8ab851be68d93cc26c5f626fcced9cd980d87a36ce0a35f562d0af4355ef1daa36e60b8346bea2ae79d67b39dc8bac8a4f984d22d299adeac87b042bca758c36d5e1ac06036c11526025749b1444cceac87b95ac75343b8d7dcc15cb5a79b64783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x4400000081400020020000000000000000000, 0x200000000000000010802520027e000108000000000000000000000) :=
  ⟨k 4 3 2 4 4 0x36bdf879a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x400100081400020020000000000000000000, 0x200000000000000010c02520027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x5a4d3d4f26bdeecd32a2e6c929653d7bce9d9b7341b17d4d7bd783586d027675279a6532759edca1d33daf435e3391a6506e06c9549d93cfd6947f54a769372991f57905fad0daa5f93c6655828f0a83b92bd7e4eb22cecf1287ce598e59b069ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x400000081400020020000000000000000000, 0x200000000000000010c02530027e000108000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x106c0d0be698413cc95e1dea8c10f34fcd36c2d3ac36f7395359034d86936c54550817a2aee9ad258a4e498a60e7444d8bbde8de44f7e531d8a6affa8c2bc494b64bdffde835a0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x81400020020000000000000000000, 0x200000000000000010842500027e000108000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc507ad4e7db6876d83f5ef9a185086fce532c23ba58fd4c0b0ca021d5df8694a3378a3b30a5d74991a2921c0c521cd8bc1a75e932443c1a592c873ce0534500bf45310fab81b66826539dd0d783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x8000100081400020440000000000000000000, 0x200000000000000000002500027e000108020000000000000000000) :=
  ⟨k 4 5 3 5 8 0x44a1066477cba4a62bcc48bed0916bf068a36104ed251f43e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x80001000814000a0400000000000000000000, 0x200000000000000000002500027e000108060000000000000000000) :=
  ⟨k 4 3 2 2 4 0x3b2d5ecf1a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x8000100081400020400000000000000000000, 0x200000000000000000002500027e000188060000000000000000000) :=
  ⟨k 4 7 4 5 13 0x52dd5b15aa609b245839b4af39be0c749fe412bab334d5fd2bc579cc96f5e25bb688343dacdc0186c77acdc7680ff9a530e72b4b476ab359dcd23df5645d26ec56294e197adcc9f65ebce55b993ab918976dfaea70326e8176703300e64dd32673ea57f76f85c0d2325ee77465cdb1d036a715fcd15f812042eb302ebb2cd693770322d81c57add02d3d9a4dadbbf7eb7b1fe70cbb6eeb7b1f873efea7eb50b09a24acc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x2000000100081400020600000000000000000000, 0x200000000000000000802500027e000108020000000000000000000) :=
  ⟨k 4 5 2 4 8 0x3a4d6e778191f4cba3334d080e93a6c39cfd7dbceba31067b578e342b9110d0496b4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x2000000100081400020400000000000000000000, 0x200000000000000000802500027e000108220000000000000000000) :=
  ⟨k 4 7 3 5 15 0x76f57408c9272855a6596163b389963d820ea0e6c1ea7ad8bd87acd188c88261367925a2a2c133c8edf2c8ef525b53a4e136696d02ce9da8d24b0e65588d19a57ad1d9f9301a7ad4612b524b8ad58a34e825f0d93d453d0ee14ed6994d7565e62b5991e61a24075e8374f5f4c3c91e32e259ce26957d4d6903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x400100081400020400000000000000000000, 0x200000000000000200802500027e000108020000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1eb6c7ebc8a39a45a246983048a2543c106982de4b9f04c088b922194f559aa35cd6e47cf205fd58677c2cda5331afcec77f95199fd5bade2dc5df6d7cc33b1da6449a640943535e6559cd2bc5921800d419cd2cc33ea703a5a7c1a21dd2f90ef07a0e0763d63e2507aded6c9680590e1696d6206bf735dcf140d4e4e2ec9f655f566b70b1a9a9d302f269660654c3479869bacc35620e486b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x100081400020400000000000000000000, 0x200000000000000200842500027e000108020000000000000000000) :=
  ⟨k 4 6 3 4 9 0x12f469ee6ad30d7dcd50b9a704c96fbcd70dad5f82b341a8dbeedc7fc8d44b30dc8d9ee64f16b33ea70354e824b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x20081400020400000000000000000000, 0x200000000000000000002510027e000108020000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3d225d8efc6dbb7b258757d3e070b6b532ac958fe443a48d7d4df39781cbc8c821566aeb7ab12634ecd32049be6686d8ad86eb43bf5f49a5b14df855b6d0236d61c0e96a3200d6ecd96cd09725b8b90fb362b8d30e07a5ba592a312f1344f1a81f533583917458397ce519c0d8270055f99ed15467d730d458a857e946408a6cc76663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x2000000800081400020400000000000000000000, 0x200000000000000000002512027e000108020000000000000000000) :=
  ⟨k 4 6 3 5 11 0x14b4964f0e6cb54fc3b51da7c32c53a46af2798d323a6c37c80c86eb7594c39a57fd26c902ec9ea70489ac342eae92279360a64bb5d5c36b0f09ca58e800703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x800081400020400000000000000000000, 0x200000000000000200002512027e000108020000000000000000000) :=
  ⟨k 4 7 3 5 12 0x12552f7e305ed7655c6df5b24cf9e3247e1e5fb8d381a2497f63f8dabcd46a348f3780e48f6c2d3adf3d787341c4d520202f0abdfaacb94f514f0b408cb56753a569241cdb2a7563532ad46f5753f0e569462bc7fabdf49d3725afde59d4cac260c13a857c2d327cce16d5744b5327ea732b3da4b4e89cd6ded20fa9d5ca5f94961f5029c0e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x181400020400000000000000000000, 0x200000000000000000002592027e000108020000000000000000000) :=
  ⟨k 4 7 4 5 14 0x22f7b2fd28cd60b80d81e57c72544eacb361866abca54634e14072b7b8edc016d9a77ddf26981cb399aec9a56745a25e6957c068694343bb50af02cd406566b9504f72c066c130cac06cb381ca64b32df2a7222a72b31a0d86c976222a8d50a45634ed6c31d315b900c16d97e4f8057ed30c5468d2dcc556982d4a2d36b151501c8cc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x881400020400000000000000000000, 0x200000000000000000002592037e000108020000000000000000000) :=
  ⟨k 4 7 4 5 12 0x16a9ca3f2fbc98dad122946ef59aed5d7c2656c394d37020cd51aecf2b09a9912f45991d7c36cbdfd5e6b34ba6849527aba1b15d5e4cab34dafcd3e4de9ced0e3e66f7611785de746b99223412619ad8bc680259ea9d1abb1ccba9fd7791afd4e4cd66321a258fa4a91ae24966a35194bb0e9c90d63432ef2579a66bed1d9bb66be1ea99e35d0dc5d95d1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x81400020400000000000000000000, 0x2000000000000000000025920b7e000108020000000000000000000) :=
  ⟨k 4 6 3 4 10 0x11af59ea4a32edef4458eddbf87de604bea6898be8685f4445b2d52e1a0cac768d3ef322180de383d7bcdf4a9516604bb9a94fa99a44a4bf57e195a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x300081400020000000000000000000000, 0x200000000000000000002500027e000108420000000000000000000) :=
  ⟨k 4 7 3 5 15 0xd48648f7ac14967d0acb9da8dc2b9d0b68160358bb04fd43b7331b691a646e1baad86ebccab667d90a3255613586f134235b60b3554206906e2b62ee73b62fb9ec51936227dad3148ab73351664ff39a2cca7237ca6d8acf81361bf306b12ee30ab567c903fbba2cab4e413edd9d9aac8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x200081400020000000000000000000000, 0x200000000000000000002510027e000108420000000000000000000) :=
  ⟨k 4 6 3 4 13 0x3d7abeb723ca42490e56066d3a741a966ec61aa4762b39260ac3659b655bcd6037caaa937cd51933516f91e35af4d59c57648cd45fea35b0c0b91a044792d01b0d012ddd9f58d18b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x800081400020000000000000000000000, 0x200000000000000000002520027e000108420000000000000000000) :=
  ⟨k 4 6 4 5 12 0x6b05ce8a3408c2060006dd3e9b3276cc97027037582e0349fe0d9c9d5011981ddd538dc3e63cd060360b9b7f5a891a7833eeeb6890de69f375db9877a1bb5a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x100081400020000000000000000000000, 0x2000000000000000000025a0027e000108420000000000000000000) :=
  ⟨k 4 7 3 5 11 0x195d7cab219c12d4cb86df26186642b34e6ab723f89326c37cf86ef5c6b1e38d4ee608aa6ce559c174b585e6e07eb48f2af2b55bea1dd06b93c2da6db9d997358163056aec3b4865a9e26a9f21ccc6acd060db76ab9136f8ad06b0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x81400020000000000000000000000, 0x2000000000000000000025b0027e000108420000000000000000000) :=
  ⟨k 4 7 4 4 13 0x3b4c27782efc36fd4f5b0b4d99d65b60bd6406c0e12fdd841384fb1d9d97ef04c0be1aa44b9ed6104fa9e568366952340eea52c9495e341dce8898643bd5300fcc26a0d0e6fdd8695f02c6c301a0b69ba5b7fb51b5461b31a242bce9ebf45b8f03bcd6cb4695b7c9a9a2add8093aa1ac0b41aaf57439f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x140081000520000000000000000000000, 0x200000000000000000000400007e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6ae9cb68578ab346be3de1b8572a51fbaef1312eb0ccb85b69ddae1690e8980fca16d1efb95329eeb75da59d13d08600c2b721ad36967c2f2ce906c83aa931bcdc736218537c4c73b1b7ab45a35a9625db8f91ec344c1931d2bb2d14498a252fa6dc7c43fd37f971f0af4bb3e8326bb0c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x100040081000520000000000000000000000, 0x200000000000000000000410007e400000000000000000000000000) :=
  ⟨k 4 7 2 5 15 0xa58b16eb25e269c2995f9e19012f96d9760bdd5378e6532788094c873518cc1971b0af0694fc2f51a51b453365fb2f2b0362b6e37a3e5b459172b8dd86e51b1ae90fecb1b6d7cb4736d1309413fded9ac6e653b08d921856b342f26293da79bdc6f2c0605f33549dc6cd9e0f7efc2b3cd225e22762c52d5c383dc52346c2231fcd21dd714c73849592d186d0db24e268be147a7dcaed31853bad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x20000040081000520000000000000000000000, 0x200000000000000000010410007e400000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1ed36e83f3434cb6b3e77936ec5b4d4ed6f385b44c98aa9a0da664304dbed026376b5e640c71b5a92b1c6262fbce66d129643d8e60f5a9a729b933b5f2f87796eeb3407f939b87c73daceb54b2996dfc1f9c8dce00265d6959adc4b77c205653ddbd8aeb4744a5e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x60081000520000000000000000000000, 0x200000000000000002010410007e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x19ebd126287e07bac7a57830431a2db6e9ca72658bb8d853148cd28d8cdd2d0e43899e5bbdb710099fc77b40e17e70180d163cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x840081000520000000000000000000000, 0x200000000000000002010412007e400000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2dd3991f77ae888de696f479fdfc5a4dc21d0b7a9c13ef311a235e9ed6f5ccd24b13da11a0354e46452988266334cb21b2436947d1749c4d0a6c5cc86bc50a3178e190f30db2dfc683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x40081000520000000000000000000000, 0x200000000000000002010492007e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6d62fccd2e0f371014e768551196999541c3797ae54a883b2fd201cbe1caf8c1e22250d95b4fe95d7ce653d1dfe921ee6db729db5ed301e26d3c5df749843e3de4a7a030620e5945c738dbab6c6e1928f9235749af79035b45c9309f0c18d949a443524de6f5e3444deb121992644caf6b02dd3c735a0ced3293668173b5c131caf705a2b71bd37c4b7312ceb15b55c8a99943ce39a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x40081000120600000000000000000000, 0x200000000000000000000400007e400400000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x74d8ee9dcd267b77dae53f7e718ff2da39bb79e73bede1db02e6a06ebf933cebc4bf30ec5037ad068e77db853021242a27fbeb339c0c868a1fb50a7185e749b583306ca0dee6ed605e5694eac5074489341a2a2e5789c1cad6e0cf6cf7e901c0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x40081000320400040000000000000000, 0x200000000000000000000400007e400400200000000000000000000) :=
  ⟨k 4 5 3 4 7 0xb9a0cbcb73d222d23e28fc6666b48f8a127ab61967592bd7990eb061b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x40081000320400000000000000000000, 0x200000000000000000000400007e400400200040000000000000000) :=
  ⟨k 4 7 3 5 14 0x1734d6c2cc22f67534e8c7c532de9174ebe93102c12cf6edf3581d4076dd4ee1462c56b127047b9dd8f35c562b7b39cc2fa2ddb83afe8cd9a72c61cd11714eacb363f64dd666e5b769856d98ee8b16a5c5018b366b3674ce36dd4214be0102f29d8ad623202a66fcd86917b714c704b94cd07fefcfd2c34ba8d54a9641ad9f57f91cea770a21f0b5b9d3395a6e04cd9bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x40081000120480000000000000000000, 0x200000000000000000000400007e400600200000000000000000000) :=
  ⟨k 4 4 2 3 5 0x10b54f9a94a1e648271c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x48081000120400000000000000000000, 0x200000000000000000000400007e400600280000000000000000000) :=
  ⟨k 4 6 2 5 8 0x904ef349ac017e78106d3785b83bac39a64f849c2d030db1fd3762f75ed60912e3352698021966c826a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x40081200120400000000000000000000, 0x200000000000000000000400807e400600280000000000000000000) :=
  ⟨k 4 7 2 5 16 0xeda65a709e981e0b5f9f1e16b0ebdc8cbc4a0d22d243262441d9a61a1535b5e2d21f5e64b2dca39c2d4af0b6cbd27793eef5d8b20ea2448e69c59b91d32d8b41c2dac99779dda5bfe180c4679c2ff97e69310a345fbd9ee543⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x40081008120400000000000000000000, 0x200000000000000000000400807e600600280000000000000000000) :=
  ⟨k 4 6 3 4 10 0x31fa0106ed68953a7384d6db6ef4d332cff683302d52f49c25107dccf1ee91ed3f44c06d9eaa07b52bbd3dad328019e0e72899a36533b2ebfc6a075622737a607d53b6d28de25b9d0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x40081000120400040000000000000000, 0x200000000000000000000400807e608600280000000000000000000) :=
  ⟨k 4 6 2 4 8 0xc58fba1ca2830ec5c345a5bf41a39b756227d90ce9c2d95366a72dd3989a43f30ccccd6a57665337541a2ccc85bb21c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x40081000120400000000000000000000, 0x200000000000000000000400807e608600280040000000000000000) :=
  ⟨k 4 7 3 5 13 0x1db4e8439b247c51b1812776f329a3630d2073bc9b2eb74ce128a1fb4b2df84d23df90b60bf11b37a3644f51bd5bf0726cc3992e974cf86391c8e4637c3e492dd413e2a66bcc769b388e8db646f92970b409da78f7a2cf14714724a66393a2f3e1c2d8a4d0e52be0d46dd6835868364990dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x40081000130004000000000000000000, 0x200000000000000000000400007e400400400000000000000000000) :=
  ⟨k 4 6 3 4 11 0x151ce9e05d3bae9e4bf6bdc8685608385b58bef93b794ed4669a608eb2a93acf285031005ba7898b0128a77e912f01462b8a14a1e530c45d62979af376b2dbc00b81a6d839d28d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x40081000130000000000000000000000, 0x200000000000000000000400007e400400404000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa983b1e04a9039b38f3a31f69365d60936f71b257e5d5f31c8928e3577f96e5a6457488341b4cd2317dac6ba179b7e1a640fc4cbedf0b6b51d0d61a7e077890568f71640c0b41be4e929ddd7acc061b2a10b1477592c150d366f3512050315fa518568df362ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x40481000120004000000000000000000, 0x200000000000000000000400007e400410400000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3b3d79d785b7bb4b8b3c2a6ed9210b449cad81bd35ce9f856d9ae2c9449e26991ce132b7afa66297a703866d91251c9babdc809203d31cdacdd3f879a3ce169bbd2169bbd2db9d315a14e06158ad2dfc1c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x40481000120000000000000000000000, 0x200000000000000000000400007e400410404000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4ad01e50ddb2f5d36dd7166eb78fe3f862e13a73229d00f3c4733669b64fcce822c2cdf9a50d63a4f4b938e0530cdaf50d5ac27ab1ae276ce5309b67d78d0676ba9473348d5d60335ae78f38f014f89920a20d36f1e81b30362c54497479a3dc8717f5759b3148a789ca81189a84ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x440081000120000010000000000000000, 0x200000000000000000000400047e400410400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x55a15f0894129db736fc23f32ce13b327fd28f2a030c36a880c59d26deabae5ff16e9b481834d13eb0a77588848cfc67bacc5324c762e1ac7318a70bebda6435f9999c980fb215c968571630fb289220029d8884a8df992a137018751ce133916ee4ce82425be735a14ce903bad3693726f9902b8b18bc5b1c8035897b93ae2c6c86dc260239b658ba1a75f0aeb0c84d5e60cd2acb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x440081000120000000000010000000000, 0x200000000000000000000400047e400410400010000000000000000) :=
  ⟨k 4 7 3 4 11 0x1ed95a842dfe6c908b0c692f47097265b45367fbaf75cd61365680d86ac31522cc78a33a320ed92013e6b2917e6b7230e099175984952e4b8118b55ac345bf968f33c5e0989e2f042fdf678bde6b3dcd664badcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x440081000120000000000000000000000, 0x200000000000000000000400047e400410400010000010000000000) :=
  ⟨k 4 7 3 5 13 0x91a39d2628f1446f9f6cf980335ba7adaa59304bc4ed13cf53ecb31aa73a6ef84c50cd69acb59aa36f25e1896fce52e475afce098e486b1741ea90d166a33c8b781b160b64bc647309ee4136cfda7a31cef1f0199b92eb91a24c9b210de27c1209fa799d0d8b751b25933619677c8f6edfc4a712c769304f75ac38262953b108795d7a1ae961ed20bbae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x10040081000120004010000000000000000, 0x200000000000000000000440047e400410400000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1eebd10f4f13066b539bafa4bf713bac13b9e1ae4cc9f4f06e9f2b645f55b0798866c351b1c30a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x40081000120004010000000000000000, 0x200000000000000000001440047e400410400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x95a0dfd2e8e11e78b4e6390cc9dfeba8d26c1db2f06e8763a694efba2a15ce8f5df743b70984e28c6f2b685b0c8b6f37158709baf05040053b421495e61a2ceeb04b1cc370cc5681e899ca0df99cd111495d9983a1bb7c7186e960d47434c835f85ba4eb20cd86c1c4883bae15568f375a2e6312036dc2903e49d6349cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x40081000120000050000000000000000, 0x200000000000000000000440047e400410404000000000000000000) :=
  ⟨k 4 7 3 4 14 0x93489f9f5f16f1ecced241d7ad78a7ca4a77b493d7bf389f2616f16ccc9ba47d5e57ec72d4d29f96397ee9cb8fa375e08059cf00e458c5eada76987445bf392cdf42f37a51c032c93d7acd065b339bb9c8d8edc2da539ac8bb0dfd973529832170f3ae066d75b65b004cc92949ae7365f864df15b0db377c11524b759330cee66b8d9de698efc24e1e2cc199695d646b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x40081000120000010000000000000000, 0x200000000000000000000440047e400410404040000000000000000) :=
  ⟨k 4 7 4 5 14 0x2361bdd761691633fa76dcb3a5c2717d9c308f619d766829d16a2d5e5d331c33a4dbe34a7e9b67e4f9dcdb6eeb0cfd94dd7845a2db63f3858f97bd20e4c928d2b79a3dcebc5a43e48e7087ba6d202ce1987749b639ced9a5332f570975c93b5e0e4db74e7437dba55648b61daa8c45ad37ebc368912bbae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x40081000120000000000000000000000, 0x200000000000000000000440047e400410400010000000000000000) :=
  ⟨k 4 6 4 5 9 0x7522ff9e3963dd025479b409058876dbd1ff5d4bcbb2cf26b70b77dcd29404e09b6536cad29dc24e8dcf6b6c8b10b25baf45a7fa6ebeb91a82e898775acd75b5bad86b374be2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x148081000020400000000000000000000, 0x200000000000000000000400007e400100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x26ef2efbe5ccff1b5a712698f26dbfcf90343865d668be1a17fb7f2ef431bd7596520db09512733e2c16d6779f95aa738bf159a2c6683159f0ddaa182d8205a1cf73e598eeb15a62b237daaf2b20ef0d61b6799f1785fa9d0b69177ac66dd757dc4897223d67b6ebf2c46235132317e0b66bf94f0899cd81a7ce0b32eb345c0dddb8555a30c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x140081008020600000000000000000000, 0x200000000000000000000400807e400100000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x312443386d33c96cf24e63a5be787019bd6ca4349b83da1f815a1cd2698d06e368f060ed31dd783d7a0ad7aeec7aeb6d1e62eb4e779302b48bf8f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x140081000020640000000000000000000, 0x200000000000000000000400807e408100000000000000000000000) :=
  ⟨k 4 2 2 4 2 0x12a59f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x8000000140081000020600000000000000000000, 0x200000000000000000000400807e408100040000000000000000000) :=
  ⟨k 4 4 4 3 5 0xca0ef374a0658e113c509f9059d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x140081000020600000000000000000000, 0x200000000000000800000400807e408100040000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1a5811167ed4c9b65bb896d942e481283c640b2fc1215a9dd07750903a713519c175353b812f791b7451f6e053c5e9881bf5c7379824a3e15c533ddd8dcc89ba426a0c120278285c160c2bd644ce9c2d03967c4b525b8b3fd912f79d5615ce626a31669f72074cc9ab3b3d930da504b749f791a433ae85d8f4b3a598d3263c6a583734a9488653d2a21eb772a0aeab8c96750b991066b6eb46743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x140081008020404000000000000000000, 0x200000000000000000000400807e400100200000000000000000000) :=
  ⟨k 4 6 3 5 14 0x62df1bece1b1788a27c59a6ab93fe17798dfd536fb65b99a0996d1322a67e95672374f27fbd39cb30957999139d0a2c26ce4082ff601ccd284c34bf140c78b7032f7818931a728033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x1140081008020400000000000000000000, 0x200000000000000000000400807e400100204000000000000000000) :=
  ⟨k 4 4 2 3 4 0x22b29a5eb22d96ea2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x140081008020400000000000000000000, 0x200000000000000000000500807e400100204000000000000000000) :=
  ⟨k 4 7 3 4 12 0x11f6e3f272cf26cbbfed5e53889194ec972bf9be535fb267f159ede988d13eed13a1631d7a622b3afed0f3c28c9ca50f94c5fd38464c2694e20f5a27b24fb4ca7332ca7a1df4a7285e06319f3eac36d1e234c795de2e3d1fe112c0c694f72a76521fb38ad33c7764f7008b733b7ddf2c062b69f5eea721b599739f1a653354fc863354ae8b4d648425342ce6d37658678b529b33e2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x140081000220400000000000000000000, 0x200000000000000000000400807e408100200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x76da54e45b061a2584d86e479299e01f9f53031e232cdc4b82e14af6af849003b34b50a8984d83e387cfab18e90630cd9d26cc12d4b11a7360bde1cd15caa238ad9681cc3d28d1aff70cb877bc1033da3f3e9b2928de90b275d38a34a364bdd641366c10c681b9d33ddb65f5669de413f366c1289d377a464b76cc12c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x140081000028400000000000000000000, 0x200000000000000000000400807e408300200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x2ae2713c596da6e74e0b22ed5f04a6f49aa27fb124663614a7717b0bbd46dd6d28d0416bcdc6a5206bf32cec56e5a8de2dced11bdde83abd496e12e860faa9d46d520df9aaf667bc13aa12d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x140081000020400200000000000000000, 0x200000000000000000000400807e408308200000000000000000000) :=
  ⟨k 4 7 3 5 15 0x6350bb3d7b0c72744a6a34e844c60ffa323db07f1754d4c56f0d79fac13724486647bf1cb1ca77bda5ffbc8fec241304e98736cc1e442198d21c589da7aa87e2de7c3c2f9214ccf1848fea6a4168cf13c7c2225bbfdeab55f11d0c8fcc46a1ee9566e954fd705ea8e87cdb2fcfabb4cf78dbf555aa4e9896a598d2169dbdd9296a72b04e1bf375ad5c56b0ed2a589743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x140081000020400000200000000000000, 0x200000000000000000000400807e408308200200000000000000000) :=
  ⟨k 4 7 3 4 14 0x392446ca57b1dca6af3a724ebd8eecb1cc4db1d813bcd55afb38b72d326b7c98257d19ed027eaf37c9868f39a8d72f4bef3c8130a8b4cb64f9d939033e1e26922ff6a513ab75a0c727e7082db9d9178a25d2449f8a304b0dd6b945663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x140081000020400000000000000000000, 0x200000000000000000000400807e408308200200200000000000000) :=
  ⟨k 4 7 4 5 10 0x5a82a2cb94813f1b15c7b964bc585b2a9ee43b476dacf3fae89478aeb5cbe2cb765b42fc221eca9d3465974921c04d46a8de2dcb64b26099d287c9e49d3465248f8a0266b68bf248bd1a28bc791714e5d33f50ee2df1ce1740b3d79f77e6150b2e1295f8f72c9f643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x41181000020400000000000000000000, 0x200000000000000000000410007e400100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x72dde4bb1e041368bd16391cf97b58e746c120d1bc3a2debf9a151419b05def9a6c371b540ee393adac36a0763d69981c332c7304dbef2f5ced83c138603f56cc11eb71a83e231d4d31adce06c0de6e16aa557c4a378bef8e6d7a36afe231ce626f1703cb31bb7bd714032d33c7aac0c06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x40181000022400000000000000000000, 0x200000000000000000000410107e400100000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x78bd7891275c38836a68da4ca09b59d6896aec7000f119695ced822231719aacc86b3611cf338e07344d7e24917435198d9c954139219a832169da28d99c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x40181000020440000000000000000000, 0x200000000000000000000410107e400102000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xada45d91c17b9b25ee31663a7b9339b71da75c198a754ebc57afd67b90d87237400d1ece36d2f04ce946a34068b8c658565b7ef31b78149453⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x40181000020400800000000000000000, 0x200000000000000000000410107e400102040000000000000000000) :=
  ⟨k 4 6 2 5 11 0x20d1c84d626acb6769c5e2f6b85d38e77bdc6f1626c3c789b86344ef72200f842ccd92fe581d92e047591332f13c7e255d905e83593c59d68d92c9d0d813321cd8a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x40181000020400010000000000000000, 0x200000000000000000000410107e400102040800000000000000000) :=
  ⟨k 4 7 3 5 15 0x46c50108d8e0320681624c32ce890eefbdd9b248b7af2856231ea863d5906196394dca7096a315c8ec531c98513cc074358a280888368377ac13188d4383006b3588c391be40419e631665e4decf80a69379a25809e28e0bd5daf81996092414d326386b1e26bd763b4c837c6dc0c1267627ea4731136e8cbb4d071ce46e07e0ea34ea025794f344e8ccb79a5ff82017da51913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x40181000020400000000000000000000, 0x200000000000000000000410107e400102040810000000000000000) :=
  ⟨k 4 7 3 5 13 0xeb64e6b408c354af24feb0cba674be1fa0e6a643a604e79946c6699f137cfd5cc81824121ce497376b4a3074e4a73e5e8ff3d9bbd95fcc83b33b4e9e281346681316ec7ac07ab11866103281f2432d96e90480554f146c34d5ef3afa3b5f3eab76830c636c92f563b81fad1e6189ccd82b64f709a89b6ec3037a309b24ccccbecc1c0bed28c89af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x40881000022400000000000000000000, 0x200000000000000000000410017e400100000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x56d50f9c7553189745ab34c9b676bc530fe37b2fae19d66956e25eeb54997a3ee6bb08f32cc6ac5ec321aabd236f1ed4cb21dd2f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x40881000220400000000000000000000, 0x200000000000000000000410017e400102000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xacd669bbd0cb8572abc9af17cebc22e2479a31db6fc34894dde9a4e2b820570340fe5b7bb3134b68bd9e4e7e4d4c8296e97a2b22f61cd096e34af7a1975e4ac15b78daccc4b0495e09222f3c449c3322cd7f215e9b856f354b8a631d0be3bee4970ce31b1ccf6893b672b4cb8842146e9b850b68043d58dcc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x60881000020400000000000000000000, 0x200000000000000000000410017e400302000000000000000000000) :=
  ⟨k 4 5 2 4 11 0x6e5c690c66956f342f5e4174678dc99914ada948a32e56db6695989374d2daac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x40881000020420000000000000000000, 0x200000000000000000000412017e400302000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xa48376095e289dfefa5aca8cd968cd22cd29df0f3d31272554e53358e00cf1adebb498b532d597903b0467255434e443651bd1819aaf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x40881000020400200000000000000000, 0x200000000000000000000412017e400302020000000000000000000) :=
  ⟨k 4 6 3 4 10 0x3f275d669f3b1e9d76483794b0d39f0fac33e901aac3faf56cf1131ccbd532e145bd6d9822322998acbcb052f548990e96d2dce64b76b4a2b765cd12e44a2d98eb7ef61a732b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x40881000020400000000000000000000, 0x200000000000000000000412017e400302020200000000000000000) :=
  ⟨k 4 7 4 4 12 0x5ac506dce68de681323f0d4afd7d3795b2ceb74a8d12d46c57e3c5d2c332ebe80938c8b0f217f57eb2435e22b72b126cb940b44843fac16f5050532435890f9fb3d5fbd18bded224b34ef655e67cd4bc44a86e4654923fa9d645fa8d779bcdbeef28c23a395fb394dae1676934fd3d69cc49bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x60081000020500000000000000000000, 0x200000000000000000000410097e400100000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x970b79a38685fe334a522d16c59ff283d79a3364b6d1cc219305af36520cf344b8a05703152bc942b52f0e653d1ffbcd2fdfed29ffeda67acfb688d39ce4a9e6af3f1b25b9893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x100000060081000020400000000000000000000, 0x200000000000000000000410097e400100100000000000000000000) :=
  ⟨k 4 7 2 5 13 0x12350f91ba7987de6e8c4b65be507aa6ce345fcad679e940ed99135cb274e64aaef6f1743f511aac3a78588dddacb14c568eec073358bbcd81e52843e475d99042dd201d68eecc9b2f9743d87334545360cd4534b74e1625893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x10060081000020400000000000000000000, 0x200000000000000010000410097e400100100000000000000000000) :=
  ⟨k 4 5 2 4 7 0x2c7a941c127944d4cdb782ce6f9c84132512f8b09b17833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x60081000030400000000000000000000, 0x200000000000000010001410097e400100100000000000000000000) :=
  ⟨k 4 5 2 4 9 0x45c9a25cbf784652cfe302a0699c182bb1003b48300ee34c03286acc72ddcb751c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x60081000020401000000000000000000, 0x200000000000000010001410097e400110100000000000000000000) :=
  ⟨k 4 6 3 4 12 0xf3573431a6c98060aeb3039936539bf5e20f8cb965ff35d274cce682f5cb7a704d968036f2a6dd8773d92ec072a3813cd16b6b1f6c92f058e58f85dc6c4b8c9d30ba57f321d287eb85ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x60081000020400000000000000000000, 0x200000000000000010001410097e400110101000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4ad3231de6c13567e772a36200e46e118ecb04c32acd468a46b639de625b25726301986f72674c83383f8d026318ec4d46907d29198025a528e726c92f59e1a2a24ed9d66d34ce09b0c96049774897c26189771b148014c574dec853e714d37b2eac831b351a94d9540512bdc9b7a6f03ac8d68f97b4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x840081000020404000000000000000000, 0x200000000000000000000412097e400100000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xaa61a290779ba35551a015c556675c5640d2f32262b4dc68187342888338e41d66c1fef060d6735ea0f7b5d9d371af1b082c969bb646bde6158a9b78c8d6f4adbf7d37826ac27ea8dae7ebbccc68ad1390ecd3345eb89cd32ece1a8a2d53e20e27d4ccf3361d301b052f1429c08fc371f557a4f6db36e716a34143⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x840081000020c00000000000000000000, 0x200000000000000000000412097e400100004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x12f178d5e7ea95f44a5cb21ce54e420b9d0ab25a3f72e4659d76b629ebd0f1ca4c3f2b07bd3dcd9703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x4000840081000020400000000000000000000, 0x200000000000000000000412097e400100804000000000000000000) :=
  ⟨k 4 7 2 5 15 0x41bc7dae2bd66995e687d95ee17b3539adcce8836863bb3e6337d46ff114ae7b4f5acd3ee221f5f662c3a19ec4564170368b894b2210da6def7cfc5b654f2210feb8cedeb34ef99a35acdf1c9341e0d402cbc95e40d414da0dd26a325c452cde79e1798ef74815c1683688529cfafc29703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x840081000020400000000000000000000, 0x200000000000000000400412097e400100804000000000000000000) :=
  ⟨k 4 7 4 5 12 0x637c103a63d10cd53d598525696a97033511b99620d328355584bb49b63b3ac8280caf70cdb381a4d40779024ed10818eec89a0d7a6da6cb5dd4d7a6db46bec368a2b71bb7bd7292210feb95b4d371bcd89de28a5c6489c0f7237c528f41d27efa28bc66c5351e93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x800040081004020400000000000000000000, 0x200000000000000000000492097e400100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1391236497f1a67b0d16a22c4fadd6f17b4da6b0365e6079cc2f2db07910d7870d3666a94feb89a038b91ac0c78965e2a1897a354946c3e0893878732da8379ce4b6f09a664a391a45e07bb696f5e9443d1320efd72219624e735ce8bc5027019a558f75195cef6a8d54499d6d4d62371b95e87ae03c92be89f5f2341a2f45b012f54d9a0d4600feb7498d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x40081004020400000000000000000000, 0x200000000000000000080492097e400100000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5668e4b72bd5e3bd4f744f170da2e6b8ae36d0dce05f69b9a33fb6e8f76b472bfad53f36c770cae8b46e8a9f266322fb25f88aa9597a74197e82fd04310edcdfbcc05735959b319bb5f8f6ae89caf7344f58e76f0e18e26911940633709a8d2b52⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x40081000020600000000000000000000, 0x200000000000000000000492097e404100000000000000000000000) :=
  ⟨k 4 5 3 4 6 0x21339d7d5da3af6685e9de072903d11d78043⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x40081000020404000000000000000000, 0x200000000000000000000492097e404100200000000000000000000) :=
  ⟨k 4 5 4 5 8 0x36457b4c81f4d2bf88e985e30368a4e8369992d7a70352d1514dc72f4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x40081000020400000000000000000000, 0x200000000000000000000492097e404100204000000000000000000) :=
  ⟨k 4 7 4 5 10 0x24e7269d384ed7548bc56ccdd3d4c40a17fd59cae12b24bf259bba48bb3309c56a3c713efd59130d9ce17d2193c2db295cfba9745d5f5ab90ca24a5374bcd0af0bab74dbec3eebbbcdd244c8b3ca7329c690cc4ac0cd9b0d8695e5b747ab8a4fb4a7e3d672acf5599e17bb5cba4a1ecc2c9e50fe2e4929ce4d60333366a5fab10168e7e490b6605603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x10040081800020004000000000000000000, 0x200000000000000000000400007e400100400000000000000000000) :=
  ⟨k 4 5 3 4 8 0x255516117a2dc6e0ce6e1364f30df0bd1d1e45d5542e2b026d9722adbaf6dc99a9612b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x40081800020004010000000000000000, 0x200000000000000000001400007e400100400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x256d5f77dfa93b33c4b90f6e0aaceb4da61abf17191e656837d6d9aadaef54c5880382d85ae7a96d66385bb7bb3cb5481e2f62104cc8688ad79a61b45b23aafd4c9eac5b936620d9403f212e4c16e8e398e2fb6d32065979a84bccc83ce12e991f8c26ede2c0a6a4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x40081800020014000000000000000000, 0x200000000000000000001400007e400100400010000000000000000) :=
  ⟨k 4 7 3 5 11 0x15194406bb3d9ba73359b9b31be848674b45bcb349d3a42dfd21b9b9dd3ecc33b664cc53d43dd0bceb6cb82c83a04725136583d16d13fa39704e9b73f5663ad2672cd7982d5ecf859ac08da7de0eccd5204d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x40081800420004000000000000000000, 0x200000000000000000001400007e400100410010000000000000000) :=
  ⟨k 4 7 3 4 14 0x6931c895f0bb7a73ab31d892ffca59d798e2676ccd74885dcb34c4de1a2d320f323ecad86664c055e168954db73240f529ded53b9f33ae169f0c3e55e7c2d96683c5f3cd7ab0a10e06e9ec8d4c801f945e58a6efe41d25def7cad2cd46bcd173cd6da6c97e8b658a5edbd83a6390618de9e0d1cc45883e0c4a7434c3e598af137d9a0c72c727df12435e7b35cf221e60fa2f2c16cb351b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x40081800020004000000000000000000, 0x200000000000000000001400007e400500410010000000000000000) :=
  ⟨k 4 7 3 4 13 0x4a54bdad0cc937e68f93c95e71701998e5fbb93c4bad72e2c17cfc2cb3bf456ee44b7bb95a4ddcae9990598d2ad75a74dd6b91c859a245fbadf4397c59d433ae6396cb7365b450429067e5bad73f0859dcd0503f9fa31c80726391c8b1b9b33366836ce15ce6f17e7f4d02333102397842cc99a1305a9b5cf022977e35395aa44416f033ae1a73476bd3266a9c2d96b57b1f6d81a8d04b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x140081800420000000000000000000000, 0x200000000000000000000400007e400100404000000000000000000) :=
  ⟨k 4 5 3 4 7 0x2d44e2a478f3b5b069220ac89c2db12bc5e51d6160a2de222d948f1941d8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x40081800424000000000000000000000, 0x200000000000000000000410007e400100404000000000000000000) :=
  ⟨k 4 5 2 4 7 0x22618af93c0dd6f2709ba319a024e1bd1e76cc99ce5f963ab0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x40181800420000000000000000000000, 0x200000000000000000000410007e400104404000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1ce1f67eaa1c97a6cf7a2b6644e5681cd84ce478ecd5081c9b97f983b57d59eee4888c786107f98220d037bbc16b321fcd2fdf982ff265a8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x40081800420000000000000000000000, 0x200000000000000000000410017e400104404000000000000000000) :=
  ⟨k 4 7 4 5 11 0xb5a45916db7a2e32aa217984dc2f46734d41659f961765dedd06c3c9169490e5f6debcd99df6815de6dbdad8318599355a147b588ef74f8c818526e92060c99e42846dc60bf93a399adc72f08a4d36d94aa97c21b3e23b0c99167b54f69d21992c6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x40081800026000000000000000000000, 0x200000000000000000000400007e400500404000000000000000000) :=
  ⟨k 4 3 2 4 4 0xa9a541b6c674⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x40081800024010000000000000000000, 0x200000000000000000000400007e400502404000000000000000000) :=
  ⟨k 4 6 2 5 11 0x9c81f5b9aa13dc92df7c5b07ae603058681df9b5904e113b666b0921d9ce9cbbcf1dd6c176def367ea22f8299f7cff2471db03ae60352dd6917e2f056de6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x40081800024000000000000000000000, 0x200000000000000000000400007e400502414000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3484d23d8c5b85248d2ab7af05a47b18b39222db64152efc25ad5fab838b70a1d07845b71aa1041c5b9d0a372cc56c0b761b6716e4cedbc24abc59df8343c4a39684e7257f5626150995e0a2ced691fab49a57fb128358f5644ed99ad75a47b18edb094d2691fab24857c5e98d6a5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x400000040081800020040000000000000000000, 0x200000000000000000000400007e400504404000000000000000000) :=
  ⟨k 4 6 3 4 10 0x18a07222de2cdb8d6a6f95cb19ed02e2e2b78f36e2b6137ceb9631a01b334483094c9c572b83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x140081800020040000000000000000000, 0x200000000000000040000400007e400504404000000000000000000) :=
  ⟨k 4 5 2 4 9 0x42d16f25c5c0210d051e4728d8e79f6d23d9f9b8d19723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x100040081800020040000000000000000000, 0x200000000000000040000410007e400504404000000000000000000) :=
  ⟨k 4 6 2 4 8 0xc36cefc1ac593c970859933beec121755bc4031c9961586ddee47f1e752cecba9c53e56ac4d72e2cf8b0874219b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x4000040081800020040000000000000000000, 0x200000000000000040010410007e400504404000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1b3a7726a64f166ac8d9e779d52e46435a6cf3da25315b14d36f8475e58c69c9a168b6586de448d16f0c058648c728259df3849b796147cb36193af6353b4f23a847275cce949fe5390ded7f2cc4d96a6ce2392cd7497df0b45bc72fce415ed8c59b3345afc41ae4e7284a4e2c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x40081800020040000000000000000000, 0x200000000000000040410410007e400504404000000000000000000) :=
  ⟨k 4 6 3 5 11 0x25613b7a0320642d96d098e4d99e50bde6fb851b31ae27f950898c9520ec60994ac30db8534da2cdc9c8d3a60c7e6836c82f52fcd17061b7327db54e6de1814cce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x40081800020000040000000000000000, 0x200000000000000000000400007e400504444000000000000000000) :=
  ⟨k 4 7 5 5 13 0xc4c44d85be5df21bc852d524fd2af0b1dac1f9d4bdea6eb79286615ccd5ef6c31a5790be66bb34a34b0d9a13cbb1caa571a3ac32196270c0be06595ef7c0a45ac7d19a468122ebcdc69af563415b33467c9e4f576155f99291e9b873cce1e88c368841b3db87750e665ea453efc949936651749cc9114ed5ec701868455813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x40081800020000000000000000000000, 0x200000000000000000000400007e400504444040000000000000000) :=
  ⟨k 4 6 3 4 11 0x5b74ea971a142de066b42f5e0f314f8c546bc2666e3499cb5f905e80278a437efe3cc6c0cc7a17c92c0a9b3519a506ccc32c776e04d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x140081012020000000000000000000000, 0x200000000000000000000400007ec00100400000000000000000000) :=
  ⟨k 4 3 3 4 3 0x3539b07813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x140081002420000000000000000000000, 0x200000000000000000000400007ec10100400000000000000000000) :=
  ⟨k 4 6 3 5 10 0x39d4db44e8e45d422930b49a8b47bef722d147bf87e694159a85ea52345a4bda2e614bc8b18ad63884adcb15ba72a72ccaf71eed132ceb73a1a67c8c5111419857204b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x140081002020000000000000000000000, 0x200000000000000000000400007ec10500400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x393190bf472ba26b95bca770be0b251ef2a55e172315b8b43f775148c17424f3c78b8020eb2fb38611e9415c832d16d84a9af12a09ba0c8ac2f9af2dcb15aa0439e0b449401685735a64d59bf2409cf375b35c8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x40181002020000000000000000000000, 0x200000000000000000000410007ec00100400000000000000000000) :=
  ⟨k 4 7 2 4 12 0x1b1d11743dd9be2813951ef09a67b34c768f16f9a4d57b6d37d20b351f649ba0d33c49de5b6876c86df3f2ef3a915a2bfd65332fd856cce130921980e5372ce907cc8ab4a02765de626c204427f926f470af4699e2264cb91a995260147a491c138709ade898b98d7a32cd44f2106c1ff932c79a6df1a8eab4cb1c36b16b90da40ab2dde1142b89e8c36c4dd67e90e067e8b45d1824b368f1a8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x840081002020004000000000000000000, 0x200000000000000000000410017ec00100400000000000000000000) :=
  ⟨k 4 7 2 4 11 0x22b572bc12e5fc77bdb5cd5e72bdca887e24695e0b7c61c4521f13d1a0da035db4fc8d30dc57ac97ae1d32669b5b85bf452af79fde9b447c3c5b84e3870f69377aed746d16350397b732dcfc705c657b95e7be584de8516a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x840081006020000000000000000000000, 0x200000000000000000000410017ec00100404000000000000000000) :=
  ⟨k 4 6 2 5 10 0xb4a80da9ced345c3c49b99783df6fb93253dd0b3b7c9cbfdcacf79544d0dc9796a43d1a95ad16039cfaa5726eaae59168be7eaf14d9e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x840081002020100000000000000000000, 0x200000000000000000000410017ec04100404000000000000000000) :=
  ⟨k 4 6 3 5 9 0x4ad75b7c36714cc80365842799c262d348f05af3d5e3dad02373b0214b840f840aecb15a1c6ee2b4b257b531e6d34134ce55e9f8f2bba019c3c583c76fd6438c92f6d3497021166c32dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x840081002020000000000000000000000, 0x200000000000000000000410017ec04100504000000000000000000) :=
  ⟨k 4 7 4 5 13 0x36deee85f17a6cdcf0da42cb1aeee4d9dce5324c2713aae46b2d267149b666f8cd9db36daa4c220d9271b6cb95d24e476a9305d2724f08e5a17c3628d84ad5c468734cf0efbb07f2dfaccad24bb451321b9f2ad3629e8b2f1628c5db69110eab5270c57b2c5dae2374f3cd49c814890e390b3e155c8a6e5a160395adb6cf42c86d5e73629a100e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x60081002020004000000000000000000, 0x200000000000000000000490017ec00100400000000000000000000) :=
  ⟨k 4 6 3 4 11 0x22dae1febd757d31aad054acc2f7f0eb62987b90578e1abde87c4f464b6c7a7cdc9f71e6613990774137c262c51e0d34e10e9e33da3cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x60081006020000000000000000000000, 0x200000000000000000000490017ec00100404000000000000000000) :=
  ⟨k 4 6 2 4 10 0x25a4f5e4dcd804f153d33483de46f354fa472e3319216cd784ddc82b47c34984370a89d6d5c8732105cd669d269f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x60081002020000000000000000000000, 0x200000000000000000000490017ec04100404000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3cccd92e2b7cb72dd3559e512f4e5a17f34b3e0415a15e89a73f140bd978a55573375819d82c1859dd1b9e79224aaaed9b6dfacca1317ea59ccd0af520229b970817b2d0b61cad63ce62bd9e85d178b495084e55e9854dc1843bcbd6539e11126c62e59d83d8e8cd2bb2e36a72571245b46ce28c4f13e7c268c37a3dfc656e5b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x800040081006020000000000000000000000, 0x200000000000000000000492017ec00100400000000000000000000) :=
  ⟨k 4 7 3 4 12 0xbd22afc834d22bbafc4fb1bd2bd7881fec961ce73b5cafbce168354669dbcd93425096ed19f395baec97ad881cc79d0d624e496b97a4bccc60b5ef35ea128a367d64bd2a13cd8a3beede66bc2f875b6d42b69b35d134d92d1963de6f84c3dcb2bdcde5cb7ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x40081006020000000000000000000000, 0x200000000000000000080492017ec00100400000000000000000000) :=
  ⟨k 4 6 3 4 10 0x66817c546f97937bc85f6bb0b22fb68023e4d7aec78a473668facd6d3dced6f2cb05b959cd7ad2bf5d1353b67b8ed2673415ca986c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x40081002020000000000000000000000, 0x200000000000000000000492017ec04100400000000000000000000) :=
  ⟨k 4 6 3 5 11 0xe48b2cfec95f2352bda506be400f5e8f4af4531cd4510dcb45b3cf26be4cb3f8b24d4b9ae935c91601b9685e4d21f97e2cd67ecd2fde5f0bfb3649967cb204dcb66763dd38ff6811cc789628c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x40081000028014000000000000000000, 0x200000000000000000000400007ec02100400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1565b57aa5b98a83362dc69d03702dd6b0d0bc580ce0eacbae54483b49990d8a72ea421b55458a9866775e5699842b1667106c0c4fa2c0a39b5561b9b162afcd46cb68f022b2ef9aeb2a48cd22a286ef0f62b6689f77bb45d1b348b87b0dde8d9a27de9783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x40081000028004010000000000000000, 0x200000000000000000000400007ec02100410000000000000000000) :=
  ⟨k 4 7 3 4 13 0x46d25ff0fbfc8a368bd9e0a3a9d3fbc32237ad13f7c26368dfeab2cec13664d353fce07ae07ea07c3030795b0d3208c1ebeb05b16836cff1b3fcfadd4283cc52d9c1af351a19f16f546320ee508f2148b212d4c19964c703baf73b9c26f35b9c2d69a678282609428185315522dea1e63166a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x40081000028004000000000000000000, 0x200000000000000000000400007ec02100410010000000000000000) :=
  ⟨k 4 7 3 4 13 0x99aac75aac39ac5e0426ab4d935d936f350cd16b1f5ce58bdcd6c176643752c2990758f7537aadbbc56c6948b77814d6ab6ef6236684c558ab9cb3f35df72014bc3352d17062ce738b626d02cd98f42894cc8e4e56f5ecaec426638029399ba9bbe892ca1825cbd1c4ddbcc760d52fd5a979932517a231839c9a508598c8e4c16e8eb6e0c19ce4c6ddebdcaf39365aa4f0654e4a94ba96dceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x40081004028000010000000000000000, 0x200000000000000000000400007ec02100404000000000000000000) :=
  ⟨k 4 7 2 4 12 0x11691e64d05b5fb9b136b730845d560b7405369bbc63ff3808b75b1582d26efcd1295faa5ec3b50a4d70590d149b335b45c97468c0a6d66b741add08cf14c814d0bc4a92af35a14db998d12873a7ef821214cbde9869962dd512fceb26ce9295a8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x40081004028000000000000000000000, 0x200000000000000000000400007ec02100404010000000000000000) :=
  ⟨k 4 7 3 4 14 0x502ba4512228908b42769dac8ac3360e36eb319b374c005ac5d7394c1e642dc4164b294e87295215e21eb9ad0eac5bb07a134516604d1548c9dad04c1e62c78dd63dd11695a3466334cbe8725e053cce65cb45326e9ba35a3a92337ad1e12ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x140081000428000000000000000000000, 0x200000000000000000000400007ec06100404000000000000000000) :=
  ⟨k 4 5 2 4 9 0x10b7ef30aa6b84f3e89438dba46205644f32e34cfa200ef6b77f2dcb05a0aecd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x40081000428000000000000000000000, 0x200000000000000000000410007ec06100404000000000000000000) :=
  ⟨k 4 7 3 4 11 0x24d1d48934752e2649a382088ce8c98aa9301a2932db8654ba2c86d0e22add02b6d22984664f7219d31a930190d65a0cbaf4356f6b4732745dd66b4c6f1ef65b75fe652acc6b65af7d8c0bfc81e736eb4c8ada2deee575917b94c98d2b35b0ca6d76a37ab1e64c977d8366c305a4adde592395b47723266b64612ea0e8b7689b44157fb6592341a2876283d54af32d4615bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x40081000028040000000000000000000, 0x200000000000000000000400007ec06500404000000000000000000) :=
  ⟨k 4 6 3 4 9 0x2149ffa9b7c81eb98d06bd7026eb70efc1660bd7e4cf8241b25e0fb8c837e6437081349f7f423428bcc09759d32cb70cea4d36155ba1e841660dd50e4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x4008100002c080000000000000000000, 0x200000000000000000000400007ec06500444000000000000000000) :=
  ⟨k 3 1 3 3 1 0x69⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x4008100002c000000400000000000000, 0x200000000000000000000400007ec065004c4000000000000000000) :=
  ⟨k 4 6 2 5 10 0x5908ddec4052013a49f020b319b0b24c0809f2dc844ed9b28311bce646aa2b52b17ed9e1aeeb5502c49d0d18ccaea0505906cd285ae419a379143⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x4008100002c000000000000000000000, 0x200000000000000000000400007ec065004c4000400000000000000) :=
  ⟨k 4 7 2 4 13 0xc49674e64157269cc851b16629dbbfaf3535a21e984dbbcb3a31aef1ac09d5893349363a5de04cb778115ef32cb599a50096cc999a6dbce5d9d0dd6bb70004c4a5a33fcd73b5a044cc14b08982a314ba08bb04bd0c19a52805a2ecbef4905b6604eeb65a1dd6e72c7e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x40081000028000000000000000000000, 0x200000000000000000000400007ec06504444000000000000000000) :=
  ⟨k 4 6 3 5 9 0x66db77649f43978583995ad83db7466146660418ee8b499315938518f65bf402eb6663ddb619714c9d99d176946e0461a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x1040081000220004000000000000000000, 0x200000000000000000000400007ec02108400000000000000000000) :=
  ⟨k 4 7 2 5 11 0x458f85b0bc4f07aa25ebf2b7d8a6c5336db136ab913444cb2cdc0451335e60930f993af348f344bdf23165b355fce04efc34bfe5ef3255f6cfab44a26ab320f32deaf7c5a5bf1e68dcba0d13fa117bb330a615b0d93ba58fd7af229893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x1040081000020004000000000000000000, 0x200000000000000000000400007ec02308400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x74cad0ead369d1568f96e9d79b285ee58b42feac1209e26d3768c571b5e614cd22cce6ddfa962e478266aa558f5d6d0a4efc0ef02fb214a5bd5af2b6bd0e6d1852658775d6d0a453ac16853d6c5a2ca27fef75a79f6536f509d882f0ada3fcf4bc2eb0f075590d21b14e41ab2b9f6c0e7e55c7adb6e041d8e26fd2abd6693da7581761b6b91af5eacf2aeb34ab741b0d9af27c1893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x1140081000420000000000000000000000, 0x200000000000000000000400007ec02108404000000000000000000) :=
  ⟨k 4 6 3 4 11 0x93bcf209b659adf3d5616d97bcd1da743c2eb2936ff285ec80765d618d7636f970b6cb22679038d6a18564dd9efa5e7b978aacc12094bc8b768501c460b779d2f3ea3278aacf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x1040081000420000000000000000000000, 0x200000000000000000000410007ec02108404000000000000000000) :=
  ⟨k 4 7 2 5 11 0x9ce5f01d3758ab160724c0d3f536d35b63b06c53a3fab09af44bf1cda3baf72436800d8b56669b165f365ada8162b9575db3e4c1eacd87791cf854b10ef4135ef3205f03957a33db699242ac16ab840ae07335ea070d79b6d03a1c6681deb11bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x1040081000024000000000000000000000, 0x200000000000000000000400007ec02508404000000000000000000) :=
  ⟨k 4 7 3 5 14 0x9fa85d5509b6b6d11f5213b285a27e02dc1dc6c8b7834c98b0b0cd7e5c6cb3707fe6172d56ddec30b4cea7af42bad8093a4cb196798a996093a9ac0be272b48690d0e6437af1024c8b645dc6f99a4f1461a4cef9e6d26e6942c6e8ccb36030593db927c8edb76671259ea679c93478997a658bae70b70217754afec4670b629a648fa85d1805d6509cb519dd699aca33c1bac0fab15bbc0a2be8fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x1040081000020000000000000000000000, 0x200000000000000000000400007ec0250c404000000000000000000) :=
  ⟨k 4 7 5 5 14 0x256906322305277cad72f0b037e6d35ef62d99aa4ef03da6bdec5a17cb49bf2709bd7c82623789a8de4bcfe242df3eb9058ed63ee899af33da3584bff98ac52bde064992c2bc26665961a8575a35dd86857418b09abdd579bb168ec407e68a2a8cdac38c38a765b0dd02226e501d9975b12ad5ee210e735eb7e7341b44914bbeb315cc9eb61c225ec60dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x400140081000020020000000000000000000, 0x200000000000000000000500007ec02108400000000000000000000) :=
  ⟨k 4 7 2 4 11 0x667b95764529ce4a4645d46645d56ecc61a5484d86c8f926a944e724cdc0815d972b275649eaa031ba73d592e1c227aa4af7a7393893d529fa7793e1704cf6c92f0d6482b81b8c52c97a61b0baafd458dded489578b1bba100dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x400040181000020020000000000000000000, 0x200000000000000000000510007ec02108400000000000000000000) :=
  ⟨k 4 6 3 4 9 0xd555c2b2e66d9e04d86947dd6cb72a4272159a64bff2ba2880704e5257fe54623549ebaae57d42f6e64b2cdcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x400040081000020020000000000000000000, 0x200000000000000000000510017ec02108400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4cd4beb2f582daa21a0d92f6984c051a001e0da0adeaa4ba292599d500e0b054266d71d644fd4587472d8bb5eae4d9e881de46d8eb9c4590dc6f5e7b599dd76b245d66c6c3b5b0c7200361a04a2f83d73923fd605a6533631485e473669903a57236b325c12fd89f68fd19cc664a25f0ad7723f52fd8bb9aad198cf36daeedb8cb5d34f0348cab41a034e65b7142899dcd72c88c5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x400040081004020000080000000000000000, 0x200000000000000000000500007ec02108420000000000000000000) :=
  ⟨k 4 7 3 4 13 0x21573a449a949cc2b24d0cf6c9ea9c81b5ebca2bea6cadcbe49c0ff3cc93850eb226a9623bd529de4e14cad95891214a2e9cd067c266eb49301336ddc1a0de90b35c8c49d640610aa134b7064b539a0ceb0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x400040081000020000080000000000000000, 0x200000000000000000000500007ec06108420000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b384fdc0baad666eb5d693762d8217f9410109802e160d56ceccff2eb456c6c58375a25b2330d2919d96ab58f041627adf9e8754bbde8c850af430c5bb4028b6a97858314e1193aadd30ac08f0b60795ea8328af809444ed9ccd4ae08727ec1e43a1ccd99b5c1aed2f7a3322ee1df923127ea378290d040caf53e6a5c2d439acb08785ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x400040081000022000000000000000000000, 0x200000000000000000000500007ec02108420080000000000000000) :=
  ⟨k 4 5 3 4 7 0xab6a88ff53adca8d2bd502d52e404e9bf3b5accc3b053c295f208763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x400040181000020000000000000000000000, 0x200000000000000000000500007ec0210a420080000000000000000) :=
  ⟨k 4 7 4 4 14 0x224daca1b9176c846917dcb9669b6c9d6cb3359639684dc6a91cda5b27cb0377335e9fb20630e686d93e581bbf636541570087777b4ca6609cb35249c0fc97b8c45b9da31b72cf9ae40bd9723d52cc2d85bae4f035dfc94f9eab10f905bab9089c1751b65aaaf75272c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x400040081004020000000000000000000000, 0x200000000000000000000500017ec0210a420080000000000000000) :=
  ⟨k 4 7 4 5 13 0x2d2c3054d25c61c6f3735e6e4b8c3d139b2c9f067cd29b8d0daa09b91139eaf37304dc88c3366899cb0c942fc1c1e4a9c14b0c89a5643489ec02ff3f92676dd06a5153966b43dda87857725e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x400040081000020000000000000000000000, 0x200000000000000000000500017ec0610a420080000000000000000) :=
  ⟨k 4 7 4 5 11 0x91b7c42f35558af7a165ab2efa0760bc0a1539a8341aa305148887f5d5e2661b6cf69aace5844d32c5d536ff24c160784b333e6936eff77d03b30fbdbec149990dcb62d3682d86694a5b0591016b32a958bc1acd48f935ebb18179942f21730dc0bd97b3559ea86642f3d4b9645d968d29755f4d94936eaf0205783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x8000060081000020001000000000000000000, 0x200000000000000000040500007ec02108400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x177d3ccd385a5ff16ef40b6c85ba13556485382e1593364b97e4af7a1638a6c9324f7455e4076e43536d0f6b0532433a27536a6f5186e4056b95ef6ac740e5bd755d2d8ae437b680a274b453636b4e256e35724585930c36894e25e4097ef429baacf6e9f03f2c268571633345a250984d96256381fb61bb1eabeda14161308904cd99cd1bc83ea5c072d6380b2c5578692262a4ce09a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x8000140081000020001000000000000000000, 0x200000000000000000040502007ec02108400000000000000000000) :=
  ⟨k 4 6 2 5 9 0x6a60bc09ee878a85ea34e884f6b9becbb84e42b63f5c80e53b5986eab05b650aa20bc0bbeb52c73ce5345ed679d5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x8000040181000020001000000000000000000, 0x200000000000000000040512007ec02108400000000000000000000) :=
  ⟨k 4 6 2 4 9 0x52f51b4b506f90538a14ed3283628a34045bdaf7694f4d983e580c5416cd319b54b8fe0682f044ccd923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x8000040081000020001000000000000000000, 0x200000000000000000040512017ec02108400000000000000000000) :=
  ⟨k 4 7 2 5 14 0x56db087e06c55267a36894f358af17c649ab71489e87c8a2cb2cce572bf65aab1ca6213793fd3c9c7b509fd02de1c1344bb32f200302fd59245ea850576bd529db403367c925ae7d043e06c9e8c4ad7287d276b5e6a3818b5cf7af1aaec7c913c53410b15a4bd40c1dd8c54998445816c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x8000060081000020000000000000000000000, 0x200000000000000000040500007ec02108401000000000000000000) :=
  ⟨k 4 6 2 4 11 0x12aa3600b30a5b770f28d92e9926e999e61cd069c81a6ce47234f692efcfc1a37c06e6f4e4e9816ddc18649985755865cac408a60b144de8537a5a37900e6a3529a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x8000040081000020000000000000000000000, 0x200000000000000000040502007ec02108401000000000000000000) :=
  ⟨k 4 7 4 5 13 0x35be94a5f14959bac130c896cc2db09c1b969964b1e09b2d7be46e5605b27544ac7a99ca33c1dadb5af590b21202e79a16b9c3ea0eb227a8cf692cd755499beab19ced504b5d98dec635ea04c3c0bbcc4b4a9e78325e3a09da6cd29f986552ec7ac9690c0b91d6598acae7928d43d8e9c3660b14d5397b4d16fc174555a8dc439cae1ff48093894d1982a20603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x40081000420000000000000000000000, 0x200000000000000000840500007ec02108400000000000000000000) :=
  ⟨k 4 7 3 4 14 0x93472658f7c807e023e538dbadd546ecc86a8d22f2767296ef29f2e4b069ccd497ecb6598664b418357d63c81371563d3844ed98a601d052833cc9e589cd4b7ac97f3c35eb35adce06340a57dd10ea9296ee1cd866912b6ec0d22457a9785c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x40081000030000000000000000000000, 0x200000000000000000840500007ec02508400000000000000000000) :=
  ⟨k 4 4 3 5 5 0x85ad360724adf14e6c0f9274c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x40081000020000000000000000000000, 0x200000000000000000840500007ec02518400000000000000000000) :=
  ⟨k 4 7 4 5 12 0x912f0213c94a6048278a27b6605deacdd67bc139ad3359cafd2d01a0f86c2c962c766ea052789752e1b2dd562eb375ab765a41b2c581013e1b14c469e3a738264cfb28789ff97bdd502731da25f0b8704d9934d93a912f40c7a25e05d6acdd36bface15afd39c139ae470913d98ac63e13c04ff1a03fcf04e704eb9830984e2ecaff22eb6225551640ce999cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x800481000120004000000000000000000, 0x200000000000000000000404007e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x11337bcde3bd3a0344079ea741a31b077a6c3c78e2b4cc68e6bd311d8d2bcf440e9897e357818169b6cba88e7a759e20683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x800481000160000000000000000000000, 0x200000000000000000000404007e400000004000000000000000000) :=
  ⟨k 4 5 2 4 13 0x153ae690bdc829ca8f77e3d0e91c80643404c55c8059a60e2325a2c72f2a15c0a0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0xc00481000120000000000000000000000, 0x200000000000000000000404007e400040004000000000000000000) :=
  ⟨k 4 7 2 5 14 0x31b778a6af7220fd453c484aad1b9011caf3c5161f372c6fa2302173c518ec9e04d3e9885a26b6d9a108623963ccc6b6409ea5c82ba355a0c478c1686d425569c95cb2cb9e3ce4b7dbc7da56b0267b6af11f0f12b35e834e44265b5eba1703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x800481000120400000000000000000000, 0x200000000000000000000444007e400040004000000000000000000) :=
  ⟨k 4 6 2 4 8 0x9fa8b14df90b70be40b804c56bf78188dd2e2374f32d1214cb6b1734853aaf54bbb88e64fdebc440c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x800481000120000000000000000000000, 0x200000000000000000000444007e400040404000000000000000000) :=
  ⟨k 4 7 2 5 14 0xd543dcb76a1ee44cd4a1282f3258add5c67790649384ad6e596418a555db3a57e40d6668e1681319ae72e789a1e379a2dc28fdc53d5c0d3859626826f57f64b70531ad09c1f23778d5c39f7dd17381adf5d18f016e97ab9f8423bed1e64fb7192f629faad0d72588d1bfaaaf3a08ec69f755ba358835faef3c6d4f958b8de5cd06db502120603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x801481000028000000000000000000000, 0x200000000000000000000404007e400100000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x395ce3926789563d64b55b8d1777dbcb74b21bc371bd30c3325da6a37aa718ac97aa7ac4689fa662b761b23e5bb34abd1625a5d2b0e68d883⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x2801481000020000000000000000000000, 0x200000000000000000000404007e400108000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6e74fc3ed1e57a268fa2696ecd93049cc1685792b38644fb640d87346a5c0c9b16b8054c66fd4975023a4d1e9325d68bbd2d1aec6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x100801481000020000000000000000000000, 0x200000000000000000000604007e400108000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6a3b5176357b1fd67b7ef7a3577ae9695f67ba6d2d3571cd5137b270dc74b698afc58642bf16a967439ad7d735632e68959a546a6f503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x8014810000a0000000000000000000000, 0x200000000000000000010604007e400108000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x15b6d715e8fd6434071dc74b5cf344de97e80643a4d2db1d5173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x801481000020020000000000000000000, 0x200000000000000000010604007e400188000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2a5d975d92e25ab2949bd7f5d9b3725aacde6f1cf917caa977a49312d46b378e4b4b9a9d39e325c9bbd75b54bc9713f4bb6ebb70571bcd2a7db5fbce550e825d16a913c5628ac2adb2e592f15a4875fb15539a5ef926acce603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x801481000020000000000000000000000, 0x200000000000000000010604007e400188020000000000000000000) :=
  ⟨k 4 7 2 4 12 0x15ce5de00709bcd266b945b4d1be06966952f204f560a8b71e09f1451fa5eb6da8c8bc4f322b1985cd56d3b14cb559a3305e1275adc7e965b67b92d66b67dcdaa3d3667c5c0d76e19d2c48a9813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x100800481000020040000000000000000000, 0x200000000000000000000404107e400100000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x120e2b8c1363bf1da4398365e46f1311b57f9db3b5ca9fd78911bbdce8558f3efc48f2e9f17fb5c200dbcb6ce57f1fbcc99f5c730a35391b65fe2365c61b78b066c93db83b7bc53fbeeba47c972bef7f0bf5b8f86093c8730cf8d22453d0b58ad92ebdef21decbb1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x1800481000020040000000000000000000, 0x200000000000000000010404107e400100000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x354380599926ab6af7a4490df9e66ce74566c378aa84b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x400800481000020040000000000000000000, 0x200000000000000000010504107e400100000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x72af71e012ca68f21cebfb6113a6fb408b5f2f2b338501bd5bedf6e259bab24b02011cd03d9c464cc86eb5c11fcae473933e18204d2d32a383f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x800681000020040000000000000000000, 0x200000000000000000050504107e400100000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x186a2d02e816f9adf34a9ce26b4cdfd64b8964cc33236ab429325a64c1599ab3d74bd60b41c0dabc4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x800481000020040000000000000000000, 0x200000000000000000050504127e400100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6be1cfb5255426fb973f14d64b54bf1ee07835cae7358e7eb25fc68301e2f82a01c0bd502a5326b378949acdf0fce14d4ebbf3adb24c4bf1a4403a1d6bd2f576bdbed262573d472b404c08f275ea846b426639aac5a230201cd70dc68291f059cd114b78be3760bd19330ce9ca9c5f8629524b100373b266bc681d112c46436ff12fe680f25f1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0xa00481000020000800000000000000000, 0x200000000000000000000404107e400100040000000000000000000) :=
  ⟨k 4 6 2 4 12 0x45abc93c0887aab97aad1aad93e12b78132e70a04e522654f13279e55b81302a5bd95ae0b32db2e7fbc0f35b3d54960cdb6b8d2a7c5e0d163e4096329ed8d2bdd5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x800681000020000800000000000000000, 0x200000000000000000000424107e400100040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x32c008835c9d25c8ade29a972e33569df3d4ad02b0215249b6d56167cc6b97be72788050265451c6d8ae0a44c98c711a55ecad3bcc226198afbcd0659dd2e55ecb861009ad629e279a8cc1026d7b340ba8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x800481000020000800000000000000000, 0x200000000000000000000424127e400100040000000000000000000) :=
  ⟨k 4 7 2 5 11 0xb1b75e941aeda6e05fb349da68373830e6827ebf1b57ead8dc60c89b1344987c5957497212f5028d1f15af17de0cc79b53c573dd6e507e9739921c17eb766f37eaf709dce0cd1204e7ba04bb3b1dda6d738bac49501643da3c96c1777fa4fab9ec166f95128582bb7aac877b4d07ca8c026d4fc72358e5788fbed646b4d46ee4da643779fd6437ef11b8f544517e3e10238d47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x10000800481000020004000000000000000000, 0x200000000000000000000404107e400100040800000000000000000) :=
  ⟨k 4 7 3 5 16 0x156aea17805f321474c78717366b33995697de73546e384a37aa1aa4d821aa54f1cde6f772ace11e8b11e3adf4b3257b06fdec31055f164b646e0d0a0e72accd872b8d37d2466795a623d9a5457f0265cfd40b52237caf3b6ebf790cc5a057e34cc1e96b5783fab9feb02f10246eb42ced5e8c8ac54af2b311833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x10000800481000060000000000000000000000, 0x200000000000000000000404107e400100044800000000000000000) :=
  ⟨k 4 5 4 4 8 0x1a99db81b2bcbcb213de419734578aa988ef204d998ad2bfab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x10000800481000024000000000000000000000, 0x200000000000000000000404107e400140044800000000000000000) :=
  ⟨k 4 6 3 4 9 0x12d4e5b140cc95cfab1ce1532c3eae15830d92f47ea038e3bd7a6210c8faecc477447d1502c1223f1db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x10000800481000021000000000000000000000, 0x200000000000000000000404107e400144044800000000000000000) :=
  ⟨k 4 6 3 4 10 0x1ae95fce6d96d973c0926d3651815c2bb73615ed0b65a6c0505e2e4213c1a6df5642132da6cb2d79ad78347324ecc54afe195e684de6e738f925ef65b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x10000800481000020000040000000000000000, 0x200000000000000000000404107e400145044800000000000000000) :=
  ⟨k 4 6 2 4 10 0x35fbd439e86b0aa7160cf593d817369acdd06d56231c95031136166eb8cdf540e6c22d5c727aac16b5e647d461a74016c35f823f56630c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x10000800481000020000000000000000000000, 0x200000000000000000000404107e400145044840000000000000000) :=
  ⟨k 4 7 2 5 13 0x525c8cb6dbb1d1baaad7a371ba76382aad519724b0205a6e232da05b921fe7711c0f144fe32cebb2922a35f13066cce15196b40e04e5f556b91d24a839b4a5d8e19a6f2b4d954d808d54e9f7950ad23c0c0b5a65abdcaf39706496ccd0be51afc2dd66b364f027db4788ed9ee44efdd6996b0c2be5551e21f0a932bde8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x800000800481000020000010000000000000000, 0x200000000000000001000404107e400100040800000000000000000) :=
  ⟨k 4 6 2 4 11 0x5020e16d7a06f0325a9906600284379a445b4081cdbb8edde32402d48e1b2dc9632e60a0743ded9a43c0e081333860e1412f412d76ebc5ae462b69b957127e7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x800000800481000020000000200000000000000, 0x200000000000000001000404107e400100040810000000000000000) :=
  ⟨k 4 6 3 4 11 0x37205e4b8f061d00894974b6a16d7a06703d5b4cd01302d5b0230a10e369a93fdb845f0d13f5337026644bb197315a6e55c4817270a0d2cc0d1883026a428875ae47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x800000800481000020000000000000000000000, 0x200000000000000001000404107e400100040810200000000000000) :=
  ⟨k 4 7 3 5 14 0x1209a3cabf1386a64fdb236e0b25d69d9f8d1080063b6bfff465ed72b0cb99aa1f1413da4af27f8724b5da05ed10cc6b1c8ae691d409ea9633a0140e9692addc9228bd276f1377b80cb263affe6586d5bdc935a1c569b957aab2ec8d73913b3566c37db25c0a46d548c47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x40000000800481000020000000000000000000000, 0x200000000000000081000404107e400100040800000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b254ccc93200aa3158ae59d9239342cb3a540ca01114d0f019e43bb0711aad550672592c0418a4a805b2d3671e04d99c4de2224c8a364b5ab9b35dba5e119805cd6ce146ae424b5add6c2cdee08b7a3205db90518d740bd56970ad5d44979e3b71c8d7c8e1fd52f224b97332ef6a97aaf6a6405833666ab628878ab33853ef67adbc8d28dff3d54982b33419676af8a29316662301bed5ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x800481000020000000000000000000000, 0x200000000000004081000404107e400100040800000000000000000) :=
  ⟨k 4 7 3 5 11 0x3ad539b785ae74e30cd4fbc72e82760030562e07f3a1c150f1cef7a79fad8fc5b535dac96004225da871003f1fdf69dd3cf72203a871bb391a25eb17b124845bad36f17ad28c9ba6cb0c5f943967b0ee688c065ccc6fde5b78ee384f8f596d23cb9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x200581002020000000000000000000000, 0x200000000000000000000484007e400000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x6c9766808c0681381a35cd8eb41345ddc00d336213627091394d02725082c972b07bb71a0134269925b9cc06d7ec4f25b901a84d06d9604e99a8e139a1c42f2793ed76c9e2287a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x200581000120000000000000000000000, 0x200000000000000000000484007e402000000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x46fdfeae30409b5c4d223814ed60cd922de48528419a45a881cd74b44e5c5303aaa512553970896b42660b6ab53e5cad42f55736068319a85c495525faaa73bc0c4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x1200581000020000000000000000000000, 0x200000000000000000000484007e402100000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa5ae5eaa8ebb40f92e44b2ed669bd937cf960fd72545bb33cd02a6e7c909c024ea00a634c92adc06d8e56053dad26d6696c9e8d564831d93d8ed564964d5980d249177670322c144be28215eaf64444deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x200581000020000000000000000000000, 0x200000000000000000000584007e402100000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1993c52caf9a2009096bb0bfeaceb225826df61f0a4505910d809223b3060f152276f806693bfd579fa924d64bb6609d5550c89e2adef93af0ba2ca99281734a2c96b43af56ab2afcab91a557eaa3e5aa5662345e48b09bf250bab1d9807263fd27c47ad7a347936fbc5da7c95bea84f7fdb1bccf464cf86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x2000581000120000000000000000000000, 0x2000000000000000000004a4007e400000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x20ef9fd479ced221940d120de3325fc806bb4cb9a6a68a175a0a6ab4ad326555d7283589d8d9e775e8925c46ed603e1aad05b75c383cd14ac469b7abeef2eb80f86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x2000581000028000000000000000000000, 0x2000000000000000000004a4007e400100000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x95b57c9c63a54d66b8eee0c01ab35c00ca996d110712d1abe0b0ae268fe25a55e475e2ca66f932e55ef3d799246bcc556a9b9571512c2b227137451e64a9aac26c13d75666b58bab1698950f96c0291363be4489305b81a7e356f32d736ff222df6007a1cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0xa000581000020000000000000000000000, 0x2000000000000000000004a4007e400108000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x196ed14fc34699abcdd392956bb6abd55a1d785aedd5bdceaf2db6dd31b67a8980d6b72e3980d05af583355a8903d516f34b93456f727d3c2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x8000002000581000020000000000000000000000, 0x200000000000000000000ca4007e400108000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6ac36d991735c2d56e1e659af6d1a3b0af4a5acb6ea9974475d4da6e53b6681197d057032a6cb68ac6cac0c198a7549f015b355b85c139197a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x2008581000020000000000000000000000, 0x200000000000000800000ca4007e400108000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1eb079a489d8d1ae0366a8b06192ed55b54e3c0ee301988dc639732ee9f29571147faad1c7aae5ccbb7dd0e1a3f17ae5ccb0a7635419f63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x2000581000220000000000000000000000, 0x200000000000000800000ca4807e400108000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3b22b429fa817434691de14280ccc6d57ba55a0389aa382c2bb2efeddee039a8ee65092af2b4cb7662905b66f37c6d530ac19913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x2000581000020000000000000000000000, 0x200000000000000800000ca4807e400308000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xc5eaf1a55d6bf1a55eabafedbe22fb51dec624295a15b55a2ad157f5b00ccc849a9aad82c572f15cbd52f33e635c2d06ae293e6293ca1347b9eadc98f305bc9ebdb8e415ba792cbf775f563b9517b853e64aeb91760bdc2819a269834c29865c5e56f5a1537cf564b4abbb3a5acb4ca498330c9571a7434512ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x20581000020000000000000000000000, 0x2000000000000000000006a4007e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa1be34f01b6bb4a1ba7a8dab01be30260348fb9ba7a8c4737a6de3f7244f1c640b31c334a8a711a91d9c2f9d06dd7a2d3dabdac97d56bc7cb55bddb35457e1654fd4383455d1275eabc7f5fed4da45e47547c5b0e1405d6abdc8d5d297275dc8d9f3f89e8f95d83cfda75f168695d9385804d26f34d4d56bb3566e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x400581000020000000000000000000000, 0x2000000000000000000006a6007e400000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x59a237eb59aa3f4fdfcba7b52a9803bc576bceddee49922671cf5254dafea4ce4f55b5554c0975c57eb6ad47c3b58eea34f5db75ec8f354e45bb315b436c7a3474f4b3e6197ae558be7f13451e1d79f24b274347b9528da9da4ab4b82dd1f8ed44ecb70fb513c91335adb2cb4787c11f0daa6435c879258b166b560492649caec964993f69ea811ab8481379a8f86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x2001000581000020000000000000000000000, 0x2000000000000000000006e6007e400000000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x6e4fbaa4381b78493819cd1272b4a1524e0f01a44c48acb23adf3074a22ed42471bccb9f991c6d8d582431dd2dbaf2a14ce875f976a75e5236dbf1386f9ed5d2d12745d28a42b83fd5ab72b024aa623e5bea57c0f3dd844c14e965fe23966a27c5772126c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x1000581000020000000000000000000000, 0x2000000000000000002006e6007e400000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x4ed3e11ed96cb90cb64e9ca8acf170f3ee14fb6e1f1cf6b6db6ffd3f03b878d38da74b55ef6fb6ce33b2faecbb64d4f869b58f549292717ea49d1e93d46fb27cb74fe3689b5d8593a1b2d44b97d1dd38614abe9ceb05b4344417bc1ace99ad60e358e646ae75a4c26e8fc6ab079dfe08b19a4525eab69c6d1d66a515428f3c2fcb56703757198d739b8cfbf4b223e70dc6537787503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x581000020000000000000000000000, 0x2000000000000000000007e6007e400000000000000000000000000) :=
  ⟨k 4 7 4 5 16 0x224ab98d32f14f265f165b6182cd5e81dccb7af549ba64cbe190d2219faba344f969c6b14a965ccacbf4d37c3c09864cfd0233a65370f09a6784db26233aee4a1f289153c7db685568ab4c26ad150efbcb0f3c472404567435680f25f7903469e6f44f09f3d04cf869b64bd4e956cf7225fee870371499f0e1b3cf98bb5f78c73202674d46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x110000481000020000000000000000000000, 0x200000000000000000000484017e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1b696559de56f0272d36adee7ab006192ee194186d4aca6ab00684c1527dab7ed2578a97db75690a299ad1ad0a05d690b72eeb785d01d966929b071af94086f41c347a2b5e5cf53479704012eb4ad48a994d8cad6d5d0fca95b8c72f41a6bc36a86ae9b606974597094bbd8c0895c62590d5cad6d794d53b8daba2c4538ad9f241ccb99b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x100000481000024000000000000000000000, 0x200000000000000000001484017e400000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2f369aa6e75bcf2e4b782d8e79965a035bc6b12baef9f3b43997734f375244b9997eb75bc763055abbfd5f70f7660ab554dc6838c84d6aee32e02d26717b235722d769728989dd68ac5c8bf06db7198bb8dd2f54e8b5484db2ea006e31cebedf1bedce0071d8d1ace9762f45b8bad2b05aa439d126001e0b6c645f25ca33c413eb3e5d8ea9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x1000004810000a0000000000000000000000, 0x200000000000000000001484017e400004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2e46f43b5fbb62b8d3521f129dcd9fd6db4bf79722086a43d16641b4db8e54fe19a9dee794d28df514cd8838e62b52f59ad5c3857ca4f2e59731a41d8c16380ac4ef20302c15a816d9da92b3a5cb5fc3948d6cb47975cf2a5676a4acd853472a5f0c09180331a136a8e819916e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x100000481000020200000000000000000000, 0x200000000000000000001484017e400084000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x3ed4e18d71ea6aa9225950e6b97c36cb06695eb35d7357a17b2643519c0bac15db65d19cb50eb5d8fadb29474136af3a68f969b2e9ab8252b2cb555e534a9a136ce71abbb34764c128cdc7492a173a4a51971c5201c0d2afe4635066c19ee975da8cbaec7d60abb6eb05d9d168b2a55daf5aec173baed852d76a30cb8e313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x100000481000020000000000000000000000, 0x200000000000000000001484017e400084200000000000000000000) :=
  ⟨k 4 6 4 5 17 0x226a5e6c43f12de89e5b7582b384ba38a353d25cd9ee869d8dbbdd9ef382938ca6b57e51af63c674bb5a9ab88df1dd7cb588d5cd9fd6392a3502b5ed29230b9ae4cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0xc81000120000000000000000000000, 0x200000000000000000010484017e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x620dcc989ea24229a037ac99725e2dc2150a7c9266e4e94322a23a1ae369d2d17778aed71083d2c66cf795b9b4836e35c5d6f89a17bc9d2015395af5e80962ab4c87e9aae870670e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0xc81000024000000000000000000000, 0x200000000000000000010484017e400100000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2dae47791a870540ece0ffaf1d662baf5da141aec5260573051a4199779da34dba72c124ce0691629d7c3e46b96032cdff40fa3266438481eb9c3448a06bd5d089c84cf09d9ee5cf23c9935b8c63a87f562d5ee48c6c0d24c569ce92473a32e949990d81d53a1b6c26f35d2e289677c243801c2492d21c05a45647d83ca8b492645833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x4008000c81000020000000000000000000000, 0x200000000000000000010484017e400104000000000000000000000) :=
  ⟨k 4 3 2 4 5 0x21387b939e926483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x4000200c81000020000000000000000000000, 0x200000000000000000010c84017e400104000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x125b6957698054c161d190d86468cdc6bb432ccc144ba85ece742372ccbc546393⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x4000000c81000020000000000000000000000, 0x200000000000000000010ca4017e400104000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xd7612d8cbb36a3d7495dba34965e393dc89d9da517ab2a6d7324535371c0c5da9a6632d13a27c745fd5edd3865abd934638eeba4f9f12ec1a49c06b93f3d2d10d67cf17a9926405b63b2e6b589f8e93278e6546a6ab46bee42b29ed88a49dc844e07843364fa016c9e934599312f38adb711f427e29932a624c6699683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0xc81000020100000000000000000000, 0x200000000000000000410484017e400104000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x21bc4a28a6245f9693391ea6405392136cb480a61516a9e260cc124dcf32305abd85b8dc99ad23f0c796e9e86a16e37262923d8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0xc81000020000000000000000000000, 0x200000000000000000410484017e400104100000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2341317d8727078ade270b1701a4722dd9eac526b32bcc023edbb3595311a35df2e5c8819da997aa55c12b4e6b69aab46ba0ef6e138df2e5c8819d246b9910c13a2cb853d589b8d23916ecd66e1eb5ec68972a7dc524d74599369a17e722927acd7e15aec91d174a9343385a312f0054569995453ccd9117a0b4e8b9ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x20481001020000000000000000000000, 0x200000000000000000010484097e400000000000000000000000000) :=
  ⟨k 4 5 3 5 9 0x1ad1c79a1c6c13801a6c35ba10f5600f59b2d56e39bf1e245ba214dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x20481000024000000000000000000000, 0x200000000000000000010484097e401000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xf952e5de33379ab12320311b1901d7efc9d988d545947554651fc604c9680a3cab9a6c0cd7a9ac26ed00fc68355a005d06227b9b49d020c7133de79603452390d73c09a3e5916e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x10020481000020000000000000000000000, 0x200000000000000000010484097e401004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb9a3f5365dc7e1a863ba0a6d8eca694d62685c29a12be518da0ab252bf88d5af12d5b96e35c78fb9a2397a0d3579ce269b72cfd2d7e3276374ba88cc9d0992977715fbd4977d4b17f1b8ee6b592c1383aeb4637bbbd3151adab02759802054abad3c747b8a55da24e035683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x4000020481000020000000000000000000000, 0x200000000000000000011484097e401004000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x14da515daed5a93a5a53da343668c52743a5f0a054aff06c71dcf1c571bd6735cb9dd8bb54e35dc10e861371b255fa36232d208ce00d6235c951c1ad1235a47ba488fc7692aec92ae22df77ba97d5ab6a60a95d658ba33c743f52a48df26ac8fbe391b011985bcce8ae9695498034fc8470f8b18d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x20481000020000000000000000000000, 0x200000000000000000411484097e401004000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x3cf80441535beb305b91a687a2da992548a34d1a796fb4d9e97188ce689efb68a468d7367b923f8abce311c8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x20000481000024000000000000000000000, 0x200000000000000000010486097e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3563274d180b7d6a9cd03305a835255b346acdd2f9da409295db326779c1be1384ceab910f744ea44bd04244e4301a27bba541f080e6b72f56ebde6abf1ce8434185c6782e53bea88e1b721eafc0d00d4b5ad15c80f34cb6b992db592fe45cdf68d60ccd3e4634d50b92cd2a47943dcb026433c81cbf65313244b5060442d2b15a02690f2364e04fc763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x30000481000020000000000000000000000, 0x200000000000000000010486097e400004000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x75ab4e23a3e5f68853c704b054e65c473e26c722980d56ad28bb1e240b9d77211db24740a36aec699464ef926a6d9dca1329a6340f1505996e367ba8c869973dc6d9fc35341a4d53a285ca6a8da99b35daa736fa5e64bba0d59ef6c2ffa134ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x4020000481000120000000000000000000000, 0x200000000000000000011486097e400004000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2adb2e8aa36afe94efeb4341ddf57bd5f474ac964f27fc3aae4eaa864386a97285eab1e3ea9cb39adcabd6879c97a9f3cd6a51b24b727c331b65e80b3c674⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x4020000481000820000000000000000000000, 0x200000000000000000011486097e400104000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x1a9e6f145434d5d17564396e45505ae43e79364fabd8d75cd55c965cbb82d3eed41ad06393499eaa8cea9f26afe4bd73f8b25e95217259aa370cb9e6588c87fb70adf2f7b23e0e5f6f1593d278a043f120b69988d46592ccf149cb3c8325eb9e484d9999695a2b92aa30c847c346bf97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x4020000481000020000000000000000000000, 0x200000000000000000011486097e400904000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x96413bea8a4eab3a07f41abdaa716921fbda7ccc1519edaee810b39a77f10e799b3392e328dce95dc6b41aa017232c26d50dba570fc3674f69df58af93c76e7333ae325485ca9e378fcdfaacb11da7798e7ef107236c98d2e3b14b479931d5de39832704a99963590d5399372ebbcdb21927381a55efbb67a1099aed20a585f0c58b36db9171492d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x80020000481000020000000000000000000000, 0x200000000000000000411486097e400004000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1a6b6d0666b456ad3461de0491e24ef061b19b8ada2e4bf49776a30d75b5f9d9d73abec9e89a3d1983309ad364990d82a2d56a8de6eac16e4cdcc86590ec7436f2d4d76f0c33202fb6e933766cb6f7b05937a2beeb77106590db247f83f52850856a9da4924f3ab664ce3244cd9ad6db646f1f15a982d21acdaa06725c27cfbdab53dc1885cdbc96e4dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x20000481000020000000000000000000000, 0x200000000000000008411486097e400004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x337973c08434cb899e62b6672909b65d176769a9441729cd6b456ad86aedd3e1eb5fa4c9abe1dff4cb470f193d4bef24343c196305aba4c5e65da6a17b246e79abfc911ccb6667b6cb9902de1ad6fb79be2993a3a0d92e1f86aea9b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x2000481800020000000000000000000000, 0x200000000000000000012486097e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x15f6ad7a950e79291325e6f69a0b2fdaedc231bea35fa979e14160ae5c9361a9df15c8886b87b90d33ce83be299a977b180cd7451725ee40ec4444f31a57d8fab0b6da240706396acc163245d6b5dab4071a735a0d93dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x1000481800020000000000000000000000, 0x200000000000000000012686097e400000000000000000000000000) :=
  ⟨k 4 5 4 4 9 0x4d23cbbd5156688f21aacdeb6cca89514548c76b54d74952f234ebaaeacc7325a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x481800020000000000000000000000, 0x200000000000000000012786097e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2481e8a6f158cc93d24581e6868eb1da04f6b7daf4adc69dbf2b526b4e6fb4d70f9ae4a9685396ae1ee5b4e9691f244cd46fb4768aad2b351b27955b80d9188e4bc806a5f0c56a8ef05aabead525973e192de5b3c57bb82d23cebaa48d86937afed7f499e2ed3b5725f0d477b78f279129d5716caab912df25cd36d4293c86ad6033ad399b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x800000481000020000000000000000000000, 0x200000000000000000012486097ec00000000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x5350863d3bc41776a0a6fb559c24b4bbf10e7cb92767b55ce969772a12deae36c922b46494be9ae493499977d56ad2be1da744ed93e6b8f91b35c8a69c8d5a8ed401d66cc0680d0562e0b469e900e68b9a25df140fadf4f2a74592d2eeeb55bd175481cf9f56bb548006b32f54d9de6d825cb98a35b5683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x20000000481000020000000000000000000000, 0x200000000000000000092486097ec00000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xc69dfb792d9225bb4e2be4d2ee45f0db6817d9b89b2d0927f168b07911b6c96042a6ababe5c59638a08e06aafb3d1dac51ab2182c8562972955100426fcb7cbd22e7c72095aed6abda079aacc504634e06d125761073b64f00cb66a4f25a04cc680aa06d3a513fae1f173b78f27aa485d79adc8d59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x402000481000020000000000000000000000, 0x200000000000000002092486097ec00000000000000000000000000) :=
  ⟨k 4 4 6 4 7 0x11245b58ac55a54561f331a5c1aeb2e563⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x2000481000020000000000000000000000, 0x2000000000000000020d2486097ec00000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x40db7c8b6cb8d31a73f52acebf0be1b8423779b5b5287b372965d896344dbfe8bf8ebec11355c2dda3b8e6956e5a5472a61956157a5b23f1fd7c95556f6543acf2d623532059d239174ae8e8adcfb3470a654cd74986a57141a11cadaaf7ffb01348984d4bc6943f1d16bb68edce4a17d3ea749474bdcbba7f45c459af18e77aa8edcd2fd374b8531adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x481000020000000000000000000000, 0x200000000000000002092686097ec00000000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x18d7ae246559925ef7646469c86477ed75cc96c27434da626fb66b695982d352afd7911d7240b7eff1a2c22c470b9f6332c1699e74c866cd56ae40d4db906af44f8f87af225232e76a5e1354b2e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x1400181000020040000000000000000000, 0x200000000000000000000404047e400000000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x44b97b04b43b9101c8f6bcdcc8e392e94052c96536a988d19da440e62455224f705e2f1c0190cc681f49c663d115901a21df4bbaed4b7e1df1324a41043c9b75c56631da45c77ba2392b55d823d2ed663c5127e3401108e1cc36f8da8c3d50ee6596d49a1dc8bb50cb31b25d148b90c07b4f522e6573d22ed42380cc683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x8000420181000020040000000000000000000, 0x200000000000000000000504047e400000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xf5162adafe56ef4ae06f29e8d82fc72a14a50be4719167a3f553a1c976b6ad134b838caf209953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x8000400181000020050000000000000000000, 0x200000000000000000000506047e400000000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x17157e2449d8c0ee1ff2bc128f332429c0f8f10757866c71cc03b3dd4b03b83758272aa4759532de917f138bf22f87ec14497cc03a01da600771761fbbe057a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x8000400181000060040000000000000000000, 0x200000000000000000000506047e400000010000000000000000000) :=
  ⟨k 4 5 2 4 7 0x6b54bf9fb2398469b429eadd491c78e4ec0b384953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x8000400181000020040000000000000000000, 0x200000000000000000000506047e400040010000000000000000000) :=
  ⟨k 4 7 3 4 16 0x95a20b256282cd1c2669ab0ee85f544a8059f8d469d3ac528de68d20c29acd59a03449d689c4fd1532186512f4fd768f9b8ec2ed59b85f62ec99e60781ad471ed6e3439a0d17aee91da1dfde7d51f865bff61cd7a6d592f69bbd3c79b60bd56e4bf12de1a12e372b822b2a7a9a3b5e5492d46a95ee74a70e10849176ab0e6f774a9c82960311b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x400400181000020040000000000000000000, 0x200000000000000000800504047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x366a8fba83543ed07349a6ac7ed1d754b5aa7db395905371761ff827a5aed6ee54535bb950738cb7790a771cad7582714bcaa0ed61a136b6a66a1dfe6c9771aad3ae46aad5341ca7f3979d14d926dcc47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x20400181000020040000000000000000000, 0x200000000000000000840504047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3af9d4e934e94ec4f55e9948a1295351aa36ab68d093d1b6586e93c0ddc49e329be2ab6a7735b3143ad9204e36c9754824671639e03f78bb59b45eb3e3477cf4b8dba744e9c40244e49d1e16dc94386ebb732221a8dc6f65b893c84aff55a784904cc92649dabb799992e9925bb9508c066bbc51b55aae9e8924f4b31b69893ccf2fb05ce9b9ad073b233a6f147c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x400181000020040000000000000000000, 0x200000000000000000842504047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x54cf7c0a4634812f0e09ca6496875b666f24a8d49ad4c98a76e784e1e4d53c17aa0ed3af6be1ac5f8f880c99a35a9a0f16ad14fa5c70009d0136bfaf53140cf9510416d5b273385b29d52240066ea29435653fda4ba583f63983fa14c4b548022d87d66360bf1c35b406472494d92d47c755ad477ed7535a80fb55fdbae07d1b45f57eb51f0d07a362f1a61c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x8c00081000020040000000000000000000, 0x200000000000000000000404057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x21d553ba44774e2e13aa7544d4f1cda69264988bdf9f21363fbdb87b2d035d6d13928aec7b24ebf77b4f9ef146e339b05e495690ed5686ee26d13554649fa110d31ce5efd9a6dd206e91becedf7ab4aa78f2098b349b3b68992b8f09f6696098b789b45f8f92c2604cb9926dfed5e3468fb5999168b9332f8687fd66fd24a2b21b55dedde11e2504d46b9332adb24eb942de9f08bc27235ebf1ed4ec8e46afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0xc002810000200c0000000000000000000, 0x200000000000000000000c04057e400000000000000000000000000) :=
  ⟨k 4 4 2 3 6 0x12d29b3dea90608edbe0731e4979b6c878c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x100c00281000020040000000000000000000, 0x200000000000000000000c04057e400000080000000000000000000) :=
  ⟨k 4 5 2 4 8 0xe6c4670b9d60ce68f239f66c59e1dccb55b95e8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x4000c00281000020040000000000000000000, 0x200000000000000000010c04057e400000080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x35a88316def6e835da8dcc8ba1a0376adf74331b8bd660d76a0f35db05c4297e3046b82d4ec7735bbf0dc5da8dc0f993778ad868e5b9d852c06d549f65873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0xc00281000020040000000000000000000, 0x200000000000000000410c04057e400000080000000000000000000) :=
  ⟨k 4 7 3 4 14 0x396e55adae1e131cf4b92f7bd521db65b4b6a28dc6191cf8e5c9c5d99acd9aecc24ed0d92c73eccda6d5aedf5e20fdc6d1c87ec97732ff5f384e1199e0c337c91aada607f5a9937cf0704c69831df73245251ed6c92cfd314ec9d2717fa7d21cf0735e2f43ff7c1cee9672413052293c58ccff6ed0778accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0xc00081200020040000000000000000000, 0x200000000000000000000c04077e400000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1d71707fe286963d6a7a98dba3ba6434b69310f6b8f924f69435711b25d4696e3b5d3c86b536c896082f15ebf66ab6afc74b27aed8a24db7fd92d76eb17ca6f9bd3afea0f4b4dbbdd489bad7809039b5dbe76e62ec69c7326ec8aac38d0cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x200000c00081000020040000000000000000000, 0x200000000000000000000c04077e600000000000000000000000000) :=
  ⟨k 4 7 2 4 10 0x14d0592e8771eae2c13b4b17d0c3b5b5b5b9e0f8f44723b6c724fc6d8dad438cab2589b7bfb5c57a8e2fd4591455a837592fd429b563cc72bdf1340098e762896e309f6aabcc7204c877899189919cd16b1008a5e09da71375b0f12a4b10441b731cea1eafa5ba4133e7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0xc00081000020040000000000000000000, 0x200000000000000020000c04077e600000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x1db05c0fe73eeb359255a3e30e6d902e4b4470404c5497da59ae076df2d9dd0f375a4b04ed6a0e478cf9baa38bbdca2a3ba8ac39e97ead792f171c59a55e875afabe39678d7ea3dc6966ee6383cdab0541967cef20a8ca1cd867176cc74dd58ee8687ebe14d820e6d92cce41f3f18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x80005000810000a0040000000000000000000, 0x200000000000000000000484057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x306e2fe29983b48a69a9ea4ef1201d0b27e8b745b43e2c9383546a34c8a93ce76e9d4e0e9d4e1ffc5dc548c46cd017608249192726a8cc80342eb2272e5a599a315eaf147c5dfec96aa406080d17fd31ab6a64a82b2d4d7281400d0b31ae29547c5bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x5000810000a0040000000000000000000, 0x200000000000000000800484057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2916fa6dbfdee45be478bbf135774e2e2ecb6c16d467a8d2bf4c17a6085b6b9125fec72f4c924b49b7041c8b6c737fb1cbd3b8d8e543334e7f37b28467b09e7200680d548fef46a63c4192fa67bf158ed1a265ddf6a08e67b540d3ebe1a6d24897d2da691f34ab7cf9211f342dbf4f9fc99264791ec32f4da9a97a48a52c4f86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x10500081000020040000000000000000000, 0x200000000000000000000484057e400080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0xa354e24249272bc613413b5f1705d7f48ad53963c35371aae9ceff9bb4d16f9fc79931cede24619244760d6e54ed1679387837c997a09e599d01e36cb2aa14bbff93861378f9403c66a331a297dd35722e18a632a14d3bec0731c9d32b97b02ce249b232a116f31c9d6d351973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x502081000020040000000000000000000, 0x200000000000000000001484057e400080000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x26d8255aa74034c76f9d36de54e83c75fb223ad1ae459f32dae7f4cf7e222ec7688d049de4b699ea34ad565321696bf51b8cd4e4465800e63959b71f660734e719abe091982090b6e2ebe453304190070de4b36536091c166a3429cf36e7090a42449c710bc4a975da64dab922209ad3d4ad7726290fd8bfbe29d56aad71c56644e48cf6b73c1eda1f1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x500081000020240000000000000000000, 0x200000000000000000001484257e400080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2351bbcebc6494063458bf26916e471825ced4cb9da89c5c1ffbced456031dac4c299242fc5c1ffb500dc864572323e8022a52e11f080eab8e153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x500081000020050000000000000000000, 0x200000000000000000001484257e400080200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1db7c7dadcc59534cf6b628a9b2e1ffc719e1c5826d6f3394f1d465cc76f378e719ecd0ccf04b19ad4e6031cc5e8405f17b04f4ba65ec6e739b5dcf5dc391598c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x500081000020040000000000000000000, 0x200000000000000000001484257e400080210000000000000000000) :=
  ⟨k 4 7 3 5 12 0x292f7cf0b775a18ccaabadaa79c993ecdf78ab1a2d8bd8793447c598de3f56d8cce5b7c86597059eed63880ff8cf49f657be6391245654d537b5ebb8d05a97345bb47ae63b47b9f3d05d22dc25d68df277bd78e73b7b3432e614c938445b5545eb9a3c2f46eb78229de845ddbcab471c65d05cc59eadd619f46de48b29bc320de67cf9da6351ead09adc1ee63bd619361c5b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x110400081000020040000000000000000000, 0x200000000000000000000494057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b911b05f36d978a2600cdaa32238c974655d7a52bfc17c590ec7a5962759738e7c58c46cad025d3bbe92f9371b578cc46c56d4d936be5f19a271b62943c52f5f29c32b2c4ce4d3c4edf8db8270e2e37c6ca3c2b198ca6c118e25e2eef0dba7e2f4371bed378a3b1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x100402081000020040000000000000000000, 0x200000000000000000001494057e400000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x344b94d1e4778217375b77d7f7ebebdaeb4e14731a70e16f3a56cd971264bd16fd9b27e351e0d1629cb9c518ebfa293a0b6c152e75e1214f3275db988b2df6d27e8eed96df6f4d1650adc904c874358b92f118d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x1004000810000a0040000000000000000000, 0x200000000000000000001494257e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2265f1453a64e54a301d0b16dae6a6c510e123a25cd0f8491cb9c598c0681c19d96ea6e64cf0a45647c9a19018764191ec06b5f15f7e2880bccb25d05ccf6de48ea02f81a2bf28d81d0bc5e2cc704c469903b9670814db8474e14db2eb54248700c8765d2e6638e76a4ba2af3698b343bc91edcdab44af35d38d7636ae4340f5ffb390d6683311b65fb391c46a8cc6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x100400081001020040000000000000000000, 0x200000000000000000001494257e400080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x8fae2d6eb39a40afdda0ce06d970a06fa36120395a47f31c45bddb65c53663bae1304f468b6292a0cdb98fd53dd72a8a6716704cb9e24f6b733ca9229f654b853a52ffd8443b2931671cfb29b459b2c73e2e950b94664c37c529098b345b04beedd614dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x100400081000020040000000000000000000, 0x200000000000000000001494257e401080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2efb9c6255e598ce39d3382739a9315b95cc90425625d634c7255cb5abb13693cf2ca6bd2a82964ca9a34499c7363419c24a96431dd7a92ce8f16c77b678d5b8e29b2856289f55f2d0a78beb14b2664d58e76afb029d157d8b2775aed6bf12473a71cfd7cbb5f1c73dd171288b95aa0a42bb5a9906adb2473a8e6bb44bdd6c4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x422081000020040000000000000000000, 0x200000000000000000010494057e400000000000000000000000000) :=
  ⟨k 4 6 2 5 13 0x2960b800db5903f96201983089e4407fac52ab769c1634cb319aacf6fd1bbf97160f9e09d28b3725640fa38c890a9c17a85059142a35663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x10420081000020040000000000000000000, 0x200000000000000000010494257e400000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x89971c9d1abe5b136c8a00714a4cf36ddb3c4ebf35e19b269d400c468af46bc09d65ebb5ef364ef471c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x420081000020040000000000000000000, 0x200000000000000000011494257e400000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x7b5c0314bda7cb92896835c88c978faa89b14c298a9dabf5121535da4bc5a168cc65c25a5d1c17f5b00b936ef6bcdae4bb5ebb88d1a6a4d76f1583266301a59526bb42b05d1d37a9af4e0980e4793641500e39db201eabd5b77d3381e468853b18d62925018a74b30add0a4f14c981c722dd16c56ccc528af4538b36acc653512805bc8d1c1372604⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x20400081004020040000000000000000000, 0x200000000000000000010496057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4de3a9087b4df80b72a296bb7468c0d6bc76cf742f86652954a8a6056c4e36947ec31149a392e54954bace7303ca40293472bf9ca94f49b0922f1856c4cd6e8f2b05c51cd99dc6854254bbcdd605e54f39c5723d5c232686aaaa03d1b539309b75e816749e550dd2eca07a6747225188da6f9423c6eb2407a385550b474763acf8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x400081004020040000000000000000000, 0x200000000000000000012496057e400000000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x25c9bc5e4d5db85cd365f2e25479235a55e41d6a96afc580c94cf22c9649af727936c7e24daf35e294e4a75cd6f344f6bf506775a139d696feff63912f87292af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x20400081001120040000000000000000000, 0x200000000000000000010496057e404000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x26a2d9a31e2f5cf36dc26c5651b098324b45c2ea9c18b4e18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x30400081000120040000000000000000000, 0x200000000000000000010496057e405000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x4da24454e1d763498cbc4e11cbd3ca01928ed3eea1e988bbd8e6e3e0c2ca17e2639d0600f27674d1241d69d309b8b54675f93d58a173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x204000810001a0040000000000000000000, 0x200000000000000000011496057e405000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0xcbc27ba948d218a17c554f336559924f3c9acd6ee5cc8bdcd0bdbe5c8b9db17ca5abb73bfea178e13e1b13259efa79ed92e4cc0fb53b59e4524b9970cc2cd52e36f1c888603c6ab9136d01833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x20400081000120040000000000000000000, 0x200000000000000000011496057e405080000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x113473b3933e2ff7915946c7384d1a6d424dadce298e54b2e629901c9362eadb2f1c01d4dbafa5e98ddd89c532cc4d3be29a93772a635bed33d7e4157ef7467bb10cea3c533c13ed2660c54b13f2e5204f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x20400081000820040000000000000000000, 0x200000000000000000010496057e404100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xc9a2723971f6fd731f8125e459838aa5c0f558d7697da837db2b5caa526643181e46db7cf2bd68a5cc80784b337276a5962649d06715e473c4e48459678989b33afe91c3fa4dd49a9d9764fb5d48c60392f141839d518adb266b4b36914ec48ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x20400081000020040000000000000000000, 0x200000000000000000010496057e404900000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x32ab4c9f2599c5ed97200c96cbdab971af2ea80792293652e01e488346af35b2355a359d76b81fb3d99bdbc5a168b419c4ccc332b84f6be12945e64e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x4000400081200020040000000000000000000, 0x200000000000000000012496057e404000000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x35e6ea5daa42ad6a1aef69af3352fa9658a634e6f1485c976b54bb54854ed726496a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x4000400081000020040000000000000000000, 0x200000000000000000012496057e604000000000000000000000000) :=
  ⟨k 4 7 4 4 13 0xd061d38a26ca896cc72789c4fd3ca2e0d722a6a81fef3723b9314c506bada2c5555ba7ccf93635164aa6fb5d25cc6da5b4d56d57331cd8f26d9006e56e45198d49fa9d068477933f02eee9e2fad520c54c5f6cd76a1ed7f33110877fa33d9419d8c877b7126ed465c6dc1d54e1a8e4bc552ec9665b77261bdc6d74e62872493562b69be64cfe32a3a66b89852f232ca892ec683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x400081000020040000000000000000000, 0x200000000000000000412496057e404000000000000000000000000) :=
  ⟨k 4 6 4 5 12 0x2d62f72f6a65daf92f578b29b27a0fd2591da3ccc795926466bc4083b4dab8a8492789b5edb4ef8adc9c6d925974684c6212754887e11b9b4f145924dab61a9cbda4c6bf8715c971b646a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x4000810005a0000040000000000000000, 0x200000000000000000000404047e400000040000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1692de971b9f2e0a51e7ecd16ade41833b0c6e0f3326b99cd0cc984f0840276eba034e471c033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x4000810005a0000000000000000000000, 0x200000000000000000000404047e400000040040000000000000000) :=
  ⟨k 4 7 3 5 13 0xb3b35bb88c6f2db6f8a3e63706ddfb36dc8b2d60c1eeb5018b453d03b72d9d0d86615fe76bded12d85ff91a62924fad603463eb53c81a31d01dfef06858f3a522e9cd26e21df2c9b6a4f17a398a70d0530b0a44b63726d8977b9c33a56286e3de953835a165bd1fe8d639d21d9930690e12f94ec7ba29fef8c29d916c4bb7b7063389ba58f71a42c067b406d7067a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x40004000810004a0001000000000000000000, 0x200000000000000000000404047e400100040000000000000000000) :=
  ⟨k 4 7 3 5 10 0x5c92f918c85ad9cbf1ed20bce81132ca521825f45a4b966832d36aa2399df3a9b7fafbc316f51bb5d0bc67644cc14e2cde1ae6dfe6b71be96d359ab7f291ec6957fb1ad8adbfd69ad38329ec32c64bb89bb5f06d1edf6b798f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x4000810004a0001000000000000000000, 0x200000000000000000400404047e400100040000000000000000000) :=
  ⟨k 4 7 3 5 11 0x12a7771993beffb95911ed21b54c6ba45a8ef31c62ed772440ad5355d4b65c2d52bcdc6b5da49bc16276fba97c2e8d7e1995ee08a350bbcc71c15659066c3652a62e1cc539f69505ebc22663d5214f6abb12d6234a7e55a964bc7304594236d3e55e1783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x14000810004a0000000000000000000000, 0x200000000000000000000404047e400100041000000000000000000) :=
  ⟨k 4 5 2 4 9 0x14a7b6d5c6e37089364e0bcdd3c02f3208c06b5caa1724c9c7331a578d0f383f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x4000810004a0000004000000000000000, 0x200000000000000000000504047e400100041000000000000000000) :=
  ⟨k 4 6 2 4 11 0x65325bed2c5bcd3cc1110cbc5a343c3188f725cce69a9132647324eb2cf2da006b89a55caad0f371a6db2e1ae452bdc6f2a22783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x4000810004a0000000000000000000000, 0x200000000000000000000504047e400100041004000000000000000) :=
  ⟨k 4 7 4 5 12 0xb3b588aa3444f0b06eac5e0749f15e6a6afc004ccd5f905c8c291cf3267d37058e65796f72b0764799cd8be3b95615acd5bcd59638b5fb3b2f926a44cc988cd5fbc4d8be09867493f179934a0bcb6c1069c2440bce69cd0af9340c99568abcb2d6b85b1785e342bec912becadf7c385b04a5357e7234a2972a642cdc95e1971aec505655ca46bc1953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0xc00081000520000000000000000000000, 0x200000000000000000000404047e400080040000000000000000000) :=
  ⟨k 4 7 2 5 12 0x667f865c2b93768e258af447e749ac429e95fca98521c12231ad16d6d8c972c9fd7193a1497349ac46a603d198d3e51cead2c30481ecba290fd0f29c15a0d17fb85fa0463cc93ad5d4836a1c40f384b9825dcd249acfefb406d4ceb32b2c57be7b24dba2099d76447c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0xc01081000420000000000000000000000, 0x200000000000000000000404047e400180040000000000000000000) :=
  ⟨k 4 7 3 5 13 0x56d3c857051b44ba5c2f992ee9b5c625fa4afa14a5c0ad2854d36b175268c2904c15abee6cbaa8565cdf6b82a6a371b864abed3d3d4133c683956e15ec1fa295f202f419d1b303e02364c8d8a13e085cd46d1c67a4c51e3719d69c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0xc00081000420000800000000000000000, 0x200000000000000000000404147e400180040000000000000000000) :=
  ⟨k 4 6 2 4 10 0x78d43881e48dae0f012ad468ae2bf8b51a80af2a6d4ec6f0d82f85fd234419f311b8a7cda9f8d93a7c11324ba873991d64b0b9cc6d13ebde7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x10000c00081000420000000000000000000000, 0x200000000000000000000404147e400180040800000000000000000) :=
  ⟨k 4 7 3 4 13 0x6644f51bb5d390ce972bb24c767b7eb0525dbed8e433b265b43313e2c8f36e6036cf11a4bb55b28668b64f0d9744cb23dec9b9db344b6b772ccc9822cd61e100f62b9d9dedfa512f25ce17bbada1c1a5d33db0cc92c4d683cf16cb85bf5df6c13649d6c20647d458988c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0xc00081000420000000000000000000000, 0x200000000000000001000404147e400180040800000000000000000) :=
  ⟨k 4 7 2 5 12 0x1f6b50af7dad41ade6e93c71981f6436bed6a313b2b1a2086586ecd2688767f189f8c13033a466b68f78e71971e660b829160fb225e11c9194380cb9bedfa82e747b447c3de7034ef24a924b896fc11a44f38d75dad4d872363235d86fc1180df3b724b97382c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x8400181000420000000000000000000000, 0x200000000000000000000484047e400080040000000000000000000) :=
  ⟨k 4 7 2 5 11 0x35b21ce4313571c08273b72bef7a403194dc7ffd0ab94db2607e4b501ca699754d066b536f973a38ec690d76c642b03a0e280956e9210311b2b89da45d5231d13a5c2a232b285ec4d4b6a2a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x8000400181000620000000000000000000000, 0x200000000000000000000c84047e400080040000000000000000000) :=
  ⟨k 4 4 2 4 10 0x18dbff63030c9bbad1d7ce870648e1814⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x8000400181000420008000000000000000000, 0x200000000000000000000c84047e400280040000000000000000000) :=
  ⟨k 4 5 2 4 6 0x8b42f904ae715b7598ecf2e7061908cd6ad71cec124683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x8000400181000420000000000000000000000, 0x200000000000000000000c84047e400280048000000000000000000) :=
  ⟨k 4 7 3 5 12 0x16f487b477a7970e2a853a89f6aa23a8294cecb79a27b9314d815b69b45c2d82850114c53edbeccc969ba5e23a765c4d0a3935e72b4774b039af92bd04a1a8c4b59b95807347752ff807a6a391b8d53da82982bdc8940c9bac9c12dcc2f123208fc72955be3a1ad58cf5123d825b3c4d79e93ec91662609975370663d520538cd8de6966bbd97995e706ea2588c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x600181000420000000000000000000000, 0x200000000000000000800c84047e400080040000000000000000000) :=
  ⟨k 4 5 2 4 8 0x10d2571b1cf122454d86b376bdcb51d23791363800665b60947d2f1c71a2411165c23cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x400181000420000000000000000000000, 0x200000000000000000800ca4047e400080040000000000000000000) :=
  ⟨k 4 7 2 4 12 0x4375685f04e9707cfc7192a4399e0ed61cc96dbb04f069d1d31c95b5ffda1e6347cdc74bb465e977928fed23b5e31e21c12233ee9b44e07cbc8fdabca0c398334dbe2cb82c4f4b8e5c00c196d73edf9b76976d9039a0ccba52af5fd6bc79a4d13e42f751a8079f8d46d4c5696d06f75de6d2d4f8691732000cd0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x500081001420000000000000000000000, 0x200000000000000000000484057e400080040000000000000000000) :=
  ⟨k 4 6 3 4 11 0xb586e891796dcecf1e4bd7188d33b2ae49778ec9925724bb8da39bf2db9b4c26b7089d0cb6f1e5ca509a1368b993455198dd864c34653da2e65fd859deae36973b2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x400081001420000000000000000000000, 0x200000000000000000000494057e400080040000000000000000000) :=
  ⟨k 4 7 4 5 15 0x197c704e18f6aba8cc82b743249b8529301e28515e955e0f7b6664618e6abe52e6f34354e16135abf164952e4301e2b34ebf271a07ca31a8d1c5a3dcef09a4fbaaf949ccc6903045a6dc3c99c3b5b4a4dc9dd53f1b8e76916505e4bc9aa7b48b46ff03c2bda2df67a3619ed50e232341790f6cff2c0794835af14b6f8c76d8d51a7ca80c322cc7aa4ec89667c56180eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x100402081000420000000000000000000000, 0x200000000000000000000484057e401080040000000000000000000) :=
  ⟨k 4 6 2 5 10 0xf23c5bf022b5ff7a244c95a8891cd174f04c87cb04d3f2d92578e377b11b6bfc663592dd0ad118f33188d0be078b05f02e60bdd6f715daf1c82c2b01adcba33b57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x402081004420000000000000000000000, 0x200000000000000000010484057e401080040000000000000000000) :=
  ⟨k 4 6 2 5 9 0x7b5052f0cb92ad4caa5b9eebc68b99c2c9ff2bbdf09d9d2a9d38a59572aa49deea078a43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x402081000520000000000000000000000, 0x200000000000000000010484057e405080040000000000000000000) :=
  ⟨k 4 7 2 5 11 0x56a510a5e18268e544512f1a617046dcc2596cb8006dd76906ee3b1e99d293990c20d6b97da1c7db753b419b10c62b50663bc5a65c73874ad720cc463ce76a970488f66a910fba6e18cd6ddf4cf75acd066834a862b87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x502081000420000000000000000000000, 0x200000000000000000010484057e405180040000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2f2a74e3859aa4f3d008d1182a410a5821b44644c2ba52eea5c46169b686fb65265a56792ce8d6aa3cd93a3ec8f136b77de7d9226159ed323c96e138f35db5cde5e6ef7137198d7435c8f30b71b0331be4c8674a05d864a7716953b831a97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x402081000420000000000000000000000, 0x200000000000000000010494057e405180040000000000000000000) :=
  ⟨k 4 7 3 4 11 0x42a4f9b89d11e524c4b09a21c6e118c07c34e8072bdf689ea403c56640f242267b64bc16159a89efb549e171ce950e08d07371a0dd2bb4f2406e38608d08b8e68f8581c86db6945b679bfdf26cb6271e6880d4e29d140695ca787994eee08ba03551cf98e4511e33468e14f65dec6bc295d3c72976bd908c7998d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x1000000400081000420200000000000000000000, 0x200000000000000000000484257e401080040000000000000000000) :=
  ⟨k 4 6 3 4 9 0x6f28459619a6f20324cd5b8c13382ec2e6897670d221178a59b3ca2e4ed67a149da58eca45a16e37dae1035783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x400081000420200000000000000000000, 0x200000000000000100000484257e401080040000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1ed2ccc96a73d2a738975b65cf636eb61e8e05298d0bf79d2913a52e3578324ff7c6e49b2d73caca1595319826eb7a3e5b014d963361069cccdd65ce5ba0a68a43ff2e875be54a80dcc5d673473ed439d31d6d339f2eb36db2c19b8cb9a3b26d344be49b66335a2df9b56f6ac8865c28791781aed35bcd96e31b7444fb6e8897991389bb5ce99283339950d94e823a5ce32836af0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x4000400081000420010000000000000000000, 0x200000000000000000000484257e401080240000000000000000000) :=
  ⟨k 4 7 3 5 13 0x51b534476b6983c12ec77b1e342efbaa34c28e94b77a3061ed821e69b98cf223522114f5bbc0ed7c6fb5a9e1281227c72a8635abfe9110c18bcd96550f524735dab5db322659d1736fba93a9ae7d38ed32d6b8a033153a520c99aed07c7f7a8db0e3f4dae9f19ad21fafca94f79910c79b568444ac726352899996092208dda64386ef06743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x400081000420010000000000000000000, 0x200000000000000000400484257e401080240000000000000000000) :=
  ⟨k 4 6 3 4 11 0x173844a14a17a92963bd892625b8d1af794e6e209b2de259a548ce88e5aee3364d4774a971d298d6ba582ea91198d31b2e4d766d3a18ac6528475422783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x600081000420000000000000000000000, 0x200000000000000000000484257e401080250000000000000000000) :=
  ⟨k 4 5 2 4 10 0xe5f267702371a54cb23de153e916f7165b56bb795866ae3ba5c88f46435a8cb29ab7833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x400081200420000000000000000000000, 0x2000000000000000000004a4257e401080250000000000000000000) :=
  ⟨k 4 6 3 4 12 0x2f6f9761936b8a374fa4f2f5cb27d9def85c91043b8270f26d7146534cb5afb2d7b8fb6965b9f4cce6583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x400081000420000000000000000000000, 0x2000000000000000000004a4257e601080250000000000000000000) :=
  ⟨k 4 7 3 4 11 0xd0608d066032f1c6d15fa975da2b44b418ad6104afedd1063cdd5c5d78da9e2837754065a579341b99711e78946b7dcdbeef9382ee3c1c31caf7cee634c92b2cf116ee55e679be21eb495e8c96e6a518ec67b1411a01e6b943ca864b4c1365cc819d29374bfe9451e6453a23bafc663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x400400081005020000000000000000000000, 0x200000000000000000000404047e400400040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x393c9c3b891a2d5bc2fe4993fcade734898921bc8fabe50be542864fc65bd28dade168a42f5e2d64dbd5fe7373044c15bf124db93893d1c6d00eab4c3b83005b9270bdae95abba4c69444b9c6fa444c484c5196d21927bbb1e34dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x400400181004020000000000000000000000, 0x200000000000000000000404047e401400040000000000000000000) :=
  ⟨k 4 6 3 4 11 0xda57aa85e1de49031da63c6e116fa726910e6e364dbd19339caed1cb5786655f8d260f3e592ebb6df64ce1e164b8dc2f75a8b52be90573ccc6e960dabc4c9c4353a64f1668fc093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x400400081004020010000000000000000000, 0x200000000000000000000404057e401400040000000000000000000) :=
  ⟨k 4 7 3 5 14 0x749163a9a6637e6660d3c50cc36897227f3018474f95421b94e512e4cf278403c4e56cb56f22d39aa6d30e654bb27bf8d126738adc6cbe5c8b4694fdd3e4c8b9be4dca2231893955cff7352e7114ef99aedca22860e5a98f0c785e0ed42fc38d3621649b11f534bb91e44d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x400400081004020000000000000000000000, 0x200000000000000000000404057e401400050000000000000000000) :=
  ⟨k 4 7 3 5 13 0x19b463f734ce407815d7073adcd6c3371bfcd6b4606b0b9a030ac36917b7d35d95af2a00f07c94e677c0a4e468708b8e5ab1240d1ca90c369371211d768570eb2630a2d795be740b7c50a61b749f6d0e36977e6f1571f52644c46e0ee70248d36ad8b5db390bdaf1e753628c855d641718234283c22d90d03cd16b4275922137d080e15e8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x4000810040a0000004000000000000000, 0x200000000000000000040404047e400400040000000000000000000) :=
  ⟨k 4 7 2 5 13 0x27227a5a9abce46d4fb5c19336e6dc3cd146d168cf52b12f856d58f3954235e1b5d38760c45198c96497fd7a537c66aa034b7196d55442b51bab00e65ccb6b82194d122568b35c974b9af471342f4a38d327a0ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x400081004020010004000000000000000, 0x200000000000000000040404047e400480040000000000000000000) :=
  ⟨k 4 7 2 4 13 0x75b8b579a5304e4abbae1e29f90d1e6d1193486d70bf460304916634da2dca9c580d23e06d4d1a77b549a362c87bc76e1102f0fe83ccc94c743c19731da47846a6fa57582facff75aed58b0763dc60e7f4674e34dba136e8ba7a355387d2cc6e26b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x10400081004020000004000000000000000, 0x200000000000000000040404047e400480050000000000000000000) :=
  ⟨k 4 6 4 5 10 0x3d2e9bbd80b32a6669b8272bc09cd0534f6d0d49868ba7c58a9570a5375268dd213baa10028e867b583d331b2a9d6bce40a3433d314a75af3ba4ab166e9f129de51f28ab2a6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x402081004020000004000000000000000, 0x200000000000000000041404047e400480050000000000000000000) :=
  ⟨k 4 7 2 5 13 0x3cd5cbd335a05fc3738db0ccb7ab5d282308235cecb8369b7c27fbd329e824b7694866a461e3d08b548e72ac5988d8cd37a1b4d96f0cdb7fdd2dc68b539a968b40ec4c196d862d654d7696df1fdf19dda1787781e831853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x400081004020000004000000000000000, 0x200000000000000000041404247e400480050000000000000000000) :=
  ⟨k 4 6 4 4 13 0x1d9a5a276b5d7c7134ab2a65b6f688f3893062cc29a2d2e1d6f9e013384c03a6add5082dca9e725e96fcab9565bdb6013d197d6ee3cca69d7434da24ddf1459da5af0a6a4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x400000000400081004020001000040000000000000, 0x200000000000000000040404047e400400040004000000000000000) :=
  ⟨k 4 6 2 4 12 0x1aec9ea47dbf5ca6385a3927c6006c44a2af35bce87cb8b0c5bf2c9667126fb4c108485329da5131d4df2f8323ead6c454d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x400081004020001000040000000000000, 0x200000000000040000040404047e400400040004000000000000000) :=
  ⟨k 4 7 3 4 13 0x1ca55c53ca47bd148e7166fce5708147272926316bb6eb98e3ff3e72fc2dc46f16e39ae1214cadc6f1f7fd9a71970268be31c97092a65212140ac7253b149377a7534c157a1892d3c4607253bacbd31498e614de52f4f2bc4b17536b2632ae14a180cd42f21a67e229dbf7acbd3a9b1b4b77a42afc5436272be78499c29b931cca676f1172ff7cc01d650814c4dc814e522130c725e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x400081004020001000000000000000000, 0x200000000000000000040404047e400400040004040000000000000) :=
  ⟨k 4 7 3 5 12 0x8568a7bd425e574222cd0786725b77e11ab0a7a35e91344f7529fca4ab0ae8654c46a5177b5fdbbcfa403ccc6e02f9a918e47254faeb3cb34c11e6630dac79735db8b83ff1b648b571b71c97b372ba1096b5e14ff2f4720b325a24e503b14d50ca9f295fde8b9c2e51b42497cabdca7bd453d5bc8925cd50ca7ae42217f99dc09391ff3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x400081004120000000000000000000000, 0x200000000000000000040404047e400400041004000000000000000) :=
  ⟨k 4 7 3 5 15 0x19294256270c66c9d66fb473add4ff5e0df2a713d2975ded1cf3374a8d39ea40ba5352f41af3425b1724ab5280404eb332653d62fadd9756973c66c34511b090a613c0eec6daff29cda62992c6f4ac4b5cb36a94498f1b73cc2becf1193bdb097270340ea58970963c0995216ad7baee26b8ae1baad959aff3541ee17853e22a46d0be4b01a0442f9432fd916ee5df8259cd2a725fcf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x400081004020410000000000000000000, 0x200000000000000000040404047e400500041004000000000000000) :=
  ⟨k 4 6 3 4 12 0x2d3c4e0af1c8d7dafa9b56e0d6a48e0c9fcc63ab53439d53b10c94cf490023b83867ca6a04fe2df350ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x400081004020400001000000000000000, 0x200000000000000000040404047e400500051004000000000000000) :=
  ⟨k 4 5 2 3 8 0x1aa49b5407aa47f3485e34c495ea5dd34abe75354f75c3c49ab876252e69c5433⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x400081004020400010000000000000000, 0x200000000000000000040404047e400500051005000000000000000) :=
  ⟨k 4 6 2 5 10 0x25ac46b25ca4afa192f5d25b58b626cb4aa58a68491137e65b5f90b4d2b5936cd2fc08d80dd2c5c92e79ac5467fd411806c5a5847483a31843e49843b71b626fc74cd715df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x400081004020400000000000000000000, 0x200000000000000000040404047e400500051015000000000000000) :=
  ⟨k 4 7 3 5 14 0x312befbca5c6ecd6a15ed9ba5e9579e1329c1356b4143f1d2e50934520e896fe6926e53f7972d2e26a2b867c95ef4b35bedd2c1d6473ccf96e9f45c9a7c374b52ef995794d15924bf0fca5bf7624a5ebf0d0ff92dca319728734c96c5729caa9ac59676fb896538de29ad8b99c92e60e69c2d8ae1993f72ba126fd1ac4c4b9e6b62be7a58135ccde8a44f1c01de917014752455be966b8ae19993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x400081004020010000000000000000000, 0x200000000000000000040404047e400500441004000000000000000) :=
  ⟨k 4 7 3 4 11 0x2942a6856482b59e5210a921ce531b6c4a27a97dae1b9d2cd6a9c2565b9c96b3ca5ed22091bbd2cd7d9166b3ca513fe653dc3f66e52868d1c8987d4d328ec597386639d6f6c74b9e899a90766fc3e87170ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x4000810040a0000000000000000000000, 0x200000000000000000040404047e400500451004000000000000000) :=
  ⟨k 4 2 2 5 2 0xd9b44⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x400081006020000000000000000000000, 0x200000000000000000040404047e400580451004000000000000000) :=
  ⟨k 4 6 2 4 11 0x42dcab5aa79305b8ed2ad49a11295b6dbead74c33eeea59a8171e61664e16f5f84caf37e1e4c12c83b6b4d483a3ce1999325ec543752f9925aa42af2989743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x400081004020080000000000000000000, 0x200000000000000000040404047e402580451004000000000000000) :=
  ⟨k 4 4 3 4 7 0xd6df726c17a2d52c9ba17a2d52cc7e7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x400281004020002000000000000000000, 0x200000000000000000040404047e4025804d1004000000000000000) :=
  ⟨k 4 6 3 5 10 0x2b6a2e5335ae5ca362d73dd229930205715bab0a3cd355bddf28092fc17d6dc21e19394e5ee48cd0c4b02456eb52934e19eedbeec9fe6b3a532096adfe744f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x400081004020002000000000000000000, 0x200000000000000000040404067e4025804d1004000000000000000) :=
  ⟨k 4 7 3 4 11 0x17b6bf299bd2b343bee8aa4095115cad1755b940329b8d8ad92e9a1cd3be7c34930f013fcc46ff289e97e354d1328f9021add65328d2b4afe3c338acd78ffc74d13d2e54d683edd7ab64d1331af974e16dd863baca71348689e64cacd7866b408dc5a9abe715ba907df394d93fcdf395c4bf944f4bf1e6d7ef41e97dc46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x400081004020000000000000000000000, 0x200000000000000000040404047e4025804d3004000000000000000) :=
  ⟨k 4 6 4 5 9 0x1d685e8b97c338be578f44d2e26b0d5b8303d1eb6a2d8bfcbae39d86565cdd34de83a6fb936a398cb823⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0xc00081200020004000000000000000000, 0x200000000000000000000404047e404400040000000000000000000) :=
  ⟨k 4 6 3 5 8 0x14aa973ad335b6b5c9bcdf103918f762f80748a62a54c9712150b509c1774ecbd7a035c28a9c51ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0xc00081000120004000000000000000000, 0x200000000000000000000404047e604400040000000000000000000) :=
  ⟨k 4 6 3 4 12 0x25f285ff0eba2d167079720efb78b15157effdf4b11ce4c7fac83b6619b0e121c15f39e439a2f9c3934d0b9c8d5031e8b1c9e9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0xc00081000020004000000000000000000, 0x200000000000000000000404047e604500040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x59a8710b5c0814ccd9357905de298b3d3b55c3ee37b9e1cc9f30cb5383c86b2d0ae15e6e3f19d359a734282ba243997385a55fc6aa7df2bebcea9d6fe0b98133ca08eebb42bf02e7b92e78c47834bbf843d87031daaba483cdb7dd86e4d36f64c6f886707af761a844cc09b6da3aed5e6736d90cd86238b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x40000400181000020004000000000000000000, 0x200000000000000000000484047e404400040000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3573b66ebb2471d6b932b9dbc355b65eef65b95f029daad29bfde29b2e5fb453bda6ab6530dc09993956bf1629b662ba9092f988dd6b928bea40becd15fe77c8a7a3eca170485763594c762abc420133aaa433a56531d9d136dabc5ec16a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x400181000020004000000000000000000, 0x200000000000000004000484047e404400040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4b6aba2489c66c732dcaf85d3d5abdcafa189166029a05e6bd109e27262fbd9ae43a9af05453b51eadafef1e4384af2818d866435b9494f9f346986794d192c1f88a9be54f1208d56aed31b0db689772033a1a65d43030091ce851c2586204992d5da67e251aed61d0e69df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x400081001020004000000000000000000, 0x200000000000000000000484057e404400040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x11355e6877c5fa34ef311791761beb059c4d5a8c86df729ba580c86910c719d54eb8bd106468b6f82cec6d4e315d3c0ee9228bf969289301c0d53e935663baf5321668537da53d91d7f78b86f05ecd93d0e3327ccf1624cc7a83d31414f8a1bb57831ce9175ee24ba759a21375d4dd65362f3cdded7cd31676b94eb34f8b866c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x10400081000020004000000000000000000, 0x200000000000000000000484057e405400040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6da27ccf2640e4a9c50471902715c20388d593745b606fe3a6298a95314c82a4504f1592c372ce929cc6d5c73058ae5431a414f678e4568a034f338802356e374825a9c5f883e38a915b01ccb9a8dc82817c66d5f3222c2812696e3d0eb5e63f0221f034382475af4a12147a598f060a534f204e2b8514098ad9763d29a433c87382d0b8495296ebbe6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x402081000020004000000000000000000, 0x200000000000000000001484057e405400040000000000000000000) :=
  ⟨k 4 7 3 5 16 0x10b0d2a0d70957c91efc5b0d52a1e0a9f217c0f8b46a9ca87902624f0639fa53dff50f26769dcdbe0a4930115a5da4d6f1634d153bf82543b6d2bd8934dbe0290331dd6b3706cd022053a171973c56d59e42f2641f06a90ce8049c7076b560cc36a9c87594e2576925410c82e6bae61bb5f8cdb363dac98c290b6cc33bac1225ce8e361f0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x400081000020004000000000000000000, 0x200000000000000000001484257e405400040000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa5c11c59aebb4dd6199531cb9d86a8e3b80d139883f15d64b600bb30f205c978e94230da638ad7682813d2f07233c954aad38a0d76e9b688d66e022e6381f2499c58a94f4c622efc024df31dceb6c897e22ae3943e29f2dd087c57b18e4a7e3943d86393a567883b6e36ac72741cb57592a783d4b5e75d0c522a25ca9ddf9b62acbb8c17d2635da5cf07091d76b8cea398d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x400400181000020400000000000000000000, 0x200000000000000000000404047e404400044000000000000000000) :=
  ⟨k 4 7 3 5 10 0x529d7948116be3ca830152db3cae3da6a729e19560877056f6a26d8d673415ad978b0ee917b6fc4b50582d98601352fc6eb72f2da8354a1e499ac80ee6336b16a381d2b1729d30b9ce51133cfeed5c2b6ae94a6a274f6b52ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x400181000020400000040000000000000, 0x200000000000000000040404047e404400044000000000000000000) :=
  ⟨k 4 7 3 5 10 0x89acca6e53915ad96064dd5bc1bc722b8dab7f12a588eb1cba4c7c2698ade28ae862b4c12de2e016f3a50cd7c62635bce8cb03c66eb648c45644d131df1c5bfd92ff79f5ce4ef5e7031c31dd1804bffad96cf16f71fe7e9c1d78cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x400181000020400000000000000000000, 0x200000000000000000040404047e404400044000040000000000000) :=
  ⟨k 4 7 3 4 12 0x30df3db215ad18d76e0393b5ee54660ebe49970a2be4bb4b52cdf1ee48f6137599ac978b3b54f0ed937400c6df3f7ad67598dc2c3580994dbbfd4d5e64b43b78b278c6cb30d7409c66334346811179ad663468ecabcd87b99bd68ef39bcc29b6599009e2d461bab8d5acc715c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0xc00081100020400000000000000000000, 0x200000000000000000000404057e404400044000000000000000000) :=
  ⟨k 4 6 2 5 10 0xd541a794d43b530439832a0a961ccb68e7eb70d4cabc4d0c3ec7106c3c77932ef5daf02fc3c5ae76a1522d4151df41f359bc4419660f519a5af32ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x402081100020400000000000000000000, 0x200000000000000000000484057e404400044000000000000000000) :=
  ⟨k 4 7 2 5 14 0x12902f935065374818eb6490270ab0e68d2defd0e4b409e964dd23fe47c69830498ed6bcb6a28306695ae5e6a1e28cbaccd6b9a3872d6d1e4b5883cce88c068af5d864375af5ca6dd7e2f4a0f1223019a880238f87a9a38b014bc82d3d4a175610974ae09cba027593ee80b25ff1625ea3b2db6d1fbbd0d12e444fb04a734f32b6635d6d03a8b9aa483024d723eb0f4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x10400081100020400000000000000000000, 0x200000000000000000000484257e404400044000000000000000000) :=
  ⟨k 4 7 3 4 11 0x32c700f89da6a1f139aa78bc494d0190eb37dcf6c9ea902744f8f23e95f1cd142acff487049910c7e1476ddafd136dba19d2dabf004d85d68d9712e5371bdb760b42c56c578953c734bc2e9d3c6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x4000400081100020400040000000000000000, 0x200000000000000000001484257e404400044000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3565253fea3ad733dd867302a73bd704b936e2bc489ceac6f133bb012ea5258a7456e3ff684869de659ba1df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x4000400081100020600000000000000000000, 0x200000000000000000001484257e404400044040000000000000000) :=
  ⟨k 4 5 2 4 10 0x6cdce69e877165f66ad3449303ac7ce4f249fcf46e7706291109b665a254f29ae3211cef383⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x40004000811000a0400000000000000000000, 0x200000000000000000001484257e404400244040000000000000000) :=
  ⟨k 4 6 2 3 13 0x43a9a3df3a9b5349b6655348fa43b2bd7cd95e6eb6be74b8796ed2c9f653dd3cc9ebdf2d25ffc08771c08252f365d270cf46a9d187910fbaa70f60bced3aa5de54f2210cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x4000400081100020400000000000000000000, 0x200000000000000000001484257e404480244040000000000000000) :=
  ⟨k 4 7 4 5 11 0x726f3acea6ef073729121d709f0736ff1109331e0deabee736fb95623c9b844ff3efab6f2c35e6873488ed6837fa323ac9632b48af36d7096b84fb549dfe219997b349ff0939a49b9a433d2c736bbdcebaca8ef998c9785f7b9a4ffd9a5b73875c33baeaf712f2b85df332c8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x80000400081100020400000000000000000000, 0x200000000000000000401484257e404400044000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1890ff89299c4a0a6fa4499274c8d4dc759c273a8e1ee6f7b0dcc8e321c213b937fb73b03192a575991b843ad3b92f0e36e2897d2eb2d4cd44be170dc63b5ce434ae4b9cc625d75a3fbbae46cb4cf4eee36123ead02b6ac1e832719035a57a8f87bac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x400081100020400000000000000000000, 0x200000000000000008401484257e404400044000000000000000000) :=
  ⟨k 4 7 3 5 13 0x8b626c8ea6aae9f7c8679b6d3fb4f47291fc4f82835d8f7b8878a53ba88aecb0da2db938b23b2bfdf24f998e868714ecb5862b7efe2650e20c7304a345a3405d79657c7a603418d7913091b4ab8dba33e69cf720ce22da63be257890daa32182a5cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x5000810000a0400000000000000000000, 0x200000000000000000000404057e504400044000000000000000000) :=
  ⟨k 4 6 2 4 8 0x1ad1a45d3ae60f222f7522af8bdca7744cf4ad4e3953e567b728019e234c68316e91e31df21ca8eff7e9b1ec5647b71893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x500081000021400000000000000000000, 0x200000000000000000000404057e504480044000000000000000000) :=
  ⟨k 4 6 3 5 9 0x636ea0e741dba4c4fd2b4d1a6b619f1795c64f287bcdb3d69e9207535ebf16c5fa62a1bc0dbe6390e4aa8d0b9ac83a1921fa1116af206dcf4923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x500081000020420000000000000000000, 0x200000000000000000000404057e504481044000000000000000000) :=
  ⟨k 4 6 2 5 12 0x222dfe491ef46937e2f4259b958ab531765caaf20f235cf150de859738edd1ba5cd61b4ce65272def550c0624c125aecdbb92d738938e2274c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x500081000020400000000000000000000, 0x200000000000000000000404057e504481064000000000000000000) :=
  ⟨k 4 7 3 5 11 0xa9b81b2f008d2bb32b6214dc0dee449276a715b2dcbc46801aeb26491dc6d2f7279764d33286f592cfdf361b7dc7ba59f32197acd861b6b37cd132dd2018b4b29a64acdf3558644dcbd889b75901e962ac78032f598ab531e02b2d4e983c491c1ae85d66f9cd3fc8032c73683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x408081000120400000000000000000000, 0x200000000000000000000414057e504400044000000000000000000) :=
  ⟨k 3 2 3 3 3 0x8897e2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x400081000120400000000000000000000, 0x200000000000000000000414857e504400044000000000000000000) :=
  ⟨k 4 7 3 5 15 0x349df8e564fd23970c967c96694e1658635caad795b2d144b8ad86192159725bedcacb28a2b6ebc34189ead423173222db9ad0eb3db1cc6b11a5992f28098e49be5b648091485a2bd14ec4d2e6b7182c1d6a168c1c6f4502f35e9775ecd1af4c1c470942377e39d153cddd375d5c0c09a2d3261e1f713a58a439c1e38830cc9e93503d335a05c6a860f562204ad96034cb3ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x400081000020400000000000000000000, 0x200000000000000000000414057e504500044000000000000000000) :=
  ⟨k 4 7 3 5 11 0x64d556c8571411e67648e04e04150199395b896cd1de98cef9e25111ba66809a16c365d6e6911910edd6e232b667aa01df2e74a58538d25b8599354d372a3a4aa901e06ccc5456482b1ce16c38e6e366fe1a77c00aef253fb4e1ef54e88b1513c91d783242c06ab073a3a64b8083a0e4999c8d0e45e393a1cd2240d0bbe1930d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x400081000020000004000000000000000, 0x200000000000000000000404047e404400444000000000000000000) :=
  ⟨k 4 7 4 5 13 0xdd1ad7a62b50e55bad62d9b92709c670844ea2a0bcd267a96359279473fcb3cdd84bf43950d78929ae70ac09d0c57a4381237e540c2f15ec00bcc68a79a06331dacd5397083a7dbde7482f42663250bc79edd96996905e84d06a4d8681e02d08c76a97c4d879bc01d614effaf402ec7d045cbe89c37fc81710dcd944e049af8b7db61698698ff5863e5e2a3bd32884118b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x4400400081000020000000000000000000000, 0x200000000000000000000404047e404400444004000000000000000) :=
  ⟨k 4 6 3 4 11 0x54d2235477c06378105ad8b36d7106b336c7329b8487e4eb35acc6ca9b70fbeeff70bc29ad6534a6d53926a4f959885ecbf36202d5f3e499791fcc46534eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x400400081000020000000000000000000000, 0x200000000000000000400404047e404400444004000000000000000) :=
  ⟨k 4 7 4 5 11 0x7e5a694db3c5b6391af5c8678329a2d9550f0ce49ca486a9268b5badf76663994e1619baf8a70949865c9ad64972f3de8841d72e85c5b67b48b972b1a81bc07234d8b866d5876dd632e453e084f1d8b6ac6b7dcff2eb5cec4d5aa85f8384e570a022d6437972b71ae4d8af9c259bb531f200bc258fc0d524d56e52d70ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x400081000120000000000000000000000, 0x200000000000000000040404047e404400444004000000000000000) :=
  ⟨k 4 7 3 4 13 0x2123cccf5f0b509412980dda2d5964db148a5794315167091e333e533a03ab2c063924f56d9326cc6ca53299ed6aea4190bd293971a7166f9eb417eb33192d70c417867a929a9395a6e191e0734a0270b5abe1f473ae19c560aad5ef0a13a1b6708c98215f32bde868a871660980af40790087ab7c01ac2b0c85e840270cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x400081000020000010000000000000000, 0x200000000000000000040404047e404500444004000000000000000) :=
  ⟨k 4 7 4 4 12 0x15b40ecc84d0439d2d7f9cacc80f95c982977f144f970364b68bf7083794ccf9e09fa13088633a066e920feb0ced9257a553c1a63526043a86715e670f195add6b280f66ef7c1aad527c9162d77cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x400081100020000000000000000000000, 0x200000000000000000040404047e404500444014000000000000000) :=
  ⟨k 4 6 3 4 10 0xc7b1dfc66729a57c31ec77710cfab426e52beed26fc5f658f282905335a095d56dad9ad095c32785ae6fb89fc0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x500081000020000000000000000000000, 0x200000000000000000040404047e504500444014000000000000000) :=
  ⟨k 4 6 5 5 10 0x4a70a8841f45b20d6ed667ca3f2289e661b936a3aac3726ca5eb320ec824812490ce0b8aec6c26f9c32137de19acd16ed3d4c330bd9a51ab92366c80243382f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x400081000020000000000000000000000, 0x200000000000000000040414047e504500444014000000000000000) :=
  ⟨k 4 7 4 5 12 0x283745b94e4f6b6cbddba5a9a3df3f4eb3290cf327342b936f290c8becbf4916cce6626ee33be72491ca579c78137e729befd99a93c231deef7dd4b55a74c2f29c57bb6538594c56efb144f922b75d8066033279b456bf762cc88b3c7814d16c8d79e6766c8eb8a5b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x400008181004020000000000000000000000, 0x200000000000000000000444047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xe379b883ae229a447adc69d38d7ac8b1205f273531ce5796349aed439e5d1a23e675935ebe188d92fe4075dabb7e9a2d5d160b27edb62eb957242db678aff2c8994d1a68309a34551264449a4471ac096fd72261e61bc52ae45d3a1b0986caa45bee87ea892a7e3b1a6a27564931a70de9c723402edd3f8226896ad12d4550a68d54a846892a759f1e0d56da7da956ff7e1c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x400800181004020000000000000000000000, 0x200000000000000000000444847e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xe5e55e64b52815a2dc0fcd0affa9222739e6f95899a6d0ee0b45b9375c82bdcb0aafc709d64b03d2c10eebb50b9d7095f8481f11292d22130abf18d3a53a26f0a1b709b57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x400100181004020000000000000000000000, 0x2000000000000000000004c4847e400000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x3b2144c8345e16c1e2474fc4f5d8c3bb2745eafc15202b325a3ded798dddcb8014b5b4c6374bd19a953e2076806a1f06e5705893c6a3d59380e2ac95689539623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x400000181004020000000000000000000000, 0x2000000000000000000004d4847e400000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x176b5725b7fd2a66a45c99a36a0e66a3c72fa69578e324df0a326355f49365668c9fb07d08b459c909395fae2dfaf2a616434481df17c6d5cacf1cb84856dee4e1c3c98bb5cb9ce135af864ba58b740976ae19870cb60f35127e39af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x1410008081004020000000000000000000000, 0x200000000000000000000444057e400000000000000000000000000) :=
  ⟨k 4 4 3 4 6 0xdd7a3f855a45e0ac6f4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x410008081004020000000000000000000000, 0x200000000000000000100444057e400000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x4945eb84f904d4eb588f7893dcd8f7e9e5e7cc2d3994d02eeb5e8d217a32cfe2da9c33dee8836198d22bceaed3200a3dd335821278f5385a86dc6ec6e31ca66d7fa35a99135da635eb1269ceb9fed4eee040bf6c2770bf8b3c95e618499ed40e0170e00f9dd089e074f9936e957d22606d8705f974b60ff2e3983c4963a1b99f0bfc872d58907385ba60fc26c3dcdd7a3d0d126158dc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x1410000081004020000000000000000000000, 0x200000000000000000000444857e400000000000000000000000000) :=
  ⟨k 4 5 4 5 8 0x38d24f882e5a24dc6f98bfc9cf07b510f1c6a8e2936bf8ae0bc4499100b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x410200081004020000000000000000000000, 0x200000000000000000100444857e400000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1768883ebfa04d5890a9c8ea0587d67176cb5fdb5f873fce7382c72395af919ab86645ea717f83d6e107d0bf64c6b10f98891c178b271270dcdb1d4cca9c9c985b8f5257d3346e2c8dcbfc9567287aabcd190211268a634af417c7e1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x410000081004020000000000000000000000, 0x200000000000000000100464857e400000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0xb9a67e56a61dd32e353365849873e4f967cd32a08b354386d7ad32677608d57461b723e2dfc699e2ec6a97bf93d7a77e0d4d4573f4b2f0c0c4f5b2db3a0c0bacf1f721deb8d360fe0c70ba5d670b93f5c49c38ada6ab70dac5ad1f3eaf2b09aa0fb8132892058876bfa45d78e6b8de5d6546ab4af1db7482c48937af2a616a2bfb0424f1d736a6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x440800081004020000000000000000000000, 0x200000000000000000001444057e400000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3a6c0db4df3229c9ab83964ff7cf3b4de7d6989b902bd50bca829da6fa21857d8f7eb91b9179924b215d045502368b6b2ce95e34cb981113cc85f71f551a6e4c79969b89e27925df328b7dab5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x440000081004020000000000000000000000, 0x2000000000000000000014c4057e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x72a66cf830271b6792ad626c86cd30e690cd738100d01a75d7345bf4822272e10398b76e3fc5f4bc1c8c66d7293a4f9c3c4991bc1ab322e96c9728d0ebc00d83c9963f21a071a7189be4768b791d5f873c65478ae721b8d120b772be2c8c8be5b34f06e4e33879e52e04e056fb606ead1183725becf696f4b8e3c1f4f0b91bc7f0e72663b68b36aad625d3e3a0719a48b0624f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x400100081004120000000000000000000000, 0x200000000000000000005444057e400000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xb5b3c97892f1a4d3b5b3d16cd7adb47c3e4acb4af3ba63caf3bb67be469e93176a679586592567b44e4fd51a5f25ae58feb7fff0979128e86c40305aa7629ce105109b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x400100081004022400000000000000000000, 0x200000000000000000005444057e400100000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x69a4af0213ecd32158fb78b9bced3193edd69a8120b2217ec8b05b6ff55e271352f29c0dbf9bd42f9127da5f0ca669cd16e5e554302⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x400100081004022000000000000000000000, 0x200000000000000000005444057e400100400000000000000000000) :=
  ⟨k 4 7 4 4 14 0x16daffa7039608a96dba45d8fa7092a9cd8b8d913e5a3f4d2af54292fb8daae4686e6a9594ef29aadb044bce12ade72addc8068a4bf162175a73917f85e2c9188e3682c3247eb43e2f56d9ee5e15afa34b6d9ea486604f2b9ca9289b928ff9f94866fb5cb947c9ff3c166acfab02⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x40010008100c020000000000000000000000, 0x200000000000000000005444057e400102000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x11905be1c9a280d138a25f1fc45c295ea9ab7a5ab9a180ca986d4afa40da3c6e18e22cf285f29c74a34e4bec912571a16f4a3257c402a9a446a95e8c57af440adc12ae6661babe9ae3a9a631267eaec6b9b5203430dda98c4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x800400100081004020040000000000000000000, 0x200000000000000000005444057e408102000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x273ab079139179d92e402b356e371b48b25dfa4bbb5129c8ac49a97b53d34b52b51c909773927dea545e76435bb4dbe4bb9d255ae52a9537488ee370bd7cceafa05674a03ae743937cee50b6097e5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x40000400100081004020040000000000000000000, 0x200000000000000080005444057e408102000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xf916e141cc3345a47b2362479e9cc312585329a2d69a032a7692e31e791487ff176059585788f2cbb2bcd381423eade0354689158cc60ba0a84dd5c90f4f9e662e771be6723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x400100081004020040000000000000000000, 0x200000000000004080005444057e408102000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x5fb34cee47951a6d47ccf2948f723170340ee2c6acb255aaca523d38c5a67eac8456325ddfeda6d9d89590b6762560d6c975a6c06c281c8ac764636593bdff97bca9be64f556b71b2e7ccf952b91e948b6303d92b16823⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x40000400100081004020000010000000000000000, 0x200000000000000000005444057e408102040000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1168b7cbe4acfc5808b529ad32fc5a4dd14c3330d8a46bf573362e72b463ec084a05b9f9f146b445c8e335b56f22f16f9cf9c649bfa70da5523b1b02daabe2c6aa23b551a5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x40000400100081004020000000000000000000000, 0x200000000000000000005444057e408102040010000000000000000) :=
  ⟨k 4 7 4 5 17 0x11b4a3e2df8a42d7b20215087a79a663fd18da7b2ce6433ce6d0278474c6db1de7087ca47b532ac7365863f4ab4e725df8ac7e392ae198f30a58de6f4b4c727461d6eb45ba30a9e325ec30069e729c324b4648f18a54d2b5db35d7335f4f259ad7762e5d1b4d2a603c50aee4ea69849b6fbbfd085355b7ffa3b73b1a95cfbf52de044e6b9720d76ff773d01cccc3508b91af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x400100081004020000000000000000000000, 0x200000000000004000005444057e408102040000000000000000000) :=
  ⟨k 4 7 3 4 12 0x464ea14d38deb8836b99b531a2ad3bc940e87f198d168e7c9712f6ab45b234488a9a312b55604a043462c146925b28d12a4ee4ea68d77cfd2d769645af305ca306a189c89fee3f27d2fc1d1e408b4cbd2b1a00dd222c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x400800081004020000000000000000000000, 0x200000000000000000005454057e400000000000000000000000000) :=
  ⟨k 4 6 4 4 14 0x52be61489930eb95c8c95d69e321b03b1ef168cc6ec5e03f6fb0696ffb9b64fe68b373807485309c082ed369e2ed2e71193321c247b921bdfc0fa267c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x400000081005020000000000000000000000, 0x2000000000000000000054d4057e400000000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x9c91d40ed7cab3a3aad8f82a526bd136dfeed312ee96c562ddd2f4f6624776024685a2e108bb44c2a724bf5ae6b1780b2c59e262f91f56f9f1b8c46c5fa5ba8768d691c939c86f5e5ce1a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x4400000081004020000000000000000000000, 0x2000000000000000000054d4057e401000000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x172a430ce7029c99cc6b8c46a2933336e79d10d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x400000081004020000000000000000000000, 0x2000000000000000004054d4057e401000000000000000000000000) :=
  ⟨k 4 7 5 5 15 0x2a41e6b8f80ed73816e5479cfa698da6f15b9f954675a54ad62e9dc0b92e517aedf005f0ee6be6d331335fae4cc3cd449a4d8be4ec472fc70c4685f9deb345a56e3dc90f2b49a0b52b0220ab84e995fae8cb6ec4cab452ae24e56a318bdcd22c79bcd9388f03b639572e72b5b8e4be4f5fe1d3c39224c548c5eff62362b71d16a9510923ced23dfec97f398adc6b5ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x400800081000160000000000000000000000, 0x200000000000000000000444047e404000000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x3bab37136e4d49242b21b66cf720d3c57691cebc7280980d2074058af108c9287e1f4f41cd62a079d4242b01a473bca9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0x10400800081000060000000000000000000000, 0x200000000000000000000444047e404100000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x7363feee1c3aa55208f7365c88e7848b2e6c372becb375609c095cd86a223c4b875833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0x800400800081000060000000000000000000000, 0x200000000000000001000444047e404100000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x52a004f9835c02f1821ccb2158781a2b95250bc3b0d43c6b832b99d6d3438031543d76e650b0ad25d44172a1cc93016ac71553b3248736819973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0x400800081000060000000000000000000000, 0x200000000000000081000444047e404100000000000000000000000) :=
  ⟨k 4 7 3 4 16 0xcc89c0a102ae7ea80e9a6a91582302c1c2bed020af32040ce56495cc72eb44216599499991aad43c96a93a196452a4e1363e20ac76f1391cb61a2fa4e75e0db3bb64735475661b408769d6479506603aa95ca1d2a914ab9d6045ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x400100081000064000000000000000000000, 0x2000000000000000000004c4047e404000000000000000000000000) :=
  ⟨k 4 6 2 5 13 0x1f6f5fbb4b82cc164614ca3a4295aa9d66943c637923709aab4599d109c882d568b70591b9619d02f7caaf9b60557ca91a97993ad489f66f25c85ceb11aadeaf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x400100081001060000000000000000000000, 0x2000000000000000000004c4047e404004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2ce81e188459a184d8c98d869975a419d052c0a459d482450c89e673264fd56fb084eb9210853ea558b0c92089a28485e18a482dcb1cc24cf39f38b7419d2136acd56febda8ef31c9b6294596e44bdcca13327230b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x410100081000060000000000000000000000, 0x2000000000000000000004c4047e405004000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x35aa415b8f8d7201733956435b5a0ad96d2b5374d12c18d2a86cbcb62ae3644e58ed69a041cfd1dc84635d0bd948ebcc142f72ed7ef342b85e1dfc9a9805262914d5313f90111468c67b4eb5ae0be575a13506d4ed6e7e65d68c60b50e0421a8158217fa10469474d58e54b99093475ac922350b95c915ceed6f5eb5f139cadf07da81f8844c6b74a95b96a21ee4881ce2bb502f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x4400100081000060000000000000000000000, 0x2000000000000000000014c4047e405004000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x1b48f4a34a548db235927afdaaa35b6b549c8f99c285f99f4580d417a33cb05a44aae2b9ca3217eba50c984d526d5ebea35f254a4773b55c3dabd4b9fab971588db355493a3efea95ee48ba1b4d325aa5149c8d47d34bbc2431e40d203c31dcdb5b5465f10afabdc8b2570b4a7435da74faebb4e845a506b5adb36b55b28105ee523c48f4a5af97226a465e1dcdded78a4e8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x400100081000060000000000000000000000, 0x2000000000000000004014c4047e405004000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x14a5c8271ae5e66d3758a99d21982e66eb70b17d8226d565b8dc2851153445cfe18ad455386a688b9db2d7a8ad42f35267360f6672375be4eb7c94715ea4fdee01f15ca70bf6cf3137c9bad993e9b57b508ecb2cd1f9389bb205bd943dc94be4a2e76c89d57ea5de2fe48516b1ca8fc4a676f170392145af1376415a931553edba398ac4293456ca963972f08c9c8f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x400000881000060000000000000000000000, 0x2000000000000000000004d4047e404000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0xae5e0dd481691c898535b8d9bc32a592dce028b752cc9b8d829bc36b911d4b52603b1ea1e43d2beb9c006a7e15162b5152e4f94cccf2a483e5e0ddc6b8bae20924745cac2c46275038ac33f5c8f45cd6d592d0634d66e0cd64b68644db274e5a2d37ab69b6380a5e12b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x420000081000060000000000000000000000, 0x2000000000000000000004d40c7e404000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x156adf94390200d11f25768de75f2578235aeb9f2b518d5beb994d4ac76adf079240e8a84e38d590e6bc6b8bb505716f8e657ca270182b54d60c9eceb4acd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x400000081100060000000000000000000000, 0x2000000000000000000024d40c7e404000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x52d9af1b778396787ba195e6839ce1e4ce180c9689cc1774c84d7bcc033da01b2d9a51d735481d58a5e242fc3eaab6d5fc1ba0c56ca549a031f646f2af89c2c58f4235db5c9a3ac0ed354a6946435492d94cd5535262b65385ee47847ae62349bc70c90fe1f70668349aa7dcf785bfc880ce6856a0cc72a3423d7269461934f0eb83b70f5da5de0b224d69cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x400000081000060000000000000000000000, 0x2000000000000000000024d40c7e504000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x3b7738525fc986e5653723accc860306e3b543ed01e5e335435e439aca680db144134c297bde88c06438476cde2aacfab1a70d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x408001181000020400000000000000000000, 0x200000000000000000000444047e404040000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x10e5f5ffa1bcbe4d06040340b6b091b56b1154cd7cbcedd2605534c2df95c061fad9f469cdd6b71d4d9db95bd2de05b403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x400001181100020400000000000000000000, 0x200000000000000000000c44047e404040000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x925b6ef0732bc97be5f26b03a7e311aecf2e635863598⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x400001181000020400000000000000000000, 0x200000000000000000000c44047e504040000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x297cbbb006c0d7bf28e9c00cc918e66ac6cc026f8175182d7bdc0108f06637c8690bad3a7c5838ced2871a571983d7bea9dee4d4cf3db598978d1d30daea1de0b819d0bf756a9f276ccfaf1c8ca7bd9a6e53aa83453da1f30e9e4d6af6b2da634537a97ec26e5309a5faebb0c36f941644f9344e269344f937004137cb84df2e44c26d0d0e6c389a75e028fd7c623d5c6058ce15ab9f17995683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x400008181000020400000000000000000000, 0x200000000000000000000444147e404040000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x494c98dc6bdec3622a70013a9aac22ec0ebd520e9757e986d6391395c2f8b1ce449ef35820bf2d33c922774c5ee1f04e34034c17155c54a75fe9e1eeb5abdac13aed943e082f36b8c107957b4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x408000181000020400000000000000000000, 0x200000000000000000000444947e404040000000000000000000000) :=
  ⟨k 4 5 3 5 8 0xcdbb4b78d32f02f1ab7816162a79aa800dc0bd5b71a39f363975b62dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x8400000181000020400000000000000000000, 0x200000000000000000000c44947e404040000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x276b5e7783e056cd40f2b4578b346b8272dcd072c0d82d060b6a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x400000181000220400000000000000000000, 0x200000000000000000800c44947e404040000000000000000000000) :=
  ⟨k 4 6 3 3 11 0xc3406b164b8320e8ff642106be147afe7f9439d01136c2b15ad5dd8078ad9a3062cc6ff7249f355f1856193aec447d06f95db32266349fb65da6f136cbfe60cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x400000181000020400000000000000000000, 0x200000000000000000800c44947e404240000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x7e700161214f839b2c19f2bb3f5040b6a6e34ebf658fa1a74d6a0b8e529175a767eb81a9a65002d2da44ce9ad0331ac163c08c68176ca0c0a0b6cad397e3e549a20e9c0d6ef846ad2691349b2792ad644766e362ac9a0fbbd03363ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x400800081000120400000000000000000000, 0x200000000000000000000444057e404040000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x8983ba6ebf75dc26d596008619d2e1238d6a91ceb4606808893600823e941735fa9d08f679d60d5a3a1ae46937e150b81833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x400800081000020440000000000000000000, 0x200000000000000000000444057e404140000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x72dab006789f169d691fc45fc5e0cb20c63aac5f3583248116b82f963274458ad9a61913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x400800081000020400000000000000000000, 0x200000000000000000000444057e404140040000000000000000000) :=
  ⟨k 4 7 4 5 12 0x5ad66e6406eecd58bd13448a1add4f9a1799d5ef34e068370cd1fd42b42d1669e5314bedaa7dc01bd42a358130cc96e902df69d771b95a57bb702e5de02af8df69d6008b859ad3ed436c560cd87ea298a351d5b8e4bb81124bb81033d5ae6cccb2aa27025e707d5e2f06395ef4009865b30306891cb935b0c5217af06f93c6ba6b358d1d68b378135ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x402000081100020600000000000000000000, 0x2000000000000000000004c4057e404040000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x31b3edd63528d92d6e7e4f548b94615a45f162297a4c36b564b755b9d2d53f4992d6aecf6c3b3ea9e0cf2e4b5b98374b569cc96d9f7694ff27299a61b8cc698c3b8d6a06603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x400000081100020600000000000000000000, 0x2000000000000000000006c4057e404040000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x32a7346b2d93916ac75ac3d21ce6b005cfda01269169ccac96b2d22ce8e3daf17348f9a44b99edcacc78346d4cfa7e0c924789f58bf9d4b71c26139d7369a9dc066d30c30661b418c725aa404e8691377c1b4311dac9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c786 : Box (0x400002081100020400000000000000000000, 0x2000000000000000000004c4057e404040200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x95d6fd79a6862c44f88761d7ca5c7a3a5e5b81f31ca587adf1688dcb25a1b70f5cb7d827cc96a1d52c327d92d627c982218235d52e352caba501a4ffea93ead1cd0cf06037af7135813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c787 : Box (0x400000081100020400000000000000000000, 0x2000000000000000000004c4257e404040200000000000000000000) :=
  ⟨k 4 7 4 5 11 0x329de22bbfa40bf2d31e0e56b17a2ddbfcc1a93aa9437ec9f2320cd4af9f5f43018df453e05f0f5921bad118775b0790de9badebc69439af76b7286161e1ae62b6dfe11fb615127464359b55d94f992f4b261bbffbcd108399b8d4b566d37d847b2d53fa70634c469ac9eb25585d73c17dd23c872b70faeef36ebf8a04aa6014be1b8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c788 : Box (0x400100081000024400000000000000000000, 0x2000000000000000000004c4057e504040000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3b489c256a48f496a48f497d39cc8d5746f4cf2640eff9f5c1af5756d6d7323625b15e9a47b02921fd9576dd4e19e7254059e426f734e20fabd5a7b42367b547e9418ed03c86e04799d47e982ca4d823755d2a51d3e9adcbef5ca52094833374a5bf356e76fffa624e9231a0ba19a91eb5a23040b71b8a6197244f33755c274f0b348979da020232f9a2463b65aa9ae64baad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c789 : Box (0x4400108081000020400000000000000000000, 0x2000000000000000000004c4057e504044000000000000000000000) :=
  ⟨k 4 5 2 5 9 0xdbb48aa31c967d98e9f2f59b1d157bf11edc3edff55c9629a117a50b3efb4898e539b654623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c790 : Box (0x4400100081000020400000000000000000000, 0x2000000000000000000004c4857e504044000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x625c138162277a7c9618817734c70dcd31a536532ef4134a6966f0894e15843322cb6c56e689f5759dc8bed01f3cada6a0afecd45e05daf534d66e94c47232daa0127ee90865ceae869974897e24a6736df18866677fbf95712991725c2a5c2c294ef57141f33a4a53e90b2515d26e7664e7367f448978015dd7419e5dad56c3654c873020dea2f3321d7046937cf52c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c791 : Box (0x410100081000020400000000000000000000, 0x2000000000000000004004c4057e504044000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x25256a7e9650e6a187598226fc9f72246ac250d4c338a85e78a8bbd84d49a1cd44338a9e604eb28cace305b561394f365a8b6bbc679f162371acb6ebf6786f8a9e78402cd5cf35c3da989745e2e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c792 : Box (0x4001000810000a0400000000000000000000, 0x2000000000000000004014c4057e504044000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf5e293de7619a28972e5d7d0fe255329a6354b829a6fb7dba5316897aa08fb54d38da0ccae2b657bf9317f15510cb9eb6bf51917ead5ecfacd548c8f71aa91e03d33945bb74b73b53cb732dba4eab8e0d78e245e512f8d52b3f0baaf892b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c793 : Box (0x400100081000020400000000000000000000, 0x2000000000000000004014c4057e5040c4000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1ae94db2e140917a2d61b53c5c6d7e9aafe942c0b9ad02c944be16061db058912685937628199ede2c472315a59ab2ccc54cbb324e2b9df59b23dac182fb25d6fb3798a36b7da630bfa375864c19a0f9327b206e536ab6bf5b4e1321ed082067b51581659d08fb548d06e4b8ffb5db58d6f15ce77cc644dbc330019d976a25f8b090cd862a8b78b6c937f9bc8c0996dd23a4006eabc588f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c794 : Box (0x400000081000120400000000000000000000, 0x2000000000000000000004d4057e504040000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x12782a72f4523c9645dd5be6037181126488f94b98db47219138dd69d31303c4cf343f9247cac2605cd6e91a1af866cb1db35833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c795 : Box (0x400000881000024400000000000000000000, 0x2000000000000000000004d4057e504140000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x206837764d48d3dbd7e9c19c8d4af6a27999d7324b648681c4d609028d893c5ecdf2b733146f54b3f8dfca6f82d968de873a227430596b8c4bd50ad3af0b69a25d180773835c1ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c796 : Box (0x400000881000020400000000000000000000, 0x2000000000000000000004d4057e504144000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xdccdea4cb6db881229516d35c6cd6a4794ae8c71aecdd2440ce6a2ba523910ad22737d2a960332688de5922f103a976aa4440c91eb395f0b6789883d490b9ad862b48f1ae86ebaec04be16578b44f25b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c797 : Box (0x400000081000020400000000000000000000, 0x2000000000000000000004d40d7e504140000000000000000000000) :=
  ⟨k 4 5 4 5 7 0x6699774b3356577c58f8449ca2273592ab7d532faaace8b617367895dc0d00d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c798 : Box (0x4400001081000024000000000000000000000, 0x200000000000000000000444047e404040400000000000000000000) :=
  ⟨k 4 6 3 4 13 0x8523c701549c291dc6b34cb12cbe47cab66b373360b0a45bc67270cf059a45b19a33d58cb2d8e047302ae70c2487b5db5cfdb5cf6ce7227ea69be3d6f15ecd3e18e46b5b0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c799 : Box (0x400001081000024000000000000000000000, 0x200000000000000000400444047e404040400000000000000000000) :=
  ⟨k 4 7 3 4 13 0x31a05e9c70b74574e168111ec12005f5566c55a6027ace0bd51adf350b54460baa232e14ec170bbe64985be30759ba6d981376727c76866f1723c73c18e08a02d199e58e3b6b6c55539202fa6bb27bb52cfc1c3d4fceab55aaf948902b2e95d315bb3ae619d9b230416a97eeecd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c800 : Box (0x400000881000026000000000000000000000, 0x200000000000000000000444147e404040400000000000000000000) :=
  ⟨k 4 5 2 4 8 0x25bd7d51a5078a578012ee315a759ab0d86e9422c96b8c41af5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c801 : Box (0x400100081000026000000000000000000000, 0x2000000000000000000004441c7e404040400000000000000000000) :=
  ⟨k 4 7 2 3 11 0x276f9e0a0342e8a3c162179105fab972a7222649f522de5ae6c116018ad29d65bb329aad32fa4cae3362697eece940322f84745b0d7dd996d06f7ccaf5cb2f468a77b90f10bea5d9ce67261bd50676588c969aa0e1389b1b2d5aea949fa88fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c802 : Box (0x400000081000026000000000000000000000, 0x2000000000000000000004541c7e404040400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5681d825745a47e8ed463a143efa928c4bf7da3de42179ac8b4a62315b9922b64d62b5875b66a189cfabb53a656a81c46f975ceafb5ddd9b8c1d3e5706e35dd3e35c2af69c7633dac12bd815ab7e577dd260f72a5bec1d2b9c73061e18adf3f2bc8ea1095bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c803 : Box (0x400000081008024010000000000000000000, 0x200000000000000000000444147e404042400000000000000000000) :=
  ⟨k 4 7 2 4 10 0x4481f89199af176760569a41649c53b320ef17c40735d2904a605c295c8fb0c23ec30e909c16690cee676f9d7359c28484c07aa3ffa5c66ecf07a9e5aedd0935fa5dba1307b9760337e7b97ee4903e0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c804 : Box (0x400000081008024000000000000000000000, 0x200000000000000000000444147e404042410000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ca5902d96e0f2bc2d737589b410be531e92e7a42ec84684e738720b792dca43bad719992f50f436e6d366807a13395d86e04260cfab759c833c4a05bc106795f46c36695fb0e40d70e95e2b7820cf29a672bd7311c974a47d7a52a16597ae238481a8b67afabc1c2eae0875605a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c805 : Box (0x400000081000024040000000000000000000, 0x200000000000000000000444147e40c042400000000000000000000) :=
  ⟨k 4 7 2 5 12 0x7670e3fd23f37cca176e157ab41b9770a6099d88548a95f8dd390c59d8da6d4dd1ea7586390bc4b9b4d2e053726eb50887c1f379e648c366b23acddb9ed00eb9ce496a9329d70199d369a8a84dd618eae37e217cc88ae62cf5214d6b85bc05690d283695e945c15b3443b19d0ed83e6ffcbf35ae7244448bf675a82f0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c806 : Box (0x10400000081000024000800000000000000000, 0x200000000000000000000444147e40c042440000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2258f02ca19ae4ae64902067e9e0c7eae87225794fcd52fdcd2fdc19959290c08b5ce50954c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c807 : Box (0x400000081000024000800000000000000000, 0x200000000000000001000444147e40c042440000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1499e16afed4f4e1cc683f54638c6f8484d318130e8731b87ae38fc7ab20abd44fe109c330f696a01675966932355b3e1e4bfcd2706e2182cf2868b99a5fbc8dae1af96044660d2bc4eb94615aaafcf46ab9cf55b274438563f9735ea4150bb0f1b8c7cf204f06ea13419baa5734e4d26c529df994aa2c2e77ddd53e715d434435ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c808 : Box (0x10400000081000024000000000000000000000, 0x200000000000000000000444147e40c042440800000000000000000) :=
  ⟨k 4 7 4 5 13 0x6a45639aa05c2ab72b0262dd9c2e70276faa03ae68c2deed1cbd05d30668c85a95b00cd8e522f52c4c8fac7c900b84c0caeb6b57e1096eeb7e942b9f86c58aee56bcadf9d2a819b8cc768b7daf96b53bae91c07aa616bae619e2e07dcdf55ac068c530dd0c5ad5eeed68648f7c5e280fae5d30663355759bf74afb284aa61db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c809 : Box (0x400000081000024000000000000000000000, 0x200000000000000001000444147e40c042440800000000000000000) :=
  ⟨k 4 6 3 4 13 0xf2d9767a5a97ee6913e816eced6c17362c33a7cdf95f6d22fe9ec85b92d3ae84d198a0b7ce4679aae12b5833a51bed6c173ae6693af54fdd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c810 : Box (0x400001181000420000000000000000000000, 0x200000000000000000000444047e404044400000000000000000000) :=
  ⟨k 4 6 2 4 9 0x6e6143f0b666375507b350f05c8d726a236a72d12f431cdc35f3e86bd68701ae3ead147b90f483e5ffba795da665788f8acb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c811 : Box (0x400100181000420000000000000000000000, 0x200000000000000000000444147e404044400000000000000000000) :=
  ⟨k 4 6 2 4 9 0x4285e3dca88bb9914d81dcbb503d974a3719e20562fe629b8998d4a44c7e639e7a444e55114dfc9ef0f13b2dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c812 : Box (0x400000181000420000000000000000000000, 0x200000000000000000000454147e404044400000000000000000000) :=
  ⟨k 4 7 3 5 16 0x11da19b719a9def793e7c14f30668735be791e535eb3000d6f9e3dd23fdd73205679f2921a68910c6836cb9e291ef1b78b80b7db57c3cac168e629a4a34722915759daed57cf64c2b29af5a1c76f8d829e6435ce34c47f3546d30e9446d2a8b6f65c165b73758439ab8c89f960b60685e3482c1693313cab5725a57b971b15fedb7de5f1935e1b8deb5441f35099221320699923220d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c813 : Box (0x400001081000420000000000000000000000, 0x200000000000000000000444057e404044400000000000000000000) :=
  ⟨k 4 6 2 5 9 0x22eec6b3fca729c6189dd1aecf14b25cc459783ecbb0976acf6ad69c7958edecd9ee365ae16b3c98d2ccd567cd33cd53c1f270bd9e23430e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c814 : Box (0x400000081000520000000000000000000000, 0x200000000000000000000444157e404044400000000000000000000) :=
  ⟨k 4 7 3 5 10 0xb50bcc301e3b5831767e2c75bc0635d39a7ce26b91a5ccae2edc6a5e5fbbaeb911684fc6a5f27b1116c07abd4e0b68371ac688ac74aed7a89235b81a2267ba258695dbef169de344a344ac89d9783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c815 : Box (0x800400100081000420000000000000000000000, 0x200000000000000000000444157e404144400000000000000000000) :=
  ⟨k 4 7 2 5 13 0xe9aa5f32e7b93e2f1b6164647cd09261c9bb3d4c9656cd05a84dc9f966bd9aa4d276cd24b5e7a9c4c59f0af96de652e599cb30dab9585d5f4b8fb57bc0c8babe9667bb0cac892bb2c155682560b52fb084c168914a5d7259bb2e06c9e48164fc2d12c772c8b64403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c816 : Box (0x400100081000420000000000000000000000, 0x200000000000000080000444157e404144400000000000000000000) :=
  ⟨k 4 7 3 5 10 0xb5f4f9f55e684bf7270ba935aa416c118977e5e2d0af2b3503cd2ce34c4b895c965b5cbf2cd7fc947f28e4f8ba13878bdd6fc946c23a5c10a4e36f10b3765c0d61fc79a5bf63d855a5998e95916f23b63703f44dd2f55cdab4da65864580dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c817 : Box (0x400000081000420000000000000000000000, 0x200000000000000000000454157e404144400000000000000000000) :=
  ⟨k 4 7 4 4 12 0x10d55b6213f3a5c1e3ddb6fa389ad60b406b9f8b9133274bb92610e1723ab5b9da9c2dbfc818c0694ab6ebe45ecf35a038555ae59137285f271305e02d9b0cb6b9705a4449b660b48b7aa7591b4ae45d83c8ec301ad60cda6e17e5c84dd0fa2c10bd8fdc9314ee2b9d29330886b5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c818 : Box (0x400000081000020000000000000000000000, 0x200000000000000000000444047e404444400000000000000000000) :=
  ⟨l0 0 2 1⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c819 : Box (0x400010810004a0000000000000000000000, 0x200000000000000000040444047e400000000000000000000000000) :=
  ⟨k 4 5 2 4 9 0xaae130797a295e3cb1ea293ff838cd5ce83eb2a6a911828d006e0d585cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c820 : Box (0x140801081000420000000000000000000000, 0x200000000000000000040444047e400080000000000000000000000) :=
  ⟨k 4 5 2 4 6 0xa5b1b959aad39fc20f468548d0e593e5b5d953eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c821 : Box (0x40801081000420000000000000000000000, 0x200000000000000000050444047e400080000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x25a3e54b9f8df638f89d35ff1199844b1e610b9a2d2eea31378dd489c59e6ebe27a92c6e26f18f3eb7db396492fd5855e8e1e277c74b7441e3cdc704f33b65d1949b20532ef65d9e51e5c2a775db2e8c91aa286e3a5c3fcadc6ec6897f7a8dc4d970a1fd930abf1a0c12ae228fb3e8cffc619a3f871d7f62b3aeeba33b851e6374afba832638c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c822 : Box (0x40001081000420000000000000000000000, 0x2000000000000000000404c4047e400080000000000000000000000) :=
  ⟨k 4 5 4 4 9 0xa913d3bc64c57781b89d927bce1b8e9533048ca93f2ed334affe67cb11b09119b4966cc783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c823 : Box (0x40002081000422000000000000000000000, 0x200000000000000000040444147e400000000000000000000000000) :=
  ⟨k 4 6 2 3 11 0x3340f8216f609c335a07c919e17038e9681f1ce544ff608f88798e49fe5f83bf02ae1aee290674b04d954691614c1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c824 : Box (0x40000081000422000000000000000000000, 0x200000000000000000040444347e400000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xb74c7fa7e811c2eba4369a546080ab84eb750677b49361c09d41382c9827051369b8008a9d8dc00cc078f93ed3187867cba180115322d59d2984177e35cd0e7b1a65c198162b788b6e8f06e4d7688a5ae72e64bcae3d1d6d82f61ce437daa3968d33db63f60ed2da57b908b71e0ca7b8402c170f8ab575c8f2b345ce8014865c3260ce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c825 : Box (0x42000081000420000800000000000000000, 0x200000000000000000040444147e400002000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x152e3609528c5a51654c6682c16e471b7f9400f3fac79f7cae1a3cfb817e39cc85a55f6fff6403dd66a3df2b71dedf392c1e44f380d9365d01cd1c9dde63472ac695249f924df03c9543f686ba64ac5302ec2d0333a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c826 : Box (0x40020081000420000800000000000000000, 0x200000000000000000040644147e400002000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x23207cab4cd0c7b3de36fd6c5d8dde7de4c01e527186e367bed4d11303789e07c98ff0759301a4dcac0b81a899e6d325f3c16796e7676f956e4f3da64435bd9566b44358734ea6a72c9b90376998d2260372663d105b456e331af06f8fc695ffcf05e566349a63cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c827 : Box (0x40002081000420000800000000000000000, 0x200000000000000000040646147e400002000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x428f784b7b4cd3a92098170ed30c1702e1a8d023e7e30cc504f04b5d3c1969c6e35e0cc7192df81f247de121e283725cdae702f191f718271af070431ed38cc64b7e7df111817193104e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c828 : Box (0x40200081000420000800000000000000000, 0x200000000000000000040646347e400002000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2268f0ce13ef227893bcd2adc4929a6d2a753736cc8cb25bfc26492a12f746558d42ad371ded2bd14af27b0b1b842264cfae156b5586d3e5266f4c198f7715299abd0039187c5da546d931da35aa45f45bedb68d5932bd92f487623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c829 : Box (0x40000081000420000800000000000000000, 0x200000000000000000040666347e400002000000000000000000000) :=
  ⟨k 4 7 2 4 16 0x1964912a73a5acf680d71c13251dae3f38d7e4eb306bf7a8d14fc6d2bf5847a2d2bd89b93876ac71acc38c7385d39c7adad4cc28e13af799288d9ee23778a08b8c91fe5b8f69e0d2688daef7b58b15ac4f4ed4995cc55603311b8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c830 : Box (0x10040000081000420000010000000000000000, 0x200000000000000000040444147e400002000800000000000000000) :=
  ⟨k 4 6 2 4 11 0xc6ea12eec78978f17c0e977da6c7c130648b215f9ee945a10c7259d62d008bae72059641980c321901b908e8dd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c831 : Box (0x10040000081000420000000000000000000000, 0x200000000000000000040444147e400002000810000000000000000) :=
  ⟨k 4 7 3 4 13 0x76d25fd970490467caac3ac66b9188b84107e5ca450b724e2a5dd49b16ac827cb779118d159aa5dc8344361fe482241b903e75b6c807bac92ade408d0017137b6d9c8ff98e1734da05e8d5925dad1e59dfafaa94d6839d1bdc825832495c66a3352603c52292826b58b979261af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c832 : Box (0x40000040000081000420000010000000000000000, 0x200000000000000001040444147e400002000800000000000000000) :=
  ⟨k 4 7 4 4 12 0x431ccbc92c5c97bda3dd5268545df219d8510c7e26cb3fb412e7980e46c8d62233049677ebe3116a5362e79c1381b65a08c79267bd9621dd2d68d977c906599eec5d28072f436cb317759e67b88d1ac468df2590e33adcb207b1097049ef4be5e5714c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c833 : Box (0x800040000081000420000010000000000000000, 0x200000000000004001040444147e400002000800000000000000000) :=
  ⟨k 4 7 3 4 12 0x597546957d13ce1546e8c18308b5dbe78161d3243b2eb2cf301bab9d898d76ae723f6508b9c371bb33cfb2741aec8a9c64e8a364765a32da0cc098bec837596f67bdc606e600b7266af79d3aa306f4a0372181025ce3697eb047b91c6624b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c834 : Box (0x40000081000420000010000000000000000, 0x200000000000004081040444147e400002000800000000000000000) :=
  ⟨k 4 7 4 5 13 0x2358f81d9efa1c7c70c8efcb6ad10b73c0d921ed61ad3eb91b0a9381b24c3f9100d46e138db25c4b2e6c583c21d218c0bccaaf9dcf95c0d8a1cdbdc0505e89b801c65cfc4e4eeb79a196395609d2f8bf325c71a7184dd3d1d3ff9dd769bba4aba2e8cd685cc121cdd3a72a69ee90e6633ac183a798cbc26c561c8b24813172376b82729c9b0c17ab2f819689baa3301833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c835 : Box (0x40000040000081000420000000000000000000000, 0x200000000000000001040444147e400002000810000000000000000) :=
  ⟨k 4 6 3 4 9 0x6cba300e0df3207dd01c8bc68ad19f468019a83afed5fe320361dd70352bb013c76b042c0b727081cf691413452bad72351ae714d822219721c5b243e088302e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c836 : Box (0x40000081000420000000000000000000000, 0x200000000000004001040444147e400002000810000000000000000) :=
  ⟨k 4 7 3 5 12 0x9ce6508a76f3614a767942118971b6ffe43ece1e0b811178907fd375bf0c30e0453dc02b40b5a15a61860375705c626359299e96d6af7967463065b487199a00bac5377a0c129941816e4cd5ef65719a9d3decae3c1aed716b45cd0141990e94c17302852e20e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c837 : Box (0x40001081000024400000000000000000000, 0x200000000000000000040444047e400400000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x3fd15466268277216cd3e1d4d83ea9d01317498083c6631fcdbc39344eaff314d669ae5601c689a2b4c1e69bf3be669127e519897aae9305cbe75912e6bd5d38085a3534d6bb6ee906546957e3b9aba58fedf6b8c660751b95d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c838 : Box (0x60000081008024400000000000000000000, 0x200000000000000000040444147e400400000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x19b7d287060164157eb0ab9d0dbfff85bebbf240b85a6e46d967bb53878322dd75433f758aff15cc938ddb27494e78f0fcb2cea0d89f240fb5ba34b34f8c1f673146815aedd7cacfe4db2aecb2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c839 : Box (0x40000081008024400000000000000000000, 0x200000000000000000042444147e400400000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x56a819ac323ade3367807627de137a84bc76903b0cb6f770398d1ebc48464b609dd78acc3a23e9910e41387b48b066c372f229a318162344f2547eabde3ffc8c0cf16cd72f9f489fb97cd096f237c0c783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c840 : Box (0x40000081000024400000000000000000000, 0x200000000000000000040444147e408400000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x10a2ab443ba04826e368cd191a5ce14043b583c100b92313cf115a45f96d95a821d167d46f9f40fee6ba4c12b9aa986c56b3a3ed8afd48c3a5970b5c68ffe46538e26b722bcadb7fbf35ae1c3a332ae14b3e2409c08cc8fac7106ba5d06b58d60fe64831f85852277ceb904c53b6df48b5f8f19ee61f85b35fe482d675d0e72e0c3f3505ed6f5e5dc8fac769b25bed41956b5b648e5c3af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c841 : Box (0x40001081010024000000000000000000000, 0x200000000000000000040444047e400400400000000000000000000) :=
  ⟨k 4 6 2 5 9 0x233978019b1cc96c13012dfda0268b9c334e6f92efd34b944239cc72e378d8bf9be741f0d45b04e3989d6a2d24bb16d3406e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c842 : Box (0x40000081018024000000000000000000000, 0x200000000000000000040444147e400400400000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1169ba9f2c6b35a8490e3bbc3265e8482ac1bad3177827830db3e7cbc05dee304e0067d584d6480e6b7365fa3ed4c7aa49f7bee819e477838f0623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c843 : Box (0x10040000081010024000000000000000000000, 0x200000000000000000040444147e408400400000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2095ee081975be32bd418becbd248af11a04166eb58f8208ff363ab21a28de404ff9a3f88c1c180109b7dc42bd84da1f8eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c844 : Box (0x40000081010024000000000000000000000, 0x200000000000000001040444147e408400400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x354af162cd8208c33d591fb274eabafb6da76a493cc56d73f22e63b7694795dfe304966e1f975b83ba11a271b9662eef99187622efc3eae46b1f955c4483a59b725d7e325bd9ee65355b75e7ed51609f3f681991375b234bb8978764ed12d6279775c1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c845 : Box (0x40000281000034000000000000000000000, 0x200000000000000000040444047e410400400000000000000000000) :=
  ⟨k 4 5 2 4 10 0x120a45b112d4ae2c1ee544b6c78584d9a1644db2d54055d8e860d9ce94bca⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c846 : Box (0x40000081800034000000000000000000000, 0x200000000000000000040444067e410400400000000000000000000) :=
  ⟨k 4 5 2 4 15 0x327bd791c335ce16c1ec0932d73be79491d2d34df21ae168d1d15ec99e17e60f614b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c847 : Box (0x60000081000034000000000000000000000, 0x200000000000000000040444067ec10400400000000000000000000) :=
  ⟨k 4 7 2 5 13 0x3cd1e41e413431ac5959d6f834584dd0805aad420b10655a65d2633502ecbe0897223de84fabc1a6398f592bc0b84aadd26193af6129828bad80b2aeb90cf46ca379d7119a82e8c44972910758ad03cd225ce975c24722cd74aff1f3afbdb3df46c4fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c848 : Box (0x40000081000034000000000000000000000, 0x200000000000000000042444067ec10400400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2640f605b789034075cbacd44bce41ba614a1a2c82a92426d34128a838491e20edd30a016c269aad03e6f2daf5a1364bf7638acdf758a40bf2fab2db24fc8c6cb6a092ba7597ae6b90d0491ec121bbbaef5e5e8c19924121badb93781ad4942ad5d18d9303599e15085ab7fed6e725c9b64d624f484d171bae141fd933cb06623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c849 : Box (0x40000281000024010000000000000000000, 0x200000000000000000040444047e410410400000000000000000000) :=
  ⟨k 4 6 2 5 12 0x51ab5ab43054ba52224e1ea564e890de9484960ac7e4d22f19c2526ef324e16a5c39e62be98201219d2d9e4bae64a42ce7409c2d4a6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c850 : Box (0x60000081000024010000000000000000000, 0x200000000000000000040444067e410410400000000000000000000) :=
  ⟨k 4 7 5 5 12 0x31bcac4e148b8cc378aed44b9d627eb385acecb2134b51b9792615699918bc678897527ce8c2f876a4109ab7ced9d1c33040f74ed703eeb522004df2f7d97d161884f1d66530cfab12e16e3149e6dd66962d6b26765d16ef40be71e15ec9bb67450ff6c378cbd624d940ea5e10b774f25d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c851 : Box (0x41000081000024010000000000000000000, 0x200000000000000000042444067e410410400000000000000000000) :=
  ⟨k 4 5 2 5 9 0xd37938c2601ec36e35f725a25dd60b4762d93839a62b0b449c94ad4afecf1a1213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c852 : Box (0x40000081000024010000000000000000000, 0x200000000000000000042544067e410410400000000000000000000) :=
  ⟨k 4 7 3 5 13 0xeb7d9c4b5e3cf3264d1d6b9dd42437f2565f426ad97eb284c99b26cbe0914f739ca0d09cd6eb6996ba92bd93781e6d34e9624dd4eb3188fb6f97225121c96e56fdc167bcd04ba960c17ee4de1c19543adbf7a1d4b62c36a1e6f25a4b44bd041881fdb2ad1a4098cd9e0964ceeb0499eb99a569625693781817e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c853 : Box (0x40010081000024000000000000000000000, 0x200000000000000000040444047e410410410000000000000000000) :=
  ⟨k 4 7 3 4 16 0x1c99bdeab325c25569d05943bda449bc7bbd7890b3c2f9224e4a69d65c8098e17018e3e96b14ad381e5a2dad126bab6cc2b8300b6ff7395f4cb664cd940f94a5f2d0dc98059ba54f0a78b63939b024d19724b866191025c324287ca0a44cf3431670853650255a6bacc19e5bed064d785a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c854 : Box (0x50000081000024000000400000000000000, 0x200000000000000000040445047e410410410000000000000000000) :=
  ⟨k 4 6 2 4 12 0xb5b5c675ff04d9e7e20c3b8ae9654993eefcc3e518d1bae610f5902ed6ea95ec558b648931a118650b066691025dc6f2df2994316614f1b8db6f851ce130982c16d4eac41785973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c855 : Box (0x50000081000024000000000000000000000, 0x200000000000000000040445047e410410410000400000000000000) :=
  ⟨k 4 7 4 5 13 0x1676b24c5ac083443406f916f25391ac2460b9e287aa473a06e60b9804b0b15be049cd359a4076a700bb59efa5835ae52e77425006bcb64ba413459aa12920b1661434ca459851d385c730572627a8e9f4d33e17a324a9057053ac2cb9c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c856 : Box (0x40000081000024000000000000000000000, 0x200000000000000000041445047e410410410000000000000000000) :=
  ⟨k 4 6 5 4 9 0x85ac3586b1703ccb32c6ab6861405c7fa2f96e78e3cdfae525db0d62657962c11e166a22b247ca42e4b1a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c857 : Box (0x40000181004020400000000000000000000, 0x200000000000000000040444047e400404000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x11374430fac7a9f44d538db065753c43aa7e04a6e35851f1687e2492eed37dee931a977ce69f2a284d9a2277ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c858 : Box (0x50000081004020400000000000000000000, 0x200000000000000000040444057e400404000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x256ff28e143952d78c9e3f94c734e369128949cbc851639fe6468641715c28207b165747f281fafa21118f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c859 : Box (0x40002081004020400000000000000000000, 0x200000000000000000041444057e400404000000000000000000000) :=
  ⟨k 4 6 3 4 9 0xe1b04134c37895fe3076b7461374696ec1e8126fb66be1f0bf4d710f11b44be615d6d2ce90969344929d6dae38d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c860 : Box (0x40000081004020400000000000000000000, 0x200000000000000000041444257e400404000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x16b406b886e2455d2a1f5dd052707e389bfcbe68d16d37c055e90be07b9c20a4a7a0b2e75aae4e7b285e2d9a2334bc1917231da154b19bfda3e73a30df314ba4cf21656cad16d9f7f1e8eac5319867d5b5bed75a6157a3c7d74385467a706942a81a246c591f74af8d370f94fd62ddc1ca70015331fe8ed86694d2655d2e8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c861 : Box (0x40000281004020010000000000000000000, 0x200000000000000000040444047e400404400000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1bb5ed51bcf306b5399cf1099dd74eb19e2da6e618a3fed2650bac95e269d6bce69a16f9fe2a56be9e2a1f34f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c862 : Box (0x40000081004020010000000000000000000, 0x200000000000000000040444067e400404400000000000000000000) :=
  ⟨k 4 7 3 4 14 0x3d339aeff5e6885fa5d3f5d0ba2f46e285e9167485301c9b28d1809d26f34af4db63bbac85a583ca2cba8bec94d779d0c988a3cc2f87c5aa616f7e14fa5f7479cd0c74549faffce16cfcb0a4dc8b694d0bd1b4d852abaeac7ba6783c04ac578cfaee995e3c224c8915cf345b8bdcee899a175b68bf8eb47da80a268e7ba33e9e96e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c863 : Box (0x40000081014020000000000000000000000, 0x200000000000000000040444047e400404410000000000000000000) :=
  ⟨k 4 7 3 5 14 0x34d9a437d27db89a8f650df86fd08b00da3910bba94338ad1245b4bc49240b8917335b47f1cd362c730953c28bbd2a9e15d59af1137729977eaa18978426e88e54d2e009993c795ca7c5f286f1f0c8af4a6b864bfcb0a0bc529af4bc79acbed6a248b6c5e97a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c864 : Box (0x40010081004020000000000000000000000, 0x200000000000000000040444047e410404410000000000000000000) :=
  ⟨k 4 6 3 4 11 0x94db04809ab437b8914a6a89bad82c120982c5b973968ea5c5cd386e8b37aa4c39d39959175cee5cf24de3343522024cac59bcd1399792e3214d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c865 : Box (0x50000081004020000000000000000000000, 0x200000000000000000040445047e410404410000000000000000000) :=
  ⟨k 4 7 2 4 11 0xf4ba4c62775ebe36bf33dab42bc4bbae2f9699f885b852fbb245b8510bf1e2d12b6c5663d16d6de5305448ae86e97f5d0be3dd74f44d3cc61590f4d68f7a66eb6764cd08f7cb4482bdd957a347bab40241744e98be5334f8b94cd71ee89f05d1053f1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c866 : Box (0x40000081004020000000000000000000000, 0x200000000000000000041445047e410404410000000000000000000) :=
  ⟨k 4 6 4 5 9 0x7fafdf4e048665748bf0ca5e20a2d7c5e20a297dcd0b55b778b77b98258a89fd7d2dd329d3bf3cce5efc757ef244dbd2df381dee657cbc85d4338afcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c867 : Box (0x4000040000181000020400000000000000000000, 0x200000000000000000040444047e404404000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x6ad17d59ae164ad3641d45c2327945a72be5ab64b8892b4e6bb6789df24ccdd243ff2fbc1849e14355a02b7571fc1e58ad9ac89df345d5b230b7575c4d82629f9649a3e151310e8175af35c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c868 : Box (0x40000181000020400000000000000000000, 0x200000000000000400040444047e404404000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x31bc0c6ad90a7f8d281b4b690cc78e2dc6acdfaee0052e07c9054b064b92a44db2daa41dbee6016b25efde47b6ea968b07f9d8b3ac949345a9e5b49311ee88ba9796393aa38e54b9af14776d013072f9cc1d70c0095bf46022743fcc1d68d483a4da06b5f5f118c9a6188eb52e69df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c869 : Box (0x40000081100020600000000000000000000, 0x200000000000000000040444057e404404000000000000000000000) :=
  ⟨k 4 6 2 5 10 0xf499dd4189cf869dec18b2eecb87063d68b7f20cd2ed476b1342dc63dd0da540c42f06917866436dac043179abacb3c5df69062683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c870 : Box (0x40000081100020400000000000000000000, 0x200000000000000000040444057e404404200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x22da6e85a50362f7390dd6c5f3df8f84c18ed39bdcc4d17d7394cd334ca66bc5433b5bd7c534ba180cb7b67c87ce1757143ca9ebb8ad219d6db6ef1dbd7e0c09824b8839af36fa68ea534e46a1f34d29e7a35b6d1ec88f7ac61a2910bba920cf36b432eea475b168b7534722f0514c948b23a2fdf1c54917b3d1ac71a783d1aa5b4dd1e6f64f5df00122f81a47ae2161370fa5b8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c871 : Box (0x401000810000a0400000000000000000000, 0x200000000000000000040444057e504404000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x592bf40cd318b419c0d4e5009b23088bca71893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c872 : Box (0x40100081000020600000000000000000000, 0x200000000000000000040444057e504484000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb517eb500717ea7e8ab4fb4c73f3a5824e947124570ce53f93a6f34b7e24d0b0276917fd6669a2a3036b735a0bfe692a242ff9a7f3d2e52ddce953449a1623350bde880a578a50331a678bc4981663646d1c48748668b600926ba16c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c873 : Box (0x40100081000020400800000000000000000, 0x200000000000000000040444057e504484200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x113772d4c0d15e23b632c5a333ccde24c09d24e86b66bfa62f23d8132bd1b3c2de89f35f5980d868b44b816ab493a75623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c874 : Box (0x40100081000020400000000000000000000, 0x200000000000000000040444057e504484200800000000000000000) :=
  ⟨k 4 7 3 4 13 0x1a374ab6b12c82bc2d1b4ac34c81659d865918c49e8d39a63ee09c56817534490a962f1ce975ff54d25c7dcc466066816458e6b88c8bf0995c8c57b224c76e91648b1315f574912c099e5e8aaf45e784ca24c4735b66690b236ca2d666881c160366bba4fbb8d2d4bf49644f44e166b0ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c875 : Box (0x140000081000020400000000000000000000, 0x200000000000000000040454057e504404000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x2b315f037df3cbbc56394981a878364c0b8e00c886b8592d16d921f34a4f5e74de45617d2ee45d264ba8e883d1b17c970e7d6c5d24e919bac0a94b30dfa869e96557bd1b14b7dc6467e6304f9e05893ace17f952c2b2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c876 : Box (0x40800081000020500000000000000000000, 0x200000000000000000050454057e504404000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x668e7dc6af70a1cfcf3baedf3b5a0249056b64839d01a9734ce6937cea4a2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c877 : Box (0x40800081000020400000000000000000000, 0x200000000000000000050454057e504404100000000000000000000) :=
  ⟨k 4 7 3 5 15 0x73b401b3de68898e42ba49d0dee1f691752fe7a58e68ea50cdf3c5022695f27c274f730331a40b875c72dba7404a580c63b37c503240eb9d50c9690767991355bad8de88a5d16859a8d1a8d773f4f0d86ea7d179a773cdbf7deec13a7a152a9f755fba2e93a5158139486d9e51ea7c0e53a7a3341e2e0c6a9f47c0c0b064a466c53d2072374f53c82333ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c878 : Box (0x40020081000020400000000000000000000, 0x2000000000000000000504d4057e504404000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xadbfc12fc43375b80e1693d78a96e12e8c1ac9b6eb619c568b7d239866039a7590cf5127eca8b897cbc7335d179b44bbe46a289411ee60ee96e09302c068582604be14143140a8aed6a10979145c2c5e0350ea3748d08c063913966b249f8a7170a697458a8672b0846334c804e2b9ac4b8586f7c5ef8415450fd601181278595b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c879 : Box (0x40000081000020400000000000000000000, 0x2000000000000000000504d6057e504404000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd503b310f3c91c8985ed370b474fe029d13894d6a58ac5f8c1f448cb35df856d700c418cd21bd34d8a9a0a713187c76e9056a4859906bc5e16dc4bca4eba180e32f441b3010b3216613209743e9745ee448478ae6be1b0ef10fa18ed31050395adb41bc574362f24ee97458ed0aeb730b5804d2cc980d03d15b742cd6f7743e68ccc49e56e969b97913710f6638d8683392c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c880 : Box (0x40000081000020000004000000000000000, 0x200000000000000000040444047e404404400000000000000000000) :=
  ⟨k 4 7 4 5 12 0x8c987d08142b492070a635824ebe56e471a0c952278cc6b1437a3d6dd3d169d45615853cdba5e72085e8fe98a0ac59b2f170b17a9735e650bd9742f84a170a66724e54282cd488c0659dc64d516eb4592943980a6b5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c881 : Box (0x40000081010020000000000000000000000, 0x200000000000000000040444047e404404400004000000000000000) :=
  ⟨k 4 6 3 4 10 0x10cdee413c045f3474a909e648e68b756f7710ec5695160c12edba757cd2326c592d25be7a91125244be7b924ca4c641b867158ad0a2269783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c882 : Box (0x40000081000020000010000000000000000, 0x200000000000000000040444047e414404400004000000000000000) :=
  ⟨k 4 5 4 5 9 0x56dca728379be442ef752ee3ad9bf29c28120b86715a265f02d10d69a41beeec9a270cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c883 : Box (0x40000081000020010000000000000000000, 0x200000000000000000040444047e414404400014000000000000000) :=
  ⟨k 4 6 3 5 11 0x10d061bcd38adcf7096485dcebb5ae374b41bcd026c5b0d63c995c718e4182a0df8a6b1cecd2fbe91337e62a4b68b05a2f1f267bb8ce68a72a87840cc0b19b17e911744fe22fd29aeb983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c884 : Box (0x40000081000020000000000000000000000, 0x200000000000000000040444047e414404410014000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a36fbe957f5a9878e68889ca7cf1502c0915937dd6c03a09e2be79933cad77cc1ccbd38543af70a7cb85ce708585cc17f894f1b28b772804f8b8662b466e33bee2a4dfbe51e0cd2d09cd70bab619a5d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c885 : Box (0x40030002081004020000000000000000000000, 0x200000000000000000044444047e400000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x454be128c266f013094a3e6eb46f793a2daf26b2c178a4cfcb1fe95126ef351f8d76c9377bac591952d093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c886 : Box (0x40030000081004020000000000000000000000, 0x200000000000000000044444247e400000000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x1d6869f38551b4eb7563b756a6eb0a09eaec76c4c26e1eeabf6d130f9f8f9387023af96a111920127df79824ce12d5ba8842f230b503cdc6ef14fc356bc398cc69f7dbc68a0d3dc6a20d4b25b593dc6f0b0f0bd7a3a393952eb12749dbd4fc9b44f94fba93d794957567e3a5b634494ddbca9c950eb680db180da1c8c7fb47c2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c887 : Box (0x48010000081004020000000000000000000000, 0x200000000000000000046444047e400000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xa43ba5fc1c6f2d534bcf986daae0571fc3a93d72aa49787745fbb0ba7ca7dc4844d268165b42f1240f2b7541e2d165712f3e5ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c888 : Box (0x40010000081006020000000000000000000000, 0x200000000000000000846444047e400000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x9533a77e7818f0db89c485654f1dd7136cbe07523f6aebe583e89eb4ad12a3ce959592d1fc3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c889 : Box (0x140010000081004020000000000000000000000, 0x200000000000000000846444047e402000000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x154248850e6350e4963dab070b0e7c34d44989f6147835daf901e3438163b6b300f9885dac97e50fc795a6778b7821cf692b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c890 : Box (0x40010000081004020000000000000000000000, 0x200000000000000010846444047e402000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4915420502d0a654baf1377a24098b7ae84255bbd2ef9e310024b1ee434d07f9dbcfbc50ed84950f989694fccae520487fcbd69b50ffe167f9071e053c22a5d62bf912baf6b4da95a260e3c151e0b3c22a5de292a5dfc1eb84ea44f726f4bbd4774dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c891 : Box (0x4000030000081004020000000000000000000000, 0x200000000000000004044444047e400000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6475c926a175df12243e5d66942faec5ecba87c1e8cd45776a7091a1aa8cc6e251bd7ee1eaf0ab9a96035cb54a863abf7934f34069f9237c4953eac46a336b45dee2445def44c048fa6a7705ba4e134d0ec2b3c2d2beda87db7938cdae617d993c921ee34a9e93b5afc8adc52d46abec45b5c92ecb9f2342cd4a9ab35a10da6c0d16fc47dd47e72cec378252e1b6bff23135da8cf38cda19f34af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c892 : Box (0x4000010000081004120000000000000000000000, 0x200000000000000004046444047e400000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x11239ca2d3fa010e686f143352d8f19bc44de52043961c37c2f16b1f6b21d66ebf10a857bafc50cde6e1fecfc9f3e1b7dc585481b2606df3c5b95e1885d17c3955db7cdc913e5deaebc102d7e605ece15882bd012c8795e289be61620c6e1e7c19b7cdc9f9924921dc690cf0f109cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c893 : Box (0x4000010000081004020000000000000000000000, 0x200000000000000004046444047e400100000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2b3d7ddf5c449d7e5eb1a749f9af5a569952e5395f2a53f1aba6d89a95dd68b509887ce3e57d9a1979172196589f8a5c2d52ea731a97a969394a243cae89825a6a330490a6729cada6a3764a5f5cd272903a732b86609606352fae693c72b72e0be2f935dc46c0cac469f0e9e92b85b036bba5153451278da99ae5f592a6c91190e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c894 : Box (0x400010000081004024000000000000000000000, 0x200000000000000404044444047e400000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x754a55bc30e048a24bbfbf326270c6e9ae707cbf7b04347e6957b54755a44f092ba2d123a5107486b5059f8e12d35aba2a5785f57a3172825efbea60b2a6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c895 : Box (0x400010000081004020000000000000000000000, 0x200000000000000404044444047e400004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2ed7ee736eb01ad5ba52f74a9c88fcc08c6734cefdf14abade06a2cd6af28087569a93adf1be58295d3578b118e2354b2a70cf5698d5abaee7299a7ab4f834226ac06ae489ebe578edbb8139cac3e2e0b44e161d3804894bf2b50632cec37338d188b4f48260ab556967c73eab4a3f7ce79c2a295b52d37dcf934dd8bdadb8d8384a2c70af478aea63cafe9b8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c896 : Box (0x10000081004024000000000000000000000, 0x200000000000000444044444047e400000000000000000000000000) :=
  ⟨k 4 6 4 3 9 0x2a45da26946719a3dd52ee7f471aa89fc1a9535aeb69f76a430a0b7298b70a78ca86345a259971b745d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c897 : Box (0x10000081004020040000000000000000000, 0x200000000000000444044444047e400004000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x361227fd301b34d168d20b21bcbfcd49d3f4c179469cd3b523e1f4654178ff2683ddfa744f8b84b5f75f95a83482fc7cabb50bb9aad1ae9534cf6db74a3153d123c9a758784ca45bcf351ed6392af85f2a5f7dd9a0979598e26839c51dcd5cc1795f1006cf7e26e4133ef3fe7db7150859a97dcd72632ffa6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c898 : Box (0x10000081004020000000000000000000000, 0x200000000000000444044444047e400004040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x39a57e576cf12d75bbae91e0b35aa78574b99f12be6c99107d7335f14b04c5d70a6cf772634d93b9ae6344add4e6d013f29d1327c6f91aed580d2a6095afe7b1ac74641eb412ec69804f16796ac69a16e9d3bf70da95dcdc58b03fc4f56ad36561896336b3bc31ad65378698e8834eeaf9cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c899 : Box (0x400000010081004020000000000000000000000, 0x200000000000000000045444047e400000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3a5c9c73ca5721b69b17ee5f3cdc6eb34e1bf252f3c806218dcf4a05dc852a7c3cbf1b4e8ed7a9e6e392f922c726e5f24bb95094f6e1c4759f1ba953e1eed9c9931988d5a749348828fe1739525ad96f420dd13d5b3c59aae5d0ca7891eb5d6912ad4945baad15371ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c900 : Box (0x4020010081004024000000000000000000000, 0x200000000000000040045444047e400000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x34950b80b7c63c65de147d4945b2cf3cca53bbcedafd7ffde464c745a6d8cb90b342cd4d7c2532a6a5ea45bb93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c901 : Box (0x4020010081004020000000000000000000000, 0x200000000000000040045444047e400004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7e7f3dcd5698e910e16a472e2843bb9127f393c93939548d6a2b96853cd89f134988dfcd937cda6b269319d8dd251eab426f95be12453cdc82346be4d31ef355ac420d42675fda6ebb686a5a8f968988bb4169731229719f5f3c0da2a19f3b1bddea8c4d2be573d17a92b1216767bd178cc795ba54f0582d76a2e5190a885c5631d83e8f55a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c902 : Box (0x4000010081004020000000000000000000000, 0x200000000000000040047444047e400000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2925dcc527eba4cd37cdafe4f75f2fd4e5cf31d0dcbce812a3f619c684af5874afc623544ae26287e30775c5d2df16dd30934c28d9559be589ad65cf6bb4f1f44ab7076577781a97b9089d2dc2dc8b989016a5390c76ddb6e98ecbbed69cedba47f515faca9a6476d0edba2dec7436f7353e2c86fdfca0b70705d1324a907a964b7507d10d3f1b918b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c903 : Box (0x1000010081004020000000000000000000000, 0x200000000000000040445444047e400000000000000000000000000) :=
  ⟨k 4 6 4 5 12 0xacf1d19ebb952f888c626e7028db04f354e2dd92ee15387c34888cdc70ef072214b82a2e9253d827a71b54f4a293f1c062d561bb9fc393⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c904 : Box (0x100000010081004020000000000000000000000, 0x200000000000000040545444047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x394ee05d34abe5fc9cbe4939c6d5bd47c3202dd6eea98674de93678929245faa131392d5486a9433e4d0aaf2b81ab43c0229ee9266aa24f09e93b7292b2a666dba96562a45a22cabace51178d59b8f86ab790c4dc9f7eade6c32ab8ea74552faf8bc4c3211551ca9e0d39a41b23dfb4776799087896238187d1253e96a9e4bc3daa1f8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c905 : Box (0x10081004020000000000000000000000, 0x200000000000000050545444047e400000000000000000000000000) :=
  ⟨k 4 6 5 4 14 0x3153e56a9716e966f36ab311a4bd7bd8fa5a242cc28a5a1795b252cecf7b8c45e5391cfabc5fd22d56f8c5273ed18d56d51cfb443c8ef2a2d72efbb0c0ad4b627dccb2b5aae752e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c906 : Box (0x400000100081004024000000000000000000000, 0x200000000000000000045445047e400000000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x792a35d3d0d142e04b5a85e48b988b5ab5db9d5a3354ced9ce8d5255893e9be7ddba4d1ae5c78dfae1987caba1953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c907 : Box (0x400000100081004420000000000000000000000, 0x200000000000000000045445047e400004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x548e568c64182559f4f827d4d31c49dd8256fb5bbd0f0e3caed6afaf4145472520d34a616a1ffccdc6cd5cf6a223d6e392d95e9968bb2a7b03c8da55d92972928ded63378834e171e93f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c908 : Box (0x400000100081004020000000000000000000000, 0x200000000000000000045445047e400404000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x7cae4430cae72d4047e78b97bf2f9a5d4d2ee61f691ec471f6d4a5a177e211a235cb840c0478f2b72c4ba95d4f605b412f4d734ce52d4fcd17e50ef98a57261e9c323685fab7415725d2e5e034074372f468d7d89a369668b961b13caf4b2a6e95db47222ed52f98c2f9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c909 : Box (0x40000100081005020000000000000000000000, 0x200000000000000040045445047e400000000000000000000000000) :=
  ⟨k 4 2 3 3 2 0x4dd72⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c910 : Box (0x40000100081014020000000000000000000000, 0x200000000000000040045445047e401000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x54b871aa95e64a054301da7337ffe62964462d736dd820ae17ce554a95d0f2b6543e4e3de4b34a505764bd538cb2d42a00a5ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c911 : Box (0x40000100081004020400000000000000000000, 0x200000000000000040045445047e411000000000000000000000000) :=
  ⟨k 4 7 2 5 9 0x1bb40eac3591b130816c9c5559dc6d978ee1529c64a550c067b52f11ae392d5247d976abb11c6aced5e9387dd544b2571b173cc36b1fcbcac5bd42c158e4e67cd53f7c11163352bfcc902d1248ee869cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c912 : Box (0x40000100081004020000000000000000000000, 0x200000000000000040045445047e411000400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4c515a5c02d52769714362ed52a06b8f2b54cad1e7bb8df9e65ef6e50c25672ae4334ab654a71a392ca7a05f4d6c9dcce7b7a6ef0c77f94a42c4fc545ee7af4a0db2422e96b958cb98cd50b5bded6aff6bd5dc6ca12784c4e3ecd1c2993b4a3eae9dcb9e7ab77bd1215c6eabe1aa94a163d7169b4e6b9373161739a723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c913 : Box (0x100081004420000000000000000000000, 0x200000000000000044045445047e400000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x31ac7ae5398d23365f4621ecba8cddb65b0378d1322ff27b48fb1dce893cd585cc3682d43b110cd68ba31006ddeed4c5b531a7d60a49de50cf25585eed63dabf1028b01ad461a2c935f0344fadd9eed5d972b0374ed517d1951042d2238d6aa1f8e17ef4efb47b478c279b9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c914 : Box (0x100081004020000000000000000000000, 0x200000000000000044045445047e400400000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x1534bb9873f76e6673c2b122c82b93e765b66a1396964ae34f18245ccb3c36e9cbe2e69f2b9fca7dd59dad01bf472ff3f5efbab5ab3a268b52b14bbdf7eae7221d6189789d28d228834e69953649528ea4aa17a2408fbfd78cd13c66c91af47529a685a28c7d59a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c915 : Box (0x4000001081004020000000000000000000000, 0x200000000000000000045455047e400000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x89d571ecd74d016724e74592e2f860b6c8f44ae71da5cc59e6d73e4b0a3178b81d2ee63470fcb45d573f95ceacf868aacdbf12aceafe98b05afdf36a530c6973da3cc3f7e1ee71ba571a31734cb68a8d345b6b5ca86b992f87e595349a5dd3ba2a1f19feeacdc6034bbe5076c0d29c158d30f6437bbef724e30976e925fe96598ac4b62c86a1eac63c86fd756ee321a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c916 : Box (0x400000001081004020000000000000000000000, 0x200000000000000000445455047e400000000000000000000000000) :=
  ⟨k 4 6 4 5 8 0x2e4ab8cd6aaac08468d743a73f4a7719a97e076ebe17c56c3cadc69571af536d37d15725abf8b61ee7d68b261afd157f0c341bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c917 : Box (0x40000801081004020000000000000000000000, 0x200000000000000040445455047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x72141adcc75b15a6d258c88818966b4472d1442b31dbe70a767d0eebde157fbe668f16c8296e6f4d5c95570b1981fcf2987ff51af926565c6f3bb178968cf14bba2c2bd7a679455c2bd78185006bd7f1d25cfd37cee7bfdf3159953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c918 : Box (0x40000001081004020000000000000000000000, 0x2000000000000000404454d5047e400000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x292334abd17a5b45ee3233cadf9aafc9e6e9e9b57a31599a55bf8deb4cf4d467034a9d5f5ce9c6a2d5535c9f2922355945ca9e668556e3cacc6e9cb957a30b681270a9b549683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c919 : Box (0x1081004020000000000000000000000, 0x200000000000000044445455047e400000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x2ac7c93df0b78e4bde3d31af7e3173ccb33dd8f467aa0b5cf97bf02b11b34467c781b67e075cb8cf11724929b26eba930da57f0539675f823d51a7cdb2fc32e7997e7d6750138140af0fb718a7f1b6ebe25a3362c9982d1289a473afa7a4cfd5c7ca6946b8d67b94d3cae72ace009556c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c920 : Box (0x100000081004020000000000000000000000, 0x200000000000000000045455147e400000000000000000000000000) :=
  ⟨k 4 7 4 4 10 0x223b773a5dadf2c2be4ed073e711085f94d942f9ee03c0d84d23b171e037cf71eed1db698a3057e382f26f96951755fcd9a4f34bcadc69a0acf3c2765d9a11c8982d23ade349aea9f1a17dd73cc0633696b8d2f95c2baf368cdb4d1444e0887e5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c921 : Box (0x1000000081004020000000000000000000000, 0x200000000000000000055455147e400000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x36dd106be8aaffcdd48659ef55c56899a02d6be79d2c8e9499a56e58f7175e965348e95c5f4aaf0481713482bf2f468240a79b2fd4f78ac7694d23b8e27e5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c922 : Box (0x81004020000000000000000000000, 0x200000000000000000155455147e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xcb1b683712bad32f2184d2aeaa534abdf39a63dd33ade55c29cb29b19b7faf2d3e639ef898a2eab41e2a92b375c4759ba28e8e39f1a5f39abc8774e381b435af95b7d75daf4ac0a7bd96aaf26b9329ce8b48e0545933d1b3c2a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c923 : Box (0x400000001081000420000000000000000000000, 0x200000000000000000044444047e404000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x4f24db88bb568632e60c9686b1f86ca395a2fdb2a77b3df4c16a77204fba9ab50cd76bedcbfd8eb2c6b2ce99d2b054fd91189714c307959ede0b7d83c95336d16630603781734a92f3205436a96368c6ed7de55c66da7e2b8b6190f9448c50d4a51e734af4a1afd6c395c19537cbe68f0582cabf1a25ab41bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c924 : Box (0x400001000181000620000000000000000000000, 0x200000000000000000044444147e404000000000000000000000000) :=
  ⟨k 4 5 3 5 7 0x905ebd227952d99138ca1de8c681cc6035ea0b39af464f044c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c925 : Box (0x400001000181000520000000000000000000000, 0x200000000000000000044444147e404200000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1e9d23272b9512c1b2429c33ded847751aecb95b089699ba5963ce5685fe3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c926 : Box (0x400001000181000422000000000000000000000, 0x200000000000000000044444147e404300000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x7350f834398f774c2bc419a5c6959cd0292108939a2317641b74df770657b0de82af3ead264375b7f8e779b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c927 : Box (0xc00001000181000420000000000000000000000, 0x200000000000000000044444147e404302000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2d3ec14ea0c8fe350e6385b1a87f66108663dbef7592bb2e157b9cd4390d69a2853270e0c90535e7f37b20db35663b707d58d6b3566eb35c87082291ec3690d668339b259560b878e2eda0acc29e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c928 : Box (0x400001000181000420000000000000000000000, 0x200000000000000080044444147e404302000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x74a4dfa4182789a9c65c6e94a040bc98331c4dc9ae701a45e569b40a39c0d4da55a5e0d36e5e950a3decb06630acc6b1e96b8e950b82c71a693b2e097be36b0c29af301ae7610bd797ba6dff3dd698f93d71d930ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c929 : Box (0x400001000081000424000000000000000000000, 0x200000000000000000044444157e404000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x238110a2ed5db94e8864c0bbabce9248b619a91e02a85bdb23a2ad23903776b549eebb7299937196dc3a560b6a02eb14a516d3266b5289263de6e914fe930c2f07399ca135ae8708f7b16a3dca9c81bb848f775d2812421b23ce9013d5829561bb35eae611eee9f2d84ac89826ebf2d84ae876cd73744ce93a4b36c2d0295644deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c930 : Box (0x400001000081001420000000000000000000000, 0x200000000000000000044444157e404004000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x18a01d2e3d58be88c9e2c3a1abca1aa9b2e0b5c715a274a29c1130c4b64e2d44875715c672f00e3e4916e360664c0b54809dae35481e76e298fc8b71973f4ad1cec32b5af15f3658e758f87d02db87d0ccdd9e35d20fead8adcb2cdbe5819371abdc1cda44c736c73209783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c931 : Box (0x4040010000810004a0000000000000000000000, 0x200000000000000000044444157e405004000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x9cfb2c38dc2cbd6ba55a6ac171222bdd5f5a9b1f064c26ea33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c932 : Box (0x404001000081000420000000000000000000000, 0x200000000000000000044444157e405084000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2da47a5316a5069cae812d2b95a8b6fb74abe639d73dab0a89a4ecb8636e2dfa785c65ab7a6e350eb78102dd72a65d801fc33504f9cf9c64c694232b4610bbed162b1d69d5caad76045cd6e169582db7f912c65b44bc1d0dc6ef1d374d580dd0c35c96d6a22656b5df7532e5408bd4ea372da4596d5a7d32260b58ed5e0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c933 : Box (0x4000010000810004a0000000000000000000000, 0x200000000000000000444444157e405004000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x6b70e5ddeb52c71afcd3e59cb56e721a05d28cdaa69922d198320ee2fe8411116f9db3b73b78a51a699939cdae26e68d5b0ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c934 : Box (0x400001000081000420000000000000000000000, 0x200000000000000000444444157e405084000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3aad0ed6be1703024d94d1adcd32db87426289eb4d5a920ddd6f86d8f5ab6a765c2b5fa932e9912f069b56b752242b96d54913f0eb4b424db8d72c26a1adcd38532ebb70fa08a25d178b4780d73d1456d5c4dbad1c95bf5d68e35acd6c55288f088c4535b85ad3c1e3c1d52bc52af9e34bc3d26c3b2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c935 : Box (0x400000100081000520000000000000000000000, 0x200000000000000000044544147e404000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x354cefde9539c2eb76b63b69ddeebbadfe9b13bdb95f3bbe358ba73e144d5269b1dd9fab4832d39634cf2fcdd2c493f1a54e496008bea31a23718630035d2d9efce798a6d1691faae3c6ebec424c006b7e0f0f6f0a2f14fce2651bc51e5af2d62635ecd127e7a5ba432d5c6ba257dd9a00c69a315fd649d51af29c6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c936 : Box (0x4000001000810004a0040000000000000000000, 0x200000000000000000044544147e404100000000000000000000000) :=
  ⟨k 4 5 3 5 7 0x4a8092228b7de8d4cc6957019b67baed28d936f1733ed5d49957896673e31cc5ba478b9e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c937 : Box (0x400000100081000420040000000000000000000, 0x200000000000000000044544147e404180000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3e70fb95c4aef60f9333e8db025f58ed23c77c4f9f5a2a5ee304e571eef9e24acc67916fe27cdf225973ccd073b04199a0e740c2df7e3cacb688076b913c67b718c4221da0331eadf251fc465ef626092cfd53cb916e38da2bffa00f4b9d38459731ad269e7ebe5e63e769bd3c54b95680d6ad7a2e41fadbacf285cc53a21da22d3d5ba5f17cb4a368c76c7761b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c938 : Box (0x400000100081000462000000000000000000000, 0x200000000000000000044544147e404100040000000000000000000) :=
  ⟨k 4 5 3 5 8 0x2299726c24e9b3c2a10235ae4e95f9d1320dd6d72f8bf3a2fa6e061381153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c939 : Box (0x400000100081000422000000000000000000000, 0x200000000000000000044544147e404140040000000000000000000) :=
  ⟨k 4 7 2 5 12 0x3b67bb0459272151ad1ee54acc28d3ec23c16127d8c53bb4674add38bf0ffc9fcae4dc7a342633696e568ca84b35b240585e16ed7cae53db5326fca2629b3da097198db1fc6d22edf6090044ca371b616c7734ef088e320e987cc7ec14daa5c185ca77da316fb31e91328dcf334e57d0e761d978a572af335afc20ee92cf35279b0b2cf375f6afc481a51bd293c46d95f18655953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c940 : Box (0x400000100081000420000800000000000000000, 0x200000000000000000044544147e404102040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4edabf8dfc2b6f16694beefbc371a4d3aa2e978006a6cd2af6a235a67b56b39b4ce2cc619f0234af5db84db90b5c8b4e76bf04682198d22dc65b48fc59ede3d68f38c14df6519f678b193cc72e741a59077bb88da267b4a9ad331ed3c573a4df07434c768d5bff088086ab52b04f6926c17181b31913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c941 : Box (0x400000100081000420000000000000000000000, 0x200000000000000000044544147e404102040800000000000000000) :=
  ⟨k 4 7 3 4 11 0xaf40ef569618e53988d3e064ebd84adc6b93af61cf089e013998d16a570df6ae4075b6884fadb84327a349c9d29adb145951f982e08fa47b4c725c288d6fc92856054d16da81c6b3592f4615913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c942 : Box (0x400000000081000420000000000000000000000, 0x200000000000000000044554147e404000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xb348ea5dc6931a812d4ca698d29078dbfc6693304b57bc7188d52fab07c732a66448008d3344d591c13e0c47289f33c82c12d5a0d13b5e8e193a6236e98cdf1b8c69ae4978be85709a3a8bbacc6ddf534e94b7c74b4afa1a2e13c24adc7992bcd6e97be7248841ba3ca9a26a8e34a9f6446e3b4ec1e4c8e6bb4d6a9310e45c86db4dc51563ce2c86c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c943 : Box (0x14001000081000420000000000000000000000, 0x200000000000000040044444047e404000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1637bbc536d69a75a0955601744fa78ca82e8ec6b710bc530cacc0b4094c142125a645db2a3dc98b5088449fdae19fc95ee868c1dae158977b5cbab34674a87a524b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c944 : Box (0x4001000081010420000000000000000000000, 0x200000000000000041044444047e404000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x687556fd3bdae5f3944d541c9d96d1a92bcdb246a4909e2c8c5bdddc9e8da239712d8416bce8682a16f9c1eaf55843ed37b446604ba2609db62af5217a9e3e0d23db989765b0aef6bd710079edc1dff6c9f782892b0fbd7371aa5d4c795b8d33dd739dee348504e1f79d96d0743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c945 : Box (0x40010100810004a0000000000000000000000, 0x200000000000000041044444047e414000000000000000000000000) :=
  ⟨k 4 4 2 4 7 0x35b67a2ade051c5e74b70b72⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c946 : Box (0x100000040010000810004a0000000000000000000000, 0x200000000000000041044445047e414000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x14ed9e545be16bd71f28c9ce72f4a85e0b9cacc9a168d325f88a8250d768257f3b4fe0e972bea82b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c947 : Box (0x40010000810004a0000000000000000000000, 0x200000000001000041044445047e414000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xee5eb4bcb80565e150ef51cc16a57600b52bb0c4d9e56fd034a228dc2b94e68794f2bbee94d8a22f677dd7e635a3a69908bf656331af7e52578391a34c5c26afa6ab5fb8234f79f0ca6adee2d5c173d4bf30285b0a837a8e66b566873c5ba769f60e50b8580dc4f8e7fb6946e450f2bb50a85ab585b970f93eddf8345374695630765b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c948 : Box (0x6001000081000420000000000000000000000, 0x200000000000000041044444047e414080000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xe1b44ae2a876e16c2dfe76c5a0e6eb6eed9a76c95ab4f39e304ab52a09cb6a05ad565b41aadb08bb51d7436097243f2406bddbe372dd2d5f290c648e5babf379d96d86ac⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c949 : Box (0x4003000081000420000000000000000000000, 0x200000000000000041244444047e414080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcdbae9461978702f6d1f0b06d427eef773da8a3e33466972df6d451f9054d72fddc8ab5abd51cb55d08424594a7432dad582dc2b18e6ec9fa7425eaa5cc0acbaae9f8cfbea9839dba5c37cc297109c8dbcdc0c2b1aebed31c220b68d434cb6c934502d16c7cb7459c5c4fa13b2fa695f13ab7917f1ad497c0aa6c3e55a639bb1a04035f98a7417246e56ac5af76e160ca9cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c950 : Box (0x4101000081000420000000000000000000000, 0x200000000000000041244644047e414080000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x6ed62f269553f3a38473042d5da95da74c795c022c93a7d942b159301a678195fd7c9b5ac4230201a0508115304f01cdd9354b73b1bab6d6b109c08a98ab73cace88b651a37704fd08fa0454f070ac444b27f5cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c951 : Box (0x4001000081200420000000000000000000000, 0x200000000000000041254644047e414080000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x324c8c7ad51ecbc031ed1f0978d54b573473a593e054f1a3b537322e96d2985a6ab275b53be0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c952 : Box (0x4001000881000420000000000000000000000, 0x200000000000000041254644047e614080000000000000000000000) :=
  ⟨k 4 7 2 4 13 0xec95136e169b4c3e4a310e323ce4ed0a35a7c97a14a2eb4c87f5e0e39f9a3912323454c16e1cc3373b48579582dc269ae3956271e349a1c39a62eba5b9444e31aec9ee57bde748905fdf45960ae07c9b2fc3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c953 : Box (0x4001000081000420020000000000000000000, 0x2000000000000000412546440c7e614080000000000000000000000) :=
  ⟨k 4 7 3 4 16 0x2d6877a2b1b34e892b69fb667315b2fcd0c6cb5cec6ab3ebbbf86e1d66e091ab08f2e6fb5b8143de02ed0aaa79c23c16b52e686091aeca412f629a10a913c2e85663cad72e9d164d58e3e1b65d5669442e6e1f68f78195d718b552efe35698acb8ed5bd8b958ac9d13b5afde69e57c3b4ef64af6c597d976d3e17e0d806338dcc8b71be4aa7d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c954 : Box (0x4001000081000420000000000000000000000, 0x2000000000000000412546440c7e614080020000000000000000000) :=
  ⟨k 4 6 3 4 9 0xb1b77b535325c56881594d6e777b4d7191639d92e1cb2eacbbfeb29a43da3bcd8cd0ec992efa6acdb279b785136e6b37fbe80af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c955 : Box (0xc000010081000420000000000000000000000, 0x200000000000000040044544047e404000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x10363bf65d5cf918d72baf9e87d99a451cb5c926c2d49e2d74c5f14f65bece805ed7aae5a4949ccb7a0574b5a91bec765e15493c626a31222336301aab60bbae8799cc8f76898b6d9394f94a9c0d28da372d73bc9e1524b0b71c0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c956 : Box (0x4000010881000420000000000000000000000, 0x200000000000000040844544047e404000000000000000000000000) :=
  ⟨k 4 5 2 3 8 0x16f9ca8e358b49a9ce32c78ef6fbb6c5e417f92666b5cb71b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c957 : Box (0x4000010081000420000000000000000000000, 0x2000000000000000408445440c7e404000000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x8dfae7cc05de92e721d2a5701eb4b06c775cfd722cc5c536ff8e782462356f1af6fcca149ea6c9c696b71d8d9e41e87f551dcb56dd76eee7c73452a6935eb8ef687e380c59d76955ee75f855669f78034d8b5583e939434ce6d84adc769a4917878e78d80c5d2559a1c64311ced100b58f4e473b52e60afb4999aa1e54b14305c2c462d9d2bfcd852ee5b8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c958 : Box (0x4000100081000520000000000000000000000, 0x200000000000000040044545047e404000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3da418baaeba41886b5490c2fc89f453615879d96273cf1d38347e7a58f4e0d7ec4a92d73c74e1edfaed2f59d7b48be3fb94631a34d5a51b4bf0f4a269b25f988d65cf13cd06e901bbb6affa7d9596e79f5eadae8c93658d78b5cef3ccc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c959 : Box (0x104000100081000420000000000000000000000, 0x200000000000000040044545047e404100000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x185db1b99faf85b327888d13637c891117eba353a1cd83449a6735da201e2319d6f3a1aed85bf5d16952e7664c12ee54567634a823924579b659558f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c960 : Box (0xc000100081000420000000000000000000000, 0x200000000000000050044545047e404100000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x44ef28e4487c51f869102bddb228e45dccf947f0bddb6ac30af46e3786d0d727961e16089654ecb67b6d3fa444457e58de76342bb97b6cbdae86fa32a3978aac04ee9ca943c2c76f70b6953d08525cf33dae956e45bce8f8913c1a89de64421c94893af76ad1c9e17cbf7cf13beadbee34c93a04193af6bbda45946e5d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c961 : Box (0x4000100081000420000000000000000000000, 0x200000000000000050844545047e404100000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xaa55f4633cdcf31a873ac2df33c74ba48b6456fb2239f2ae972f79e1513353c92fe2993a39e00da26e5e100dccfe1f6893c72edba2ac3621bda9a5e33c73f083995331a3401b3ca22266bcf2df6e580d227e3faeb6fd2a52a8bfd08dd3037eb61f1788d755e180da2f81b46957d0e7e177381a9dea988ff345fe8ebc478e7b1fc923f8725e2378959751834e574f6341973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c962 : Box (0x4002000081000420000000000000000000000, 0x200000000000000040044555047e404000000000000000000000000) :=
  ⟨k 4 7 5 4 10 0xb36c6f8f55ea55cfc0dd8d0a92ee73cf18efe3b84cd72421728b345bbe3b7dd89e7637cf34e0bd523e5477b1b242385b2fe3a2f11a7248945852572d9cee4a3634d148e94b5cd35cf2487e35cf2218cb3a51f3c966b7dc173cca9f252fce4f781af44cc52358a528a9bae978a72b29ddd0f304b968b713f3dc2f30fed78dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c963 : Box (0x4000000081000420000000000000000000000, 0x200000000000000040044755047e404000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x11406d9344bd5179e657b92628d957365f0bee36521be36c4f382f7267846995361dd79965cad95d8765d70c24b8ef9963f160b46695e3434dc0115321a17d7fef80b72bc82af35e88698af477f85f28cc5d0bb8c4603769ab21d2e15ff6b6c564cdaa01a89cd7c7098e88f261f6e09dab819590d6a73a57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c964 : Box (0x181000420000000000000000000000, 0x200000000000000040444444047e404000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x7355fb8b9e1aa5c62785f1ae77a11a66dba644be2256a5a6466bdf03876a2791a27d9691ab431cf371e0d52e0a6bdf85de5b2d85754fb345e33c02b73817834c8ac54dbed2a7b92f68fbdd170b6b4cc60cedba6b4a3639cbc12a4dce1914e9449920cc560b0afb3cb6c9fd10b827ef865976e09734f66a12c6854164cd8603583ab005a991adf7019d97d09acd4a49b4b50983382e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c965 : Box (0x100081000460000000000000000000000, 0x200000000000000040444444057e404000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2d5972bb515a1591320e830c695374dc6eb8e5d248f956263782d62e148f91e0d7212e8749b2e906d968ebc42e89498adecd2ef3a4ed3a1b939315a54cbf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c966 : Box (0x100081000420400000000000000000000, 0x200000000000000040444444057e404040000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x113518c7b13f247be5e2e734e68d655233581a51b10f9ac8d8988d14572b31b75f78306b618adca2202da6ae50986577b6ab8ad1acb32322cc70816169371468c66930c08f0644604a5e12b36532f4bc94af467355294c4d48ab81ac5d48b2c0c6040c1ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c967 : Box (0x100081000420000000000000000000000, 0x200000000000000040444444057e404040400000000000000000000) :=
  ⟨k 4 7 4 5 12 0xcce9c569ad6ac6b7c96a29aa4d19a8de15f7314e8a386489ab430ac32d5a174a230959aad72b5ca62550c6f3c5227b4d56af89fe786a9713a4d2a9775b01a5decb22f2d52f2b685da4b90cf771af1c9a301b65fc8ca7ba70b5e11f7c3863f29eba2c12da85e819ba32fc2dc28cdb8df1331ae5333ce68c5497272b71f9e057f8681233baddaef7a3e1596c19d976eb4292d0e52f4d8b6ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c968 : Box (0x801081000420004000000000000000000, 0x200000000000000040444454057e404000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x24ede9ce9a77a0d67478325e293219dae8b07ebf1da46f348f325f6e9941f8ca9c7192bce78cd155009eb3541a64289cc4719261de229325e89065cdb6d2933b8cc39cb6da1bd1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c969 : Box (0x801081000420000000000000000000000, 0x200000000000000040444454057e404000004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x72ab2e3657689878baab5b6d61f4d8af3c0d11c25cd59e2c51ab2593adec133d5692a41e32e40d11c92b36ab670592502de9981ae34e41fe35ce9cb8dab3a1a35f146fcad65f71b0e268ded5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c970 : Box (0x1081000420000000000000000000000, 0x2000000000000000404444d4057e404000000000000000000000000) :=
  ⟨k 4 5 4 3 9 0x3a4f6bdf3c2a761ab7207aed5ae94696f2aec4f95893492f2906cab7d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c971 : Box (0x1000081000424000000000000000000000, 0x200000000000000040444454157e404000000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x22e11f781d97ab66335849109a66769d2002325d6e769d2650604c20b12c93a7a3e2ade0585953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c972 : Box (0x10000810004a0000000000000000000000, 0x200000000000000040444454157e404004000000000000000000000) :=
  ⟨k 4 5 2 4 6 0xe9e049d90859276445655df6a535ee94a61a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c973 : Box (0x1000081000420000000000000000000000, 0x200000000000000040444454157e404084000000000000000000000) :=
  ⟨k 4 7 4 5 14 0xecb2b7704b1057dcc146b2a769d317ace0681f97ded03e5681d6c5b4da5e0e9dbf840c0bb1a59f4618dc98a85f39b273de885922c07cf7a2076f933de898df2cc25c254cc9c568b9b68ec5c9d320aa6c9f7372745dd75a69d2072fdcf590c1649ddafadca9ad6fb6e98f6aff6fdf54b2fd9749378ab4498434d331e88740bca9a0ed9a09e07a33726c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c974 : Box (0x81000420000000000000000000000, 0x200000000000000040444554157e404000000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x45cbe96916c983e38b4a4ce992548be880b21abb54512d63344f02f86e34668d74daf5c172347b89eac26775018b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c975 : Box (0x40000000181000060000000000000000000000, 0x200000000000000000044444047e404400000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6e46bc25e819c285c6baa5c60c545459bd0339e64b99f3f2bad60368f04e527750661675e640bbade2609193761994f8b02ee5f804b59a74d5ce45bb5f039af56ee789dad939cd72d098a6eb28fb84d6aa263359b0315cbcc735933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c976 : Box (0x40000010081000060000000000000000000000, 0x200000000000000000044444057e404400000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xfcb25c80df7389acbcd6078a883a62c0773514c8126b02c524abcd0f22317458cd9bd38590ac94cf37b1113c9a25c7d872dd267ba13bedb1aad972480c9335b1705aa408e9c9aed26fe1783e4f8061eddc857c22e7e046833001f5998dd541d60b766a1623625add49416f8c1dd1a56fd6663ada2bf338f386a33802315be00b022b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c977 : Box (0x40010100081000060000000000000000000000, 0x200000000000000000044445057e404400000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x11b75fb1db4b2e9f731c7353ecb2a1cd66c37daf71972673e106c5b796595af8a0be489fc2ad0e6a28b14d1efbf25f6d154d17c1431a52862a74f4c6a1992d1dd6bd31a1084dabb9a7de546bb3eb28aec0b20ef13cf17fa108c54ce7349bf0c1ac66a56b3786a009953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c978 : Box (0x40000100081000060000000000000000000000, 0x200000000000000000045445057e404400000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2969369520dd16cd9502f921cc19caddf578a382c549bf27b5a05c0a1bc862ecfa990e6a189f241b3da100ca9d976e321c88b3059240a06c9781bf4a3319292af0a9bce96c1683d4a9318592cd8d047f92ae691a11813a19674182e1b8eddc82e9e771b2f6242c2b4666367834da0323305d1cd6df72cef7712867978561917f887e1854fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c979 : Box (0x40010000081000060000000000000000000000, 0x200000000000000000044455057e404400000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x24d81996bc9ff016945276b62f32e12be4a2c58217d7f5cfe592b8fc8535274a04d6bcace6a9f56a90462469abbdaacfcb460806b8d06d9e2b5bc5d69ab0261b545177582e2c6c167dcc0ad3ee0413f931c061938aed6b2897a942c93614982a1ee809d170985cb65649f70668286d9c2d5983042b42b818242bb973a80740c9de636ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c980 : Box (0x40000000081000060000000000000000000000, 0x200000000000000000045455057e404400000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x2a5c7ad9a2cf1bb17892b2799174337c0bdab5613355a59be2b286140796614899318b466536f68d76ac4d9536544a9ad72a54e5cbdc6e9bafcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c981 : Box (0x10081000064000000000000000000000, 0x200000000000000004044444047e404400000000000000000000000) :=
  ⟨k 4 6 2 5 10 0xc6f2cde9ce571d2e578dd3e7dbd56ceb4e3d666305aa5e702e966b0f94a33802304e57460a88e3285d6fb06355a0589033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c982 : Box (0x10081000060000000000000000000000, 0x200000000000000004044444047e404404000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xe5f6eb366eb4fb704d030e6c1f9405e2c16882dfca78c19caab83320ad86228978db55b87fa734d66636c816aa5c2a1d6bb68e49e27a6342372df6f80cdd609b1ee4888b34e322dc28e5ddefb7bbe0f59ae71235639cfb0c323311ba5d38ce680906e74ec3900b45b213dd1f6e0c9636d1d19d25cbb854d8b3ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c983 : Box (0x81010060000000000000000000000, 0x200000000000000004044445047e404400000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd5b07e650b13fc91473bb443e0b1a64dd2af9b608b3ae430c336cb7441ae25431db99a1b105685a2413092b3c1e657bb26736444fcf2a50c98436cbe0350992d03ecbb3434e2b8486af3dda35e8734d0b64827499db725be7d0d598331dbf9c035fa8484e8a0592df398d0bdc967e4be305ba6bf5f59896acd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c984 : Box (0x1081000060400000000000000000000, 0x200000000000000004044445047e414400000000000000000000000) :=
  ⟨k 4 4 3 4 7 0xc0ef94d216a54d735bc51c72d08478c1c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c985 : Box (0x81000060400000000000000000000, 0x200000000000000004044445147e414400000000000000000000000) :=
  ⟨k 4 7 4 4 15 0xe57097acd29b7ce2966cf72cfadee592429870877404c350f0305a3b5ca89eed664d3e1e2b7814274b7ff38bf768d72caf76660e5eb5cd31db7ddd2b7f1397e583309b35dc952145bdc25e79a00b489c110d548f4a17762ceb29a4d83ba85b95adb5ad7b96b588ff277c002e6b71be7cf0e68bfc96e07c5f5f34211aa99200171794d8e08e3c32870ce07c46b5b9783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c986 : Box (0x10000081000064000000000000000000000, 0x200000000000000004044445047e414400400000000000000000000) :=
  ⟨k 4 7 2 5 13 0x18b9e170f7231acdda61e5cd9387b94d7e5fa744f2bc0df3c821c42a9d745baa240a86d9cae259a52b8b7f9394d6b82e3261f86ee57c42d9335d922df3385f97cbcb87a5312c84ed6c8c19c052⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c987 : Box (0x10000081000060000004000000000000000, 0x200000000000000004044445047e414404400000000000000000000) :=
  ⟨k 4 5 4 5 8 0x166b8148d75083cdb1dc94c7f8df0663cccd714a13118ad3107a9028b3150a605dad05a14ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c988 : Box (0x10000081000060040000000000000000000, 0x200000000000000004044445047e414404400004000000000000000) :=
  ⟨k 4 6 3 4 10 0x364cfa9a23a68863ca7a905ca70582aadc0fe53d48b7f290597305554cd93e0845e7a95bec1730661354bf1629e216090f0539594db21dd33a016684dab0529ab78b742623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c989 : Box (0x10000081000060000000000000000000000, 0x200000000000000004044445047e414404440004000000000000000) :=
  ⟨k 4 7 3 4 12 0xd6a2d52c992a2a870bf79932fbb94e89aaa137987b256899a2d85ba7e5d16fb72928cfc93af52236ae5265f76b566b44b39b2473781d7ee641ccd906ea4e466b4a69374c65cce64dd1cda13e51271b458184f4a6671b7fcca799b2126ae19cd3ccf2d1376b562702ca6c9ccf9e0415bcd52efc9183364e8d91936c93cbe404a5f29ce54b9d3570ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c990 : Box (0x81000060000000000000000000000, 0x200000000000000004045445047e414400400000000000000000000) :=
  ⟨k 4 7 4 5 13 0x45166464a39e09f3f0f31eadec42cd59a102d7e6eb94d5b998692472d175b8943614b566b378841cd22f857dc7283e86bb96ac6603301afb60fc5c3ecdf71a09d8b52e698e61935e29c8544ea5acd9ae278701993391aa7cf1dae5b362fa18d48c1820b87e14759b95da5b235f2e56e5f960cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c991 : Box (0x1081000020400000000000000000000, 0x200000000000000000044444047e404440000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x103769836dda218aad72edf3c3ad8b65acc04a6cb3dc4b3ee2b1de29f0d26977d5b3d1cff205cd7f95a139802ae6d37815f6407b4d1270356be5f1a433adc70d775bd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c992 : Box (0x1081010020000000000000000000000, 0x200000000000000000044444047e404440400000000000000000000) :=
  ⟨k 4 6 4 5 12 0x10984b4db3c798d473849730543e0a736ce9429acfc6b3712540598eacd75b966b96588e460c60f85a698c5275d9316b9f04d4162db29efd716ea537525f957acc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c993 : Box (0x1081000020000000000000000000000, 0x200000000000000000044444047e414440400000000000000000000) :=
  ⟨k 4 7 5 5 14 0x32eb7ea549071db762be490d6e3b75be708b77ce183eb712d7277f4d02c556847244cf558fe199dd6734d959409cf64cf6e46bbc6710dce76bd62b4a67aa58c5985309729ddb8b7d873b14975cc170a1be66fbe308bf2384917f19010b64c882e6b8545a842dad9b0dfa8292f5cd6625079269ad3572c3b1d66b3accafd38892dc65b5a6eb7d3f538e39679231c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c994 : Box (0x8000010081000020000000000000000000000, 0x200000000000000000044444147e404440000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x15a2b6cb1e72f8db6eb715a63b7264b539a783017c7cbac02727bcd131df66d83a78c14b9885523da9f40cdd64f25f2b92c39c56a90410d54b9c95bee173ba7cea32e496f372c16e335e3740cc89bab11cbc4d4ef6344e664b46e9d67562086234536fbde39079a5011530b15a47a25c889c2eeb15a4305baf2e41c98b7298985c938c49c0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c995 : Box (0x210081000020000000000000000000000, 0x200000000000000000844444147e404440000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x2cdb4d8dce5c0624d6239d66833f2c57af5ed955fc966d7ef97464b56f121f36208d7697238c4434480b85b8c16380ce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c996 : Box (0x10081000020000000000000000000000, 0x200000000000000000844464147e404440000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1f9fa9db4592d25b4fb1307b65d5693303d26dae6ce9d49a4d5bdb863bf2e4b96eb0bfa62356f6e2ad02e4b19b8da9a6617c799f3c140bb204fe56b460f305a0788f19f318efd76cf95d6f4d4cd681f25435e87989331b7b4f8d4b670a24e060cf92443db4a0cd882370f22293f2e930047245ced3ae70658c0fb6c60aa6436cf824b3cb13008d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c997 : Box (0x100081000020400000000000000000000, 0x200000000000000000044445147e404440000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xc4f2fb52f2af14f394c6bd9be35ad19884d9cb704b41c951f1905e82381cb35f43be590c19e2f95244b61ac9eaccd8add2fa77cecb0bbe5891025a5342318936ca1e48181b418c1a86312e8b48fea5af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c998 : Box (0x100081000020000000000000000000000, 0x200000000000000000044445147e404440400000000000000000000) :=
  ⟨k 4 7 4 5 11 0x317be484bb0d0669912f43c7aa5ce002dd6f858cf5b73bb668e24d6684be6253cc8ba8493897d5c2c1692eaa564484c56476b44845fe9b87897a331aaa170572c8ba2527127e3e574c8de78ad09417cbcb05a1712a18cd8242e1344bc2cb9cd76bc721d36bff20c645d33f9fe323ee27cf127ac19c2ed02612b2a1a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c999 : Box (0x10000281000020000000000000000000000, 0x200000000000000000044455147e404440000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x4db39e56b54b502693ecc6d97aa20e8f9ea8f331bcd56337fbca5be0b249642bc948de6c95a82dcba1a4781b98d21adf24b343b58c269012f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1000 : Box (0x10000081800020000000000000000000000, 0x200000000000000000044455167e404440000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x3b219b3dc558f223c2b26297dc76e3345af50590caf133c2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1001 : Box (0x8010000081000020000000000000000000000, 0x200000000000000000044455167ec04440000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x43095315ae088867913a0a3c2e5a578a5ee7b184d3ef7bd71d279365c49c0cadb30213033990c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1002 : Box (0x30000081000020000000000000000000000, 0x200000000000000000844455167ec04440000000000000000000000) :=
  ⟨k 4 7 4 4 12 0xde8c6bae6403f2a123df36f4d1e09759a4d9ef68e99f303d26dfecabaf4b6cf9fb5193efe7e9d0ac72b5572ac824e172d6b4ac1365da9a819a69866940b1360899c4d450cd6411776b1ba1621cb25b5f89304ea88ca80bc4d461643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1003 : Box (0x10000081000020000000000000000000000, 0x200000000000000000846455167ec04440000000000000000000000) :=
  ⟨k 4 7 4 4 13 0xb6ef949e74c574d94bc864d4bed690d6b62119a6effe784dace2eef99913e46234db77d647ba0e921348ba0ce8433a2cdd3a86b89a25e0605ba45439926dbd021b178a1fcb14ae85ec8af08f96e26f22a6b583331b77ad4ad0489374d0c9f2673693774d0cc37cb47fe67cf9479c03a066081e94d4c6e634c3e893e63c8025ad417e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1004 : Box (0x81010020000000000000000000000, 0x200000000000000000045455147e404440000000000000000000000) :=
  ⟨k 4 6 4 5 10 0xac91f48f3e4d0995b44bd6499916ee6defc294718de33ac82882a0979a62903faf104cc4b24dd0295952e437288beccf39e344e4fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1005 : Box (0x10000000081000020000000000000000000000, 0x200000000000000000045455147e414440000000000000000000000) :=
  ⟨k 4 6 5 4 10 0xe9acdcc7b6dd982dd6b122cd4292f3227c0e737ddb672b44b22eb37c673905111c526b3599f960be7c96137af11e88d6b8a6c36fb8b7509074a09723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1006 : Box (0x81000020010000000000000000000, 0x200000000000000001045455147e414440000000000000000000000) :=
  ⟨k 4 5 5 4 9 0x657433a45f16d81be9e4f6801e54d86c73335a40fc67694007b14936dadb6eb12e2598dba81a54d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1007 : Box (0x81000020000000000000000000000, 0x200000000000000001045455147e414440010000000000000000000) :=
  ⟨k 4 7 5 5 12 0x76890e7449f2e177374f6b59981ec5592a1a2e66d4ad6bb2a2633586e7702e46e93925ce568912b5afcbe54db8a61b04e9c8f7add12c499175cbbeecad2a74322ee57c5bb69d03c97eab459916fe9e1764b9b3e6d921d3856bc7b9a286e974acd1cdd93748b3c2e727449ee217d5a049c09a627d95a84fa68906ed5247b0a0a40fbffc7086940a0b8cc523fbbac16ad7e5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x4000081400020000000000000000000000, 0x200000000000000000000000007e000000000000000000000000000) :=
  (s 132 (s 91 c0.h (s 117 c1.h (s 137 c2.h (s 125 (s 151 c3.h c4.h) (s 129 (s 151 c5.h c6.h) (s 145 (s 77 c7.h c8.h) c9.h)))))) (s 117 (s 91 c10.h (s 87 c11.h (s 79 c12.h (s 135 c13.h (s 71 c14.h (s 143 c15.h (s 55 c16.h c17.h))))))) (s 87 (s 137 c18.h (s 133 (s 147 c19.h c20.h) (s 145 c21.h c22.h))) (s 92 (s 105 c23.h (s 93 c24.h (s 135 c25.h (s 129 c26.h c27.h)))) (s 137 (s 77 (s 69 c28.h (s 150 c29.h (s 105 c30.h c31.h))) (s 62 c32.h c33.h)) (s 77 (s 142 c34.h (s 147 (s 125 c35.h (s 90 c36.h c37.h)) c38.h)) c39.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4000081000024000000000000000000000, 0x200000000000000000000000007e400000000000000000000000000) :=
  (s 117 (s 136 (s 91 c40.h c41.h) (s 91 c42.h (s 73 c43.h (s 88 c44.h (s 76 c45.h (s 94 (s 154 c46.h c47.h) c48.h)))))) (s 132 (s 100 (s 129 c49.h c50.h) (s 91 c51.h (s 105 c52.h (s 129 c53.h (s 137 c54.h (s 145 (s 88 c55.h c56.h) c57.h)))))) (s 87 (s 125 (s 136 c58.h (s 100 c59.h c60.h)) (s 137 (s 118 c61.h (s 136 c62.h c63.h)) (s 133 (s 118 c64.h c65.h) (s 149 c66.h (s 145 (s 93 c67.h c68.h) c69.h))))) (s 107 (s 129 (s 136 c70.h c71.h) (s 133 c72.h (s 137 c73.h c74.h))) (s 137 (s 72 (s 118 c75.h (s 94 c76.h c77.h)) (s 67 (s 69 c78.h (s 81 c79.h (s 129 c80.h c81.h))) (s 62 (s 91 c82.h (s 105 c83.h (s 94 c84.h c85.h))) (s 69 c86.h c87.h)))) (s 142 (s 67 (s 129 c88.h c89.h) (s 72 c90.h c91.h)) (s 77 (s 147 (s 125 c92.h c93.h) (s 123 c94.h (s 135 c95.h c96.h))) c97.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x40000810000a0000000000000000000000, 0x200000000000000000000000007e400004000000000000000000000) :=
  (s 98 (s 117 c98.h (s 97 c99.h (s 92 c100.h (s 72 c101.h c102.h)))) (s 94 (s 117 (s 72 c103.h c104.h) (s 132 c105.h (s 72 (s 123 c106.h c107.h) (s 92 c108.h (s 137 c109.h c110.h))))) (s 78 (s 132 c111.h (s 97 (s 117 c112.h (s 123 c113.h (s 129 c114.h c115.h))) (s 117 c116.h (s 107 c117.h (s 95 c118.h c119.h))))) (s 118 (s 66 c120.h (s 58 c121.h c122.h)) c123.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x4040081000020000000000000000000000, 0x200000000000000000000000007e400084000000000000000000000) :=
  (s 100 c124.h (s 94 (s 132 c125.h (s 92 c126.h (s 72 c127.h (s 107 c128.h (s 97 c129.h c130.h))))) (s 88 (s 74 c131.h (s 66 c132.h c133.h)) (s 76 c134.h (s 136 c135.h c136.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4000181000020000000000000000000000, 0x200000000000000000000004007e400084000000000000000000000) :=
  (s 94 (s 133 c137.h (s 93 c138.h (s 149 c139.h (s 145 c140.h (s 137 c141.h c142.h))))) (s 90 (s 76 c143.h c144.h) (s 78 (s 132 c145.h (s 92 c146.h c147.h)) (s 74 (s 132 c148.h (s 97 c149.h c150.h)) c151.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x14000081000020000000000000000000000, 0x200000000000000000000004017e400084000000000000000000000) :=
  (s 98 (s 87 c152.h (s 97 c153.h (s 92 c154.h (s 72 c155.h c156.h)))) (s 90 (s 105 c157.h (s 147 (s 93 c158.h (s 149 c159.h c160.h)) (s 117 c161.h (s 123 c162.h (s 129 c163.h (s 150 c164.h c165.h)))))) (s 78 (s 97 c166.h (s 117 c167.h (s 92 c168.h (s 87 c169.h c170.h)))) (s 74 (s 100 c171.h (s 92 c172.h c173.h)) c174.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x4800081000020000000000000000000000, 0x200000000000000000001004017e400084000000000000000000000) :=
  (s 100 (s 98 c175.h (s 74 c176.h c177.h)) (s 105 c178.h (s 98 (s 76 c179.h (s 142 c180.h c181.h)) (s 94 (s 133 c182.h (s 119 c183.h (s 140 c184.h (s 77 c185.h c186.h)))) (s 90 (s 119 c187.h (s 133 c188.h c189.h)) (s 78 (s 117 c190.h c191.h) (s 74 (s 97 c192.h c193.h) c194.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x4000081000020000000000000000000000, 0x200000000000000000001084017e400084000000000000000000000) :=
  (s 81 (s 151 (s 100 c195.h (s 88 c196.h (s 76 c197.h (s 94 c198.h c199.h)))) (s 156 (s 100 c200.h (s 94 (s 137 c201.h (s 129 c202.h c203.h)) (s 78 c204.h c205.h))) (s 100 c206.h (s 88 c207.h (s 94 (s 93 c208.h c209.h) (s 76 c210.h c211.h)))))) (s 76 (s 151 (s 98 c212.h (s 119 c213.h (s 147 c214.h (s 161 c215.h (s 77 c216.h c217.h))))) (s 98 (s 72 c218.h (s 142 c219.h c220.h)) (s 119 c221.h (s 133 (s 123 c222.h (s 87 c223.h c224.h)) (s 147 (s 100 c225.h (s 142 c226.h c227.h)) (s 77 c228.h c229.h)))))) (s 100 c230.h (s 88 c231.h (s 94 (s 87 c232.h (s 105 c233.h c234.h)) (s 118 c235.h (s 74 c236.h (s 78 c237.h c238.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x281400020000000000000000000000, 0x200000000000000000000400007e000000000000000000000000000) :=
  (s 125 (s 140 (s 151 c239.h c240.h) (s 132 c241.h c242.h)) (s 98 (s 130 c243.h c244.h) (s 131 (s 140 (s 144 c245.h (s 74 c246.h c247.h)) (s 92 c248.h (s 74 c249.h (s 86 c250.h (s 80 c251.h (s 146 c252.h c253.h)))))) c254.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x1000081400020000000000000000000000, 0x200000000000000000000400027e000000000000000000000000000) :=
  (s 128 (s 86 (s 154 c255.h c256.h) (s 74 (s 126 c257.h c258.h) (s 78 (s 77 c259.h c260.h) (s 94 c261.h (s 62 (s 144 c262.h c263.h) (s 126 c264.h c265.h)))))) (s 125 (s 86 c266.h (s 154 c267.h (s 140 c268.h (s 126 c269.h (s 147 c270.h c271.h))))) (s 137 c272.h (s 131 (s 105 c273.h (s 129 c274.h c275.h)) (s 116 (s 86 c276.h (s 77 c277.h (s 140 c278.h c279.h))) c280.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x20000081400020000000000000000000000, 0x200000000000000000000500027e000000000000000000000000000) :=
  (s 87 (s 118 c281.h (s 130 (s 136 c282.h (s 84 c283.h c284.h)) (s 128 (s 154 c285.h (s 77 c286.h c287.h)) (s 120 c288.h c289.h)))) (s 135 (s 69 c290.h (s 118 c291.h (s 154 c292.h (s 150 c293.h (s 78 c294.h c295.h))))) (s 129 (s 103 c296.h (s 92 c297.h (s 82 c298.h (s 77 c299.h (s 67 c300.h (s 73 c301.h c302.h)))))) (s 147 (s 73 c303.h (s 130 c304.h c305.h)) (s 99 (s 150 c306.h c307.h) (s 81 (s 128 c308.h c309.h) (s 105 (s 118 c310.h (s 119 c311.h c312.h)) c313.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x81400028000000000000000000000, 0x200000000000000000002500027e000000000000000000000000000) :=
  (s 128 (s 145 (s 147 c314.h (s 152 c315.h c316.h)) (s 133 (s 140 c317.h (s 147 c318.h c319.h)) (s 149 (s 147 c320.h c321.h) (s 121 c322.h c323.h)))) (s 131 (s 142 c324.h (s 157 c325.h (s 152 c326.h (s 162 (s 149 c327.h c328.h) c329.h)))) (s 119 (s 133 c330.h c331.h) (s 140 c332.h (s 133 c333.h c334.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x81400020000000000000000000000, 0x200000000000000000002500027e000008000000000000000000000) :=
  (s 92 (s 125 (s 147 c335.h (s 129 c336.h (s 81 c337.h (s 93 c338.h c339.h)))) (s 118 c340.h (s 126 (s 139 c341.h (s 83 c342.h c343.h)) (s 128 (s 77 c344.h (s 147 (s 94 c345.h c346.h) (s 129 c347.h (s 135 c348.h c349.h)))) (s 130 c350.h c351.h))))) (s 77 (s 147 (s 125 (s 130 c352.h (s 151 c353.h (s 129 c354.h (s 140 c355.h c356.h)))) (s 128 (s 90 c357.h (s 76 c358.h c359.h)) c360.h)) (s 152 (s 125 c361.h (s 133 c362.h c363.h)) (s 142 (s 129 c364.h (s 146 c365.h (s 128 c366.h c367.h))) c368.h))) (s 82 (s 128 (s 147 (s 78 c369.h (s 91 c370.h c371.h)) (s 157 (s 81 c372.h c373.h) (s 142 c374.h c375.h))) (s 125 c376.h (s 131 (s 157 c377.h c378.h) (s 116 c379.h (s 119 c380.h c381.h))))) (s 129 (s 128 c382.h c383.h) (s 131 c384.h (s 128 c385.h c386.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x40081000120000000000000000000000, 0x200000000000000000000400007e400000000000000000000000000) :=
  (s 94 (s 128 c387.h (s 140 c388.h (s 149 c389.h (s 125 c390.h (s 131 c391.h c392.h))))) (s 82 (s 81 c393.h (s 93 (s 66 c394.h c395.h) (s 79 c396.h (s 123 c397.h (s 105 c398.h (s 99 c399.h (s 66 c400.h c401.h))))))) (s 88 (s 74 c402.h c403.h) (s 118 (s 74 c404.h c405.h) (s 130 (s 64 c406.h (s 40 c407.h c408.h)) (s 64 (s 74 (s 136 c409.h c410.h) (s 66 c411.h c412.h)) c413.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x40081000020400000000000000000000, 0x200000000000000000000400007e400100000000000000000000000) :=
  (s 128 (s 123 c414.h (s 81 (s 99 c415.h (s 78 c416.h (s 159 c417.h c418.h))) (s 99 (s 74 c419.h (s 132 c420.h c421.h)) (s 93 c422.h (s 87 c423.h (s 69 c424.h (s 57 c425.h c426.h))))))) (s 116 (s 120 c427.h (s 85 c428.h (s 78 c429.h (s 71 c430.h (s 64 c431.h c432.h))))) (s 119 (s 85 c433.h (s 93 c434.h (s 125 c435.h (s 77 c436.h (s 69 c437.h c438.h))))) (s 125 (s 80 c439.h (s 152 c440.h (s 136 c441.h (s 88 c442.h (s 72 c443.h c444.h))))) (s 131 (s 74 c445.h (s 83 c446.h (s 146 c447.h c448.h))) (s 98 (s 143 c449.h c450.h) (s 81 c451.h (s 74 c452.h c453.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x40081800020000000000000000000000, 0x200000000000000000000400007e400100400000000000000000000) :=
  (s 74 (s 136 c454.h (s 64 c455.h (s 76 c456.h (s 94 c457.h c458.h)))) (s 94 (s 128 c459.h (s 86 c460.h (s 116 c461.h c462.h))) (s 86 (s 85 c463.h (s 76 c464.h c465.h)) (s 78 (s 154 c466.h (s 128 c467.h (s 140 c468.h (s 146 c469.h c470.h)))) (s 66 c471.h c472.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x40081000020000000000000000000000, 0x200000000000000000000400007ec00100400000000000000000000) :=
  (s 97 (s 128 (s 100 c473.h (s 94 c474.h c475.h)) (s 116 c476.h (s 131 (s 74 c477.h (s 98 c478.h (s 80 c479.h c480.h))) (s 125 (s 74 c481.h (s 98 c482.h c483.h)) (s 98 (s 143 c484.h c485.h) c486.h))))) (s 87 (s 74 (s 76 c487.h (s 64 c488.h c489.h)) (s 98 (s 64 c490.h c491.h) (s 94 (s 128 c492.h c493.h) (s 78 c494.h (s 86 (s 79 c495.h (s 58 c496.h c497.h)) c498.h))))) (s 132 (s 74 (s 93 c499.h c500.h) (s 94 (s 128 c501.h c502.h) (s 86 c503.h c504.h))) (s 142 (s 77 (s 128 c505.h (s 116 c506.h c507.h)) (s 67 (s 98 c508.h c509.h) (s 85 c510.h (s 116 c511.h (s 98 c512.h c513.h))))) (s 147 (s 72 (s 125 c514.h (s 128 c515.h (s 116 c516.h c517.h))) (s 125 c518.h c519.h)) (s 94 c520.h (s 88 c521.h c522.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x800481000020000000000000000000000, 0x200000000000000000000404007e400000000000000000000000000) :=
  (s 92 (s 74 c523.h (s 90 c524.h (s 130 c525.h (s 82 c526.h c527.h)))) (s 120 (s 87 c528.h (s 133 c529.h (s 140 c530.h (s 91 c531.h (s 77 c532.h c533.h))))) (s 78 (s 140 c534.h (s 132 c535.h (s 142 c536.h (s 117 c537.h c538.h)))) (s 71 (s 129 c539.h (s 117 c540.h c541.h)) (s 148 (s 74 c542.h (s 90 c543.h (s 86 c544.h (s 84 c545.h (s 66 c546.h c547.h))))) (s 155 (s 64 c548.h (s 57 c549.h c550.h)) (s 162 c551.h c552.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x481000020000000000000000000000, 0x200000000000000000000484007e400000000000000000000000000) :=
  (s 116 (s 129 (s 97 c553.h (s 92 c554.h (s 132 c555.h c556.h))) (s 133 (s 92 c557.h (s 87 c558.h (s 135 c559.h (s 159 c560.h (s 123 c561.h (s 93 c562.h c563.h)))))) (s 125 c564.h (s 130 c565.h (s 132 (s 145 c566.h c567.h) c568.h))))) (s 140 (s 136 c569.h (s 86 c570.h (s 91 c571.h (s 81 c572.h c573.h)))) (s 119 (s 92 c574.h (s 86 c575.h (s 146 (s 135 c576.h (s 129 c577.h c578.h)) (s 80 c579.h c580.h)))) (s 125 (s 96 c581.h (s 86 c582.h (s 136 c583.h (s 146 c584.h c585.h)))) (s 137 (s 86 c586.h (s 136 c587.h (s 146 (s 92 c588.h (s 95 c589.h c590.h)) (s 151 c591.h c592.h)))) (s 107 (s 133 c593.h (s 132 c594.h c595.h)) (s 143 c596.h (s 149 c597.h (s 133 (s 142 c598.h c599.h) c600.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x400081000020040000000000000000000, 0x200000000000000000000404047e400000000000000000000000000) :=
  (s 116 (s 132 c601.h (s 147 (s 125 c602.h (s 76 c603.h (s 90 c604.h c605.h))) (s 142 c606.h (s 137 c607.h c608.h)))) (s 131 (s 135 c609.h (s 117 (s 79 c610.h (s 140 c611.h (s 146 c612.h c613.h))) (s 105 c614.h (s 153 c615.h c616.h)))) (s 128 (s 91 (s 147 c617.h c618.h) (s 136 c619.h (s 121 c620.h (s 81 c621.h (s 76 c622.h c623.h))))) (s 140 (s 136 c624.h (s 121 c625.h (s 91 c626.h (s 96 c627.h c628.h)))) (s 125 (s 121 c629.h (s 136 c630.h c631.h)) (s 98 (s 137 c632.h c633.h) (s 137 (s 92 (s 96 c634.h (s 136 c635.h (s 91 c636.h c637.h))) (s 95 c638.h c639.h)) (s 146 (s 105 c640.h c641.h) c642.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x400081000420000000000000000000000, 0x200000000000000000000404047e400000040000000000000000000) :=
  (s 91 (s 92 (s 66 c643.h c644.h) (s 72 (s 146 c645.h c646.h) (s 132 c647.h (s 62 c648.h c649.h)))) (s 131 (s 92 c650.h (s 120 c651.h (s 71 c652.h (s 148 c653.h c654.h)))) (s 116 (s 135 c655.h (s 147 (s 93 c656.h (s 75 c657.h c658.h)) (s 129 c659.h c660.h))) (s 96 (s 128 c661.h c662.h) (s 121 (s 140 c663.h (s 98 c664.h (s 92 c665.h (s 128 c666.h c667.h)))) (s 81 (s 156 c668.h c669.h) (s 76 (s 146 c670.h c671.h) (s 129 c672.h (s 105 c673.h c674.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x400081004020000000000000000000000, 0x200000000000000000000404047e400400040000000000000000000) :=
  (s 142 (s 96 c675.h (s 116 c676.h (s 76 c677.h c678.h))) (s 62 (s 91 c679.h (s 76 c680.h (s 136 c681.h (s 121 c682.h c683.h)))) (s 72 (s 54 (s 166 c684.h c685.h) c686.h) (s 92 c687.h (s 82 (s 76 c688.h (s 60 c689.h (s 64 c690.h c691.h))) (s 76 c692.h (s 91 c693.h (s 97 c694.h (s 79 c695.h (s 73 (s 117 c696.h c697.h) c698.h))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x400081000020000000000000000000000, 0x200000000000000000000404047e404400040000000000000000000) :=
  (s 74 (s 131 (s 105 c699.h (s 92 c700.h c701.h)) (s 116 (s 150 c702.h c703.h) (s 96 c704.h (s 136 c705.h (s 121 c706.h c707.h))))) (s 82 (s 116 (s 142 c708.h (s 54 c709.h c710.h)) (s 104 (s 131 c711.h (s 121 c712.h (s 136 c713.h (s 146 (s 66 c714.h (s 81 c715.h (s 91 c716.h c717.h))) (s 151 c718.h c719.h))))) (s 128 (s 91 c720.h (s 84 c721.h (s 77 c722.h c723.h))) (s 92 (s 123 c724.h c725.h) c726.h)))) (s 62 c727.h (s 142 (s 146 c728.h c729.h) (s 92 c730.h (s 64 c731.h (s 104 c732.h (s 128 c733.h c734.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x400000081004020000000000000000000000, 0x200000000000000000000444047e400000000000000000000000000) :=
  (s 116 (s 123 c735.h (s 131 c736.h (s 128 c737.h c738.h))) (s 136 (s 123 (s 144 c739.h c740.h) (s 144 c741.h (s 129 c742.h c743.h))) (s 138 (s 131 c744.h c745.h) (s 128 (s 92 c746.h (s 85 (s 82 c747.h c748.h) (s 99 c749.h (s 78 (s 155 c750.h (s 162 c751.h c752.h)) (s 162 (s 64 c753.h c754.h) c755.h))))) (s 131 c756.h (s 96 c757.h (s 146 c758.h c759.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x400000081000060000000000000000000000, 0x200000000000000000000444047e404000000000000000000000000) :=
  (s 131 (s 92 c760.h (s 148 c761.h (s 155 c762.h c763.h))) (s 128 (s 86 c764.h (s 96 c765.h (s 136 c766.h (s 146 c767.h c768.h)))) (s 119 c769.h (s 137 c770.h (s 104 c771.h c772.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x400000081000020000000000000000000000, 0x200000000000000000000444047e404040000000000000000000000) :=
  (s 82 (s 116 (s 120 (s 135 c773.h (s 104 c774.h c775.h)) (s 123 c776.h (s 135 c777.h (s 147 c778.h (s 93 c779.h c780.h))))) (s 131 (s 92 c781.h (s 78 c782.h c783.h)) (s 104 (s 81 (s 133 c784.h c785.h) (s 121 c786.h c787.h)) (s 128 (s 86 c788.h (s 146 (s 123 c789.h c790.h) (s 136 c791.h (s 91 c792.h c793.h)))) (s 92 c794.h (s 119 (s 86 c795.h c796.h) c797.h)))))) (s 86 (s 120 (s 146 c798.h c799.h) (s 85 (s 119 c800.h (s 128 c801.h c802.h)) (s 99 (s 76 c803.h c804.h) (s 78 c805.h (s 71 (s 148 c806.h c807.h) (s 148 c808.h c809.h)))))) (s 94 (s 116 (s 120 c810.h (s 128 c811.h c812.h)) (s 120 c813.h (s 92 c814.h (s 128 (s 155 c815.h c816.h) c817.h)))) c818.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x40000081000420000000000000000000000, 0x200000000000000000040444047e400000000000000000000000000) :=
  (s 120 (s 91 c819.h (s 131 (s 140 c820.h c821.h) c822.h)) (s 85 (s 121 c823.h c824.h) (s 71 (s 133 c825.h (s 125 c826.h (s 121 c827.h (s 129 c828.h c829.h)))) (s 148 (s 64 c830.h c831.h) (s 64 (s 162 c832.h (s 155 c833.h c834.h)) (s 162 c835.h c836.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x40000081000020000000000000000000000, 0x200000000000000000040444047e400400000000000000000000000) :=
  (s 86 (s 82 (s 120 c837.h (s 99 (s 137 c838.h c839.h) c840.h)) (s 100 (s 120 c841.h (s 99 c842.h (s 148 c843.h c844.h))) (s 88 (s 117 c845.h (s 107 c846.h (s 137 c847.h c848.h))) (s 76 (s 117 c849.h (s 137 c850.h (s 132 c851.h c852.h))) (s 124 c853.h (s 136 (s 58 c854.h c855.h) c856.h)))))) (s 98 (s 82 (s 116 c857.h (s 136 c858.h (s 121 c859.h c860.h))) (s 76 (s 117 c861.h c862.h) (s 100 c863.h (s 124 c864.h (s 136 c865.h c866.h))))) (s 82 (s 116 (s 158 c867.h c868.h) (s 104 (s 81 c869.h c870.h) (s 128 (s 91 c871.h (s 81 c872.h (s 71 c873.h c874.h))) (s 140 c875.h (s 131 (s 80 c876.h c877.h) (s 125 c878.h c879.h)))))) (s 62 c880.h (s 100 c881.h (s 64 c882.h (s 76 c883.h c884.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u28 : Impossible (0x81004020000000000000000000000, 0x200000000000000000044444047e400000000000000000000000000) :=
  (s 136 (s 150 (s 137 (s 121 c885.h c886.h) (s 147 c887.h (s 97 c888.h (s 152 c889.h c890.h)))) (s 158 (s 137 c891.h (s 92 c892.h c893.h)) (s 154 (s 86 c894.h c895.h) (s 86 c896.h (s 78 c897.h c898.h))))) (s 124 (s 154 c899.h (s 146 (s 137 (s 86 c900.h c901.h) c902.h) (s 144 c903.h (s 152 c904.h c905.h)))) (s 128 (s 154 (s 86 c906.h (s 94 c907.h c908.h)) (s 150 (s 96 c909.h (s 100 c910.h (s 82 c911.h c912.h))) (s 94 c913.h c914.h))) (s 120 (s 146 c915.h (s 154 c916.h (s 150 (s 131 c917.h c918.h) c919.h))) (s 140 c920.h (s 144 c921.h c922.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u29 : Impossible (0x81000420000000000000000000000, 0x200000000000000000044444047e404000000000000000000000000) :=
  (s 154 (s 120 c923.h (s 132 (s 116 (s 93 c924.h (s 92 c925.h (s 85 c926.h (s 155 c927.h c928.h)))) (s 86 c929.h (s 96 c930.h (s 146 (s 91 c931.h c932.h) (s 91 c933.h c934.h))))) (s 128 (s 92 c935.h (s 78 (s 91 c936.h c937.h) (s 85 (s 90 c938.h c939.h) (s 71 c940.h c941.h)))) c942.h))) (s 146 (s 132 (s 148 c943.h (s 100 c944.h (s 91 (s 124 c945.h (s 172 c946.h c947.h)) (s 145 c948.h (s 133 c949.h (s 140 c950.h (s 105 c951.h (s 119 c952.h (s 77 c953.h c954.h))))))))) (s 124 (s 147 c955.h (s 119 c956.h c957.h)) (s 128 (s 92 c958.h (s 152 c959.h (s 147 c960.h c961.h))) (s 133 c962.h c963.h)))) (s 116 c964.h (s 128 (s 90 c965.h (s 82 c966.h c967.h)) (s 120 (s 131 (s 74 c968.h c969.h) c970.h) (s 132 (s 86 c971.h (s 91 c972.h c973.h)) c974.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u30 : Impossible (0x81000020000000000000000000000, 0x200000000000000000044444047e404400000000000000000000000) :=
  (s 90 (s 150 (s 116 c975.h (s 124 c976.h (s 128 (s 136 c977.h c978.h) (s 136 c979.h c980.h)))) (s 124 (s 86 c981.h c982.h) (s 100 c983.h (s 82 (s 120 c984.h c985.h) (s 136 (s 86 c986.h (s 62 c987.h (s 78 c988.h c989.h))) c990.h))))) (s 120 (s 82 c991.h (s 100 c992.h c993.h)) (s 124 (s 147 c994.h (s 129 c995.h c996.h)) (s 128 (s 82 c997.h c998.h) (s 136 (s 117 c999.h (s 107 c1000.h (s 147 c1001.h (s 137 c1002.h c1003.h)))) (s 100 c1004.h (s 148 c1005.h (s 76 c1006.h c1007.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 106 u0 (s 86 u1 (s 91 u2 (s 126 u3 (s 116 u4 (s 136 u5 (s 131 u6 u7))))))) (s 106 (s 117 u8 (s 132 u9 (s 137 u10 (s 87 u11 u12)))) (s 126 (s 92 u13 (s 82 u14 (s 107 u15 u16))) (s 118 (s 131 u17 u18) (s 130 (s 78 u19 (s 94 u20 (s 98 u21 u22))) (s 142 (s 98 u23 (s 90 u24 u25)) (s 138 (s 94 u26 u27) (s 98 u28 (s 94 u29 u30)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
