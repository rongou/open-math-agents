import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x31000000000000000000000000000
private def initB : Nat := 0x200000000000000000000000000e020000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
        i.val = 108 ∨ i.val = 112 ∨ i.val = 113 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 112 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 113 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 101 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 101 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xa1314a9b1e2a669d22342d62a92726255c5ea0ae35a3a598a43b4e39aa2f8c866a7e8f303a50a69e2c4d99323f5860965a9c7a578590692e638e79934854383681405561959a919f84336b3c4b6451525f92464c785d82898d7541808397494244777f3e877c3743534f478a887b59737d8b453d
private def palNc0 : Nat := 0x9d2aa231a9a127304aa59b2f26a33566a4a03a393bae985e626a9c2c4e8f7eaa5c99a63f7a60322e48958596334d3c695a75418c4058796b38869e9f9a366389618450789181935249648e824290469244773788577f7c5d55548d3e974c8a51808343735f7d477b874b534f598b453d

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
private def c0 : Box (0x1000310004c0000000000000000000000, 0x200000000000000000000000000e020000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x91b8a05ead81dde35d2250d7263de39a0539a7484b952726f92e3346f24c47ba6d24582cce6be26891cdd6eb6912b37434954851b0045c7079a5391a85a4540b446a9067b5ff6a2ac6bc660b4ca121df2b25a15c8da1a85a1149a0daa2ac09a8d222ee391e665350391fa4d39daa95525d5479cd763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x40000000310004c0000000000000000000000, 0x200000000000000000000010000e020000000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x54d05b559a4d2458ad8399334cde8c1eeb3713032aca22eabe186432b5cd9a9ce699e8c918e40894d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x310004c0000000000000000000000, 0x200000000000000000400010000e020000000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x19452e59d096a725b80d1afa8d452d9786794ae75d66e1dcb4baadd7888c9a2912bcee8b0807754a93cae0b9a4b97a58cd9be060366857a4eaa87a0c096928090beab868993cd773c77a1dd66cd352f4b8ce90107355a92063cc66e9f6bdbcc2cd5b1942d2815aa966e90694526a5c254bf0266b378e04abe0645993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x100310000c4000000000000000000000, 0x200000000000000000000000000e020400000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4db3983c8b34fe6dcaa6e8982c2b997ca4bfb4ee55936e7cdaac0bc004ddf1c02ecb0334da6db279712e7980d9249e1c675b799258cd34c9b44b0aefb4cb02685fed822cb2d72fb36c9ad375be402296d3cad82a891d34485735a65da7d92659595763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x2000310000c4000000000000000000000, 0x200000000000000000000001000e020400000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1d68367ca6dbbced76fc00e549443d8d0e62bb7427340a755aedf2afe8e4a849c52fbd5edc0a66404c9681d0efb6af0a664aa002b993137db7deaf6e0573202635bed16f1475a6b7bbed3d62032a666b42ba081e4c35cf0e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x310000c4000000000000000000000, 0x200000000000000000000021000e020400000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1f275cd205d861fd63ed1e60729e2e1a254b69b3dec79614cf30702ef93af9b458c3f2f166aaf0ccf39a70e4983aa0761c3ab63c61d3f3f57aa408f61bc89301ba4e9b022818ad250e64319f8eb6d6d8125f0d06c3604e40bb7325bc72a83ce6930a949f8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x310000c1000004000000000000000, 0x200000000000000000000000000e020404000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x55e00483e1d2b2ee1013dafcb0db9c2596a1eddf1235d4a66a582446d9e29a564b78679426964c0ad160aaba25498b3c78903a56d56d61e13776da8702b39e52a05ad3a72382d76cd78e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x310000c1000000000000000000000, 0x200000000000000000000000000e020404000004000000000000000) :=
  ⟨k 4 7 3 5 12 0x1bebb79221c4acf4b7094909a3c09a524d53291ad28837230aeaa27fe5dbc9c29aa8575279cc968771229e4340b816962de0817a0d02f002bb7341b6df5db2dc599cd02e6c6e6c3589d17d5ea59827aaa2973ea6272963b17527e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x1100310000c0000004000000000000000, 0x200000000000000000000000000e020405000000000000000000000) :=
  ⟨k 4 4 2 4 7 0x1492e1d24752aa53ebf496fc14a5538e4d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x40000100310000c0000004000000000000000, 0x200000000000000000000010000e020405000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5dbcaa7bc9b2c775aed2622d4228d16ccdb2654e4699b3825185425d8e64b8e6f37c4d54af3a392b9b8d9e0168334d772bdc692e922cd516eefff0399a05a5334aedaaf9481b37ca0c98c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x100310000c0000004000000000000000, 0x200000000000000000400010000e020405000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x32bb5471a871bc09d9ecd6aff976705c86de6eab39b4592db017cd2d3a41fe4cd755813aba5bc5d3225eaf0a520174b466b575a795a2509e2638335a9d2d427a5c668a53470b2e40465baceab5dbd4a4cab6e6cb746fd67625ba4ece105027a5b37b805b4e59d5795d23a939a533⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x100310000c0040000000000000000000, 0x200000000000000000000000000e020405000004000000000000000) :=
  ⟨k 4 6 2 5 9 0x2cd25accd4689f19aee9434d8cd26233b4e30b9cf365a39d96fe966557f4995ae5de69a7335b3dc99f56aa4b4bbf57c9667e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x400000100310000c0100000000000000000000, 0x200000000000000000000000000e020405040004000000000000000) :=
  ⟨k 4 5 2 4 8 0x13962f9c75c3f966b7634c5cb9a321a2e536373a6053⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x100310000c0100000000000000000000, 0x200000000000000004000000000e020405040004000000000000000) :=
  ⟨k 4 7 3 5 15 0x1ad44b728bb0ed875b9857c266a4df2f5c9ac533dd1689b9973fcf04cf02ac5361b815f905376621d1296ecdfe69719bcd6cbf36c89443fea6b467d3483e5df939df129bc3fa05ca92cd998f6ce68719bb2db6da4d5ae27cb2dbebb66f126677cdf345adcd9f996e04db98531fed8fdd84bffa12ddae22dd916ccb737cdbfe880814bbf59c8d61ad3adca81c168d9967bbe57972c973da6c4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x100310000c0000000000000000000000, 0x200000000000000000000000000e020405140004000000000000000) :=
  ⟨k 4 7 4 5 15 0x272806695e25a2d20fc919215dd9ccd66e19213592d20fb30b9d57e95272319b05cbbe128f26a1e15d4894d1690772f1ac5cc56a1233b4d704f64b02e64b242346b1730a6ecd96b6fd1985cd9546d33be4d6e35172b9da41897f7ff14eb36bb9f932cd7313d76eb7aee05fcd2e30d89ecd2c8253b92e20fee6f9d7312c7b755cf37cc9d28cde483d9f32189ba486973527e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x3000310000c0000000000000000000000, 0x200000000000000000000001000e020405000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x86731dc8b52b416f1c919e529cd3a4fed0e7a9aef592e6c4fd245856d342f250212d97fdcd25df2be1e25001fd4ef37deeb95755fa716e9eb29217dd35885e2a57b2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x4002000310000c0000004000000000000000, 0x200000000000000000000011000e020405000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3ed02fa4aee0b6eb4d1066943b9029d0940e7441b955392693566910cbc4d2a59533aa614c16a372e7a4b609ed299c97ca6dfaf34d1f0106798e6045cef3a3669032cd16cb07f292c092c556a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x4002000310000c0000000000000000000000, 0x200000000000000000000011000e020405000004000000000000000) :=
  ⟨k 4 7 4 5 12 0x59a44553afc56db95b274a0b3e5424249e5294c88ccca6b2e93eaf74090ae5c6a60942e4f0a8d5337c7129b7321a35aebdad0cd732e203a6ca5c01b00a1def570aeb364e5c3a601821689c3c0427d5d640bc4d63c7079b6d02ea9627231fef571ee29bad278705a74eb9acdae4ad1e6830cdbec3b97cac5cd9cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x2000310000c0000004000000000000000, 0x200000000000000000040011000e020405000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x15294ea94ea57ea76665cd2bb64bcb9e709baf55c95d9ff0812a5792e14a67e90a3b794dcad99a45cd8d4d8496dcdf68c7eab972e3a15d19bed02db6b5742496794ae87d24090635857536ab852d7b2ea9e74d6665dd6f95c76b362cc96a9f00cbb72e9b29e4299e6e3f542e72ce16853092e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x2040310000c0000000000000000000000, 0x200000000000000000040011000e020405000004000000000000000) :=
  ⟨k 4 6 2 4 11 0x1935dc525cc53ab6ff28c31bd9b24ebbd67e69b32e6ecd8ba6566c97d5e58cb643594d9626483310ab6a0d250599e628aa9481a2dbeea0d6ecc2980d2e62584f741c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x2000310000c0000000000000000000000, 0x200000000000000000040011400e020405000004000000000000000) :=
  ⟨k 4 7 2 5 11 0x124b68b658ef2b529cd345a599a62dd99ce4bb8a44b9c97745a17896ecd8bc2d0ee8aecd558023dcd8832e65916e95d1985399a0d7704b99134cf901c7ba0e39cf391abb4af233e52bfe9d367bd310b4202a5c47491a5cc59b132565360b33cd1eece16897f1a25c59bad76747d242b42d0814d33e53ded91cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x1000310000c0080000000000000000000, 0x200000000000000000000021000e020405000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xe4833ed829269b6869b77223325a45fbe1b7902595f4d8e446f84a4f39d2554b9aedaa64b634b923ea5a6bb6ab82de66300ae3f542e64322dd64473⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x40310000c0080000000000000000000, 0x200000000000000000000031000e020405000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x1e5520361840e115f0981ad3549cdfe6091ac66a9029b012f25c2a5c56d11092d4b7cc9fe902c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x8000310000c0080000000000000000000, 0x200000000000000000000031400e020405000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x354f355d242bb2259e6ab416f5e74cd3c45590fb6852b69778e6c92a013df933482c79a6d95818102c322e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x800310000c0080000000000000000000, 0x2000000000000000000000b1400e020405000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x68da3c862e2a33023afa91ef795ae45d16590afe90af1c1e719211942b25a645a932c8a6b773ccc9be40896d84605752073a2eeb05bf5f3c2185749f48578e6576b8a4800344991664e16c2d7673ce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x310000c0080000000000000000000, 0x2000000000000000000000b9400e020405000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xace072c1a0712f853782c381cedabdf6993c582ce99e45bd53ad8e6d360b1419e70916eb5fab2af06295af8dd28b982320a566993050271a3dc59c17d424c060b0f0a064a4a2cd6b83f5690705a0b7ab50433275356bc1c82a91c8b82ce9d170e0d1b39b1b9674d1a57e1e168de579d3a2c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x1008310000c0000000000000000000000, 0x200000000000000000000021000e020405080000000000000000000) :=
  ⟨k 4 6 3 4 8 0x5389dbe07191a0ac9676a532acf3071aa48d2535165ccd93a511bfa6afc005827d323121ad0b21a6960690a60c4c322dbaad4963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x4000008310000c0000000000000000000000, 0x200000000000000000000031000e020405080000000000000000000) :=
  ⟨k 4 6 2 4 9 0x1550f6025f6b46c1e5503b7eca66b423af0b0fcbd1b3350fb0dcc2bc4c00a69a55c947266a575165b6dbbeeb9e64f1aae619b21739e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x8310000c0000000000000000000000, 0x200000000000000000040031000e020405080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2a6abda6d92dcebcd38cc90b2df5976df5535490d49997b2ea9785b0345af934de2dd393fd22dea905e2f55d75263454dcc09b6d75b2e6865f86abc0e965d0980b7b2ee6d34c45cad9e7d4a4d93e99a766a49e2a566b06a7fdc8b82fcb04c10f77cbe409b73048918d3a5d79b5860902e79eaf076ec5c52856029f571b4cb9adacde6d21b585b1cf95c6cbb8adb2ee16ea814e3225d4f43e4b22c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x310000c0000000000000000000000, 0x200000000000000000000021080e020405080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4cf94026715e5154b804c166b9abf5498a4e6873498a7f12164b57d10b3af05aa24674cc9ae7eb8b76af12f548f61f25cbe4d4ee03611ce799a498ea75e8b85b5551d2aabe8b81c1699ebd80d42d91a2b089b6416f71fbcd52f9d466268a2dbaad55af920b7b8fd66455322e46cd7faebf92445045c73f1e66b3fc5a657890aebe3855a2d0a02c161e1373⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x31000c80000004000000000000000, 0x200000000000000000000000000e020040000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x6695eab4b57995f57bb57248a22d2d8cb571482ee8ab4af56ff7c6217454a02d942f04dc7c699d352c32a0d205aab5f1483c8e736af026959a70feab37813294ec4f56ef3690726c5c2045232703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x31010480000004000000000000000, 0x200000000000000000000000000e020840000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x8daab60b8d3b6e1b50ea94a73cc9453e74af4941bd36521cd6cbcbb5d8b3ae4ce3aa4a94b8d314f8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x31000480000024000000000000000, 0x200000000000000000000000000e030840000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6d20c05f19694ae05c64a3fa49bd79848cd138c5532f0900121304af00f04e17695201fa1cf8a25304a3741c2a5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x31000480000004000000000000000, 0x200000000000000000000000000e030840000020000000000000000) :=
  ⟨k 4 7 3 5 12 0x6d91a5bf91e0d53f3792c36d970278c15c6391564b1621d4233c9aa71591a240ebcd86e9f5b6aff1a0cca070b494a3e8c518b740fb45e65c02cf287cd637f4b9ea441d28dc25ab02c9323409e940d298cf41627ab5cbc9632eb01a69f5e48f16dd0960b93996add56e80eb285a304b748f0b95f9b64048279990628dc0d554f8105248cd060e9e16cd70a80c605a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x31000c80800000000000000000000, 0x200000000000000000000000000e020040000004000000000000000) :=
  ⟨k 4 6 3 4 11 0xa490e21ab64eeb2f79a0792fe26f02f26bde0537f4de1b64c0f0991698255b3300fa972fbb66b7ad2a09c93048131e95d4e06494dbd963e6b7ad7365e6f419d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x31000480800001000000000000000, 0x200000000000000000000000000e020840000004000000000000000) :=
  ⟨k 4 7 2 5 11 0x15a9b539a5c6d312206bb48b69e05026fc22ddf66c997ded1e017692cf1ef3706fcc125ce3d369476f37831a7fb70e6ae5993d2fb265e060304d96005260ad52cc9c144dd05c05da9ac69a17ebeb1caad9509f9c59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x31000480a00000000000000000000, 0x200000000000000000000000000e020840000005000000000000000) :=
  ⟨k 4 5 2 5 7 0x16ba566e0f88d85ccca068f7e9b0249e1e54d84ce2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x8031000480800000000000000000000, 0x200000000000000000000000000e020840200005000000000000000) :=
  ⟨k 4 7 4 4 14 0x4da2996697578294027f931a7624977bc93bcdeaf91b9724c733afd64471a957fa8f18bb2f88164e0a74f59719bf678b0b32783756d91298cdbffc9723c033544b149382e0e0e36c88db05c6d03d5664ceb85a1ce2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x31000480800000000000000000000, 0x200000000000000000000000800e020840200005000000000000000) :=
  ⟨k 4 7 3 5 13 0x449df034ef02e8be7b3c6b62709d1ead9fc564f2f14da6e9829402f258381ae43224a8dd3ed069c73b2ea3b1cd38138b4502f2b74664f4b19eb9793977c2d5ec99009c96a933b6d9f82c98d74efa6fc4da9e4d20d67e094e0e266443b14b174e6f5a8d7bd8be89ad0be55292fcb901304ab7f8b3a60a83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x80000031000c80000000000000000000000, 0x200000000000000000000000000e020040800004000000000000000) :=
  ⟨k 4 6 2 5 9 0x15da4a122f7908a0dd1cd8182d925935e64b604d683257be6976a2916ca72f39065ae6002686eb7ba71325fee53bf1d0dd2ea586d4ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x80000031000480000000000000000000000, 0x200000000000000000000000000e020840800004000000000000000) :=
  ⟨k 4 7 3 4 14 0x1aa1554fdf5426b2e06e0f4ad942b7afd436a5e631a6893af0754a96c78d15b6098ef756b4c0168483c7a340f8e1d7e3e912a1e7bc1316e9959ae7b81e6415b2816a639f8f33e754b9634c6692e3107215b765c8dba0204b5e0922da0d97ce84d06a108bf87fa917ca720cd999335524a5289815a2d5291f9ea6a8c98e57bc738681e83906069d28252a9bd56ca3781069ab6f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x4000000031000480000000000020000000000, 0x200000000000000000008000000e020040800004000000000000000) :=
  ⟨k 4 7 3 5 14 0x3b3e10685090520c42f62338356c95dad520de0c86604c924b4d9a344b91255ba778d33a60c324f179f64ebdd7b594da5a8df6b02133c4a71942fc1d921e0a0cfd47897b105e1b469ad6890a42714c18ce0ec812dc84ef6a173a7c3bdaadd1e2f7024af12e47781557637c7a9066a4eb29b6362c76a0df1fcde6e778133261378703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x4000000031000480000000001000000000000, 0x200000000000000000008000000e020040800004000020000000000) :=
  ⟨k 4 7 3 5 13 0x5a2b5782b6098adba66992deb7c9d211ef026eb498f792dc0eacd7a6f590771363b56d813050cab7ec655c33625daad9f8535ef1e2560a77a12ab02e53466edee7870eb4da1dec6c5c0f94aff658cd5bc0a334a25f68aaeb8dabcd09a29d772b2f87b3412949498c0b3ca10eb4639b5a25f2aaf3af040ef3b05c2b87a60bde7d884685675a0db2c6be511a1586d9a2aec7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x4000000031000480000000000000000000000, 0x200000000000000000008000000e020040800004001020000000000) :=
  ⟨k 4 7 4 5 15 0x2260590a3b6c9ac56a11e6946c1a3325a6cd182bde6c25a6c5acd62b90d92e34def221d6235f295b913236c0fc2b6d79bed9a4201b4a8ceb6a5e05d0986d15d97fcd9ae067590dd0bdda985c8d56ffefc25fed71661ec91bfaa37c66092bec66b0c42e6b6381a0c36817d01b4ef81e3129b6d99a5bfc39b12b97359a35e78bce93027bc2bf39ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x200000000031000480000000001000000000000, 0x200000000000000000408000000e020040800004000000000000000) :=
  ⟨k 4 7 3 4 12 0x4ed89b5de9324e269b129966cfe241cd7840b1b54bd20bea9f2b4d262d79e8dd48571609c2d19296fd986c9bf8f4a681f9d6502511453a94e13098277cc19d58464f351b0dc2873d4c3c9f610694a66f59aa1f878adabe1895d66a0e6b61bf919dcaf3383b11e681ec6bcd669b356dd64c05f6c5eef97bd869b341aa4e929b311231ddca97da62c28ebc2e36bde25d0ee15658cdb3d99cd7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x200000000031000480001000000000000000000, 0x200000000000000000408000000e020040800004001000000000000) :=
  ⟨k 4 6 2 4 12 0x22cd12bd81eff99220d8af243268b3477d958320d37acd6eff64359af8524e161b91312edde924d1f3358d3f0adb39b80d957f1056b34f59a17cd3868346f7671e741a703568c5cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x200000000031000480000000000000000000000, 0x200000000000000000408000000e020040801004001000000000000) :=
  ⟨k 4 7 3 4 14 0x45b87ecd9eefc8e60b473691a6c53ce3b80d81bc5c663965a532e60353895d01b321e8e79769f3324a24977659582f373a6971dc86a7394e0b264c7da4b507a360985a3389bd9d18ce3bfe5069481d87ae335c360ade64f703fb282398f305b225b8dceb25acd5354896d06f342b0b7ae1418e76dd258274c9e016fcdf3010eadb06af06f36cce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x31000480000000000000000000000, 0x200000000000000020408000000e020040800004000000000000000) :=
  ⟨k 4 7 4 5 11 0x857eed445a14d18f90be13c3cae85e95a9ca327a5be5298523c7d9b169d84d73cab3dbb166be50720c78e19bd6334c8944b6af9a70f4a18a361905ebfa2bfbe3cdaacc81cca3ac49a7e38e70b48923d60bc8c2927e71aecd38f3cd79aabde69a86bde830f726ca945ae13ec9e785e6adb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x4000000031000085000000000000000000000, 0x200000000000000000000000000e020440000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x421b599f29b37e42892164f2f861addba81d68e4e06c9ba20c5c5cad2b2ae06f824c0f5874ec74b075256de1b8b5bb019d2c6c36daa0d3279063e06c9e3c69c36e28d5278d098ad6e7864f1fe386e4e378e042acd78e74ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x31000085000000000000000000000, 0x200000000000000000400000000e020440000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x60d7501817649576769b810b16ec9229edc38ab45bb39926697a413b66f35090935916db486b3321bc7a175b4d96312fd4a3a2d8d32f2f371344bfc873046f0e3170db63666cb67429ad4634cf2a9423002714b5ed52cf0dbc58960a111e05d47891bcf3637e2110db9c0d29f9ad83c929358c32563d0991d96cba1751cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x31000884080000000000000000000, 0x200000000000000000000000000e020441000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xf5839a90f107018df43ff79e274358b2ac93078d0e9eaf14303125e468a7ed3b4d97854bc5b208748e34c3db6d34fd93d9ff3d5add80ce8c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x31000084088000000000000000000, 0x200000000000000000000000000e020c41000000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd5e0f37fbd6e42e54f66e108fd4bfbeaff75c90f44b65429dd9381ae648d54bf140d56a9077318755b43606dcfefb452734f52b992e46cf76e40ecbc677974d9693466c0d099d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x31000084080000000000000000000, 0x200000000000000000000000000e020c41008000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1692a26d04bd7129e7030481ec90755b8cdaf363f38b41b079a7572b57c1e26d541ce98cc326b4e98cecfa498a6fd30ef0cf36e40dc9eac3b9abfcb81cd765fe61bf1291d26f84d6c17add733348cedc988f6f2033a0775a109ae07eb75cdcd6066b5ef41bc503726b525a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x310000a4008000000000000000000, 0x200000000000000000000000000e020441080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x49dad5ad444f5e9f08d82df6a5f0cf2f958b8a6c3628e90e6e4f974e330da759d129e58cdf2f1c0c982b71bbed4a7fc4da9364674e19c385eca5206fb7fbb9f25c29de948a7a5e24d6e33fee935c84ae5df6b976bb49b233a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x310000a4000008000000000000000, 0x200000000000000000000000000e020441088000000000000000000) :=
  ⟨k 4 7 3 4 11 0x4a0b639a8d9190d83af36da37d22dc696fc8f248f3badc6913a7cbbce5f4b2cc86bcec72a23508ab3dd0903d2f2ceb25b63e601164923e4765e2d9c06c32be3b1a12ab87492f9521e39a62348e34db9d59af176a83dd354dc1a10f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x310000a4000000000000000000000, 0x200000000000000000000000000e020441088008000000000000000) :=
  ⟨k 4 6 3 5 12 0x2f17a9d609a72af79264684f56e083b8dfee5180f8b2236aad2acbf99e2a7301c0c86e875be503679dad6e603b26aba0e9d8d26e97ddb07b72c60734e5f14b39ad0af7c81c8d09af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x200031000084000000000000000000000, 0x200000000000000000000000000e020461080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2a638ab6cf9a4779a026a92a7a153a1d6cf7026c319a34b3c869d0eb92c66cde33468079cd9fe5cf3429a4937da2481b0cb7c51fd1b83589ce68d582d91170a8792952af865ae42625ae40bea40ba136e4d1e6e82a4d1b9559ad92ee9ae678296e734219a6fbdd79af3cd4d5597e585335aab75205e4b59f14f32cca8173ae6982f15e5af02fd7e0e29e7799a614d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x10031000084000000000100000000000, 0x200000000000000000000020000e020461080000000000000000000) :=
  ⟨k 4 6 3 4 10 0xc68e758784892124d7a169b669c37ddb8d35c99ad61d8dd3a35abe2cd2c3586b45509d4d381ad7c2f968358fc44350859adcbd858fc9ce6116ec7b192cd305878b52216b4f92adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x10031000084000000040000000000000, 0x200000000000000000000020000e020461080000000100000000000) :=
  ⟨k 4 7 3 5 12 0x113397ae699e9ab0522ed6b0d1a757e5f8de26043b481741b0435fb241fcdfa77026d59ad1aea4259a6e3772fa139f64e982f5312ed3d453497e35b8b74b714990d0b2502ed79a7cb41b0a978187f72a4b61cd381ac3676dd32bee113ca0b6e629a691d5b9cbce877e304b7275b5722dfb90701f2e56280f1874d8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x10031000084000000000000000000000, 0x200000000000000000000020000e020461080000040100000000000) :=
  ⟨k 4 7 4 4 13 0x192b97273475d66aa87efbbb26268f3166c305ab5951120d15ebd32275a43349d6a3506e8ee3a3de4b61cd375c4c1f14ce8e435e06a9683794a9c976db3ca4d1f96d34abcdb07cf2b6f5779e25230c87db4835164abe0e6b42c93a2b87b711ada8da91d3e5e5f4b59274d8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x31000084000000040000000000000, 0x200000000000000000000021000e020461080000000000000000000) :=
  ⟨k 4 7 4 5 12 0xbda4c8263ba4ab64c115f67bf17299a557035cf0d12a5bed63bed218968d4282f0316834498a89b5dff00e947a6f93a7292acf3c794d35ac4d49a16b434fb69dfd5235b6871873565b8d9bdd387f61d8fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x31000084000000000100000000000, 0x200000000000000000000021000e020461080000040000000000000) :=
  ⟨k 4 7 3 4 14 0xd36cbbedd1b633a77903cf79a38df2e17ce06e34f327e869b05db957cf207659ad69a74da6957639af12747a106621a8b24b6dadcd19ad03d5f0361b579d7b2e834730334d7fee8a4f2d8806093af04f3bcc3e4032dd6361a0d3a6ee05c5240a6da589a93c034ca6f3762fc90b29ba16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x31000084000000000000000000000, 0x200000000000000000000021000e020461080000040100000000000) :=
  ⟨k 4 6 4 5 11 0x34db2fc4fb579ca6c4d66913fb3058cd748d3023d334b57120f526f9039d0870a6a05c86e8e79c363f2d8633646cf39a68d5e72a05f459f359560a82a62ce5899524b42e156b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x4000031004080010000000000000000000, 0x200000000000000000000000000e020444000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x89f4957f963b96a5e96552c55032f530dac0776e5ed315ae22d639b0889588d2ef5c52dc9e8a95e1d3daf558fe5cc20daf39daec63b50f5a0ed4254a9725a254b2be536237022a5696bbd2c53fc4a5572e0be8ab416306ab6abf507682dafe0b6b956697a764cf274b4e8b188b9d28334085f66bb983a6966b5e87491ba5af1030e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x4000031006080000000000000000000000, 0x200000000000000000000000000e020444010000000000000000000) :=
  ⟨k 4 6 4 4 12 0x6d44a5e0b6b9a1ebceaca695fc38f4a41e0d03af2db34dadd8af1f95d9794ae72b7271ccf3c38f4a2ca1c735ce8b5ad53c782d0a171ea389582a5731a061ba72b81d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x5000031004080000000000000000000000, 0x200000000000000000000000000e022444010000000000000000000) :=
  ⟨k 4 6 2 5 9 0x25686d43f28c395a3352f30c3dacc82ba232808b6d4f7b2af3b182d7234917cabe1d5fed655ef1c72ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x4004000031004080000000000000000000000, 0x200000000000000000000100000e022444010000000000000000000) :=
  ⟨k 4 6 3 4 10 0x9c867b69b702cc68518659fae144194efb6b11156814dab8cccd5c816f941aa58653bc8ef1e748c8b6d668f6d940be998d4a0536ad79c666b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x4000031004080000000000000000000000, 0x200000000000000000400100000e022444010000000000000000000) :=
  ⟨k 4 7 3 4 14 0xfcdae34c5332e5bb344c538fe1b4b50b72c6bacd66b251be3edf7343a70ea3b1dd48c58ed9a70ebf66cd17b81799611cdf2831a9495e8c62e99fa78b6d8bce324bf548f75e7a0d9d5966c2a7ebf5647db0bcd072962e1b58be3f2a39b5153a465660cdb66bcd8645b65acd6ec0e29e3dcbf9ad3957ba0c3ef5685a65cad7fc0e9b5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x1200031004080000000000000000000000, 0x200000000000000000000400000e020444000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x353456368f22e521dec6d171ce1b6c3dd88aa8f4c9d148c98b325326777aba5e74a2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x80200031004080000000000000000000000, 0x200000000000000000000500000e020444000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x4c96497fd792765934c2d3324074241a2af3ba6a264288baa6ca1df8fead4ce71b7c34e954e8bb28e74b593ccb317e817d62172ac1074a146ce8b3580d3584b73a664c5992b27a951d1be5804c532c6bd191365bf51866c166a98a7458a9d78064eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x200031004080010000000000000000000, 0x200000000000000000008500000e020444000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x4575b45bb754e1d131de8b166692e41299ab4eb06734e697392a2eab2c917d072b7209b2ed3abf731cd5399996da7e08b4d795790df4a37166ec0af078a2deb31cd2f39a97ee6f9d573b6768b3c6c35a96e629259d28bb5d90dea91a37bb16bd5e8b51b86d02615e0c556bd5e15658a453d422dd927ca832fbad7aaed2445dc1837813b0d45d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x200031004080000000000000000000000, 0x200000000000000000008500000e020444010000000000000000000) :=
  ⟨k 4 7 3 4 12 0x133d5e684a24da815e12edc58c4fb6b11ef6a2f2ab14d1f79dbe51f24eccb259eacd5798b30ae9945927662c626eb68f4cc9639326ca34c5d3239ee4ebdbe44e25cf4e76fb0689a8fc94b28b34993aadabf5c3d046dabe39a2601d0c9fa63bd960b010e5354b0512719256bf00b31ac528aa5a5453a2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x10031004080040000000000000000000, 0x200000000000000000000420000e020444000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x1124069affabc98d227b5da7ef0eeab7cbb2419d5605f06c902efb48be25fb45bcd2e9ed79675a26a98681122df8ba5a3da56c9cb118082d2e57259cacb75a69cc89f356b806bd820e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x10031004080000004000000000000000, 0x200000000000000000000420000e020444040000000000000000000) :=
  ⟨k 4 6 2 4 10 0x14b4b7fabb4c66278ed418ed4a68965a15956337cf9201f336f28303fe6b9312ec63b5d6f909fdd6e9372eb35a80805896ca2a8c02deba2c196277f4893266b3674b506c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x400010031004080000000000000000000000, 0x200000000000000000000420000e020444040004000000000000000) :=
  ⟨k 4 7 3 5 13 0x991ed196147b13662a518736abe737ca1fc83df9db2547b138db459cd698b745bc107bf496276dd1ef9cc2bc5a1547a1eccd1485a6a2ea7066ec312d1227a0c3d27cbc900bf91d735a2472b5fa58bb0ec68173cda7feb9e65bb13a4c1339857c04b21b9c3a7502f00f4e92695a156b321b27ebb27f6f0c4db13f2c7223486e702ba48d7c332d3d67fb76b9afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x10031004080000000000000000000000, 0x200000000000000000040420000e020444040004000000000000000) :=
  ⟨k 4 7 3 5 12 0x31b03c9a85c85608ccd8b350f4041eb9a449cd6acd68510fcb875699d38ae37dae995a60b5b64516858966350981cdfae8c367d5ca8eeea1d13243f236329a65bf510b15ab5aad96ed592ed58d610c73e5f5614c59ce47229b1bf637244c6fcb28b12e6976c57ba0242fe1f5dd747314ca84bead8beadc6e2dcc57e17ff0cd73a2dd6a66c7d7d5b5029bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x1000831004080000000000000000000000, 0x200000000000000000000421000e020444000000000000000000000) :=
  ⟨k 4 7 4 3 11 0x6dabb59579bd116148e5500d3aec73382db0c259076c320cee853ae473b2c669b316ed02979cd12af70a4190d3081863344bb1aed22c24334ab8357b3ead93b916053848ad5bd80535271cc4ad7aaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x831004080000000000000000000000, 0x200000000000000000000521000e020444000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6664f8cdd723c829302ee92a6e30d83f87c5b26ebc6d5ee8192410b5a2610d3ad4b61b5b5064ce185653429f224d86d326cf95ead06c130ed6c11d70302e0913d03276b59d5e0b1a0b25e65af0614efd8c35a02e1d564b5792c7341a4ce08963c0c8bd5bfcdafc701b99f0e4940e0bccff783ae60e55ce54ba9e8590d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x103100c080000000000000000000000, 0x200000000000000000000421080e020444000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x357b90d35c5bc3c48136ade992f01adafdb6fd12615f899a8536db7ff0c56a97c3c09b5705b4da3c08a91af326a876ae13d445b549ad019aff00356d368f6202116c299ad1bf0f69a05e7352643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x3100c080000000000000000000000, 0x200000000000000000000421180e020444000000000000000000000) :=
  ⟨k 4 7 2 5 16 0x43821215d189b6401302d1d7f970b76b870f9011d699336b178384d97f3fab819cd21d7e2dd796ec302edcd56b1776ec504e9748979222d144b2ac36b0b1a1581364ba48f28daaad72ddd6d95bdb44be23f5e60305a0589686ac16e260be0548cf13d5b4dabc06d609b38192966e8459e486dce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x8031004080080000000000000000000, 0x200000000000000000000421080e028444000000000000000000000) :=
  ⟨k 4 7 2 4 15 0x1c34a36a4677b5cd782cdda491055adbb4d698970a2e96b2d62f8716d586d83f8ba6d22dd6ad76ae8f62c1b8d01b358248f2365947f92d35e60912ec77964ad3d521f5603708014d20c59a9908297e46cf564f21fde1c592c06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x31004080080000000000000000000, 0x200000000000000000000421880e028444000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4667387e24db5f80f83b0fc433bb1ea7369f72b43b98fbf8b2cc1f85db06c22c4956bb792c39832ae12c1f6a972a12663c6d6fc48a9aa0538e71643a2fc952479ac5156c96a9d6ec790ecb61b45d5f0d0bcc96407ad1b3c552e07fae97a2d53478100ef2246b25e24878cd86537fb85f4b4030ec6a5ae4984755a94dae54fb75b8f002514b95bc5c97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x20310040a0000000000000000000000, 0x200000000000000000000421080e028444080000000000000000000) :=
  ⟨k 4 4 2 4 6 0x7a81ee435e2e13e7cadf3e0675e0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x310040a0000000000000000000000, 0x200000000000000000000421280e028444080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x749931676d572435ce676af38e6d71923c4969c1ee3a1b5c964f8a0ec35f9fc85a94c669d6c38a7093af2de1275c2b5583e5875d86432546f6447e2c7308861b6382595747d2dc12916f05c995a25c1073210362f26ba606e45eed405e2619a40b8e3259305d9f29d6e75f0557258cd39ac28b327110f868ac08f603681f67b264c7318393a6db57bc7129b0e5275e140fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x31004080000000000000000000000, 0x200000000000000000000421080e028464080000000000000000000) :=
  ⟨k 4 6 4 5 11 0x2c8d2e406d96d723580e68a9bda41fc29c8b39ca930a699526731caa589cedb6d9ceabead32446962e45b5869a2eab12c73ab5565d12658b87172961c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x4031000082040000000000000000000, 0x200000000000000000000000000e024444000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x116f6d7bfab4bfc930c7ea2592da74bfcfe409a13159a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x4031000080048000000000000000000, 0x200000000000000000000000000e024446000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x3928b7eaab19a35db4d8395db3e4ff74a78f92244cff6e33fb8021a0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x4031200080040000000000000000000, 0x200000000000000000000000000e024446008000000000000000000) :=
  ⟨k 4 6 3 4 11 0x5646f863defcf5ac9730a5f77cf6c32c94c6134af41c5316eb3d409f8865d322c2680d32aca57237a9dbe07718fa6d1f196ad0625eadc1ab5d0665c34b7fa592ad7026a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x4031000080040000000000000000000, 0x200000000000000000000000000e224446008000000000000000000) :=
  ⟨k 4 7 3 5 12 0xf4baa50bbbaaf322d668f391a15cb8f58afd7f993a4d318332252dad15fa5f5cdb691cb9f2a8319942a5e93455abba6794bca70ad5e146ac860cfd6af09a14d4be0d04bf3b4aad9316655bcd5ad332a9ccc6b578e07f5913ab65a3fd280ab5afbf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x4400031000080040000000000000000000, 0x200000000000000000000000400e024444000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xaad79507bcd0e48f0da39bbfb56f5bd395bee3dfc19c9249418a569bd6436513c84cd23bdfc5aad2af1d96335025e79f183341bd5592be4b06136d30b188af7a71679b2f2932fc61340ec33a7d7f905d2c1a833a70427f4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x4000031000080840000000000000000000, 0x200000000000000000000040400e024444000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x127e9a96583f229af3217e5b2f8896fd466cba4f16f7f27ab22d87329a3549bbd88d6ad29cbb4f06922d93c96a3399ba3827ab64cbe14268b74b45a74c39b3324d7742f35a0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x4000031000080040000000000000000000, 0x200000000000000000000040400e024444800000000000000000000) :=
  ⟨k 4 7 3 5 14 0x116a05e3de85c19eb65a8db3dcbf5b3fc63b4ca535fd92aa8276cca68374135d975abc3076c12d9fa9110bb09ade9917ab4ce058706f0acddef9165896c9fa07705b99527576cda98b65f973b59bfacd697f0fda55e342e4942ed461d7f7cee41cb2e76877b67ad97c590f23b0cb4af036c333a757e93230535eb15919e409a538b8566d55b361a0b241a83707b3449d209f8feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x400031000180040000000000000000000, 0x200000000000000000000400400e024444000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x12a3da6b69b7f0c58200db6cdf14d83cd2bc8bbdf7431d9272673789cb90ed2e5d2914d36f9d86631da45faca8c769108bd2f73f7e28291e0cfebc6a37afe220456cccb31ae4ba9c8334da8dd87d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x500031000080040000000000000000000, 0x200000000000000000000400400e024544000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x722ddebedfeb2109fd725a6bd6d6695aec59961348f19af58cd91a0d924507e02983fd73431ee768d60e045263933a51e9833d4d979a6648d602cda6ad7fe4b3e1a24f1426a1009eb8c833ab9531faff761bd321ccd2262dd65e48b731c86af030ed25b5df140b4af07a0cebd5699d099739674a47bb7f4dbff0355735aaa17ea32cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x100400031000080040000000000000000000, 0x200000000000000000000410400e024544000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x7da0c0da677ace32daa066b302116cb54a474b2fcb0c3bb7067e5de455ea6b8a833c18ae91d37a64b6c896d940d956884fcd9674c87136f9a9166c467f59075d07f5ca653a5eed2e2f72202fd734319a92dce7858956b9d0837311845e0d003cd06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x400031000080040000000000000000000, 0x200000000000000000010410400e024544000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x76f1c76ad3238edcef2966714e534a0cc76b33cadca4bb8333b8172966573f4ad7aa4ee89c1d2c1ca5f5cd7992ad3005abd69e4f26af7ba606332faf729de9579833253a19e0cb2c59e6586fd7335e965a5ba9963361bc006704faf⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x40031000080040000000000000000000, 0x200000000000000000000440400e024444000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x32a170622da7cb94174c06bd36ad72a36525ac322e9ba2456bbdd31de8336dac36e80ce684586d16f9bdce5f3e03b54bed013fac16fb833cb44a775e4d71ca1351f560be91fdf332a6966b0c96d97bcbedeaceb2b6063156beeb8313682d773174d4213d2c946aaf2a41e2fd197e34db7444a3587bb6e3fbb4abc42f56c3eb0669b59b8e66bfbc88cb09aa7d2cf3c40cfa41bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x100031400080040000000000000000000, 0x200000000000000000000444400e024444000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xe5311955b55b16975bdd3f2b0232af1ef95baea246ab51b8118d09c25dc0f5a1c8b7dbd2f39bb7e02e70387f82ab4f2bf1a2a9574dafade997fe10f4bead56a57c62cd7a2ee8207a1864af4a530a3f23ad86bd0cdd6e84f6f991bf83b3c499c80b3eacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x31400080040000000000000000000, 0x200000000000000000000454400e024444000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x430742e74454df94b9c7874bc541af45a5a70af34afabc1a6740cae59cd34873622261b8723ee9b4d21e96735684750a599319ba7eab0cebcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x31000080040000000000000000000, 0x200000000000000000000444400e424444000000000000000000000) :=
  ⟨l0 0 2 1⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x400031000080400004000000000000000, 0x200000000000000000000000000e024444040000000000000000000) :=
  ⟨k 4 7 3 5 13 0xc9a8c7221754a1732d550bbad85b078a2137e20d76c9c08d885ccb5a66b7588742f49978c080ed76b7332cd09d22ff83a0ea9825002a091ead6a01ad30661365508358250f2221181b106099054c863b6930b40824e0792d3a4c2d76ec487f97acc961975fc8abf1a43850f080c93aedcaae9c536542e8435e96d3732a5fc6796ee6b50e6c44a9089c1684d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x40000000031000080400004000000000000000, 0x200000000000000000000040000e024444040000000000000000000) :=
  ⟨k 4 6 4 5 9 0x22d26ee5e7aa5cfc4b9196a584d43c86cb019f8d94e6a136a2574fd2084894264b4d9aa6452c1e94d86dcd123b40b8932492a1d09f52d3a1be495c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x100000031000080400004000000000000000, 0x200000000000000004000040000e024444040000000000000000000) :=
  ⟨k 4 6 2 4 10 0xa857bafa88285d6f14d3fcb76e2c69b8946e2cf550f25a83366a933aa7db6f371b04a17465530a761d751efbb375b8da2d425532e61592a882f49b76afaa84ea9b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x31000080400004000000000000000, 0x200000000000000004010040000e024444040000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2b456b9e9494dd3e3cbf254954dff2c52c7e639f1dad82e198ad06e85e7ba4abadb4c6a62a31d43a16d446615e0cf30df76a376221e7906615fe5af1bd0f2205e498668dd869ad0a65c4a2afcb599666ba1126ebf8582819b9796d7d5b0dd5448a4b34cd4bd2d282b39be43b5f996509d6952520e99c33a1a1352818802b6e6f344b9ab2a33825d16990456e117753667946f0441a5705a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x140031000080400000000000000000000, 0x200000000000000000000000000e024444040004000000000000000) :=
  ⟨k 4 5 3 4 10 0x6b0aa912f73e5f56b35860dc1581968a83a4891569d01362d2c568929368ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x40031000080400000000000000000000, 0x200000000000000000000010000e024444040004000000000000000) :=
  ⟨k 4 7 4 5 14 0x1a9dae25e609689e0cc3ba833275a87b2a13854bd6887bd3a5064572621fe4e0b448ed02ee350b9570580d306425a86e7f34dba10775883bd067ea3b8d9adf6946e9e9457dbed4885dd354ced06699d185b1df89785d15dc8331da5dd78858b3f2c7297a044a13fca042d47d58a7b845c9881ab723b5075933a06ac53a76080a7705ccd63c09a7a051bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x40000100031000080400000000000000000000, 0x200000000000000000000004000e024444040004000000000000000) :=
  ⟨k 4 5 2 5 8 0x8ca55e739d29931344b7365a2df88adc74d1ecb60ad7b74c2b6ad13e5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x40001000031000080400000000000000000000, 0x200000000000000000000014000e024444040004000000000000000) :=
  ⟨k 4 4 4 4 5 0x7db4a17d1416cb68bab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x40000000031000080c00000000000000000000, 0x200000000000000000000114000e024444040004000000000000000) :=
  ⟨k 4 5 2 5 6 0x8b5b81b74e159ad43df945a292d80dcc96a15163db2573e93d7a2bd695b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x40000000031000080400000000000000000000, 0x200000000000000000000114000e024444840004000000000000000) :=
  ⟨k 4 7 3 4 12 0x2962bd1e4a0dc09d285e3b68b45a2e26f4dd6d1eab6b3f44f7a562b4d6bd49e080cfb6bf77aa3cc64ae5faa56d59ad02ec54ab4a2f89c168b64e61bba2a17a229e811b385a3db4ca10d8c4deb25a0ca3db869a3db8d5c2b0e26fceb347cb725a359ad9a75b52f305972f9cd5347b7029b574a235485b856a99a37322df5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x31000080400000040000000000000, 0x200000000000000004000004000e024444040004000000000000000) :=
  ⟨k 4 7 3 5 13 0x18b6082fb7e8df3444c16242921fe5c683781d16dce1a48577fdbfea16a9ae745f57e965850bfda0cfab25afcdd24a1b52837e04a6bce6e3612d0beae8b3cd1f07d291742e8425dedebd810db98b35da41a4e61c694ea3e0b45a25a2bf361b5ca3d0f4cbd3ada87897e5d5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x31000080400000000000000000000, 0x200000000000000004000004000e024444040004040000000000000) :=
  ⟨k 4 7 3 5 12 0xfcf8cdb599d26454f57c43592d7bcd805856d35f97b4c64b74b74891966ca2d66b1ed474906e635d6bd3251a0b9521f8d56c105f54327e4ea43c124c8ccd79a8d1dbe312ce689324c6a16fc85b1b64fb3e5f18e5c4b0ae685cd79d5ccdf2fe076a124e445e74b340a466fb4290bde75b885d712f85b2f8c0da15b7019f562b74f2096af37218cc9898b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x40031000180000040000000000000000, 0x200000000000000000000000000e024444440000000000000000000) :=
  ⟨k 4 6 4 4 10 0x376972af362579cf563fd6a03cafbc44a705dc75d324c0fea22cb279baf130146d35e88b32c96a9f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x40031000080100040000000000000000, 0x200000000000000000000000000e024544440000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2340ac7a9dca90bb1f341bbe6b9be50751d1dea1d09d821de176c8940a6c04b01a036a9e4d4bc280dcc89283a7d8e74832174be0bf845dab034de9916c91ae99e21dfdf34ca3256069c1a1b3acb7009fd60e891a4b8e909ef21c038573fce2d4afb235f0154c48b98ade1490ac688351f2557e91285c13edb5dcb8edc93a31a7c9b129a020fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x40031000080000040000000000000000, 0x200000000000000000000000000e024544540000000000000000000) :=
  ⟨k 4 5 2 4 11 0x49c4c08260c1d9255b3381a51bb39e449459c19c5d11d19f3920fa6692a3b045953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x4004031000080000040000000000000000, 0x200000000000000000000004000e024444440000000000000000000) :=
  ⟨k 4 6 2 4 11 0x2a7497351bcc946ebd53f560877ab76baf69a24d58d758739b1a73126593a32ec92ef97d8da996728b369a540ba2cb29ddc95df8b69a034284bb1b5116da632655967af6a2644681351a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x4031000080000044000000000000000, 0x200000000000000000000404000e024444440000000000000000000) :=
  ⟨k 4 7 3 5 13 0x454533fc6137d602d3a2e53bb6e3ea3d2d9257a173cd1695a2d32e04a5cad92434b25bd799056c983b524baa6ca4980ef5d7b50968edebe06d4aa6fb4b354c2dd5853920eda7ea8427d7a565449ad492eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x4031000080000040000000000000000, 0x200000000000000000000404000e024444440004000000000000000) :=
  ⟨k 4 7 3 5 14 0x95d20cf66d514696ebd79512b923e5084f50890a4cc160cfd217a9faf6a256c92be29478520da686db3d0954d1697740a3d2e53bd7aedea3242dc0c87060937aff34cc29a6a565359449b4d4e70186d421d5689a2ebda951debc8705b90a7becf54b9e04eac4b86f6fd72912f06a5376928d64c21fd75754d33f7ca5efea12dd9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x31000080000040000000000000000, 0x200000000000000000000004400e024444440000000000000000000) :=
  ⟨k 4 7 4 4 13 0x1f92065ef3275065ca9c64a9676074e78cd2221a5bf3959da74e00e4c8472551b979b5324bbcee3d907bb73bb1216b5e43d2eaf05b39aac9242b8e79250754cf3e7823b74ac8beaccb56bbb929d554153dc9d7c085cd8a732f5736b0c26816f5c16a4d53fd3b30ac1af4ce9eae57ca476522cab85ba5f564b40a32f4f4bf68d6574fd23cabf18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x31400081000000000000000000000, 0x200000000000000000000000000e024444440040000000000000000) :=
  ⟨k 4 7 2 4 11 0x10d9c8530552f6cd32424e15ed8dcf959b909394fc969b17bb37518d37555b62a568c4e06b1728d90d1a3334260acb47e00a69919fb33366696190d22c15c86f1383ceb7ac36ee61b9a469db3c5b0de9606046261b436a73b4af189a8ed2bc62f036d990fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x31400080100004000000000000000, 0x200000000000000000000000000e024445440040000000000000000) :=
  ⟨k 4 7 3 5 12 0x669a71b7f916e49766158a81e4a85c09198ab93a64299c0fccb2f8db8bce15c98c6ea9ccd725eeb36b805baa1dc9e90d3fceb735bf93a6b30c8b7a2fc995f78573022c9840d7c51c986d42695965afa7ea532e633794168f6ed9e65e9f495fc64b4afef4b347b6db46365ccafa9c818dd06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x31400080100000400000000000000, 0x200000000000000000000000000e024445440044000000000000000) :=
  ⟨k 4 7 3 5 14 0xb1ac4ce0aa0867caa4ed7a4bb68698aa90c6a9339ce4cf335070cee9ccd1aeeb4c7f5f2487a04bc2bf18d592d952a5f3a61d372e581ca75b9ca951873b4ebd1ea4dc5269379364d06e56152ac31a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x31400080100000000000000000000, 0x200000000000000000000000000e024445440044400000000000000) :=
  ⟨k 4 7 3 5 12 0x4e56a1bbd3eba6eed1efe8e4397604355f09c51ee46bdadbcd0cdd7cbb970345b10f46b0f6eb9af32c94e2cc8d00742e749ddbcdf49eb3610da80bb48d1a96bf4cafd557c37c709b361864332cd86f8f06a8d53b549372d79b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x31400090000000000000000000000, 0x200000000000000000000000000e024445540040000000000000000) :=
  ⟨k 4 6 3 5 10 0xb36c1b79003432fcd98b3478cc1a68cc669b2ef4a357d5aa133a34a1b00bc4857daa3cd895d0b22d9532dcc06be7051117cba4ccc69af329e8f70ae59426670a8c33b37e51e76cd78c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x31400080000000000000000000000, 0x200000000000000000000000000e024455540040000000000000000) :=
  ⟨k 4 7 3 5 13 0x42a5e194a3dc154e9422e0beca5146fa589a1751fa5c94e75631a71935a63255aebc72cd357bb0cbe9733408d275ead8cd8c1c869bd619abe543be1dd399b18bdb2735b58e830a68a87ba34a1d49c207e73667ed0e3de07ad3130a3aa532c8578c96fc0313619732cdd3d01e0a41c8b2a59674b815fd3a6db4dbbd39341da4cf4b556d1e74c020d8645bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x31000080008000000000000000000, 0x200000000000000000000000000e424444440040000000000000000) :=
  ⟨k 4 6 3 4 12 0xb36b6896334998c4274a575e75b4b825b5325b6b74b18ea10b9aa51225c636840675b50700c12da61afea816e58ed6543c9990fab41a9c1daeb50bc0da78cde6817363959e400ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x31000081000000000000000000000, 0x200000000000000000000000000e424444448040000000000000000) :=
  ⟨k 4 7 3 5 12 0xb289fac87aeb306e0a16892cd93a5a05a2606f375bed7d4110122aec64ba0aff39e469b6d16c24027a565ba454800d1262cc683b629d7c93c2937cf51b2065992f49ea8b1db1476ea9ebcb32324d8b75a681cc126e59fe45bea301a2df8a0979902e798a5169505a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x31000080100000000000000000000, 0x200000000000000000000000000e424445448040000000000000000) :=
  ⟨k 4 7 3 5 12 0x2b6e81921acd4169c6e6cc29a658843419a1003b632ce17e06bcc56ab917fd41b9845da36f74c4bd756cbb0430a6ca629fe40699e4f36342256e4e95ef95b18b741884c0b8c87fea8991a6f786d3600c11202e3bd12e043651614f690b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x31000080000000000000000000000, 0x200000000000000000000000000e424445548040000000000000000) :=
  ⟨k 4 7 4 4 14 0x2332a4cd5a2bfaacef25daace6c02d28bce66dd714fb334f4ab4d70b88bc36e9c105776312e06aa529c0d2e3ad0651f0106994a6bcc86d5fa7d572e7e6afa20a62374a9b8d312ecb7573d02a594d9d17234f365e02f3b1953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x80000000231000804080000000000000000000, 0x200000000000000000000000000e020080000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x92e78a2e58b04d97e5aa5e944e1ce96ab5c8f77a13a22445c16337c509ad39e53e5a6bc589db3f5ed827b267963e284ee9a1cd7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x231000804080000000000000000000, 0x200000000000000008000000000e020080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x397abd5f29dcc1e2994e0bf3dd2e434f36cdf67926cf9bcef81b55dcc39b8f72e91bd81f5db6bb0eef5e06835cfecef039ae60faa5277371daf58ee9ca67514d8b453b95ea1b07b8ef6f1e9514f2b9ab9f4b14d86acf7235e292cdca928bbad13e376db871498d362d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x2000031000804088000000000000000000, 0x200000000000000000000000020e020080000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x1cb83a3374cf6a9752e14275bd23b8c323bdbbf17693fe093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x31000804088000000000000000000, 0x200000000000000000000200020e020080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3154bda877f2d4f75a53dea10ef22529df23d3c529fed352ff9d6f5cf14b581dcf268ffeafa3fff679b7e6f53b96bbc9b57aeab7653b21d67d9a9722034ea75bd738ef4860b62994ec936b6bb4e6a588e539dfde69dcf03f6c57fe64b43bb9793cd7affc1a6e3c29763d91b75fed96296b9adf92d3362c8603acb1f63dca38f53a962ed7f14e53b14924a1ef03779f852df6a1794ec0c3224c8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x10031000804080000000000000000000, 0x200000000000000000000000020e020080008000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1d6ba6695bfea10ed2acef354ac5cf911eaf77909a4591c498168d97aa79fe1d3c7a908703847be7b47bfb4de68f7e2c0fa9a1c03f53944e665bad25fe57c0bb41714f6599910d73a38023b0e91cafb5bd8ae812d7eed383bf9d4f2987232d58df47b9f045d764cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x31000804080000200000000000000, 0x200000000000000000000001020e020080008000000000000000000) :=
  ⟨k 4 7 3 5 12 0xdcc1e2853548b48a29757d509dea86bf8703595f7ceeb4afb94c6bf9438623e78293c32065941be352c962f28ec5f758cc2fb6b6bb95f277423acdafe1855e93b521fcf06f8521c2b9c8314f228a5c30301d336da4b23d063⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x31000804080600000000000000000, 0x200000000000000000000001020e020080008000200000000000000) :=
  ⟨k 4 5 2 4 8 0x8556d3ef43ed9a1aea5cac126f866e35b9cf307a336bf5d703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x8000000000031000804080200000000000000000, 0x200000000000000000000001020e020080008400200000000000000) :=
  ⟨k 4 6 3 5 11 0x950aef507e0db6ec5029b73048bd3e86637dc5ed3edce2ea7dc4f49b8cd6f334be0de3ea3bddf994382f1518d3b5ac92e81ea6e943f2fb223b194dc690d3efc66b497e734f247b79b83a7dab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x31000804080300000000000000000, 0x200000000000000800000001020e020080008400200000000000000) :=
  ⟨k 4 6 2 4 12 0x3c877253af553beac0fd992d2a515793b8d63346844eafb817695f0de811350e9e3fc10c52e3acc0df692540d32da51fea866a5d3335f2a3f889a4481c4d71dcd0eee3669a975bb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x100000000031000804080200000000000000000, 0x200000000000000800000001020e020080008500200000000000000) :=
  ⟨k 4 7 2 4 11 0x55f6afb83c9b57887e141ad23c90d1eba9619539053ca3b6537f168dc76928f9075ab53e0651db21ae0b6d3c4d89c75956651d6a28e8ded56b8f26b994d90f02e46ff2988e44abec37c1956e366f2228f825ab81e93b4bd31dce1d590cfc0d0ab1bea73438eb30335b69d0ffd09af88a5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x31000804080200000000000000000, 0x200000000000000810000001020e020080008500200000000000000) :=
  ⟨k 4 6 3 4 9 0x55b57d2af0fd9c044f953b8d7560d6ab54b35aa514fa6f11f26f1e29cd66f32d1b8e26a960d63fc29146f56bf35703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x31000804280000000000000000000, 0x200000000000000000000001020e020080008200200000000000000) :=
  ⟨k 4 7 2 5 12 0x1591bde692fdefca60e0cafb9bfdc88c7f92d0d4ab8192e371bea737bc97fb9e4688980e86794ee37e240f897af07ea62d3fcf59ab355a446306f1722a0e370935e5bd75923eb5ffdde99ed25f88ec39289322c064381a5b7c80657d7ae35d584296a9780f592a70074cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x31000804080000000000000000000, 0x200000000000000000000001020e020080208200200000000000000) :=
  ⟨k 4 7 3 5 12 0x193493c4cf3e7fdbc360be6e495221d85381aad2bdc2b3c94939fa9b0050dd3f921416cf1568413ecfa57bd6034e7ea4bf1dd4dd544815dd2f5e333c9e659cdc86db58b8a4100e0665c4d14e701753048a3c5d1c4d2ac0e59120afeb2d58be4cd8f596749cad87cd6dcdbdde56e664388ba700684c06f373c9b39521db34299d617de6e4911d913fbc2c7ff716da4de6b9d4b01c0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x31200044080000000000000000000, 0x200000000000000000000000000e020880000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x24d023e052bc8225ce96bfaae1ea72ba451a7d5e35de5c1082e07abe0d21ddb8e37c705ef319a08a60a06042430dce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x31200004080000000000000000000, 0x200000000000000000000000000e0208c0000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xfb60904c7f10d1068f7b65a74a3fc53595379aac14b1fc5e0870924e9e129605c27f263c47bf05e2869f831a35f8bde78a6b54d9f1bd38ceb71e31fc5e2866b55e0866a6be0a366aa4e0b81ae5eaf2f5f4e0fd4ea7f335b0d9674358fc5d2c6baaf55ceeb74f96f55b7381e38066b1fe50381adc52fd60f74cd7844302e53b44b56ef0f8f8a0bbcc10a76873921a81a7bcecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x8031010004080000000000000000000, 0x200000000000000000000000000e220880000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x313cc51498c57d3c84a6db99ade5a4341a414675e3849077ebef3d6cd61cd86bd7d4d0d36b031ea752f4c48eb9e709a1a1dceb3184d8b8dac7c29efa34c28ea7e58a8acf3e19e6c6b167914f8d88c6ab7ce37e2d7af5462cebecbdff912ec36eb69c018df2c51badf2c1691f7445d470eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x800031010004080000000000000000000, 0x200000000000000000000000800e220880000000000000000000000) :=
  ⟨k 4 6 3 4 14 0x69d23519f91ea107d51d7e1aac2adc99e4e9f93e7eb74393b27b340f237bc307d53d7a00bfcd93fbfcdf23a6ac61d6f47bc3bcc6bd2d2bc1a1c175444c172f6483ea9cfa4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x231010004080000000000000000000, 0x200000000000000000000080800e220880000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x7ad91ba323ed06043855219aa404b924b88e1dda49105b8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x31010004088000000000000000000, 0x200000000000000000000080820e220880000000000000000000000) :=
  ⟨k 4 5 3 3 6 0x10dad7bc8959c2e3002b089ae5b844cdba772e53ae259eb6698b52ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x31010004080000000000000000000, 0x200000000000000000000080820e220880008000000000000000000) :=
  ⟨k 4 7 3 5 12 0x406913d503bd1d6e9c266d1bf1989313f8dd0735cb90e06b774db64a19132ac5746e13cbc073ec953161792846baae8bb278af532ae5538d634e154edcf4b89a25c2bc4d01a77c71d594dc8a66f5a346e9efa1a1ddb92348b070f984e56bb74ef64de603470b51b8ff29b77ba6dc63d7a0870a75c347c469ea46857ed24b4b148d752f544b9803f9644c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x31040006080000000000000000000, 0x200000000000000000000000000e230880000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x7e456b8e72a580d610301ac30e0971fe557cb819a54b2a7f9abe76f960b3557f8e27fb60bcf34d9f369a63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x31040004080000000000000000000, 0x200000000000000000000000000e230882000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x11f743df85c366bdf1b7878529d1efa935469b572b6af6228de0c72a7f8fe2b10688d87eb5c6b541f0911bd625c5a21fd0cf13b67bc3e7835a93851d36f6b7008de829f56e34c6bd63918e916f1db7226db55779a6cf9fa85722eac72b564fee6aaced7a473a6c331fade3c730724a73aac669a6ccad4dbe02a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x31000406080000000000000000000, 0x200000000000000000000000000e270880000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x54b82d1f47bc1ef14693490eed713a69ce96975588a3704e2b8a073592a9c96a96f8d47be3ce6a0b7270354ff5c2851f8ac1b3ce2c7bd6703881bc5c54d78b603d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x31000404080000000000000000000, 0x200000000000000000000000000e270882000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x48d11ee9737119850e34790343f7170a3d7aa235ac944fea44e9783d5916b8ae16946907c338639519b3f5ab7888ca93ac89de9b0d2a0cd5198d2e11af0376bcb0c96b2ac66a9cc40f079b68f235af366f3d5a39b7d1cae1cd254d06ccd6166bde456a371a6d6bc7317da9b3a3b6d85aa501e6235ae147943526e81a70c9af0a5779a8f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x31000104080000000000000000000, 0x200000000000000000000000000e270c80000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x4670fde2d73c8733245af29bc158c382c143bd5639d4f0565567ccd558759a82d320a74dc8fa53719b0ff6c91970ce96a89b2c903922a1d147b9d48d373aa73e274b62753a675cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x8031000004080000000000000000000, 0x200000000000000000000000000e270d80000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3c9edc0637db2782d5675e277e0d93fa9daf56b933f1bb34787cd4905e1796334f6a5f935af92d6b31c335a1dea8990a943adc6fb5d224e5f2c57bc896b382a60b039e2c326d5e5acc7a808a12f5615bb28e98ceb92d8b15be7b12dfa97ae24c79d6a590⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x31000004280000000000000000000, 0x200000000000000000000000800e270d80000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x16d00b45b58e75e25368e55e5ba68e34e73a5913c4f917e2c73190e73e368eb5da5868f2361d6a59ed5cb0dc6b1cc771dc2c3ce23a4694305af5c5ad7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x31000004080080000000000000000, 0x200000000000000000000000800e270d80200000000000000000000) :=
  ⟨k 4 6 5 5 13 0x34d2bed7cf6cd97d54bec6bd66ce86d3446b598b53ae947b8962e41cc73e5b47bdae4deef27901ef6dba1b931659a3adf793ad4bc200c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x31000004080000000000000000000, 0x200000000000000000000000800e270d80200080000000000000000) :=
  ⟨k 4 7 4 5 12 0x31245f818d52dc10acade7429e0a5b87acd7bb8d1175c89cc2dfc3eca9641c0f30c897a7c0b4d957d674f62f11a7834da675ae1c4d82304341ac79052f5347e2b5566e9a7feb3f98a90ca7ab79d2971525ca89c8bae7a9af7bc42d635e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x280010031000804000000000000000000000, 0x200000000000000000000000000e020080080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1eb46ba9216c31520b9db8c8d0af9f38ac365482cf692fc09af2a5572cea3b7dfbee35eaaa6e37cf6e2d6e6d595149d8f63394f23f598338c22befe52c365482f2b4593678a803c7ee06cff3ba3ed82dab956ef04bdef225e8d0b32⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x80018031000804000000000000000000000, 0x200000000000000000020000000e020080080000000000000000000) :=
  ⟨k 4 5 2 3 9 0x176c500e0b5735f0551cd0c9538bda82ce6cd775b05a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x80010031000804000000000000000000000, 0x200000000000000000020000800e020080080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xbb747aa4f8bc9d33913c97e437d6cd9e726e961a9375a5413c9fc346f42c568ec6fb14c13b0795352757b42d7227c80af7913e29cbf935cf9150a3b15f97d5a51a480761d2a71f759cd938d3562329e89cd3797cc80cd6c9ea492fe575b0fc6a93c80b1276b6a929deae34ce6f527be26698b3aabcb50f6e37da8a92cd49fcd12f63a46dded4daf91ad46bec7ab9b2dd5153ca72b77951aba92b37059ed1af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x82000031000804008000000000000000000, 0x200000000000000000000001000e020080080000000000000000000) :=
  ⟨k 4 4 3 4 9 0x2d44fbcea71e2360f05cfd4db9b978f2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x80000031000804008000000000000000000, 0x200000000000000000000201000e020080080000000000000000000) :=
  ⟨k 4 7 3 4 15 0x4d29ef9e8aa469f168b552e302373d4f978eb3b1789d4b13e95791afc8ae87e4f14a7e5bf15ce4934d62b11dd7ab44f42b6dd24d1ddc4f4c4e8d0ca77a3bca9092a4f20a68b76a49bedadcd435b430263c434fc99307a1c4c5f3206b1795e64b355272c52ef6cd7978c46eb4f69a7c39c523a332db235db235f09d4ef2e248d34d351a7c82e584971418be2de603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x80001031000804000200000000000000000, 0x200000000000000000000001000e020080088000000000000000000) :=
  ⟨k 4 6 2 5 11 0x15b6c5344bd33a9b269b8d78425a7912673409d4d9bca8e3aaf19ee5434a4e8689286f53b5edaf4498d634dd6f976a002780d12e605ba4581f05d647d0060a982a931e8e0bd1b071a19d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x80080031000804000200000000000000000, 0x200000000000000000000001100e020080088000000000000000000) :=
  ⟨k 4 5 3 5 11 0xe5b035b94dda8a9f3b536b7a7996a7968b46ba2d0e6e37dad492e586adcdaabecb1a9a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x80004031000804000200000000000000000, 0x200000000000000000000009100e020080088000000000000000000) :=
  ⟨k 4 6 2 5 9 0x590a44d2aed4ca3ac5da6957120e60341aab4aa99aa669a9e8ed6f17e63a4a90b9a6ac12a5add3a9d57bac92859fd43cc9c6937f6f738a0937a53f50f322af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x80000031000804000200000000000000000, 0x200000000000000000000009500e020080088000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3d43b95ee0e6cf75272aa5e0f5034edba67f3c37b87f94b5355bb58d372f9681fab82e4f658e3334c9a62403c5bad86d322b62ce6b8f2aae06e9f9b23d4f5679bbd54a9e8d5da873a662dd54bd76acf3778a6cb9afcac6b80e624f06aad17da4ec86374b87a79156d769d7afe408526f0e533cdbcb40f2cf6bd192d9a19ba4ca3457e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x80000031000824000000000000000000000, 0x200000000000000000000001000e020080088200000000000000000) :=
  ⟨k 4 7 2 5 13 0x1197da54de61349684d0a586e7885c012cd48f2edd277935da2bde904b21a54d7981ee694f44f2480d0b04b7f031beb5f64fc923f5a07355ef20b6d9ec0ed544dc9de48ff9bfdcb7e4972b1dc0248ef46ff95e1f78b2adc9dd78825582790ae2592492dcd79a165b477e37fc615fbb50b727a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x80000031001804000000000000000000000, 0x200000000000000000000001000e0200a0088200000000000000000) :=
  ⟨k 4 4 2 4 6 0x1b40ad6c937735b51fcbe6869ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x8000080000031000804000000000000000000000, 0x200000000000000000000001000e0210a0088200000000000000000) :=
  ⟨k 4 6 2 5 10 0xe9aca1781358cd2ae3e0393bbd36cd48c0812494f7c992953baed7c85403c8c0b79aaf9775bb46b43989e6b5491580ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x80000031000804000000000000000000000, 0x200000000000000800000001000e0210a0088200000000000000000) :=
  ⟨k 4 7 2 5 13 0x93eb7cb0ee5b6fb853c944aad368575cf93a219293f5b05a26ef3cc8d5433c5b935cae40605eadd2ef5a901aad03bd58edb284ce6a9335b341c2ad931503b574a176a8563b74cb149ea4abd19974ccb3eb5bbdd6234369b126dd703b5ba72afcac9826c29edd70791a07c638ed6cb0d97455f939342364d5b905a342f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x200004080031000804000200000000000000000, 0x200000000000000000008000000e020080080000000000000000000) :=
  ⟨k 4 6 2 3 11 0x56d29fe9da8d317e5ffc957f61a7cda7411f8fe51c662f1a2276bb85dab9be5fb9f2f90e9aa2b14db108d2a3ebb561ee26a8faf77b018a7283bf6a2a6f5eb669a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x4080031000804000200000000000000000, 0x200000000000000020008000000e020080080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x14fdbcceb29fb5ded7a7ec5744ed757b850efb7ad3cb75bd5eafbb7c53abb17b33a7a944d3fd44332dac5baf5325a53f9a6a4e53aec2da75d8b65bb534e4b94ed371fedafd3889abdfad766d4c36e77f7934f73d4dc70a254f9412dabec3325aa4eafb87f65bdcdc69cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x80031000804000200000000000000000, 0x200000000000000000008400000e020080080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1a9d4d37a1a04fd6a8ace89bac97dbde96bef344e9cb6a9772db9a0da2fbc73fad027e37dab5dcad3b040e7659b43864e4a4da8c586769ea1bcd1cbcb05b65da652d0e70cc0bd2dcced752674567b979b14d59e5a56fb40ba5e0d1268c58a5ab9cd12a7db5b66999ed96ed4026dce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x80831000804000000000000000000000, 0x200000000000000000008000000e020080080200000000000000000) :=
  ⟨k 4 6 3 5 11 0x332942952e23549fb4e99b146248b6d7e07427a634cd2b4acd06f65a9a9c498bbbe8d794e8d73e55eeb7a073acbd59d4cb6f9762fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x80031000c04000000000000000000000, 0x200000000000000000008000080e020080080200000000000000000) :=
  ⟨k 4 6 2 5 9 0x246fad5e68df6f9f792335bac13bdf32745e6f4c26cd117234cb7335a8c46c5eb5cb6d1d2bc563d5874c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x80031000805000000000000000000000, 0x200000000000000000008000080e020480080200000000000000000) :=
  ⟨k 4 6 2 4 12 0xf5b2069886bb700f45d5ae0a9fdbdd776f4ade73434e268d74a1be18dccf8748ade69b722b4d8fe02100625c0d43d82d1d01a06344badb4147731dddeda391297f27a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x80031000804000000000000000000000, 0x200000000000000000008000080e020481080200000000000000000) :=
  ⟨k 4 7 3 5 13 0x2db4089121ddb825ce43bc2adec269f9689bbc48f99a5f6b513bf9e85aaaa896a16b4498d12d450ea20dca8677361f9344b7734873d86b34cd62f6ae5b60b8b36b866b4ef3e0382c6e08df3d590cd2b0da9dcb3e48ab238e36bde69a2fb2f74b5b66ea46cd3de23406ecd16c5e958160d07a21365a1b7e6c93e25e599d1762bea6c474cb3dddb3649dd46daefc9b0c69ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x2000031000804008000000000000000000, 0x200000000000000000008008000e020080080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf3696a12d7f232982d13cce37ddae74f276bd3a58ed1807e4538cc676ba57acde681f40d7348d3798647777707c9a56aa0463cacd4e9c4e394b6629b8a9a5784fb4edf15d979311b75e1f45fe3babff97b8018933547ab94ecb22139815df6cf417b3ef93021d71200dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x2000031000804000200000000000000000, 0x200000000000000000008008000e020080088000000000000000000) :=
  ⟨k 4 7 4 5 14 0xcda8402feb4e9bad02e294274fd2adabb5e3fc8ebbad126758ff4d628e9ae64f7271f2d294f53bad396d91ace994de23271da9a4c4532ada994c26f15eda7ff91579b4e9d9ef475376badfd3489d692ee56eb6a1bf953ec6fba486fe577b5a1272ab7e82ac0983bc8d2d2e0ab8bfa99679a6f35c33f5a35db9a5113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x2000031000804200000000000000000000, 0x200000000000000000008008000e020080088200000000000000000) :=
  ⟨k 4 6 2 5 11 0x5cc1034311b82f373468ecca68d2cf627b12f4acb539e5fac5a7bcc1c06583870539b9657da2f69deebccbc0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x2000231000804000000000000000000000, 0x200000000000000000008008000e020080288200000000000000000) :=
  ⟨k 4 5 2 4 7 0xcdfda5434c4fcdb6bd31a5e1b6144b72e0ba9bac83eabcb6c9f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x2000031200804000000000000000000000, 0x200000000000000000008008020e020080288200000000000000000) :=
  ⟨k 4 6 2 4 8 0x1e6ddfc5c88134379adc22e59909cf799aaf76a65e07148395c8cc6d9cbc886b72b95ecd800cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x200003100080c000000000000000000000, 0x200000000000000000008008020e220080288200000000000000000) :=
  ⟨k 4 6 3 5 11 0xd1ffda72bd9ac455e9f66e9e474a27c894ec332f2bc7f19fc9a3c66aa9b457613a76eb72af12aab4e4869bcd568f44d7397c9c46956958b742f2ede267c72eeb95716bf4ee37d91951b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x2000031000804000000000000000000000, 0x200000000000000000008008020e220088288200000000000000000) :=
  ⟨k 4 7 4 5 13 0x156fbfeb59fdaf274b270593e801aa9b3de7881f4e65d67b243f15d93f4e72068f800c744e5d3c895cbef2bdf2fd1c8319edf206ef72c46eb2ef127c346fe57f15e84e4e0decac8929d863168cc6e4cabdc9e66b064bc6ad3de70b37b51cb04cbd1ad99afc6ad7de65932c172d39f8d83d6b99513c6b9624726e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x40000b1000804000000000000000000000, 0x200000000000000000008208000e020080080000000000000000000) :=
  ⟨k 4 7 3 4 13 0x14fde6fb7e6dda41f14dcb32eb78b7dabde28c9498aedfe5d47549e5b7ba629e8d0bc4a91068d76fd3582757f120ae85262a23cbdadc96b41a05811b3d443ed2b459dac0954c4f31aa902ecae9cf024174bc37a8e5811f6ed7e58a6e69882d96e6e03f79d0f2b69b158976ee7a5796a346ff3543dcf378a42c2a9306cb28deb7d9c370f625bc8ddcdde75382cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x10000b1000804000000000000000000000, 0x200000000000000000008608000e020080080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x236c67a9f565e7b6fbd5f0455fcd164535355ced521f305bcdf2b13cc41b95d5029f2b250b5af26936a8ea8588e0b4af3397d500f5372f91c2c85acd44fd085e4ddbf143f8914c460463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0xb1000804000000000000000000000, 0x200000000000000000008708000e020080080000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd49663224e99b544e86b2449ed1976b43254de5132fd105a5779d90946046b974b50a6b2a2b6bf1ea65bdff44e2cdaf05c1dd3958cd11b14a641655a5e2346f7db2cfc604dd6bcdde765dd645f0dccb24bcd32f10cc0cc61cdc98b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x80000000831000804000080000000000000000, 0x200000000000000000008208008e020080080000000000000000000) :=
  ⟨k 4 4 2 5 7 0xea7780b265e493a6491a6b328ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x80000010031000804000080000000000000000, 0x200000000000000000008208088e020080080000000000000000000) :=
  ⟨k 4 5 2 4 7 0xb4d1c6b88d423aabec3743c478f8098a90d03ed070a3a47b2988cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x80000000031000804000080000000000000000, 0x200000000000000000008209088e020080080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2d509684681fb9badb3d98d73c536fa608d9689cab249d379af369bc8f1e20f93b509a74c2823ee7eb435ea19aa8a682ba7aa93f1873a268d9e3afb46a27ddbdb99ada1b8e4b048ef7c8f5e9336bb296a0d1ddf7741ab5e4f6b32fe6e65a8033ade6437cb91e8bdce5489c3de65a8f362b73aad7143ee6f378a2988c69c6d0efa364ba3b1e33ddef471a789d28c35e8fb3646df32afc663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x80000000031000806000000000000000000000, 0x200000000000000000008208008e020080080080000000000000000) :=
  ⟨k 4 7 2 4 11 0x1d5cbb9c09b367bc8138e9e235ed7a15fc804d2b071235e8607824e9ef354807582abf2fd639372d3698d122b14543a639d25d0dd29b957b54a77b5c35c0bd01be811c694a379a9405d8814e1add26e322623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x80000000031000804000002000000000000000, 0x200000000000000000008208008e020082080080000000000000000) :=
  ⟨k 4 7 2 5 14 0x191da3ef782721ae8d1c1255f8e4692ea3e64ab3a393167c8cb64a96423026934734a76cb71ca6414d75b9b62825fad8ac6988c07b0dc4f44cf30dcc7b4894ac89f28eecdb237c9c8d924bac718fd6c50ef6cb03cf695ec91af4331a731522795aa7686bf8c4aa78b8ca1293c4bd3ca0271945eb95e124ef6b869d0f5227c519e09d2f6397204c478f8e2de613649b99f1c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x80000000031000804000000000000000000000, 0x200000000000000000008208008e020082080082000000000000000) :=
  ⟨k 4 4 3 4 4 0xf5ae454a8d132de2823⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x2000000031000804000080000000000000000, 0x200000000000000008008208008e020080080000000000000000000) :=
  ⟨k 4 7 3 4 15 0x68f682268565c67432cd395bcee69a9d3a14b51f13d450ee63bb44d6469c909f46b9939eb71d379cac32899a6f314d2b11b43f27eb46be3e5c57318cdbce5e959ac0d34fe5644319568934c1635ef86902e69c58685e5a5679b4fc50d70487ff43afce2a4bbdbdca2e09eef1434e199d353d90ff8d3f1b8c46ab5cf6bf44f900f641afe0e9a6d21f9d767da9af41afe0e9d2f89662355bacca2adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x2000000031000804000200080000000000000, 0x200000000000000008008208008e020080080080000000000000000) :=
  ⟨k 4 5 2 4 9 0xe5adb45d68eb44b817b2626d769cdd6e240be4eebfa05ca6b17e2d7603c5be78615703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x2000000031000804000200000000000000000, 0x200000000000000008008208008e020080080080080000000000000) :=
  ⟨k 4 7 3 5 13 0x3ab9d46e976014b5e94fcaaabb52a745dde7334bc56e9f3fc256518a7b29abd8138183f6bfac3449d08f1fed9363a871ce629e0dc5fd973a60dc5f9d31f779f6fbcc5fde4e9de7dbef349d7ef738ffbcd7ec4f79b626f96e939a7492fb8c5ddef160bb4d12cf8f344f4e47f34d16f89eeef69b47bd7eea99af962fd3da3cdb9058138180ed55395eaff5344f38d399ad2c1675c57a2ff24dcddc8535689cc09c0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x2200000031000804000000000000000000000, 0x200000000000000008008208008e020080080280000000000000000) :=
  ⟨k 4 6 2 4 10 0x3d77b8ab93f5a246ce46a77afd97926064411b00d98ae5e4442c069b4cee457b06f9dc4a68640eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x2000000031000804000000080000000000000, 0x200000000000000008028208008e020080080280000000000000000) :=
  ⟨k 4 6 3 5 10 0x56696d30cdee34f2fa1c8d725ae0114ed364cbdcb44b11acdfbc4a72ac94ed396bbbc81112c593b21eee7375d64951daec0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x2000000031000804002000000000000000000, 0x200000000000000008028208008e020080080280080000000000000) :=
  ⟨k 4 6 2 5 12 0x123457e13b5bc914df3d8b799260fa262bdf3cd76998e0f8b2340e75bcdc66347fa07bdd8afcafaa78203d9372c46ef74ab2f43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x2000000031000804000002000000000000000, 0x200000000000000008028208008e020080082280080000000000000) :=
  ⟨k 4 7 3 5 13 0x1258ef362b25b979a6efe27f63c5313ec0c4b9cce7b257f51b8c4fb77f93eefa49a8d8d3cacb274b5e4a070358e44ef284f79da669c86c6cb92694744e7357fc7eb1c4b913748f79202fe5031cef77bcde66e57ef2b4aeb315d26d90979ec50331a6d11f8971afe0afae3a7edafc4bb0f27bcb4e9d90d225e2d7fdc31fe04a0b81e4f47f29c4aeff959a4aff036bf6f4dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x2000000031000804000000000000000000000, 0x200000000000000008028208008e020080082282080000000000000) :=
  ⟨k 4 4 3 4 8 0x348d7c62f7e59ad08db8ad1056efe57939b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x31000804000080000000000000000, 0x200000000000000008208208008e020080080000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1eb4a709dcf4112adc918aee59475dc8856a097228c5686ab62bfed72350e8e311f73e5b07d5ebdc87ae7cd675cd65275e6bc208e06a1794ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x10031000806000000000000000000000, 0x200000000000000008208208008e020080080080000000000000000) :=
  ⟨k 4 6 2 4 12 0x11a35db25793688bad92a32688c3981381a034a82f809fd701a05dcb49fad1cda6d104bb0ef4b40bc1d53200b2b6aebf6eb50f0ca2d0e795a2506857de79703f5a05ff3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x31000806000200000000000000000, 0x200000000000000008208209008e020080080080000000000000000) :=
  ⟨k 4 6 3 4 9 0xcd18f93cc3a817716923d01409eeef647d83a81fdbcda045de6f9eb5ee6857720270334a778a793416a8e06c4d7e4969cdc794de6817a08951d640bf8306972e075fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x31000806000000000000000000000, 0x200000000000000008208209008e020080080280000000000000000) :=
  ⟨k 4 7 3 4 12 0x53d2bf807aca39c0906c1ef43570897024c060b90a3b6535bd703358bde978143a7b983c0d3a7d37289ccdb5f80f033503c83a73592ff7ee01f13a605ef301aa91a66dc12a7d9b37af20603041b5c85b564a27f11bfcc0ee4c8fb95fb805b96195ef071bed7ffb997c072663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x2000000000031000804000000000000000000000, 0x200000000000000008208208008e020082080080000000000000000) :=
  ⟨k 4 6 4 5 9 0x37ddee61d26745bd4a8d8d3cbdd384defe7b140f46c041bc435dd224c5c6d9e75782f2f2b72ee6ef1a8336092ba641f958604d3699dcb1262bf0def2f4db81f338dff59c8d023140cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x31000804000000000000000000000, 0x200000000000000208208208008e020082080080000000000000000) :=
  ⟨k 4 7 4 5 13 0x9c897f2017714a14f3fc3252f121801b27ea16ec7779f03e5f1a5bb539100fc49537bd1057ee503026b4c66f9f079cb511715ed7e8181375251a30dc62381ac50294c0d32b81ae3a1c4d302a17b44d98b562ba4c4f745d929ad6382bd92a51298c411ecab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x2003100000c000080000000000000000, 0x200000000000000000000000000e020880080000000000000000000) :=
  ⟨k 4 7 4 5 13 0x2d5b6b1d8b426dbe7f102d11992285cf24b51ac7f112f0e66d911ba78a4b84b8f0c41ce89d9f7b9cdc42ada24f38f95b5e8d6234d179e70d4b5638cfee4d19ff71eb0a0d634e06c16cd7a0cee7fc7b88e79ca769835d499b60ba2695fadba05de5d0f3f5de1a6c49af81b99564f315bb485b0ef23dc4a4fbc873d9ad787069b33d4f5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x3100000c100080000000000000000, 0x200000000000000000000002000e020880080000000000000000000) :=
  ⟨k 4 5 3 4 9 0x3cd66e27c607236f9e0b4480846e59910f44e54ac1a7cad443d12ec5604691a60a3dd2b11cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x103100000c000080000000000000000, 0x200000000000000000000002000e020880180000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1a35087bbf0cb33bce1344ca698d19ef4472f46f1d2b19b3cc209c49598e52aab0f4369fe2734fb76e28d5343709c17b5ab15369aa21da5ef4358d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x3100000c000480000000000000000, 0x200000000000000000000002100e020880180000000000000000000) :=
  ⟨k 4 6 2 4 11 0xa543c09f6a2ddbd821f67b8cd13de357a350bcb129563a521ed451b04de6df828982af0087bc9279c8d05b3cd0bd6b531a623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x3100000c008080000000000000000, 0x200000000000000000000002100e020880180400000000000000000) :=
  ⟨k 4 7 3 5 12 0xccb9f7579366134976f3194ff3245fd56ac4b878cf6b8af9e74fe6ede0a43899dff53bd5e4ad0bf9bbdcd6edee2d3ec358949fcdb4ca9166c4ccc79f2d12c14cb29a64fcc46335abd2cf31bc2b72f33b56837007fc1699316fc11892b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x3100000c000080000000000000000, 0x200000000000000000000002100e020880188400000000000000000) :=
  ⟨k 4 7 2 5 12 0x1d68b9904d63f29cb19b9b6ab6b521a67372bb879520e70dfd439e36495fb410e5a37367884ccc93990e6d598d9265ba5ebf1cb285e5d475e6f0fc8ab4aeb6ed701a2319a37a73d9b7b842d46e17a22b32a1a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x3100000c004400000000000000000, 0x200000000000000000000000000e020880080080000000000000000) :=
  ⟨k 4 6 4 5 13 0x145ddbd8f4ab56a53c3204a371a239510c0b5a849ca6a1c8c034fb68f77a8660b757cf1129de2ef36ffb29b1e7430cb8c69b534519a6dc7e67c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x3100000c000400000000000000000, 0x200000000000000000000000000e020880084080000000000000000) :=
  ⟨k 4 7 3 5 12 0x1934169f7ea02e02a5a87b54fe66c905bccd2b93fc9aa469cb0371b3c02c16cf79cb530cf1e29ccc72058975fbc0e73cc43da8a5fd24b118d746bb7bb4ae4cd1b75f1e290354b34a7750a7caf0e8f4b6de698302c15af59a04d7b9146db78bcacf089ccc0846836efc14381d1315aa4fb50f626fb7d6cbb9289c0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x3100040c000000000000000000000, 0x200000000000000000000000000e020880080480000000000000000) :=
  ⟨k 4 7 3 5 13 0x81b037798e6eff3b6d7a7c5c92a4d5a13d5dcab7bacafa274645d6ccfd68ffc9b96dbacd9ba72f4271c054aa0fe3a56e9cbdc78e53bc753d11bf6b1a68a9ec5b57433c89cc664a986f0f198af079a558163962683506b33198de2bc00b1a69b76bab351b69bce9423656d30f6d9834f79e0fe689dc9f49e2ad1cafb82008ed994744f6b612236ad798a7648bdc798a81a7bcf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x3100000c400000000000000000000, 0x200000000000000000000000000e020c80080480000000000000000) :=
  ⟨k 4 6 3 5 11 0x1ebc79268fc4cccd8f35afc06c6a64b4735c1ba5eb7bcaf13d50c944fd5e13052209ec88598da6f1106f16e37c785c0a03977983defbcdad52156395641f4324eb0da9a125684⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x3100004c002000000000000000000, 0x200000000000000000000000000e020c80480480000000000000000) :=
  ⟨k 4 5 2 4 10 0x68d73c970869ff3fc18c9409aba576df32e7e1712cd324d483d73e309ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x3100000c002000000000000000000, 0x200000000000000000000000000e020cc0480480000000000000000) :=
  ⟨k 4 7 3 5 13 0xd7d4cf867551370ec26980d6dac793e018db688c53b75c7b05760b06434d9ef36a74a20b20369fa25f63f13135cd0e66f596de3d8b8f392d102e799660f81a6dfc5b7664150fe6ead13c29b96592cdb36f0a7b341788b77035ab7af79fa85198c1a8a361f9607390cca588c95cae957b6f11b038bd9aac814331e137593d72d54379a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x3100000c000000000000000000000, 0x200000000000000000000000000e020c80482480000000000000000) :=
  ⟨k 4 6 4 4 9 0x5ab11375251a35c6b46946fc1d2992978cfd69f359a15d5487ab41a63381a94f79990e672acdaa0684ddad88d583bc8d14b6211e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x1031000404800040000000000000000, 0x200000000000000000000000000e020888080000000000000000000) :=
  ⟨k 4 6 2 5 8 0x11b6cb39d13b5c3a582f13409a1cf75d21d33aac33d5dc70e9bd5f860ec7a27eaec443a2eedf235ab00358d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x31000404800440000000000000000, 0x200000000000000000000000100e020888080000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1535afc3e976ef71f293773f082fecdaca6f1782ec5f8b5d2e274e0f785921a62bcdc4d44f3302e2634e76d662a41789a03d9c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x31000404800040000010000000000, 0x200000000000000000000000100e020888080400000000000000000) :=
  ⟨k 4 6 3 5 12 0x32681781a54eb26b0329b65955afabd8a09c0dbedda671e4dcca53d5af5eb33acd6d79b8149e34f07a97b16e58f4a8279364f810466705d0c94a96b91aa3f578d209c66d3783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x31000404800040000000000000000, 0x200000000000000000000000100e020888080400000010000000000) :=
  ⟨k 4 7 3 5 11 0xf5ae786e1374e0434d7680d239cb3c386fd924eb57834834e09e4d2a7e64bc1752220646b9d700e306eb78236b3ac1acfd46058b0619ba52b5da35d2aa68dec5a96882795dd054b4dd0e56af254225ff720bcda4b869bcd0469df6fd6886a413c1b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x31000404800600000000000000000, 0x200000000000000000000000000e020888080040000000000000000) :=
  ⟨k 4 6 3 3 11 0x2d2a5c8f367374da6c12ee8667ece1dbf0504a73712c13746e2698877db8d714c08d7860c6c7bef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x31000404800200000000000000000, 0x200000000000000000000000000e020888080440000000000000000) :=
  ⟨k 4 7 3 4 11 0x14b69609e129723d06b9dc6a963cfd7142b5d3c51e2938491e8b54b8f328da2d23e26b803ea42f68c79b33c183f78bb51c8f78b77d90ce9a498a37ea43799f4d6a146eb234a0a4ccd498f33afd43bb8d73c171b48fc3fd439da81416c5fade9ae7a1a902f5f4b1a7d37d90444f555d970b87c2e2ccc798bf7dbb37ecfd3e20d7de7c58df5c390a3ad4f2f8445bd1b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x31000404a00000000000000000000, 0x200000000000000000000000000e020888080240000000000000000) :=
  ⟨k 4 6 2 4 9 0x1d3629d234de789bddc76cef3d6c8c1d190df6c5ed9de644a5d0fa6a508819a4574a0379e0c14ee35f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x31000404800000000000000000000, 0x200000000000000000000000000e020888280240000000000000000) :=
  ⟨k 4 7 3 5 12 0x6afa81e878ac42a1b33a250034aa14c397c091a950ec9e3c42489bcdc09c0d6bcd8c4f1e2b27eac5d39a16aaa5d46c882ed26ddeb2cc00669a38accbecba60b91fc89eb900c57835ea410f66915b66459129035c9d2a7b9e4266424be67d936297b27bd89d5f736901afb364f7f4d8aef9faa8d8aeab05bc5f0d1ae736d9f25c147980d7294f79b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x4000031010004804000010000000000000, 0x200000000000000000000000000e020c88080000000000000000000) :=
  ⟨k 4 4 2 5 8 0x119fca9ee0066b04c37ae57832e7a949fc3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x4000031010004804000000000000000000, 0x200000000000000000000000000e020c88080000010000000000000) :=
  ⟨k 4 7 3 5 13 0x10bcdc96b93b23270fff9caee61346b71c94e8708699f9b46b4931e0d7593abaeef05893b489713b895b95ed603057237b101dc98281c0b951bed203b2675d911bd70ac5ed457b27b96095f5ab52e49e6de60f36a72ae5e292b828171909ae3851bf4b01e0d03da975f2e901d36b9e35d9321c391b69f2590068e47c5361ffb295fb9f3079c8d626c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x31010004804000000000000000000, 0x200000000000000000000400000e020c88080000000000000000000) :=
  ⟨k 4 7 3 4 11 0x49bcb9f795a66be52592c978f2218b3b0eb1e1ced3e7b9e2b5173fcbea62b489da8803ecd73cc986d491dae0b592cca876dd9cc8826e7de49b8d497c31ce30a23e2fc10e0bc7286f211ce0483fc373⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x31000004804000000000000000000, 0x200000000000000000000000000e030c88080000000000000000000) :=
  ⟨k 4 6 2 4 13 0x1d3aa4c04aed4af6401ed60b5d2ccc120786c9b57434260a2ead7d295c7049701b3739ac7038f6e0b6e61783db4c843e03831e5d6e9d1b53d9bc5e17375e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x31000005800000000000000000000, 0x200000000000000000000000000e020c88084000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1e6a1018bdb934d7207b122f7dac5e2f1201a1629a526fd452717cd0f98676b870d6189e8b934bf08af9690f7e8c5c698a48f82d12dcc080765b65b935df694679b8be4cd6fd188038afa690e8ac1c59aa9753dc1a7fc86cd0b04a34107333b3406519b9d97a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x10031000004800000000000000000000, 0x200000000000000000000000000e020c89084000000000000000000) :=
  ⟨k 4 7 3 4 13 0x765069de34cf8a357bc25878bde197e951ec9b90f91cd1e4e73830906897d2ea575f2a91d63370fa311c2411af54c98a62f258281c87aa5da835a968fc98cd925ced0130da295202710f3d188d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x4000031000004800200000000000000000, 0x200000000000000000000001000e020c89084000000000000000000) :=
  ⟨k 4 7 4 5 10 0x53708835c86c62793584560b437fdc62e031feede51f51b87fee00c7be8ca3a19f1eea5c897245b1cef1f3595389ae7058ba9677826ebb5d1b5321a05f083dcd91966372eb05520dec1f61d6e6c4f540b0182c22b047bc501f5c693336e68ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x40031000004800200000000000000000, 0x200000000000000000000401000e020c89084000000000000000000) :=
  ⟨k 4 4 3 4 6 0x564e926e0d16e9dcfc06b852a39d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x1000000031000004800200000000000000000, 0x200000000000000000000405000e020c89084000000000000000000) :=
  ⟨k 4 7 3 5 16 0x4e495c110d46ba03ded408ddfe8f58574a34d60b7752f087582588d5df975a8daccd08befcd46b53d19adbdaa5c79a2d28fcd654ca3a7b6080e45ba466916debb2c161c4b3d0aaf61afdfca698ad43db99d26a2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x200031000004800200000000000000000, 0x200000000000000000100405000e020c89084000000000000000000) :=
  ⟨k 4 6 3 4 14 0x10ea5098b39aecb5e8d60b0b3e2b2a4e57245f1ef14037a6a1d268ebd482897d2ee1ca49dd7bb40f4dce8d4e1a3aaf565be2073ab3d0835b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x31000004800200000000000000000, 0x200000000000000000100425000e020c89084000000000000000000) :=
  ⟨k 4 7 3 4 11 0x49148c5ccc0d48099250916c173462fd4895304e0fc201725b3cf8b4fcb49afc6a70dd205f462bf33583cf8d4d09c6493ef85df97b4960bc2616099491009c091b67e13baf143da8cdcb728dc2b2f477b78f2a6a9f1e535cf6cd557159edb27e21688a9dbc5ca46b6e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x31000004800000000000000000000, 0x200000000000000000000001000e020c89084200000000000000000) :=
  ⟨k 4 7 4 4 13 0x1b346b39fd7869ee2398e46bb9321a074a40d02724c30528c72a6fc14c902e8c56e6c505f664966d9fa3b52a63434da9ded63b50f9829f21384db2c5f0925a160b4ab82d21ef1cf9fa82d01b93ec9f7ddb05b0ecb7e02d0ee3980c590db3e72835c9e666b3ac69f64f9b535cc100b8d41e43469824f915a16a9c222d42aaf07b1785c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0xb1000024000080000000000000000, 0x200000000000000000000000000e020888880000000000000000000) :=
  ⟨k 4 7 3 5 14 0xeca77d3cd67944d25e74b15ebf1d2b3b2f5eafa9dfa9b4166570279db7456dd34a596c3bcc37727ae6af5e04f3f5b658e62bdcd35b2de9c0e666af5e07163365689c0db2f4b11a2adc0622289e3cddb6b6d34c35b5722cb02db6ef0cba2ef9316dfa4235884690f4868d5d3ff181bccc1689f498e7799746ad92bc1aeccc6bcdea5f408e2360f86ee9e2c69e4f60fc24be879714d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0xb1000024000800000000000000000, 0x200000000000000000000000000e020888880080000000000000000) :=
  ⟨k 4 6 2 4 11 0x12d45ab95395a7b74f01c4d3dba5b011ef33dbb35a945ca3e33d61659f2d9fe71cae5688e7245b5605cf033a5e53e3c7283bb1714c5abd965fe5c2497f6dc4e880c8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0xb1000024000000000000000000000, 0x200000000000000000000000000e020888880880000000000000000) :=
  ⟨k 4 7 3 5 14 0x3328c5379a35fe77b83bdf1823bad276943cabb8d95ac4e56e9fbcc06336796575d674909ccf0c99894ae35e33c1a9de11ada9442a759d1dd75b5c88f368bf133dbc5e94d37988e532992669bd68e6873394e967b497e94a7ff17d423b9a7c22c0b6ae26a5226a1f3c13f46ed7bac8bddba5c4e54c0a9fae98a61913e9381a2543ade6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x8031000026000000000000000000000, 0x200000000000000000000000008e020888880000000000000000000) :=
  ⟨k 4 6 2 4 9 0x564431f33a962f48d7c09da835a2e5e8cd22744d7b99246b01e891ba7cfa35abb2da7fc8cbc99c2c57dafcbd1b84a3e6ddaf2ca6c16c5b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x8031000024000080000000000000000, 0x200000000000000000000000008e02088a880000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6b449e3257329d1bebf7b423ccb1fe0860c33ce1aafcbb2fa6d5f6370f0e613eaea6fe44f8c94d6bf21b0f46b1edcd4c3199f50de490ef25b5ce546c1fbce2db9e08743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x8031000024000000000000000000000, 0x200000000000000000000000008e02088a880080000000000000000) :=
  ⟨k 4 7 3 4 10 0xbc8de11ce5e4304db2991a385cab8930caf657db649c9766b6bfdbf33a4e1e269b85d7344f0b14ed09f323585e89bcecb7275bd42ee9f1433db472193246033dbd5b9e024cf35fbabef9f05f86d7cb27e27cea1bd90dcb9ede2c2f44c51696ec8fb6653b9efada190e4669a0d434b72d965b0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x31800024000000000000000000000, 0x200000000000000000000000808e020888880000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4da4766f0ed09f84d59e5cb81220434f4a33c4c507933f5a57dff629c3a5fad566dcecb35a87f562902b3d09bbfad02038df0cd0996d95263736b42465bbe260f26765e650b619ad13d10eb74d9f7dd92f67ca7f7bab76e6c9e3d9fc59f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x800031000024008000000000000000000, 0x200000000000000000000000808e820888880000000000000000000) :=
  ⟨k 4 6 3 3 11 0x81ae920ac6afb6d9734d8c93c4b5534c3da46c85e3532a70ed277ccef046d37cbcccf379a1b5e9e535386cbd2d182d93c8f4747894d3e6d4cd3a7b2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x800031000024000000000000000000000, 0x200000000000000000000000808e820888888000000000000000000) :=
  ⟨k 4 7 3 4 12 0x426ea577bdd1e48765f57e6cf3e60b70bd12e6b5619da26ddada856f9625658cdd6fb565d5e8c53b91f82ecce5a39d2aed5e88d5c1745d83e1d184e89c58257f1bec8295641e9b6ab3a70b842adc6c1f6dc0bc8eb3715be7c9383f23a41fbe0d3de765cadb2cf29b75ca4067ce332a0379ab742723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x31000024008000000000000000000, 0x200000000000000000000080808e820888880000000000000000000) :=
  ⟨k 4 6 3 5 10 0x74f9311de4cfda5bf89bdc3afb285e7b1133caf4887a74da710a6b1604ace3369f295baded7720e9a110c4696dba68b678bcf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x31000024000000000000000000000, 0x200000000000000000000080808e820888888000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1a37f6c64ab1a6c447564202cbd4d2a3a08ecb6dbc37f325ef04bba3e6234eb2bee6db3e88accf3a575eb721ad7eb0f367f51331acac46d9e8370bf565b468c5c590ca691c56ed0aa101e56236b556265f279d6e4d26cf289735ab09a69727e784af1a70f97a52344bbc9e606e96c592e11d96234c84427cf8ba91ae685434d46f9784fabbc88d3a68b689a59d7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x831000006000080000000000000000, 0x200000000000000000000000000e0208a8880000000000000000000) :=
  ⟨k 4 7 4 5 10 0x1eb428a4a5a2f65f4cd6b530dba34d361b407bcd9b378151345b07ccb9360ac026ae0b05b2a2b549b0e06cf7b23a779d8bd76c518b719ab89eefc81a2d9a69623edb25d172151999a850429383db3cdc6fae4fd58734bb46fe1dd4980530488e79fed266af571a637d9bf0813bcc4417fb60aabb2fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x831000006008000000000000000000, 0x200000000000000000000000000e0208a8880080000000000000000) :=
  ⟨k 4 7 3 4 15 0x956ca9641d0a1a6df8b3566b57a354be666ba5e7bcad26351b99aaae14f3b205be5c435382cd50a7955ba5a9a5e5269b1a60992e4deaf1f705ad42381be5aed10d5e5224ce9b55505f336c8734bcf739adcd533caac690992e14f3c4416c4c09826af1a52bb20bccc1f2410d4e6854f4681f86c8e067b609a936e979e72a7c6a605ecd9bc010e1107de440d37e6f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x831000006000000000000000000000, 0x200000000000000000000000000e0208a8888080000000000000000) :=
  ⟨k 4 7 3 5 16 0x93e7cdf148b4286ae311a15e549c47cb245a878122d0afbc5dbc4d5204d5c1625eb7cb3e0ded169d701a8595ef2b44a4d026a744c1ecdb3ed42bb53a240e4e696a01f25c2869e6f2795ef76851c685399c9e7b70f3549702ef325e8847d3635657b21b27dcd26e6b46b026e364b81637bcac93b92c8decaf4809ded114402f0619ee79f79bccf36a3f0298269bbc3588f46b10085fb55e389d1381b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x31800406000000000000000000000, 0x200000000000000000000000080e0208a8880000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe370f8a85123d2538deeec5ba469c52f384b5eabc428ec17b2e6791ab82c14279bcdd8f81d0e6b5555e67097ade7a21bdad677ab8d39f26bd362c6943d4b1e3452fd7524c027eac5b66ab81fad08c83479e2f5a5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x31800006000000000000000000000, 0x200000000000000000000000080e020ca8880000000000000000000) :=
  ⟨k 4 7 4 5 16 0x426cf83e186afde7365c1f25ce469dedb283e55390ccd789cef4a3c0ca5ed266b9621adb8a42b559c9608dfc7ba686b9acfa906f82b2e17540986d121aeaa29b8858d3118289705b0029dad02eac5c8d38aaa11c0d79be5ba46be640985319a3df4f0928eb55d30262342d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x8031000406000000000000000000000, 0x200000000000000000000000080e8208a8880000000000000000000) :=
  ⟨k 4 6 3 4 10 0x12b37b5013dcf1d2effae7d2a395f6f711ea5a53b8a7e047a705b1b48f63baa8bb697883db05acce96293c52705b932486db2c9af5d52808f1e6eb40da237241723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x8031000006000000000000000000000, 0x200000000000000000000000080e820ca8880000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1561409a93a6f3a2c82f2e79e3e53c7da7cdf8e5cf681d877b68fa3049f791e96935dbcb1569b8906babc5314f46bf18b74cd3f3999ee7c25dbed7e6e4c16cf77e68c06b9f8a7b92e91c97995c9333db05cd00b9edd2d2b1194d4a63ded2a68e525491ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0xb1000006000000000000000000000, 0x200000000000000000000000880e8208a8880000000000000000000) :=
  ⟨k 4 7 2 4 12 0x4dba10f14ab38f9e64951ac5d1c4bc852e5e41f389b63684f73e393b49f1a854918cd6afa311e97b91a6f38cd049af42389ae14a2691e8a627d18ad448168f5ba777d024162372744d16f9288e5e426d1ad54a9dcd19b15c47a30274aadf2ff97a08e79c644f44c09ef12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x80031000006000000000000000000000, 0x200000000000000000000000888e8208a8880000000000000000000) :=
  ⟨k 4 7 3 4 13 0xf5b37880ae8c654895d12852ef3abddcdfca4dde7441bdf2ddef444e795bcd6202f245444f974ae06d9f84de6aa4c549f2c87985308d6c9efcde68d7c262361d9f656c330975fcb4b350daa5f99d9fe8f44ee6e1379bcdf2baffb69b88fe48e3d3d16b7792ff3291ef14dcc33a51f0e73b5e8891dc078261c666bb6cf2a6f3b9b5fbd9b7b89ad26e97048f614c69a0d1af0340885a0da2757f4ac47a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x31000006000000000000000000000, 0x200000000000000000000008888e8208a8880000000000000000000) :=
  ⟨k 4 6 3 5 12 0xc94ee936afa04cd6cf76a0f705bd4d58d9d2788ef74fa4448aec4fbd4d0b9a3f392db2d9d2634c47036cf7e6f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x80031000204000080000000000000000, 0x200000000000000000000000000e0208aa880000000000000000000) :=
  ⟨k 4 7 2 4 12 0xef5e847b65a94bb1f436cbed367471232ec7a278d702257035c696835c31fe0e6b88a32d16d5fdf6cb34af48984345a8b539f970923e910074b6df14d35a34fd957b21b5c4db5f801ff932d64f1de90f0bafb6f98d3f00452757d15b2c21ed6c3b562fce1ff986bdcc69de46914f0739a2edb67e43e34e77b499c0d71141ae8623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x31000204008080000000000000000, 0x200000000000000000000008000e0208aa880000000000000000000) :=
  ⟨k 4 5 2 4 7 0x169862bf93c3a5f1369ff1479a091eb760c9e47d2dc76922623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0xb1000204000080000000000000000, 0x200000000000000000000008000e0208aa888000000000000000000) :=
  ⟨k 4 7 3 4 11 0x427eb91f8af7b190e63486703686d43cc37f08b70fccb517990ca3bb78f7ccb378a12e268df29b6f5e634c46896689cd226e29b31a665e6446a971bf6f74c531a6b362b824c11f96e9f2748d32ad06c66af297ca2a82ea88695e4f46f63c534dd88ab86e8e1ef534d934ddf68b3aae54a3b74820d6e0399a83a4a66f434f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x31000204000080000000000000000, 0x200000000000000000000008008e0208aa888000000000000000000) :=
  ⟨k 4 5 3 4 8 0x206d7f40ba57c7ead7ac274a574309b852a95f1ec9327a468985a550c8773556d5e4af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0xb1000204200000000000000000000, 0x200000000000000000000000000e0208aa880080000000000000000) :=
  ⟨k 4 5 2 4 11 0x1b32b85b66957247aa0469af34a14766b526ae8982e5ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0xb1000205000000000000000000000, 0x200000000000000000000000000e0208aaa80080000000000000000) :=
  ⟨k 4 3 2 3 4 0xde1a53bd2397⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0xb1000604000000000000000000000, 0x200000000000000000000000000e0208aba80080000000000000000) :=
  ⟨k 4 6 4 4 8 0x173bb7198de279586086bad796e626e4ed4af36ed79535e78a3c34c1b44ed7b906bb5828a6bca9a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0xb1000204000000000000000000000, 0x200000000000000000000000000e020caba80080000000000000000) :=
  ⟨k 4 7 3 5 12 0x6be30f9c897392215384eab1c03a429e16132cc0df26195372d36c505213f3719a506b04b1e56562bf9336654d2b89b135ab84c51132be8fec7c03788ecc78b362b2cde7dd985cad2de7dd845fc2d66b5ee48ac6bc665901a346af958627ae48be47356bf4bc2f09e4d0df94f7b99321bcfbb2c715efc8e9f3d2fb5d2f547325725da45e0d3b1e90dab2a623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x31800204000000000000000000000, 0x200000000000000000000000008e0208aa880080000000000000000) :=
  ⟨k 4 6 3 5 14 0x18a24b46bb8c6635aadba01381b45ca9f96345c4a4b3e5a8a629da74b6be94096b44f92dc9dcd0a35f2321ca904bf16bdc944f6b85542ba568944c56242344c37a260302⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x31000204008000000000000000000, 0x200000000000000000000000008e8208aa880080000000000000000) :=
  ⟨k 4 7 3 5 11 0x4481c98404ff35e6a173e00e26a77fcc9fe4d2b7daaad78026153648f7bcc35f09cab8dd2e25ded228ac1680e4bcc95fca693375b200604c46a5a4dcbdce934282009f86245173f115341a9474f2088ad7385d0681302c2c867b4d6817024556f37f2715a9352dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x31000204000000000000000000000, 0x200000000000000000000000008e8208aa888080000000000000000) :=
  ⟨k 4 6 3 5 10 0x23385acc3eeb08fc5de6488ee364a5e7ce95a87b62899d6f5ce4701de408135c65925ba4d5e24bbc49755ed39c64cfada27853a279656834fb9268653708e321a9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x31200004008000000000000000000, 0x200000000000000000000000000e020aaa880000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc5b37435d4b6e4851ad4a78d7866103aba4e55298d78af799ad1cc16db5b805c6bc91290c465344f578d34b65aa7de6f383ea77921c31ae39c105ef3b2cd6821c5cf1c88a525ae4a9ede02910c460a47c2e3db9bccd696d13d57a5a34219bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x31200004200000000000000000000, 0x200000000000000000000000000e020aaa888000000000000000000) :=
  ⟨k 4 7 4 4 10 0x1103b8d13992960dd1960d017423d264a7b469831c905a4244f06f3c553c5fa07e184a583a26e4e1b3e91f79c244767d3c89323e88fd6f17821bcda2f0d17e18d3c1b561372bab2e6d4de6f75b52968b44f45ccb0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x31200004000000000000000000000, 0x200000000000000000000000000e020aaaa88000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1c344bc1e228b8e42b883ef44d2c4fba422e6882bdc0da26f7d201dd22d2bc014fba726d901cdf7bd9ff574b81b6bf8a6908dab227f9804409a03f2d5a97f983e32eb91ca89783c89c6f135ee4d2e090a785eb76fe2ed795e71bad6be401311d17b5a47d17c1bdc119ed2bf79e966583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x31000004200000000000000000000, 0x200000000000000000000000000e220aaa880000000000000000000) :=
  ⟨k 4 7 4 5 12 0x14f7856d61ba74efcf18bd57ab6a0235a5e1727214acb7e26d239945e7cd368d703e120de6eab4863374b6a78311acd1af17e03e237794d01e083cafb17e0dcdd629520cb93a3eaf96036034ecb7e6f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x31000004000000000000000000000, 0x200000000000000000000000000e220aaaa80000000000000000000) :=
  ⟨k 4 7 4 5 11 0xc9b5ba499cbef04270ce135f09ccc2687bce1446c3443235ef7a9dee86bf13de7159f1a990f738c9d1f3087b9493e0f35a3ddabfe5cbc7006e96bd8634f79cad2dcd7c54ae861e108ecb55b9354a860b4960b22f160f91b66868ff38b64c28d95e6d5ba70ee4e069321656c879b8d5e6f3a1fadc1fad9a6ae51a2b11d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x22000040031000800004000000000000000000, 0x200000000000000000000000000e020084000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x31b692a29ec980d0aebd69af756a25ca5e260277c180d12abd88ed255ed2b59b369aa1a680d7a15dd5ec57a3f9c5b3a9dd6eb4144e24dc7d6636bf029531224db2ebfa31d5f7a83ff1a21ebad12e234e675d9f628037063fd4ef57f50e375a55cc9403365be74cf81668982e0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x2000040031000802004000000000000000000, 0x200000000000000002000000000e020084000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x91ae641b4d85921daad4e70305abdf06f8cd81b46b993646be930a1298d293988c92278f0b34b7bb81ba40a7a69cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x2000040031000800004002000000000000000, 0x200000000000000002000000000e020086000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x2ad2bc134d9a260f94842a6c89e6a448bed9692ec49f8dd20dc68490ef2989305dd2b7196cb5b835fabbae893d2d7f5b946e32499c3b92e52576bd83d9e50c3284992ddfe0f1645019cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x2000040031000800004000000000000000000, 0x200000000000000002000000000e020086000002000000000000000) :=
  ⟨k 4 7 2 5 14 0x29469e5dd32dc96deef198ca7be771759b01235cc826badafc6992ec26cb3396cd332df0b0f75e653d2ae646cc268d7bc83732eacc78c93ab2cc26f569dc62450137a9cf834ed56b2c52d45eefe6b50975669cc47035112705d7be244eb50206ab06b61a35d5995f8c5659d0db6dbfe686b88d0cab049f8e53a1c1a38cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0xc0031000800004000000000000000000, 0x200000000000000000200000000e020084000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x4533fb2830ef29d8aeeb7af75bd7f96041668ac98a704d2b31b15e334fad76d71add6b15a911a9fed0ade98a559f6559958d381b59b3ea8dcf950006edc9633b4ef395a5729d03d45aed069bf1a9ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x4002040031000800004000000000000000000, 0x200000000000000000200008000e020084000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x86ddf598a7ba0f2659512b7a31b75d98d4c96815bfc33ade297bb06e8b48bf806e05b4ca8c785dacf9cdbeddcdc8d7d9198a85413a5acdb7ca5f66a774f2b1da3409a54626c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x2040031000800004000000000000000000, 0x200000000000000000600008000e020084000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x5295fc98ae04bef456b42b621aed7a05d8aa68974a8a72cf12dcb5bb5c3363b717ced7a3b50644b1f8d394db2df25f71a09f937dd6b362100876eb303576bacaceb31f76b2cb5ddd7036e97cca7c97eee762d69f26a959fbaa9a25c6af9b2d0af1229226e253613409809714ad72ce8bb299694462ce683335b2dc2ae9dad62f2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x200040031002800004000000000000000000, 0x200000000000000000200208000e020084000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1b9ebe069969b56ba032dc9100624e06e1eb3a1c01a33b1ac2b554dbb4d1ebd05f349b05a56490489e80dba036e575fbac8d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x200040031000800004000000000000000000, 0x200000000000000000200208000e022084000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x567174d1e34b5de363fca0e6c4b4c32070a4a1220c12d4c919de0fd169b7b9a058271308ed76bb56b8d1abca75c0bf6d989331bd56dedfe844afc5d7897be3295a0f29a2056bff5450843b25fe0e2499ed77a38510443b40f30d5d668e212692eeb2d5d66d881227dd2e6913701cc07690601cc0ad3fd09ee6c753eafda0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x80000040031000800004000000000000000000, 0x200000000000000000220208000e020084000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xe9b5e853d480c4b88d94d6b892803998da8cb56908f4154aa2f5215c53ac84d0e68b6d76b403a3f588da8eea66b176b412e233ac1804f5277fd224b8ef40f5e0d55a340e615e33b6b766b66f7e097b5db17c4850730182d4dc76a17b0dabfade05473182d970a16ed4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x8040031000800004000000000000000000, 0x200000000000000008220208000e020084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xdce0d01ea6eb52140ad96850ffdebace5050903bb100cebb1ed1e53b95b4c269175a6f414edf7f01dd88c6e9c2b126a4c9030de9dcd36c575a093523440c3b5dfd6135d2898a61ce8ab7b57d126f5ea46b997dec36a653⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x20040031000800004000000000000000000, 0x200000000000000008220a08000e020084000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x23892cb5315fd7e5a74ac4b5f2bb5e81c26f508d69f5bad17cf422e25e95e83bb140ef69170eec42fdee79402ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x40031000800004000000000000000000, 0x200000000000000008222a08000e020084000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x8b56b86d30b4cac9397b1777d33e5f77dfa3a24cd7b96661feb2904f2f11b29b1a66370eb5d8ba1ddf64eaa633642a771db007f76bf90237dbb95e756c932c071b70627b81b4d8f4c0729d6213ed3355ef4395450e6c54b94d69fd64a4bf35a1e38006836cf9311a9abd3048bd653989311f2487e17a53d2d675c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x2000040031008000004002000000000000000, 0x200000000000000000000000000e020884000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2d7b4ff8ae99b3cb4ce6c52099292a735ae8b588a8998b339b544cad35c96fed26750d5916b961b5c6aca9da931868c82dd6b6626b528e56996e31a70ac2d4584b059972afccd984dbaf73609e6d120d199bab0467e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x2000040031008000004020000000000000000, 0x200000000000000000000000000e020884000002000000000000000) :=
  ⟨k 4 5 2 5 9 0x58d92e191047f6de2858ac6995389a27997c92a19756b353bad757dfbf4453⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x2000140031008000004000000000000000000, 0x200000000000000000000000000e020884000022000000000000000) :=
  ⟨k 4 6 2 5 10 0x12b65636c25a90974c7b703599e0e12c95bfe9c684467c9c261b24f2ac5acc9f8a0b6ade5b56f1e7f598da7f88fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x2000042031008000004000000000000000000, 0x200000000000000000000010000e020884000022000000000000000) :=
  ⟨k 4 5 2 5 7 0x1ab54305cbf236c17d575dad1af2622a31a25fb9cd16787d9641623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x2000040031008000004000000000000000000, 0x200000000000000000000010200e020884000022000000000000000) :=
  ⟨k 4 7 2 5 12 0x15bdf6e35f132a47d571a5735da45dce0b1cbad826fde554e1dea6ca6c699e46bf140ef59da8dd4eb3b51f1af16effe4892dd8f2f379b1273369f7770e5d382dc77b473d482ed8d374ed350975f0d6ad39cb3b9a9dc4f8744c5afc96c015b7d910d6d5dbf7f934d4b67ed13a871fd60b5a88b66a49a3d446af69cdd53b94eb5ff51c775ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x40000400b1008000004000000000000000000, 0x200000000000000000200000000e020884000000000000000000000) :=
  ⟨k 4 6 2 5 14 0x49b84018b223320071095ded26893c2cc6bf2b7ef5929b1690414edd7470b5a71db746b6a60356f0255c2f03110577b4a8e749aacd87a9bcee53820970a8a6c370f2a65e344dd6863⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x400b1008000004000000000000000000, 0x200000000000000000600000000e020884000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2d7486b8b056b80bed58b1ad15c6d7a9be7eb09bff3248d159e56c9befa969a24c9b98d7e20c598d0ab3531a62d774f84f1524982a61755539da1dc48e7a7d88cd71215d44455e2429c7f5dab0d2aee9ad361b299a688c26b1f726780c2beb09b8425c6d2afe5e281ed22331c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x4003100a000004000000000000000000, 0x200000000000000000200000008e020884000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x24d3283d768a9134114f14c86b4519eed33cb566c5a6d35aa2926ad1b731a8cda9ee56f59a236a41057fb6d7ffb5299570d26cad76e14659b7758ad180371b37b10008d5196d0054cc986e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x40031008000084000000000000000000, 0x200000000000000000200000008e022884000000000000000000000) :=
  ⟨k 4 6 3 4 14 0x5cd49ab55b5cfa5c3786ac1e7163983d6ab307bf3a2dabb3eb5e24b7da60f7e68cee6adefc8ac5681f9685619a2fefc3367091ce1630d8b5bf3ab0669f8c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x42031008000004000000000000000000, 0x200000000000000000200000008e022884080000000000000000000) :=
  ⟨k 4 6 2 4 7 0x156bc6916d6e57299868d6034abc25f815c17c59e45204e53b77a8d6749c3e36f5049ca60e416e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x2040031008000004000000000000000000, 0x200000000000000000200000208e022884080000000000000000000) :=
  ⟨k 4 7 3 5 10 0x2d5a6b511835ca69da937ab96ec434aceb0d5c70346bcaaa625ee4e6ca66e61368fbe6137af61e3ba6eb4f374efbdadf1f97e361245f2998d22f63d5a635c50c6faa3345a658795186e331ad7a330f39ab431b0a2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x40031008000004000000000000000000, 0x200000000000000000200200208e022884080000000000000000000) :=
  ⟨k 4 7 5 5 10 0x84992d04d4a70911c27ab959618fc4a929660b2aa2e36f1e0fe2c9509e28948c3de9a8b360f55ea0ee342af29c794eeb1c90d5a1551684dcb5232b3c5bad2abe4725884c96ced8ae89f81378f424168c718d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x4003100200000c000000000000000000, 0x200000000000000000000000000e028884000000000000000000000) :=
  ⟨k 4 7 4 5 16 0x2a6503568812e6af4c26af7b66d37e4536da45c15e625d133993d3e18adcbffbca666e1b7ab1cab049870ce391c98d365662e7958d3a1928a9d6234cf43ba7598af5982e8b09a2dfa826981277976f3482e34dd32dc26e53b666352fa9a34cd9f8dad66e67c57b64b7d0310077db2b40624c11ef84d66705f36c5067b95da6f1eac407709bc26a53634dc78cad1e73483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x8040031002000004000000000000000000, 0x200000000000000000000000000e028884008000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1604170ae877f1a6d5aeee2482d468a612ed494ecb3877cc9263748ea03dac2815cbad02a31266582d40b9395a6444ea3a277248d16f9146f54df140049d9f6c9b65c9a8cf222a3280a5ac69ca7469c70a41e642b3215a4d3680da98709a196ae409c26b932279995ad4146b76bb2613489c9a8d02d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x40031002008004000000000000000000, 0x200000000000000000000800000e028884008000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1dee9c48d48af2a436cf72aecccf795616469b53cad560baf7412ce1b27723cc736c2e6e479c8df025f568b784506b8916915ed623681676b3ac55d3c361a558a8f04869b10ad5e056aa1def9e335a037d2af6ae8b4f06798a0e65bed614c557dc0b4e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x40031002000004000000000000000000, 0x200000000000000000000800000e02888c008000000000000000000) :=
  ⟨k 4 7 3 5 15 0x49b27c3a646fd3c8226398a5ef74f22b315cc783dacac5449478a6bf52d8a62a54acf99457b5d926a363989b7bf4a5730cb5624e26a519f442af07899188c32579e44667e1d43931ca9cd4ebc4996e9be51eebd5dada2021d695a8decf33d4f5e7514f4f59d26632cc519e6008e4e06eafc75ac5892ae876b4871d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x8040031001000004000000000000000000, 0x200000000000000000000000000e02a884000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x81b0356995b05bd26bf109ea6f8291a73b74b05bbd69e5526736db51b1cc06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x4003100100000c000000000000000000, 0x200000000000000000000800000e02a884000000000000000000000) :=
  ⟨k 4 5 2 5 11 0x214d96b70f2a41f29b48156bd551e5305c74badaab509e8ef6e9e348ac89e645ba4d31933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x40031001000804000000000000000000, 0x200000000000000000000800000e02a884008000000000000000000) :=
  ⟨k 4 5 2 4 9 0x11b47bf740498ccd19b926fc266ad762f6b157b9120bbe60f320a44c1569a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x40031001000004000000000000000000, 0x200000000000000000000800000e02a884808000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5cd6bdc845f0f2a217454bf0f03543234d682b54b574bc18d745bc5e845ae34a191302cb696d2a1bf4645e006433a4d9227ba8c93346e969b563942fa53b59baf32668dd2b5e4783fcb5f875e1328663dcc571a3f254441e3916f5982d2b2dbc75e130c623586b16aca516e15ad3c18e47224c5607734d70bac7ab2a99adbed698d2c9dcd1a2d2d6a32f7ec46bca75d795d0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x40031000100084000000000000000000, 0x200000000000000000000000000e02b884000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x7ad1d6f725278ee351b98ce80b01a916f07829b1811639a1ba5d395f14f9d50da80644d56c57639dfe929c04b5cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x40031000100004000000000000000000, 0x200000000000000000000000000e02b884080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1cdf783e0029ce96b425d3ccd12e4973e9735d86758ad6bf0efb58663c5cf026f7481d3823b4a340499960914ff02f4e6d9aaf04241380d699de57dc088d69ddd363608d46fa2f884603318ad52c1893513d05a675c4dbac0b2273b6b263150a5a6490ef45cd53b81113a182bad1aca945d3bdcd2201705dad15af0dbe8aab8fec0a6b88d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x6000040031000400004000000000000000000, 0x200000000000000000000000000e02b984000000000000000000000) :=
  ⟨k 4 5 2 3 8 0x1368ae0c94ea85aa3351f672ba4bf6ad4504ee21d46e3cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x4008040031000400004000000000000000000, 0x200000000000000000200000000e02b984000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x8b59f1ca77d480c7b70994f8ad565f6f13c209b33adef021a3d9982f82b153b9ad039ab796f9ee85f65412774efbbddeb3f740e61233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x4000040031000400004000000000000000000, 0x200000000000000000200800000e02b984000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x24412b5645e928756453a571aace146be1ba81e49fef0ad5a85ae92f5c48231493380cbc70a8a70942eb4accc68123755ea5d32ae32d7e57832db14c399c8981d2a2d6a2b29356ba5b348351c3a1c262bbad6ac8bd6415e9d6700931181226065b42f5aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x140031000400004000000000000000000, 0x200000000000000000400000000e02b984000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1a9c416d3c4f5235d8b6a860a74a382659e2ee344bf702b71a1cee98f6c144e77e276947095af83333571a9b4094621c6897ee5d30ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x40031000400004000000000000000000, 0x200000000000000000400010000e02b984000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xacf1c1687b9a3ab3a9b478a64bb4a3ae56fc20175b71f4de5b75b518ad1f8bdd1d608e370b71c24098738dbc56ff9a28de26ab4476aa39660a675cad60ab444ea68deb41594d83c0c656c46376ba1d476bf56769d01c8538e36b5e216fdaf8872037a78837525d38b4f1d3d0635dbced67ea3073c6e8f61ef2494d88dbe6e302518d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x40031000000004000000000000000000, 0x200000000000000000000000000e02bd84000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xc9a1046a3dfea0e76ac53b4ab0a41ba572fb5c64c6db200a86a19383c2f52f5ba5cf802b2492c1284176cdad69b270fc5d9c3cd158211ca66cf86e1eaffb7852d30cd1fc6b344fd10b39dac66e963854133ae800d7abadc6e9c3eedd0e3418d385ba7da8ced24cf0d596d265d12d0dd6f05bc16c0f6beae138e577dd43f0d4717a9be69d030d66b1fcf62839d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x4000031011000204000000000000000000, 0x200000000000000000000004000e020084000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x872fd2affed2cba1c7616df63b189cedce664c4688d22774ac756bf2f21d0d96892d3624fd21acb6d4dcddd875ea729b59b05d3b8e7a9a9d1b1d2da7fb0de9feda3ed14ec90392eb1e56d976f67ea2d36c90d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x4000031011000004000000000000000000, 0x200000000000000000000004000e020084200000000000000000000) :=
  ⟨k 4 7 4 4 13 0x2906425dc4ac77dc43a3386fd3badafc641bc46ed603a2eca693f49599072e5429979508d2163a1ea480a6f9d97786e5ec006e5f2511ac5363e4ed597cbdc9c3e490e16bfcb68e3a1e237be4afb87b0dfc700765f2f11a077180742847fb40ec352fe68ceee15ff72ede4f0200d4f95c4066b74635e96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0xc000031001000004000000000000000000, 0x200000000000000000000004000e030084000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ad01b788d21a2a5daf4cbc55d767cc9174a669faf92a43b48704c359b0b441192db175e6d11a14a5907db94f99bc8743600311eca7e8ff58284b6eca8800a5f272bd2a18d608966dfa00bad19a8eb6b563f5e38f13ca0abae36c6d1ede50522c352f11ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x4000031801000004000000000000000000, 0x200000000000000000000804000e030084000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x13b5d6bfbb4cade9e50aa129158ac3dae1f3f5285f6b2bb1a578a95d0bb09ca17e18d52dbcdd008bd09816a14b64e2e5ff5dd0a60bb3108f9619532da5b72f92bad6b0696c92eb02c818d2aea6e9743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x4000031001000004020000000000000000, 0x200000000000000000000804000e830084000000000000000000000) :=
  ⟨k 4 6 2 4 12 0xed4a16d7db94dbd58e5c6ddbd599592d21d8e95c9872b27fbe87891c0b8dbca64f9518394bdca09ad36bb1ec1729b05d6995d0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x4000031001000004000000000000000000, 0x200000000000000000000804000e830084000020000000000000000) :=
  ⟨k 4 7 3 5 11 0x1c935aa484e53aa7b30abea997d1d8dd3c711a43562950e55192333aa4286c385f4ff349b35d8f29baad0f7cbb98da3d13464bb3315af52f1680ca98367d54263df8e68f3397f1e8ff5c13d55bd08cb4cbb30abd8cc6ea89ea711b5c53d6ba1e2740489f79cbc0f8aca8a5d8dd509a7355aa7a9e57fba732f5ae32ea03d5bad46c10a9d8f13a59c1884e49ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x4000031402000004000000000000000000, 0x200000000000000000000004000e021084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x15b386dcada6d1c82f7539e7c90674dd503937c88cc8d333729e88af4b95a64ebf0d6b21b21a69d31243ff2cbce9435e6f93678a0fc30da6c8d41c2e52d61b4d68dfc1914721d893f25a51d4da2a1c34cade75fc0c747be6c0ee42862186e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x400003140080000c000000000000000000, 0x200000000000000000000004000e023084000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1e921e5ed4d6f5ea36b65aa580d2691f464903e8cbd59c2d34080683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0xc000031400800004000000000000000000, 0x200000000000000000000004000e023084008000000000000000000) :=
  ⟨k 4 5 2 5 7 0x6a81fb389de14c13842380c49ea54ff5119528dea2bea8c068ba7c6dc3af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x4000031400800004000000000000000000, 0x200000000000000000000804000e023084008000000000000000000) :=
  ⟨k 4 7 2 4 11 0x8ca114f25a431565127b95bd09b5c96eb755c807caeb6ef6ec318a5c8d690c49eaa7720275adade9d2b95a6b887c1ee52cf68c6b0481c49830490f947361315870653dacab55ab7b640bedbd7d874695824f69c68941764a333cf5663f1c38933f8c32412b52a9aacd8a4969c8d02d1a2fd91a3ab2a00cc69d6bcf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x4000031400400004000000000000000000, 0x200000000000000000000004000e023884000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xd5c0e36337db0e2910d0f888d92c198f1f00bd60dc8eba8ee1046f0b4d5187bf846bc96edee389bd334bd20846b5e2752411be3400b68e9de6f7242d9bc46d95adc6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x4000031400000004000000000000000000, 0x200000000000000000000004000e023c84000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x72d01ced67970c9dacc8a072cac352ed60fdbfc6b5ccd5ae830e0aca4bfd13582e9d86e3e54ab53afb9c1d160b4c947b8dae2f6aa7b56f4e1696e57e670b739c4d808f55b3b5993cb5af160b40560748331cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x4800031012000004000000000000000000, 0x200000000000000000000004000e421084000000000000000000000) :=
  ⟨k 4 3 2 3 5 0x9b97b8b2f47⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x4800031010000004000000000000000000, 0x200000000000000000000004000e423084000000000000000000000) :=
  ⟨k 4 7 4 5 17 0x76ba45819fe6d0a848ac72e82e7498f8319e8374ab7216d61a0d73820ffca1e86cae7d07a7d405fefb5e580dd3249b68f95f92e681561523bcd97e212cc6aa073c8978a07122da4781c53a25f160cccbc488dc2170d347374a3303dd26da396e1db231291b8b9301dd30318389e20383332d466b05eeb51c17a642094f45d94b6d9743d0ef3a794df2a1e0cc62a640cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x4800031002000004000000000000000000, 0x200000000000000000000004000e431084000000000000000000000) :=
  ⟨k 4 7 3 4 15 0xe993dd1832c72bc4bd12f11830369573a72a3fa410d34e5305daca99930c46fa60baf3ca52e571e624b5e27cbe8d798da55ab1d8f3c6560b9d391a8c16cd5118d614341f2d0aebfb94d5a24acead635a4debe281394e88e9e246b06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x4800031008000004000000000000000000, 0x200000000000000000000004000e433084000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x1660baad71daedf6a441bc26b9f6b0184d22ee2eb564a81d297356bf9905620f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x4800031000000004000000000000000000, 0x200000000000000000000004000e43b084000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x57bca81f8f4182db512f544f41ad619b6f95ff2aa05c2a778e0f761a0d9672d4878a6db75d6d71a73952e61994eb5e8302d191ad73cc16a3793e85ef4a44cce1b50805828282c135e70b7299aba6dbe53c4898f30db47460b91ad69b7f27446644c60b1821e6b5a0d36f1f8226a338a51f2d53e577a02643a80d051cc6f1635ae76b71d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x14000231000000004000000000000000000, 0x200000000000000000000084000e421084000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x85954f69da005ba80e899650fab940588d01eaee6a3e5595e138dbe178b4649b75e2d3e9f288d6b94ab32ec6eb7eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x1400003100000000c000000000000000000, 0x200000000000000000000084020e421084000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xab6799d5679e8d55aeb9581c0acb3adb3658a6341c640e0c563b40fa3416311be7a1f5f256b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x2014000031000000004000000000000000000, 0x200000000000000000000084020e421084008000000000000000000) :=
  ⟨k 4 6 3 4 10 0x72d87c2987d1089973c318abd28ceb9387c22d7cb788af7a1272be1b67e5125e99e44ffa0666588d7a28ce807c92c88b19241be528cea6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x14000031000000004000000000000000000, 0x200000000000000000200084020e421084008000000000000000000) :=
  ⟨k 4 7 2 5 13 0x23277f666a89992d42da29be52b5cc8a7e5396002ff68b16bff34f2499e55c65f22353de9be54fcac06ecff237b2ddfe2bf163b6540615d320ae88c4bb3cf3633a72e83e78f720ee2c2bd3391dcfdc5bd321bad2dbb4cc6ddfe4b0da29b2c19a5e0e5369b1e33cd9e0af3bbfd66b77c5ca6791cc1fd1d65663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x204000031000000204000000000000000000, 0x200000000000000000001084000e421084000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x45cbc8403d73285b6cf95a6508dc066491bdcb25b45d824bc48b90aec6e40cb4e8910eac339242bb2c862346fb3ece0722729b39962e5f5e2ace6403860a8ba5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x204000031000000004040000000000000000, 0x200000000000000000001084000e421084200000000000000000000) :=
  ⟨k 4 6 2 4 9 0xb5220311b9938ad4888395b80cca9b26efa5a187227d6659a68fe2d3da88df1e9e47570aedc0f6bb5d5f741d32a7235af348afedfa39b2a60368e0d73ead060e90abdd763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x204000031000000014000000000000000000, 0x200000000000000000001084000e421084200040000000000000000) :=
  ⟨k 4 7 2 4 11 0x2652b0fa921c6deb253747804769b3e2bdbf43980ec60be019a289febabb49d2ceb9b388c1854c14ef672242a72ce4411ca46ffe7066630cd9c19537c38fbc18658ed8a510ed319d3ab01b84de96b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x204000031000000004000000000000000000, 0x200000000000000000001084000e421084210040000000000000000) :=
  ⟨k 4 7 4 4 12 0xc5890c5fa0cb349537cd2448ec01a5753e4a9a0d96f2ecc0e0be0cfa20560cc86f5f4a742a7f5f242852b5f93fc1bd94d2bb53a6b5d268fb4d9e861b78b423e79690d0757d1be172bb392419f27f96f906821d9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x4004000031000000204000000000000000000, 0x200000000000000000021084000e421084000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x1932a259d2fd1b49a5baf2b7cd5fc0e806ba19d0328c82fc459e3f2b72f9692da262991944acf03ac3db8571f4443a505287b705e8be0d96e1c8947566ad6390ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x4004000031000000004800000000000000000, 0x200000000000000000021084000e421084200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1cb5c39e954a8a1c73e87686e49504fb20c33ca97db66649a14b3cc46a5f44d1982925c745820df1357d600cca9a8757c9504bb8d81d6f906317c22d78d4db0daf731a04271745d18edae33f94468c1278f1fe5236f2e4d088c566566387882be53bf0105630ecb11a235c7c36cff584ed6799d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x4004000031000000004000000000000000000, 0x200000000000000000021084000e421084200800000000000000000) :=
  ⟨k 4 7 5 4 15 0xd26df92c4c208ece99b50aeb10476732d73e567c2675ae44f672a7db40ee7b3e0d1cc07ba73fd6132a28db69104e63ece172a20d7367dcd775668fa32f1c26b5e65ce6c73c5463b61f14c2bb2ae1903997c58336db673a21af90a546d99be4e9ce42a3f45f8fd28c0382b9c18e5febbce0d4666351a8b63f4e6eb40ff40ddc824ccba49d63b736b13339d08ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x4000031000008014000000000000000000, 0x200000000000000000421084000e421084000000000000000000000) :=
  ⟨k 4 5 2 5 8 0xecfd61293836f0a76be09214eaf0815c2f518d72f5ae55be0a0a12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x4000031008000014000000000000000000, 0x200000000000000000421084000e42108c000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x2e51429be5eb49ae5e3a699f67e0d7381c60305198225c1fa51e801a55c47b5ca7f34583b0ea2c4ecfea11b04fc663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x4000031000000014000000000000000000, 0x200000000000000000421084000e42908c000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x232208ba072508bb49dc26e24cfc216eed7b42468726037394d24e5625c0e94137b9f5d3963fe52024c2b02e9493d5e10148825d2ad76534284bb4db27a6099e037ab71bd27311d8c112e9547da511a603eb35911e344ec0a4a4e675cf304a77d5dbdd8e71195385d3c148967f2806ab1816cb70e44b3ca68558c46634da9b5ce24eb383c08feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x4000031000000004000000000000000000, 0x200000000000000000421084000e421084010000000000000000000) :=
  ⟨k 4 7 4 5 13 0x21eda6476e35f5ccd704e55f20c01ad3754bf29ced82fe31da41090a9273b62d755a2ff5659fc613489c57aaf5df243d5a2ed99e7434190d766ad5315c3e9ea4a3d1aa7bd305225d744bb137cbe4060a63767432db9799ebfac5c2b21d97590bc17cd905754f13679582fb452f49e9ccd7c89e38236ce808824eb700f7295d0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x4000800031040008004000000000000000000, 0x200000000000000000000404000e020084000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x119ca1ed3dbb4ccc9994d71e8d707c26e15d258bb573c568664f76e10971789f1bed2c8162483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x4000000031040008004000000000000000000, 0x200000000000000000000484000e020084000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x42f0d12c0916681902d59f2c27bbb2db2d25891c7db72f2bfaaf532f2ac1a8d718aed7e5da64bb28f6c8fa3362c9982cd04a4311920709920f626f5bdbab027c871f17393bc56ebd180d5ce258a817b9e20562c99d0d970b5505569f676f1a126234189dc784ccf6d8a07405e2193acbe072906e9f7f36215a241ae47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x4000000031040002004000000000000000000, 0x200000000000000000000404000e02008c000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x114f8561d35c88cd2534ebed78d126149ccd3475a0264b51ae4e8837dab9f2c449c9664c371b2de64f3261b9e29c65808b51264dd16143c18aa1c570b2bff36969ee409c5ee5c78ef7a1df0657c4b9fc0d664d1265c7b31703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x4000008031040020004000000000000000000, 0x200000000000000000000404000e02008e000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x859ca77266f9ba3e51b9a6eef41a2470ae7864c7cb1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x4000001031040020004000000000000000000, 0x200000000000000000000404800e02008e000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x84c9d4e47cae917ecb0adc2f324cd19a5c87902d820f870f1d14e037404cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x4000020031040020004000000000000000000, 0x200000000000000000000404900e02008e000000000000000000000) :=
  ⟨k 4 5 3 4 8 0xab46fca85ac443c1b638cbe5ea394cb0e6dbeca48d84e49bf972926317c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x4000000031040020004000000000000000000, 0x200000000000000000000406900e02008e000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6bab64f67b0326798479e240767bed61c6668acccbc650fe5b97ca5b6426d01b9f634b6f7306629127c38ce572bf2886ab99d326cb2119d8f53b83342adcaf9257e510c4768a726baad02f49d8d569cde188d2a91d66ba4327b0e82dd67b4e1d96cf9e26cffabccd37da05c861f8c9239da779d67a1d2bff9f87d2bf2bcfe4aac583311a24afdac8cc8da7a259c3b2cf3b5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x4000000031040000204000000000000000000, 0x200000000000000000000404000e0200ae000000000000000000000) :=
  ⟨k 4 6 4 3 10 0x6616ac479ecfc0640b779f705e3d0a26a30c85e6456ee7f80c8932d11a65fc84980d81d287c563⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x4000000031040000804000000000000000000, 0x200000000000000000000404000e0200ae200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1b3e4f34f3aa8977601d93b5c0f13c592f101cf9f246b2e4067b607102ee9688b9df244a68134076911e657367d27cfe5b580e6924e09a3c37cf038b17688de3b7f9c1391f0c1fae4cd3619ed5cde6df6c1323d73d4e41edfab0833a7791265a43d12603bcb1096d773787c976e43d1260714f0dc7c93e11f6836e8cf6dd674ed7c7dec3a1aa81f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x4000000031040000004000000000000000000, 0x200000000000000000000404000e0200aea00000000000000000000) :=
  ⟨k 4 6 3 5 9 0x5ade70f7912c1321070a0619f332464167ce83a2e7926e0da4a7f67c8fc6c465833e5e20a5c89e2fd9291a0d8126899a99763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x4040002031000400004000000000000000000, 0x200000000000000000000404000e060084000000000000000000000) :=
  ⟨k 4 7 2 5 16 0x1c6d6753bade3dbcdb7df6db91b4bd588cefbbece2e97ab0c68f6c552f56233ba7cab7a2f4c5224ca9123fc867e51c94ed6b502941dd6d304e92483313e516fdaf6ebacc8cc869a6ee9dff52fdacf9daf6eb8e39561b31ce0cc9a323019d13c882005833a48851d964376fca2db835bcf696dc1a8119d653d53d8fdd519acd555188fe6bd2b3fddf17aeb4a772596d966b5b2d9672ed5d3126e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x4040000031000400004000000000000000000, 0x200000000000000000000404200e060084000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x12965ee6405240d40f3167b55adf260f998d3ad59b960e1c73fced6eb0811bc772126cb5c9698d7b5c34abc517cc5c0e8314b9d8de267dd112c7c93cd59643f1d6415abc13ece003cc696d02e098f6d56d207d8e15da2cca721375b2323ab4f07b48cf726c6aeeae7e02005d26479469befe6603fc67cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x4000010031000440004000000000000000000, 0x200000000000000000004404000e060084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2ed1ec4787036caab7d9ecd92c56a0b7dbaa138e430373596d4ef57d02da96ff9db3b6498869af898656f4271f69864b23db2dbc052438606e49e562b7dfe2f0810d3f61b55b6bf4da4bb89b5a273b639bfec205957957db9272cd369b13be07636df7e5981735e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x4000010031000400004001000000000000000, 0x200000000000000000004404000e0600c4000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1e753b59b05b258bf4888eacb0efb79223e06ec9df744b0f6560ef48b0eaab40484f87b4e15612dc8e90c099db8ce1ceafb735a2649d6c3b81bcddc159ecfb6df69af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x4000010031000400004000000000000000000, 0x200000000000000000004404000e0600c4000001000000000000000) :=
  ⟨k 4 7 3 4 11 0xb48a740be2f2b61768a6c4b639b5f92c977abedd876db72a69f12ec97e262ddbecec92ed4c537ece10276659c92edb0d8a1086acf663db05beff1f8bfb714f8e5ebdb7659b8d92e96cb204971fd9a2d9ac7b704fb6acd42fa70067509ced24dda9ea4159ecc460b63dbb93c54e7535b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x4000100031000400404000000000000000000, 0x200000000000000000004405000e060084000000000000000000000) :=
  ⟨l0 3 3 3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x4000100031000440004000000000000000000, 0x200000000000000000004405000e060084400000000000000000000) :=
  ⟨k 4 6 2 4 10 0x855997e2ad4b72acb6b52002f03a415997c8d2ae46678c92c8d927b4242e657d7a093687980ce879338656ba7ee176c768411dcf86f37e2596ba09321c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x4000100031000400004000000000000000000, 0x200000000000000000004405000e0600c4400000000000000000000) :=
  ⟨k 4 7 4 5 12 0x550cf8b2c8190cdf976965896fd6cbf64569777a55ae0636bcb2777b8c91d8b2b8c8811a234e8058818dd9754efbaccd4c1351ab5c8546f2bb9dafb4b31dae41cfdac5da82c0ec1933481f65d531ed9cd83be6c7639caeab9977cb1e79418e40bb2fd60bd93337591f126b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x4100008031000400004000000000000000000, 0x200000000000000000004415000e060084000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xb5bb9ba07287a9ba38f1cab55e68ec7b779ceb4018d77409b2607c7354dcebcfadd409d7d985a4dcbe8e632192df60ad1c0f9164f698903f2419c39ad07ea8c7388dbe71c087cc99d17409b435cacd40f359d6c34568d7ea99ad1cf6f0fd9e2409ed7d984b8f84b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x4100000031000400004000000000000000000, 0x200000000000000000004415800e060084000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xb357f65426245a7db3340fc182769c37a60a55c276bd92dbf7d996cdf25832063bc3aa6e31cd9ee14e8b40b06081e677ab19570d1a5af2b7530537bb9a61c984e763b14bd704cb2c6bb3c27188c54abedbc71cbd737b249655ea53f9a38f17b341c8b3cad6b2676906eb505c469f7c063e3ab1cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x4000000031000400004000000000000000000, 0x200000000000000000014415000e060084000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x71b477da05c5ceb1c93197720992daba1c2da56b92f19e2675827d20383d8c7b62b76f0daf505c8907b1c66a68724a07199a43a83a60b5e8b5fcd7a18df6f541edee649e46c9472f4d492e09d0c4bbeb85a9bed8e723754f92693aefba839adc68ced7b2e781f0b515925b1198276bf97dcc9606e09d0f129ae3266cce324c7aef972e074ed23dd1963aef39133838c72accaecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x4000000031010000004004000000000000000, 0x200000000000000000000404000e060484000000000000000000000) :=
  ⟨k 4 7 3 5 19 0x193cd2444220d802093315a024f21c33eff4a335abb6abfd06b0edf39d1d9d1665aadaaf47b2fd0975c90cf98d76a96d8f6e561b766a33105b819ccc96a1ec996d61e01aef16652311be912ec74db95951f39e133c2ee86aaf47cf04bc2e88d76657b273bdb109829318846034cf1cf6cf099fd331daa9f86c97aa5b62efe97677d8f9b5364981da65d24cf45cf30b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x4000000031000040084004000000000000000, 0x200000000000000000000404000e070484000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x13692b90c6734afb2e598240e4f63bee8e7cd30f791f5bf312d79e55819b2fd13b12ba55605763bdbc70a22605fa494c60b644d58eb2992adc3f301e8dbcab3005dcb6e5361824784a07928f696157633a753477e1185b266571b3b334d81f635d839f91a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x4000000031000040004004000000000000000, 0x200000000000000000000404000e070484080000000000000000000) :=
  ⟨k 4 7 3 4 11 0x566c01df32333caa5315a21a857f35a2435a0b4c64ce171f821db0c12e4c17c1b1f2a771b9132eb0513a7704de7d732ce086ced5ab8e509a8d285965ae3fad16e5792f0493d68b92191326153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x4000000031000800004004000000000000000, 0x200000000000000000000404000e0704c4000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x19b1b74e22a6644be52745a9dc4b626daadc05e696863b559a0e948ba0bac0b9e68b4cbbb73546553157e0539a6091ecbc0da55ca6b5fe9b5db2db3d37db6db6bbbac0624ec6c1db855d925465ed6cb5785c2a0936db4de6c53e659a631f6d0daecc368b34ae14cefc0db79d9accb3a7197e1930e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x4000000031002000004004000000000000000, 0x200000000000000000000404000e070cc4000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x35b82dbb378f38f20abb2bf3a2daf858388a3cab9b3d1b4580cea119a64cb7dacb3cda867506b47996c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x4000000031001000004004000000000000000, 0x200000000000000000000404000e072cc4000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x63827bcd0167bbb31425531eddadb396035787454266c5e1932da14b35438e96b2158b3b6d74c3207a813df682917360b33522e6caa785a33047690a59a4f30759566bb5f803c2c7694e0187bf346c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x4000000031000000004004000000000000000, 0x200000000000000000000404000e073cc4000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x356a130fc417d247be14a2c0689e0b2301abc39b35b56aa073674795335b878274fc376facc03a2ccb05850e0b419b91ab5cb26a9937466e34b98c5621d86bc9e60a4366ad325cb8d46c0183304e947aed1db8719d45856173402c12661e2b34d86bb4d335f399a7637e88dd851e140791384b0a3c280f5da540183341bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x400004000000031000040004000040000000000000, 0x200000000000000000000404000e060484000004000000000000000) :=
  ⟨k 4 7 3 4 12 0x55450e727f6d6e818a7ca8725be4e9cb7196dbbccba5357c6b6d071896bb626a7391ad3e4d7057eac0779542f5df29896c9e9a39f16c21b9248f83041b2d2dbad558bf5732fac99ced64877ca49747a6d5db9492d0796146b4cb7e113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x400004000000031000000004000040000000000000, 0x200000000000000000000404000e0604c4000004000000000000000) :=
  ⟨k 4 7 4 5 12 0x2a3be715b81f6e62b703ee71ca56abb5ec5f7ef34f7c20ac5366b4287b7392c9375ae7b8ed9a007e7a34c6a5269b539a1526e536c7ee7a1039ee75dedb1f2930a99930cf1c48abce4cb10eaf1c68978cdfc42acabbad13dc6891dfa24665d8e96eadf55af0ac998db5ec8f871331a607baaf135e30e798ae1ee3701532cc1d938411ff19960ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x40000004000000031000040004000040000000000000, 0x200000000000040000000404000e060484000004000000000000000) :=
  ⟨k 4 7 2 5 12 0x8bf7828e616c39d9e749fae46778ad46ec4a4b5073775a2d5ae0aab6387ebf196db18347b7d6e329b47c3e3e22268a4cc4b64c8d33b92b983908b44f22657dc0c4bf13ec6abf7b0c068b49854c32e35182da47c934e570e21312c93f7cf38683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x40000004000000031000000004000040000000000000, 0x200000000000040000000404000e0604c4000004000000000000000) :=
  ⟨k 4 7 3 5 14 0x5268f33ead3649e8f32d55aa1334466cac3ccedbff8b937551e51709bbd19ad7b93147daf78ba324663668999d73cf46b700e0cd037421935c9930f03a337e77b44954e9556b1231a438cba2feb6da74b49932c168f7e4d371a8c55a3ccb12ec62b2b07c025d1e54cd6ea61347813ccc9b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x4000000031001000004000040000000000000, 0x200000000004040000000404000e060484000004000000000000000) :=
  ⟨k 4 4 3 3 5 0xb49979ef796e072fb1f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x4000002031000000004000040000000000000, 0x200000000004040000000404000e061484000004000000000000000) :=
  ⟨k 4 6 3 4 10 0xe60f946744ebbca32e8645ae926b4f267e1e30a3e654faf46b1194fbb001bf35ccf76e033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x4000000031000000004000040000000000000, 0x200000000004040000000404200e061484000004000000000000000) :=
  ⟨k 4 7 4 4 16 0x6585962f16bb49cd5ad81d727655ae1f25080745f0ca3cfb33cb1c4c73f238753e3d4a0dc68fffa84360e22ef779f3a0addf2405d08127b41563068f6e030e0fc69cc4a0c29098967cd92c9fae164f63a3f927cccb0741171541d1e3b4f9c32a62a64934064912c1be1669e3bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x400004000000031010000004000000400000000000, 0x200000000000000000000404000e060484000004040000000000000) :=
  ⟨k 4 6 2 4 12 0x114afacd1edcb1c50d3d96ef6296a1146b4cd325b8c56c9e8a4dfe849f0f33a4dcfbf962b716fdf45a64cff4dcc19f64c1f79e397a34f983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x400004000000031000040004000000400000000000, 0x200000000000000000000404000e070484000004040000000000000) :=
  ⟨k 4 6 3 4 10 0xcfd25ee45b70fd99e68a3d84fb1a7711ae499819b35a6795ae6421d939df3cf96c789902ad3fadc759d5bcea46dbe5bea695fd8fd4fb6d66ccbeb2662aabf42525d1fc90af93e5913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x400004000000031000000004000000400000000000, 0x200000000000000000000404000e0704c4000004040000000000000) :=
  ⟨k 4 7 4 5 11 0x49addc56ee4437112b14fcf38481130b6bf7f6614e360f27016906182664a0c304df80931b7249e664dc698d02b2fd9e26e34437f4eb274078640f30037e6635f861c6af3ebdad5306785daf8153bd841ece0cccdb8d5a01e4901bf332fca8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x4000000031010000004000000400000000000, 0x200000000000040000000404000e060484000004040000000000000) :=
  ⟨k 4 7 2 5 12 0xb8a2f1c7b4f3c6e9a4d224f0b553a2cc62b40fc4f9cc6c06fa25e485690f873929a058e6818d09833cf072cf9fcd6adcc900c9217b73c46b3d7a2d468bdb6498919f0b5ce12e599459964b56bc94cd0024c8be8db19ad72ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x4000000031000040004000000400000000000, 0x200000000000040000000404000e070484000004040000000000000) :=
  ⟨k 4 6 2 5 10 0x2f6be6eb24e2587c931927c82b249d37291ee426d8e788f9d386315d249fa9e7f20ac4b0c952f245fc7d7c331b779d4f72499ef215c2c3e1f5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x4000000031000000004000000400000000000, 0x200000000000040000000404000e0704c4000004040000000000000) :=
  ⟨k 4 7 3 4 12 0xb9606370e840bc26d178595017126ed5b0b48f6c3c25ab21ef172e1b305ac35ae79d8df64d735a4ccd6fd0c806fb4e9d17497e945e16cb207f4d32019330b7e663433afcc493265af0d854faeb2677da25b5c64c4f72a2577b4a8c33a052f033ba732ec70b67b84da2d93f4a3f0b77b70b09a15a10eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x4000000031000000004000000000000000000, 0x200000000000000000000404000e060484000004040400000000000) :=
  ⟨k 4 7 4 5 14 0x17ebd1f2a1b4c654a3f0b320cefb0f3f5e8f93cd0a99958fa6d1e55ccbeb4523f9e85e5d819b1b1a7c833553a2d151649e1765c65a8eacfc2ea3712cd3716cdf3ddbd102a134cc9febe1f26cb81813f6b94e1751bd259965c8ce9ca78e15a4d91a8cf9269b5c8a9d32b85a69f0cd873454c886ca9f36c7d65e69b766033e76b6c11dbb829930f0acf88b65b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x400031400020004000000000000000000, 0x200000000000000000400404000e020084000000000000000000000) :=
  ⟨k 4 6 2 4 12 0xa5edb6491ba3d6452c7c9f3f2507c3bdb62430d4db1c41cb33221c25c6243f861dedd2fd2c75a43a2b4b4ec6bd716f39aae45bf391b63c1a8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x400031400000004000000000000000000, 0x200000000000000000400404000e0200a4000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1161996281ee5c6e34aa568b39658d92f3215d569d35a6b59cd1651745bc1ca986c534aed766c77125ae76996a24b34a9e28b4d13b7a9c87f5b658e9b566b0d07d78888bceb55a216b7e6d976e091260739be4e36bccbb796e14ce6df67a0a09749bd5b590dd681ddba4d23f55b814f6b92c06b0d96097d495e2851568b39047bda5492d8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x100000031402000004000000000000000000, 0x200000000000000000400444000e020084000000000000000000000) :=
  ⟨k 4 7 3 4 10 0xd3446f9db86334d834b503bee6bff759d9b8d476ae5ef274d067933f9c54999d16b35ab7c57653a09086eb7dc849656ca1dcd325b8d878933d10d267a26139229b8e1329ac3ca120b39db4492767c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x100000031400000804000000000000000000, 0x200000000000000000400444000e022084000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x46d1d839701ca9eb592dc563933d5a3e05a6cb55639b8da9b2dd54e6b5da6f8f72eddc682c62b5f34722118aad6f5e56ee7b24cfd9ee68eecf2b05a8d96c88ec963dca019d3b371d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x100000031400008004000000000000000000, 0x200000000000000000400444000e022084800000000000000000000) :=
  ⟨k 4 6 3 5 11 0x56d63c9ea7dcd848736e38f56a9e4ce19678e55b98aa23b70e38c46c37082b6ac41cc48b492c2357734b22cf8edc11bd365261d0d26376fb9c2e1cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x100000031400800004000000000000000000, 0x200000000000000000400444000e02208c800000000000000000000) :=
  ⟨k 4 7 2 5 12 0x65b661d16db7c6ba395f45d84cfb42ccd70e49a2e1cce68b3a1b71e9ea6ebacb8daeb58ee8eecdc6737dbdabb31651cd70bd4dafcf4166dcf1e56935cecb40fcad4b6552f1e5b4d2a11c0ed374653559c64a8a5c562e2c550d06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x100000031400000004000000000000000000, 0x200000000000000000400444000e02288c800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x9c81628b77631df9fe4320343d13f4b6dd1b1e14b6e9d86e5dedd3e8ec1084755afca1cb587c341e2d177e6e686434fa2edcdb9a83166f4c922ddd995f960cc6ab7cb46c9f4bbc87743893c7cb2b65a4b4e993669d9b7107a3708c371ded72ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x1000031400000004000000000000000000, 0x200000000000000000410444000e020084000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x189d5f3c6329d827618a6ed5f3f06a77badbe76db8aef3a6351be7209dd23ba271be636d3e3df01af7dd3c277cf331b76faa71dfc61cc5748b342d3e3df0e7cb636c5392fc3b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x10000031400000004000000000000000000, 0x200000000000000000410544000e020084000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x31e2e875da8f138be3904ec32305d96dbb54e2b7e6d923f8ee6be68e147e709f18736ca9d56adff97a18f077362ff3af14eb4b4dacd253d60020fb5b646b7a370b3ac5581676f8bc6b61b68353b18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x100031400000004000000000000000000, 0x200000000000000000411544000e020084000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x316ab96d1592fd79a6c27eceefb99ccda6c7b7d4b5dcef9b5eed0f6ba6f9eacab76777db9b77dfe18de9d2f530fefb4caf171b17dd14e6289aadca33bf3ccb4db4e98de9e2769865763ccfd643757e7d34ddbf3395bd2c604c9691e021f72245adc8469ad21ff000aed7632ad56d9f01d62cda6e1670291c4da15f1ed75e8980d8e7ac97dbdd944dc6f97572e0567b192289ee76f4afac09873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x31400000004000000000000000000, 0x200000000000000000411554000e020084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x13b68b96d767f96aff50f083e91cd8a12ddd6da6da623fb316779d7603a7a1cb2d4ce6b1ccfb5d811ba475ad190b392f46b523b8172a0e7f9e4d8baed290f485988dd256eece5377b596c675a92055b5cb3151bedf55e29c725b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x40004031001000004000000000000000000, 0x200000000000000000400404000e420084000000000000000000000) :=
  ⟨k 4 6 2 5 16 0x6a8ad5e5d311a9df4a29d4bcfe469c9b07b6736e8f9c2456dd664f546b4f31659edb25a74bf5fe69ff14bcfe469c9b07b709bafa326eb779f322dd9bab17c2b5ac5c36d8d0895e90b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x1000004031001000004000000000000000000, 0x200000000000000000404404000e420084000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1c9221e5d7477484c76997421b3e4b0d1355d122cec6b52b42819d2f122dc8b90f132deef20a5d66a18a6e80b4a8a2cb77b540738eee3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x4031001000004000000000000000000, 0x200000000000000000504404000e420084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x18b41bb9c09f9afead29d69a961939aedf2f52ff9baa9e9344b98cc6ad3dac76a95ada0e32a5678c1f572baaf6b75faa42429ba982a61680222dd98d7f90af55e381cc96eba83b7a9751cc76ad722feba2ee37f1c5b2395a67b014d57ab8d62614dbec8baa6434a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x6031000000004000000000000000000, 0x200000000000000000400404000e421084000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x119e551ee4eb45baf893b15940c65b6942f226791081410db327c215b8feb4563b9df9b2d339905e1cb3ec69e5d999345ca566934cbeb009ce55690c2e9fa641aca0ad164b71833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x4031000000014000000000000000000, 0x200000000000000000400404200e421084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6ab1716e454a9dcca4bc685708b739a15c5877bad31d162a15d9673732e3e201b94ecf1a54936d96ee1008ebe13392ff487ced48f658576386290739ae3ccbb3c7250ae710b415fd63592d22ec35d9f59f72a42c37c79992d2ac6d9162d64996e990a693703bc4b3659853d9ac4e8f25b4783b5f8c59a66485b9166339a82cf65c415a2a28b3c2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x4031000000204000000000000000000, 0x200000000000000000400404200e421084010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x969f77e126cef9eacca2ba53ee85e96c67598d62e0df0b87542b62e2ddd965a67572b488a3864fb22de3804e954fa5166c5e12edc8b0ad1749174aa845c7159cb3253ee3b48b439262f4cf122673e3178a76765ccde2729f395a45d02220c6b11b67b23eeacedba8a2cd8bcd10cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x4031000000004000000000000000000, 0x200000000000000000400404200e421084210000000000000000000) :=
  ⟨k 4 7 4 5 12 0x4ad620f044ad1117439821a3cb1d91f37cc2bb7b2c322a64dc59f29d0e9586d9ec98990ce681c76b1795b2ccc70a570b42bfadf287ea3ee64fc3da69fb2fac76829454d89ee52bef0604d12f63b2f045bb71da55df91ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0xc00031008000004000000000000000000, 0x200000000000000000400404400e420084000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x6ad7185d9522c132febb1bf57423d3883e1b75caa70132ed7b77fb3b1bfcf6bb6e91f6b6df8acd4e681f6bc50a20ee859f1679f1a57bd08663506ab45bbb06b64cd26d2ccb77a5dee9f00d6a768d7b5b2d567e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0xc00031002000004000000000000000000, 0x200000000000000000400404400e428084000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x3cb509c33a43cb5644d1bee64fc93dd698e0fa394af0e8a394bd78af298af5992c49c2f5ce9243ce5327909ad872b79b9f1400d51358920e546fa593c2849e8d3e1525b95723ccdafcab05474e9cf0136df7e727b8e9648f69e449a532c963ce94b325c8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0xc00031000000004000000000000000000, 0x200000000000000000400404400e42a084000000000000000000000) :=
  ⟨k 4 7 4 5 12 0xcd02dbefe22b59ab425e66eb2498c330963cb770039ae1bc7e040c0f287ba02e6889bf33da1b64fe9c481ed5a0f068da856198e969325c8d8bd0f278f390b5cf3752388768ea795b7ce79259f765ac432e559b7f887c50065c6b1260dd1ed0ae8392c06d57348b321d8d5664b7dc86d65b48e5b44981486198ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x10400031008000004000000000000000000, 0x200000000000000000400484400e420084000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x8ab903bf34da3df5e19f0bf499c3205f26bf48f7367bf0cf7b70b325003bcb0f922bf7e53c6ab40e54c909a039a5a783766c4c57b8465c915f98dafdc8e9387926cb33dcf7ef1232c064bc50b56b0b555c8b332ea9e645b99372805b99307c9b3fc833d9385f8dd985309afc06077b78b8ac56738315f1c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x10400031002000004000000000000000000, 0x200000000000000000400484400e428084000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x75a2a6503c1ba360655833c9134daa38587b933e151ee628fcdc78b6b1cdd4c9cd7099f3c4da298cf15118b312fb32b6786391b256b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x10400031000000004000000000000000000, 0x200000000000000000400484400e42a084000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xd4a1f48cbb2ad0598a60e15d68caa24eca0590c5bbac9c08c998ff3c52b6062923c849c4b060c8eda0761a28164b800f1cceb95b15216b9e7d900190afa11ec35d981f3444df9924cf29a079a3ad15144fe4f4c0bbdb3c71e66068b3ddf807a2ed0b7f065956aaedd6b94d8ad6b09ab5e48e9b648e1c619291c36e7316e453cd4915175d9e332cc763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x200400031000000204000000000000000000, 0x200000000000000000401484400e420084000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x366b883281355ba0d66cb6731039499d0e9b4ce142de2ac64384981496d7671cf18334da4bfa9a3583b24ff35c91e47b5ee5fd083580c89a248baf00edb41be169583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x400031000000204000000000000000000, 0x200000000000000000421484400e420084000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x890a5ae64ca42d839d75363b82d23e3864c2906ac25a65c58f922e38a5ce70849ab070a5af8a27ad212237a62cf668f2690f651cc86cba4a7eaf66aff8a44e872b5f979fb6dace7bca54a8f8bb78e60c577ce4b34d9e52752794d5a6a5e8d39b3565c0cc9e2a9c0ea5672212dc1813564270e80003385b6dab349d616ec2d00b324dafe2b04c7364e7734bd0c90b739c71ab16f6590c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x200400031000000004040000000000000000, 0x200000000000000000401484400e420084200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x1792ae7cf0137a9f9e29581ff25db47966934ca4b0cd921ece0c327e0298edebcc989bb71da55f66fdeeddf9c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x200400031000000014000000000000000000, 0x200000000000000000401484400e420084200040000000000000000) :=
  ⟨k 4 7 3 4 12 0x4cdb0d6d88ac3ab5f92b5dc7f93efd483c70113b239b5dfd3436277ccb267d0e278ddb9ed9efe0f6d4dbe76db8ac55726722603457e9433964cb1499e526c32fc60cd7219207cca80ae74665838b6f76841fff50c76301a0dfce445af92637882bb492ffe84b9cc880749a49f759ad58532231a0d9406e42bc2c18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x200400031000000004000000000000000000, 0x200000000000000000401484400e420084210040000000000000000) :=
  ⟨k 4 6 3 4 13 0x492485f64e01173eed916dfb448746576715d5d29538516e737c665d8c922dc8f33c199a496ef2a1f311416b95d38dffc7ca016f1c21ab0c6635f35ce9616cba0c864406528560feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x400031000000004000000000000000000, 0x200000000000000000421484400e420084200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x316c3ac5c8a79daea79337c9799bb0c7364989c55f37501b2cdac28b961bc7ec18e91fab6182bcb7925ae04be761d5af14453cea98876c333006d9e5c76f1525872fbb648a79db6e95f2235a0660a8e99e49c4d9723489a97edf67b5ca4ce83e887033dbb7f178913ca50982ad6637ce0cc2b3da14410fa58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x4000040000031001000004000000000000000000, 0x200000000000000000400444400e420084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1998bd6f840b14a37c3c55139cf29031a45c6bc19cd1bfa845cd884f0b4bd5694d91d7ec9a24c8bb24cebb546b4f0fa5d656fb4ade95b656fa4c55adb5a074671495d133506ed9225bf649ad66354785e0f86e14f38e64f724145ad217df456f21fcb5df0cf9d2fa70664c3d864cdb3878ae17970f0d62f147cc531585f0ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x40000031001000004000000000000000000, 0x200000000000000400400444400e420084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6e6ef3ee2ddddb7492aa71b4f8ecc8b71b194bcf6e9644cc6e0da2665b74a9653495b6fd56fc3d8da766b4f95496fc271c573902c3cf9a34f91b73bade7df0919bd456fcc155bdcd2db85c27b9837b9b25f0d76cf16fb9a44a3718e56f8a769b7dc756517b55047e16e58a8ed5185cf30fa5e2f7814d15a8b8cfbd135aca6d8f141756c938591d1351a9739b5a27f5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x40002031008000004000000000000000000, 0x200000000000000000400444400e421084000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ac2592b5cc7d3162cee6f8ef204c681261698688d62d5944fd58b89617c5d656f2a16ec9c3e89e344f97b5de45bdadbdde333de440b732c2eb68803d41ae12816744ecbbda2913e338e049e6e32da5b7c96b312ab7ba88e89e2d19cc5e5985993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x40002031000408004000000000000000000, 0x200000000000000000400444400e429084000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5cad7b5b148c1cb57f561bb4c88272a9ddf99ede3db2f5c425ec5b590d21a95dd3e5751ee95e0ca859dadd4e0fd20b76bba4567373235f96070799f3f182d92fa4315c153dbdcdcb862ad5f59589744f831590a346193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x40002031000008004000000000000000000, 0x200000000000000000400444400e429484000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xace828970b5898af57bad9a9cc73a3cc2bee69432747cec3b74cc8ecc322ab4b7d9aff3e02cd8988dccc5305a047b47bc8ea779bad38ac72d968b3c958b962d69c573cd86b2b57c49ee9ddf99e6e981c1cd4e096d68dd19664c624cd45b873055a7d953c178725e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x40002031000000804000000000000000000, 0x200000000000000000400444400e42908c000000000000000000000) :=
  ⟨k 4 5 4 4 11 0x86b2d8af0ad363f116903f5648f5f6807e558ec59f6519d94e763fa4f716920c08cc9d13fa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x4000203100000000c000000000000000000, 0x200000000000000000400444400e42908c800000000000000000000) :=
  ⟨k 4 5 3 4 7 0x10b58bc53f0722dc4be2daf02bd88feb86cfda339d613c2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x40002031000000004000000000000000000, 0x200000000000000000400444400e42908c808000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1edc24da57a0db3679f77e01729b9a5dcf981e238f27849eda2644e54b87dc0f41b295fa39521a493235e828981783319edc222ee582afb137452c571a226a4f4f545bd9f74e28a11772c024c4675b2d2f5f27cac1426b1709a136db7e306f4e948b9edf2b5ef0f0624c465b4fbb24c8fbe0d0393fad940963d3269de6682d13b211b2fd6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x40800031002000004000000000000000000, 0x200000000000000000400444600e421084000000000000000000000) :=
  ⟨k 4 3 2 4 4 0x4309e64625e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0xc0800031000000004000000000000000000, 0x200000000000000000400444600e423084000000000000000000000) :=
  ⟨k 4 5 3 5 11 0x1e5cbd9008e6cf7b5eab30fc544f0863b9aa3063267879523a0b3b2dd45bbf3085689a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x42800031000000004000000000000000000, 0x200000000000000000408444600e423084000000000000000000000) :=
  ⟨k 4 5 2 4 10 0xb5b638c6a0e593ded699339afcee69b2e69cd1e092d6833e76444⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x40880031000000004000000000000000000, 0x200000000000000000408644600e423084000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2b27dd6b56ed7113c5bdcb25b29aca574262cdf87dcc6cf392d56e579cc807c6641f75ac899b5eb9252b9d0f9a13acbaf7339abc2209311d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x40800031000000004000000000000000000, 0x20000000000000000040864c600e423084000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1a746bd38a2e4e929b24e6db5ff11f330440db45f0b8ff00cd08eb294218d6b479b4486368bf16e4634e9a0c6b6551a7dcf44b9ed62f75ca5f9a7e256887ebca2683f1d66ef150609107c5ff361b67e17e4fbe139c8833ad4f385aa730b5ec223a981bdd6b7153d30395f4f233b29bdccf20302ee9fa6fbf6465e5371933a8d3c93c4f5e53093fe714a2783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x240000031000000004000000000000000000, 0x2000000000000000004004c4600e421084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b98a0a786e5fac127e78ca1e7ba56acb19af9ececb71f35d6f2cd5982412c52cf6b72da6caaad3efc407eb334fd7737ce84d0719d6eb47e5adc2f44f1aa9f755a27e71661cb190ce6c658a5344ef3cdfab0bf18335504d13fcdd742014d1f3f391304ad74bd583b74f167f9e232783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x50000031000000004000000000000000000, 0x2000000000000000004204c4600e421084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x727b2a7f101fadfb262c769cc36f2ad38a08d6bc6b95b7fcb44efa2fa35d6d1301e2816fcf46b9f1b59769d9f46e0ee6c9e42cb52c76e1f4b1663b6cf13ad4a459d26c766694c8f575b81784c15afb408b38bed2203b8b2cba27e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x1000040000031000000204000000000000000000, 0x2000000000000000004214c4600e421084000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x2b367063e52b02f89d2c329df5b831839eacf1496887c6b3b77cb13221678419b1fd9d69cf85b2587309e2c4d32fe0f9f8d7a6f97ca73b251d1352f13adcf6e10b74276443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x40000031000000204000000000000000000, 0x2000000000000001004214c4600e421084000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x29616d17c2826b9852bd25a6f9fca9ee5acd3bead5f5e963f1258d6ab9fe4860c41c2d93ccb4b8acb61bac53c89ca417a6896751057bd5bf5e6aeb6c35e9d96ab4c9d13dcbb7b0d84cafb8910f4e8b82dc267cd1c5fd875d8eb6049e667a62515ba9f28be114f5adb27dd19eab96b7b9b84cad1a2f83221d7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x40000031000000004000000000000000000, 0x2000000000000000004214c4600e421084200000000000000000000) :=
  ⟨k 4 6 3 5 10 0xfce173e72b17658acefb4b173183279f2ad2d6877d253d2907642ce26d9cc698d7660df0bf1ee7eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x400000000031040000004000000000000000000, 0x200000000000000000404444400e420084000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3cb9e48d2a782c77a38d67b687d1ed9af102cab3260ae798da1b24e818d344f5ac76df3ef1eeedcc64cfcb64ee7668f3b0dc58ad92f7dad32000941e322dfbec678c846c2e864a74ecb75a673a7162cd76fe686f43bf1b3ca4eb51c256b25d293c23403319e4181fd664d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x4000010000031040000004000000000000000000, 0x200000000000000040404444400e420084000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x296f1f6435f8ce167370b64b200b0ff66aa8f17d0070725f193213c932fc3c2cebd48498f6baa60ce3367d1e8ba6370b64cc56b1c03914b1ca91d3c2ecf36b92e127340e4cdad54018e0e0897b27814070b7a6042bda399f68ab2533a83a6438cf91561f893388c7b4cb6cbf8474d69ba9d5179e3af11d18f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x4000000000031040000014000000000000000000, 0x200000000000000040405444400e420084000000000000000000000) :=
  ⟨k 4 4 3 4 6 0x21018423648870e13095acabe2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x4000000002031040000004000000000000000000, 0x200000000000000040405444400e420084010000000000000000000) :=
  ⟨k 4 6 3 4 11 0x55badd96dd32bfc6cb0863b4af338e56bdae8291d4a778fc5b670b2f84956099c1997b8d92dd9aedc6d9454b7ca446d0f5863c2ead0c1d63cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x4000000000031040000204000000000000000000, 0x200000000000000040405444600e420084010000000000000000000) :=
  ⟨k 4 5 2 4 9 0xa5485255e32c21cade38d5d61c8d3b311a0b6fbf1c218d4b3327c40b416f0fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x4000000000031040000004000000000000000000, 0x200000000000000040405444600e420084210000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2dcbe4907d7f765b75e13e7a064f886b218393e7f10b7653197b8eda69215b3fcbf035b7670997e2966eac36f15b3fcbe2e4830cbeaf97ab8f88b6df7ddb4eca6cc9886dd9ead69bd34b77b7905265c0c69fb21ffd5e10dca46b664f33c5cb301a24808d2a75d1d7dcdb2eeb689a2f147cf6b94c3a3338a803e6abe71aed97f5a9367ceb5e0326d9d5b2fcb921e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x10000031040000004000000000000000000, 0x200000000000000440404444400e420084000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1db4832e479d865502e4c1d4a8553fdb42abbe72bd8eb4d916c727360755c198ad9e2b94f4b94ae64e00c60e16ab65807419a5e89c8e01643326e37bbd501bce616eb0c7c26887e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x31040000004000000000000000000, 0x200000000000000440405444400e420084000000000000000000000) :=
  ⟨k 4 7 6 3 13 0x2ed9db3582d9671f4afbc97b9abfff15bd8f4ebe12965b47be12a8f7d199e1262780cec3b17e10f04bb235ace699f54fb9851ad20cd3f5f0e565994e3e9502acc9b2d5608de188d7a2ade19970cb9eb42ae3267e18443967e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x400000100031000400004000000000000000000, 0x200000000000000000404444400e460084000000000000000000000) :=
  ⟨k 4 6 2 3 9 0x34dadd610cc90984993fc99f0ae84396623712f4d5699339b9404c99824cbe50d0261264d064a65c6881a5c794031499703c8fad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x400010000031000400004000000000000000000, 0x200000000000000000404454400e460084000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x553065d4e2b54b692046aba7d513a82057bb519d8d609e2424cba8c94ce7434ddec37a3386b21a0f9636811ca46d9fc42ce5280c9c0d739bf43933b1b87bb0cbb8c06aaaaf584741503e6aef609ee6838481f34358a557b31c9a41c0c9546ca4c21c2d71910074385a01a88b5ce4cc963bad50feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x400000000031000400004000000000000000000, 0x200000000000000000405454400e460084000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x65bafb8bee2c2bcf2fc820b24bc54a13a7a94b3d505dbb8dd6b9ddbd0cc133c4b9f4853b5f49dbd0cab15aeb2c551adb4c6ba4cdc68a8c3e967b56fb5d292ea352da9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x400000000031000000004000000000000000000, 0x200000000000000000404444400e460484000000000000000000000) :=
  ⟨k 4 7 5 4 11 0x98ef6df2be4face9e4a4dcef6a477026959edfa9aec831956b304cc86e37d96584caa62c14c1f4949d9817ab77daa968da9993648b795a0b4485993321a2de38d4fcb9cce441d784634c9ee7e989c381f0413a1e669acbc72be079067e2c2b8b3bc8e6b6f8f7bce916fa76f7d8c9f656b2be45b8bf534fd971cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x10000031000000004000000000000000000, 0x200000000000000040404444400e460084000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x188f645bb5e4e34283df5aee5cb81bb2799e10a3bd5bc99b5302da715c264ca6b9426df70b457ea0e543ce59c6606033fd6d3b2f3329324b3cced33ae53d9f3dcb15fa2183187d98bd56993d2d3699c0e099ce9e9b66eba45b640e0543c2de281deb99ff207261d614f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x31000000004000000000000000000, 0x200000000000000040405444400e460084000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x2278e432fd231a0b68e87e1cb24b3da31d62775fb1a675a3e4b3e3d8dd2e532dd9479f1e4be2c578e5509331c9559f89b4da15cce0cc4e95a6e481338331b49057c6ed1310ddcdb3e76933626ecc56e64870e103e87a52cc769375e71df3158543d26a664c36a03da034c765c2e7d02ac1b0fe5e25cfbe15976ca865e63321333dab4c5c5b0f2ef12c215a3df8915b538ce378265e643afcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x80031004400200000000000000000000, 0x200000000000000000000000000e020084004000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2126ad59df4b42fb1bd74563ecf43c866a744aa1e3c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x80031004000280000000000000000000, 0x200000000000000000000000000e020484004000000000000000000) :=
  ⟨k 4 7 3 5 15 0x286a1e4c41be4836c2d4d31a326ac94bd781caa4fcb1a7d71f76f24d86c7039b166b5ef12f47f8d326f95a9a7b962e4b14a57d34e88925c5334bcdc6ef371a49b976913de9adf1656c7eb4248ac6b9a49663449178de95bed35b8dde6e3493526834581cd53392bd8dc776b7a621ec59308615c2b47a59d6956895376ccd30d8b71a9912e9686358d3c64f3ee0b62f3e2d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x80031004000200000000000000000000, 0x200000000000000000000000000e020484084000000000000000000) :=
  ⟨k 4 6 3 5 9 0xa771bd677cb1ec33a14b50f9f00cd9c126c5ae75aad63da877e96c3488b31cd2b94dd59d6916a2d7a7e4758a4e9a8258d3453bc99d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x800031004000280000000000000000000, 0x200000000000000000000008000e020084004000000000000000000) :=
  ⟨k 4 6 3 5 9 0x40da2fc7aa82f5c998e56af16b85be37486b471e6b5c57ea47e2ac23df9b0d329524ca2d22b925d9133e653606d1e018ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x8031004000280000000000000000000, 0x200000000000000000000088000e020084004000000000000000000) :=
  ⟨k 4 7 3 5 16 0x3edaac594cb2691ce2bd457e4bfcaf2365965d5745faff0ea0ff2e56d6dbbfd1c6f01bd1931db5fdce48a2ea69932af524cc52554cce6d2d3097f63ba5a667e04893fe767555eef56798c87a9affbd741b1c228ac58a766f5d3306d9cc6c5ca9b22b0b15a3806c9d6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x831004000280000000000000000000, 0x200000000000000000000088800e020084004000000000000000000) :=
  ⟨k 4 6 2 5 11 0x9f62f5a30795614f6aff5c95b1fdde1bd90ec7836c7e4784cee90afcb7cab3d215da67ccb3a5dea26ad573d0759670b55b63f1bfa1e0159a4c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x80000031004000280000000000000000000, 0x200000000000000000000088880e020084004000000000000000000) :=
  ⟨k 4 7 3 5 17 0x116f68f3fc89735340c871933565e11568b2a87eb7a2f49b90447a2bd4d60b50f224572a678e78ad79b22b0be2e56e8c9e78aeb782acdbe326c59336c9b15345a671497ef5cadd457634dad9b1a11f34ae06e94b31469059cd824adb8c354bf3a6d8fe5255ca74b31aa52b39b679498d08498a897b4dafc37e85b0c6fba10f2261743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x31004000280000000000000000000, 0x200000000000000000008088880e020084004000000000000000000) :=
  ⟨k 4 7 2 5 10 0x132c2e6ab7d22ad666bf96ac6bf1bc7e0d1efa41bf589595f759035b9ea497e2786f2da37f10dacd2b2ac36a53d657a1d8fb27c1a61a1dccb8a64b29af5d8b05286f1a74315b891af2984342af136e0b02a3e7a5913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x831004002200000000000000000000, 0x200000000000000000000008000e020084084000000000000000000) :=
  ⟨k 4 6 3 5 14 0x7e5cbd11c6877bac3cd4e5f76c11f16b14b971bdc97caea6eb0dbab7d295be5b258b1a5737c89c53f962aae49a6d92ff9fce5fdcebf57336703bc9cdbaf55de6b82099e8ce6d7f50b92ec3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x831004000200000000000000000000, 0x200000000000000000000008000e020086084000000000000000000) :=
  ⟨k 4 7 3 5 13 0x64f8d8ae66d110b64e118d131136b9d9fa8d41b9ac93b3c5784acdf2a939b59f0e2a69ff8de4949f158c867368ba162c175245e5b60b89763ea1ac06637a8b6b0f4773568c6837615c56e23446d8e2ac8763bad0686448f9933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x203100c000200000000000000000000, 0x200000000000000000000008080e020084084000000000000000000) :=
  ⟨k 4 6 2 4 10 0x8355ba511c090ab7456b8615aadbce90d8b1cea11ae8eea0b2da8df1669abf1a478d2d488acc6c5f4436664db2fc855afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x3100c000200000000000000000000, 0x200000000000000000000008280e020084084000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2132dd16e507355c265992ee132dcb77fdec7a99c7ef176bbc1c2381b7365bbe60b4adb8858af1edc5a713783678f6e53ecd68936bc86d67da8c517d289763a4d7fc1385142afca2cd4c9b56c92ab18d6039cb54864acd42d66d5b40035e8da6b08a9cc5617735332cb6695be46f39b74ee6cb721f16acce6b4d239570999af52a5515d8cf3d5a57692398d82df2b423e2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x31004400200000000000000000000, 0x200000000000000000000008080e028084084000000000000000000) :=
  ⟨k 4 6 3 5 10 0x1b519a7906ba40b74720eb8396da3c06ce109f8fa1c35ae1a53a50e0064afaacc572f20073a50e02f3351ae0d0e04d763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x31004020200000000000000000000, 0x200000000000000000000008080e028484084000000000000000000) :=
  ⟨k 4 6 2 5 9 0x2538507c28930c14ce979145d19a4326596c34703c49bc25788df46b5b26526a47560960304b6ccd2191627b5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x31004000200200000000000000000, 0x200000000000000000000008080e0284a4084000000000000000000) :=
  ⟨k 4 7 4 5 12 0x641baa3b536c81cf9e388d34cc246b4acebecca40ed5472db438869d640ed4958d763db5b412f12757832255992d733580d1334a09425dab21d8fb24c2a22eb582e97acef6c9de3495a2641dfa58240e4381d27a9fb9f077a436ebacc96e908d4a35e9ee869ad7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x31004000200000000000000000000, 0x200000000000000000000008080e0284a4084200000000000000000) :=
  ⟨k 4 6 4 4 13 0xad16f551cd3ade852a1c13ec6334f98cd22b3dd653533559d7d942d2e26e70a9a86a6cfb374ac82f2f89b57dcdb05e576386b85baf54a1bceb227c313a1deb58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x800031004008080000000000000000000, 0x200000000000000000000000000e020084204000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2b6f174cb56c2f6caa538af97ab9ae88b7817364b6bc0696d8e6c3a9b55892e52d18cd9a40e2b9cf8d72c6763607d5ded83e5954aaabee276e3fcdf445f6db92c142b29aa5d17ca034bbe3cde2b92cf98f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x880031004000080000000000000000000, 0x200000000000000000000000000e02008c204000000000000000000) :=
  ⟨l0 4 2 3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x800831004000080000000000000000000, 0x200000000000000000000008000e02008c204000000000000000000) :=
  ⟨k 4 4 2 4 6 0x4a0b93b3c94f9e0e1aacc6ec3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x800031004100080000000000000000000, 0x200000000000000000000008080e02008c204000000000000000000) :=
  ⟨k 4 6 3 4 8 0x2dbc7d01da039a6270366dbf431ef89300c01d168a57831525d134689a94da2c43b058ad563ce6903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x800031004000080000000000000000000, 0x200000000000000000000008080e02018c204000000000000000000) :=
  ⟨k 4 7 3 4 10 0x2170f6b6284f43323a4798b07d97fb44e94ca727fe4a688c867ced58fbaa583886aeb6f1e4c0482479a660619a1c964b5544959f3fae72334776704b2652d03ee57c064b0e0b3db87f0db8df4be1a57b934ced159937450d87db5c87cc587031e66325e62ae3780647115833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0xa031004000080000000000000000000, 0x200000000000000000000080000e020084204000000000000000000) :=
  ⟨k 4 6 2 4 12 0xa1b8465e7690b5f871af2e3df55f252becad0aad7702a39bdc9deb4d5873c2f2ef277ad19752ee69e4a3af4fc9d6c17fc523a7cb59f5048398a90d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x2031004000080000000000000000000, 0x200000000000000000000080800e020084204000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1895ae6b40aba562a06421aa54be52189567c923d0e13adc3b831c6a43580d0ef843b70959f2b17e5790ee62860a51f36567db3d46c166438483765a15e381cdb235b8c1277f507720a5e8e15573a95e5cb05b1fe85ce31efd67844342d15cea4b43acc78d8273b1033d5beee504c4b5e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x31004008080000000000000000000, 0x200000000000000000000080200e020084204000000000000000000) :=
  ⟨k 4 6 3 4 8 0xf38cb56e6d342f4ac06c573ce0e56a5745f914d29fd6d360a5ab7a65368bcb52c06b4da3d492ba571a3fbc2eb6da88d8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x8031404000080000000000000000000, 0x200000000000000000000080200e02008c204000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd64fa252d2f5763e9af7f500dfbf408c11eef51ce56b0efba51fea9afd72915d0d29ac362ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x31404800080000000000000000000, 0x200000000000000000000080a00e02008c204000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3a6db11e5c1e713a69127774d1e640a6f5da54f0bc2803656c9e84ac4915c8dd505120510d1469a16bced351bcbd8a7d043c1b27359e5c9a6b73050382907ae87e5536d711dc92b11e2eb4851db9f353baf34844a5a178cd756c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x80031404000080000000000000000000, 0x200000000000000000000080a00e02088c204000000000000000000) :=
  ⟨k 4 6 3 5 10 0x41b47c4917691af5c1de2d01d1ed5a28505233ba3e86a77d6eaa43c668a144ef234709f2d2a2b21ee313bc24a760226d1e40d596c56252591734c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x31404000080000000000000000000, 0x200000000000000000000088a00e02088c204000000000000000000) :=
  ⟨k 4 7 3 5 12 0x85e1ab5db25525a1f2b63da07515d8663a2fc6a1e62c6cabd365af7b11d66b1dd818e8bdceb156c133219e1685725e9739a5d18d494ace70f5bf62eb7a24ca745f921e536393342847316528f6ad53a7c630cc643f53be869de35d0dadee930e4bfda6a75d1f83851be86e305853adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x31004100080000000000000000000, 0x200000000000000000000080200e42008c204000000000000000000) :=
  ⟨k 4 4 3 4 8 0x31656d1eac6acd8752b68603638c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x200000031004000480000000000000000000, 0x200000000000000000000080200e42018c204000000000000000000) :=
  ⟨k 4 3 2 3 4 0x394d967c8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x200000031004020080000000000000000000, 0x200000000000000000000080200e42018c604000000000000000000) :=
  ⟨k 4 6 2 4 9 0x10af77ab392af774f1edc5ef44b186494b9c70f9c8c957b90f496abce1f3b4f8dd2e3793bf110b3e58c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x200000031004040080000000000000000000, 0x200000000000000000000080200e4201ac604000000000000000000) :=
  ⟨k 4 6 2 5 13 0x5b054c0af234070d1e158225e8fb0dcd3367c1b8d2e2575981b96cd35b55e710b16d8c0fdb40472292bf485625da977baa5818384e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x200000031004000080000000000000000000, 0x200000000000000000000080200e4201ec604000000000000000000) :=
  ⟨k 4 7 3 5 11 0xdadd791e75b44be52e09794d6f983f49135b9b96e65374def81a1c0ac4ba1ae7c0d6e50b1e89ac12c58ac7cd3d6996e59c4b048d7a2eafc806d362bd225cd25685a6df5b3af38e4a6f88fd0f372362a57905c8f93a315ca858fd52a0735d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x4000000031004000090000000000000000000, 0x200000000000000000020080200e42018c204000000000000000000) :=
  ⟨k 4 6 3 5 9 0x16b62bab1e8e3b3f5c6bb9779abc684495f4da265b27a1e458b287393a04d7799a2c1edd0dc279c3e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x31004000090000000000000000000, 0x200000000000000000420080200e42018c204000000000000000000) :=
  ⟨k 4 7 3 5 16 0x43ab4b75bb1c9dc4925f8db1fa771229f63d4eee585687c34312da7ccb69d725d2b905623f1b5b4eb7221a5faf65082b89a17bd373a0e354833053b9de7b53bd90c70381b87720539b928681e06098a61d6d55b458361d0bdeb5b8f139f97d0694c52ef23494c563372f737910c3a1a170368f61b1cf2a1c2b97398198d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x10000031004000080000000000000000000, 0x200000000000000000020080200e42018c214000000000000000000) :=
  ⟨k 4 7 4 5 13 0x10f13972a1e89d7f4e384f1e0cd121e5a58a91e134482e07aa0a435a3a6c769952abd86dc253c80288e56b0de996de3c19f678a5686d7a42ceb06e5a5c244d3e8729b0677cd1355be51dceb8180edfa1de3b8520ef7ce62bf501d94ef75f0608b1d8f53b880bc068f17525360b9920b8db6464766f5c0e89b66840d7be2ac78442e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x31004000080000000000000000000, 0x200000000000000000021080200e42018c214000000000000000000) :=
  ⟨k 4 5 4 4 8 0x2648f0a56e4878ff6537f38f23893ade8f2bbf1ee4e3154cf9571322ccf9daf91d709fe703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x2031044008000000000000000000000, 0x200000000000000000000000000e020084284000000000000000000) :=
  ⟨k 4 6 3 4 8 0x17971b4cc944fe4b4f82ae1f05cad21b87eadd615864f90aa5cf9d5f96e596d0c9f3bce5fc28663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0xa031004008000000000000000000000, 0x200000000000000000000000000e060084284000000000000000000) :=
  ⟨k 4 5 3 4 8 0x47b6af23915a2d11859af052a27a963fc8c76dd82163a76f3e70d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x2031004008000080000000000000000, 0x200000000000000000000000800e060084284000000000000000000) :=
  ⟨k 4 6 3 5 12 0x3526dcaf0cab335abdfa87b88fb6b12381b47bf509e769dee3cb65aa482e39b4cd70e742cdcb5496de1c5ea6866321b54f79ad16317aaeaca3a3c9a1d22dbfe6985c57cb1cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x2031004008000000000000000000000, 0x200000000000000000000000800e060084284080000000000000000) :=
  ⟨k 4 7 3 4 15 0x5474333de0b6f897f562b1cf564f1c3ac46b8522bed0dc19102b11a44f2c76983263b70556ab42faae1dcd62fea6c62e3cbad78835ef2e2f006d12eb91c17098aea4a25f93639cbb5e5256d97bab1b97853d0b77fcd72234a50e1d2dde751585e5de688a58b31cd101860152f31a4ee6bf36cb72a8f8d35f9d0daa3e56ec79dcd0661484a41635a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x31005008000000000000000000000, 0x200000000000000000000000200e020084284000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2aaab9677f2bde03579c8d194d13ab0e9ea3c5af0433d0eeb5201a8cbbd2b0501b9c13daf96e59ad160574af0b61b47061644eadd4a13d5d4b8b3cbbcb16e5e6653493b3b357ff3c59e650f2245714917d67493bee969856ab47bf902de1d57412b8af06c9d2877fa692c4fe975f4dbcb33d380dbad79f6528d54ae4230c916d592df69debcd1f96234ef4a11179aae3ba5a1b287158d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x80031004008000800000000000000000, 0x200000000000000000000000200e021084284000000000000000000) :=
  ⟨k 3 2 2 5 2 0x727c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x31004048000800000000000000000, 0x200000000000000000000008200e021084284000000000000000000) :=
  ⟨k 4 5 2 4 6 0x85a5deefa50af77d29df4b7597382e56fdf75c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x31004008000800000000000000000, 0x200000000000000000000008200e0210c4284000000000000000000) :=
  ⟨k 4 7 2 4 12 0x193aec94ecd55b9a9d7c4c76e4d6da14c537ab6ef3a60e5bdfcb87e1d79d292e3bc06ae469e9d79d670e7415f0985f13ecaf0b385f9705fa70ae695ed868fe0ce98b5ff7158944bbc3f076b54c5c97ef7f2e1707ae5ce44427bf098b3ac461b7a9d3c79735c9d2b98d795a99f25e663a27a608a8b695657b925f88c1a56194cf10f3adc1b68905f0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x31404008000000000000000000000, 0x200000000000000000000000200e021084284800000000000000000) :=
  ⟨k 4 7 4 5 12 0xd34eba936578d7fd41173ccb1f0771aa5d13957ae53de279717e1524b86de39ee6b85c2cf97ae357d5b64b9c34aef682a778e784637ce317be106d1aea37e1017b94ee0b72ca6b9cd324628ba9b6b178b74a72f31a63fd2a1fed5382566e5f2a57e54bc5d28c22feac25e40db377e164d0a1eebce06f5694c38623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x31004008000000000000000000000, 0x200000000000000000000000200e421084284800000000000000000) :=
  ⟨k 4 7 3 4 13 0x9744ff5178cdade8d372d1b6d2209e8bb57b8fafb6f6dadde66af967b3d1b0ed2c7fbe399a44fa78bd1519ba78fa18e0c698ef74e5b62b72c480c47caa93835c18d5a92f3e581bf7c1716e11c180d13fd2378ace6b8a186d83e806d9661b4ab0aa2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x2031044002000000000000000000000, 0x200000000000000000000000000e02008c284000000000000000000) :=
  ⟨k 4 2 2 2 2 0x8562⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0xa031004002000000000000000000000, 0x200000000000000000000000000e06008c284000000000000000000) :=
  ⟨k 4 6 3 5 10 0x78d7bcc9c59932fa94dbb5d5604d4b92f4eeec5aaaad0a76b4467b6af82d4d9e0a7444da4417d81846035f6ed323e88e4604d2bc4b97902343bb1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x2031004002000000000000000000000, 0x200000000000000000000000800e06008c284000000000000000000) :=
  ⟨k 4 7 3 4 15 0x4489d102ee90ee24466e4eb8e7a09b642374746044acc30dc0ea33acee07c9325e04d1237d64b562cfcb6245a37ba5198112f62f21242ef2e5e40df6465e8ae5f0604dc6299187ae08f03be7e074b7e21d2e97260b447b4dc7a372dd6d676c3fe5b1397cbdcf52e969449913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x31804002000000000000000000000, 0x200000000000000000000000200e02008c284000000000000000000) :=
  ⟨k 4 6 3 5 8 0x4a7df08b6a2558274aec7a5dd0f1034f736daaf4bd336434e0b12fd2c1560f37d136c8720fb97be36bdeecc2a4bc6af3d06988d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x831004002010000000000000000000, 0x200000000000000000000000200e82008c284000000000000000000) :=
  ⟨k 4 6 2 5 12 0x535de47cdb229b6057577904bb2ddca4bbbe4d3678d75cdc9a6d6a21bf5d36e0cb9a16fb6d5c6e159ef925de53ae780465919ae3d29ae897157bb20b1ad49718b819ad9e9b4b8210bd2ec3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x831004002000000000000000000000, 0x200000000000000000000000200e82008c294000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2da5b519cd0cd9ca17b358bd96f5cad13c281a1769f741a2344dba10174ae7320b689e2bb0a415aa5c20dfce53821b77157b01b05f9757db511c10d36a6a961026f2501c0d5cb8e0416e9abc585342915d922d73c73f2d8b35a040a35aa5d266ad369b55d4dda73faf55564bb05a5c2f492b4fb39a05c2ae99b311d2495cf24363d705cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x80031004002000000000000000000000, 0x200000000000000000000000280e82008c284000000000000000000) :=
  ⟨k 4 6 3 4 11 0x4a8b5cd2bf6c9d53632ef69ae634db2e742d3f32ec93ebbc5f0a35b24bbe9216b41a6d4db287b0ae4a5a98e25e5a5d118b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x10008031004002000000000000000000000, 0x200000000000000000000008280e82008c284000000000000000000) :=
  ⟨k 4 6 3 4 10 0x156e51f2f7b0adde3b58cd64d5e8d961ccc6e97bc66bb394ed76b79d8e78523b9acd1a725803ba647340e744ebfbfca7fb971a64f948f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x8031004002000000000000000000000, 0x200000000000000000001008280e82008c284000000000000000000) :=
  ⟨k 4 7 3 4 12 0x6b62fa24ad4e514b75a2577972fa5b019a734bb8134be73a5b534da997ca2d726b4ff26116973aad39a67d22009a5fa46cdc0976b53227cb364ddfc06b536ca5e60d37845a6e2888b4ce9573659a6669796a78b52fa241755fad177192edb2147dba58836723b2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x31004002008000000000000000000, 0x200000000000000000000008a80e82008c284000000000000000000) :=
  ⟨k 4 6 4 5 9 0x2359224e9fb1ddf9a5d29a59aa3a5d29a7a73aad7235e2bfcd4600d92e8b4b42d16cd3162df6e924639d13da907ccd9a634cafb0b70740a6ed269b1696e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0xb1004002000000000000000000000, 0x200000000000000000000008a80e82008c28c000000000000000000) :=
  ⟨k 4 7 3 5 11 0xa5a06a2b45a57253b89311b242f7db45f122d62a1a16aaaaf78d3a3dc76364fc239c66a135712d2f7b72b4a0d709a0c5494ef84c41bed7ac5896e4d16a7719b4fd124e7094e03e366233e48f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x31004002000000000000000000000, 0x200000000000000000000008a88e82008c28c000000000000000000) :=
  ⟨k 4 7 5 4 12 0x6ad91aeafbebd5f2b92efe8e361a279ac569cf40cd72f88ded7237aae53c78b2b4e7a255a68dee7a1f13260f3a75ccd68cd1ad7395c139dea86b718df68fc437d5f728e34e6d3746231a7299390db3d382712cc6b9a270b17b5782f48713bd5ff40d7ac19b2c72e035d25cd0bcad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x31004800100000000000000000000, 0x200000000000000000000000000e02008e284000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1da9c21ecdfa345c0001869f2687e87269943ec82f707411fa443656bd6ee94798ed027eb0b5cc1843d7a118b08884a34b75bfc4f8b4b980c4b556cfd4203118ede5a025c3e5e8e6b2ac36d2b97d182e5eeb91be42e30c1364846803b51a39e159cd4ee95b011cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x31004820000000000000000000000, 0x200000000000000000000000000e02008e384000000000000000000) :=
  ⟨k 4 7 3 5 16 0xf5d0db6478b94d3eda8dd39494ae8a14be06d0ed345f96b206c3578d12ba56e70ed51603908586da5a4f10068596df609747f3706b4e655b6d420a1af4b69ff6390f0bca92b8553b5c69ab1b990d4bd158b8d30745c2e5e59e58bd2d421a7431186d11f7a2dabc68acce9aa52f8545eae9c566e5c0da188dfbd33e4acce9b0f1238af68ba5b94c586d83fef61c0c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x31004800000000000000000000000, 0x200000000000000000000000000e0200ae384000000000000000000) :=
  ⟨k 4 7 4 4 11 0x10aed23d2b99b5b749d66c9c56d5ef26dd160b1a45a546deeab98674bb518265b9e46b700564335b028514962325abdcfe5a41daac865cf7284a96a151b345c1a23ae22a14cdcae0306268b74c2bb8f6eab99a222b4ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x31004020008800000000000000000, 0x200000000000000000000000000e02088e284000000000000000000) :=
  ⟨k 4 5 2 4 10 0x69aab61a6cbe67ac72970ff5b4c368b346683538bcc3f0a2c16068584⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x31004020008000000000000000000, 0x200000000000000000000000000e02088e284800000000000000000) :=
  ⟨k 4 7 3 5 12 0x26d4e172af6db236cb7af927cc06e9d36dd6bce398a336d925b6d4664ae4f7af346d4f17d3f51ce93877ac1659e2bf74ce8d0b19bc772b6734eb7ba7d2d0e968328b4c89329e82d4e78a24daba5edb87fa2e29e1ca7a3ff4c8f351b0a77b222e53a36af874a47d91b6927d3847d90d6c96348b627258e5522dc66c9783da467295e68dcbc45f0cd4eebc83c164f62f49b940c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0xb1004020000800000000000000000, 0x200000000000000000000000000e02088e28c000000000000000000) :=
  ⟨k 4 6 2 5 9 0x52c5d9294d1b26388cdd24159458370cd123bead1027a513990d13f0ad9af34b0db87e2db7fc9337fca3312cf96503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0xb1004020010000000000000000000, 0x200000000000000000000000000e02088e28c800000000000000000) :=
  ⟨k 4 7 3 5 14 0x44d6bc4f5c15ad7f26b989c6b04b72a5cf16f4ff1bfa5046d7e33e50529a4c73b374babf16d5e44158e6a9641a6d5e28d49697ae68cd15536962e2ddd88785695ab15327a550f9680d3e1a39db15d1351bd0b92c36c515815d3f5af95b5fe15f7d60d75bdd6317a5f0a2fc6a66af8a624d2e2f8f6c571ffe276486f4cc53d275ccd68b4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0xb1004020000000000000000000000, 0x200000000000000000000000000e02088e29c800000000000000000) :=
  ⟨k 4 6 3 4 11 0xa5d3a1f6bd0be008ec7a17a5f42072fad1e23adec140d8be00361ad7e813cd32515a031fea7216b8239a694c322b74bbed8a7493e0d75cdf6fe72a6bf06221b2cd15a69cc98d5c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x31004020000000000000000000000, 0x200000000000000000000000008e02088e28c000000000000000000) :=
  ⟨k 4 7 3 5 16 0x1e6e6e73062af1e7c81d2c0e3c7385fd5cbe8819377496e5e779d38e60765ba78f4580f56af2183d97296ae47859af091070dae58670a8b0c9f38e64ba721ba2008d0ac3a3c2dba437f06ac1ba3c9b2fa48ce074596dd262f4ac5dcf91ac5f3905f0c56f9207273e625b25a9cd1b6e1e9463da8071e3274743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x3100c000100000000000000000000, 0x200000000000000000000000000e0208ae284000000000000000000) :=
  ⟨k 4 5 3 5 9 0x2d22726e19c2e190f44f209be15ad1f8791ae5ed294f0fb435f2b92413312d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x3100c000400000000000000000000, 0x200000000000000000000000000e0208ae384000000000000000000) :=
  ⟨k 4 7 3 5 15 0xe946e276cae5cb887adb2b922eb88cd0b35b2b6eb7e62b65719c2d66e458a48f45b21374ac66e374715b8d4675923eb8272da5b7a9f0c66c39570c34773f015cbb80270445d72ebb54a6d4c56b7032fc42dae960137e526e87ba5f9b17831caa5f8c5f166b45b6d1672b17c186030db878a25d2fc856941b78ba27230cb0467aa648b42c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x3100c000000000000000000000000, 0x200000000000000000000000000e0208ae784000000000000000000) :=
  ⟨k 4 5 4 4 8 0x1326b5af219156d36111863362f9bd808cf3a76a09d29bf7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x31006000000000000000000000000, 0x200000000000000000000000000e0288ae284000000000000000000) :=
  ⟨k 4 7 2 5 11 0x326970af2391761cb40e2795e4a278d6c358e3df8f81c3550392f012c16f1e2b659c73a2e9938ec395a45e03044e8c3865cc86b360fc58e49cab19a0439b45f0d3689c66f1d87034acf9da8e799f5e09d3c720eb3413033a71e68c3acf53ed6190c46fcc56c1d19bc7957a920f1cdfbd13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x31004600000000000000000000000, 0x200000000000000000000000000e02a8ae284000000000000000000) :=
  ⟨k 4 2 2 4 2 0x937⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x4000031004200000000000000000000000, 0x200000000000000000000000000e02acae284000000000000000000) :=
  ⟨k 4 3 3 3 5 0xb97c3c864e1cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x831004200000000000000000000000, 0x200000000000000000000400000e02acae284000000000000000000) :=
  ⟨k 4 6 2 5 12 0x1a5805e945dc409e09c2ee5e41378bd12a054bd486b12faba2e91e9f1374491fc98b8bd79e912f96d77c1a6a37e12b99a917ed5d9b578311c2a46ce921782a9370d5d12c5b0f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x31004200000000000000000000000, 0x200000000000000000000400080e02acae284000000000000000000) :=
  ⟨k 4 7 3 5 15 0x5ce1ec96a51cb991da6a566ba5e2d7e397c5ee51e8c13f4787a65cbf576b456b4437b8522633c3f1eac46474db491a9a787f562e1e7cbfe8de29eacd70b11896d4d2d6689e2ddabe29cb89fd5b65ab8961695e0da688a3c8e8b52b84b13534bc3b4d11a4e361bed63e8c3fa916a6dc3bed61e1fd47c2e7a5b270fea4ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x31004000000000000000000000000, 0x200000000000000000000000000e02aaae284000000000000000000) :=
  ⟨k 4 4 3 5 5 0x73a792e9eab44f0bea⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x4000000031000c00200004000000000000000, 0x200000000000000000000000000e024084004000000000000000000) :=
  ⟨k 4 5 2 4 8 0x534ce41aa5a692ac82b34578ca7c5e1b3aa4adb6e5f759e94344d00cb1703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x40000000b1000400200004000000000000000, 0x200000000000000000000000000e024884004000000000000000000) :=
  ⟨k 4 7 2 5 16 0x81a4715422b3025bf64e84753157be1bacda68c42a5b5786b0ad124099424be1a238e678510a37a7542b6bfe674249f2b04a5e3493bf01ba115633db2f352759b88d74f9ab72202a818ab5e95df92a3f92b8851a0954a3f1c9893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x4000000031000400200004000000000000000, 0x200000000000000000000000008e024884004000000000000000000) :=
  ⟨k 4 6 2 4 12 0x21d00c424da4dc0205559a69f25fb51334668068b49264eeb51c2859f30cf1e4eca0dc878ce90b74820684cd325fc16506ca2b54684e1c265d8a0743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x4000000031000500200000000000000000000, 0x200000000000000000000000000e024084004004000000000000000) :=
  ⟨k 4 6 2 5 11 0x2cdd3b920eb485ceac424a895c93a3c1bcd327cdb72e689d2130ba182a17804b05d199292e33ea0e68664e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x4000000031000440200000100000000000000, 0x200000000000000000000000000e024184004004000000000000000) :=
  ⟨k 4 6 2 4 12 0x10d93d6742f3a4d7e9f3fa588e5ab355c613756024bba302faac1804129b87e99a32f431aee5f3503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x4000000031000400200000100000000000000, 0x200000000000000000000000000e0241c4004004000000000000000) :=
  ⟨k 4 7 2 4 12 0xbb55694937c4b66191ed6bd6bcc9d9317c616f2a33b231d2d1ac2dd21c63a5a63487e57b53657dd2743b1916d5566c817da2d9de9e0d59ad5dd0cf487ed4c4cc9e274b2ed9af3ace85f67b1076c2e1ec8c6596bd66d0e464ae44bfb1db32e7b36ce740b2765b1a331da84e399389ad78893c8da163b2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x4000000031000400200000000000000000000, 0x200000000000000000000000000e024184004004100000000000000) :=
  ⟨k 4 7 3 5 13 0x3b297b972b560b4394b5504a6637860b251c257b8edc232b6e7c4a72348fa5ce557be172a33f15ff31c85ded9c8e158ba8c7692d91e241606a39ac36e1e4b359d6f971a35b21b59ad9af70da17e17d965bcb579bede2709c398b03db82635db2d1c5fc13a8179932e67cce7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x4000008031000402000800000000000000000, 0x200000000000000000000000000e024084204000000000000000000) :=
  ⟨k 4 7 2 5 11 0xf6ed7525ad4bea9eb6541a3cce6bd556e3a9a3787046ad76676b5ebe5126122d120f359b37bd6e3848f236826a9d5f747af2b930099931482e57a9a5a25d6835b8f12095a6096bcf995d57e3baed6fdd81de498b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x4000008031000400000800000000000000000, 0x200000000000000000000000000e024086204000000000000000000) :=
  ⟨k 4 7 3 5 14 0x6525f98d62d2681c8567f9c2529c2d5ae635a04d9753b56098632ad3168ce8688d74b7f979900d28195ac66c2799c2a7c2cacc6084d22661067ccd6ead7d4abb1e90d86b17f341d8c26fae139d061342680cd50635a27f9a1325a95f96a2d4ab26cb5ef4a25f88d470a5ef483249972063c5108420ea8ed56bc9b6cf28c61783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x4000020031000408000800000000000000000, 0x200000000000000000000000800e024084204000000000000000000) :=
  ⟨k 4 6 3 5 14 0x1aeb9ec1deac91ae74e74a77a2d1bd59913cbeb372639d46eb7dbb359b0e6562b78759d0e173c60e16d5f469ab32fc4f71c793787758ab37d1f2dd0f7c2f8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x4000020031000600000800000000000000000, 0x200000000000000000000000800e02408c204000000000000000000) :=
  ⟨k 4 6 3 4 8 0x26e2596d66f29eba4b538541b49cac7f70a5bb219ed4a1942d12e15d28eb226eba1ce47d0ff82519faa371fdc508683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x4000020031000400000800000000000000000, 0x200000000000000000000000800e02428c204000000000000000000) :=
  ⟨k 4 7 3 5 18 0x75aa4a5a344a92dd5032be5eb0a4deeb84d2689d4865c27ce4a99f2d03f65eb767534efb3a00ae197afd749379908dd5285bb1270aa7653e7d7c3d5a214f37b53753ac2dc62a95ed337d2c263b2683c281a45ccb2ac52a73a8568a72ddb9fe68d771035aba930886a71bedd58f0593cac3219e1a5707ef9756fa2c70ae784dbf46b1211341a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x4008100031000400000800000000000000000, 0x200000000000000000000002800e024084204000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1b56a68f3b4d06ad5a6cf21e1309b69b2c469d641d03a9f12cb7b9917d5a2138a33ae869dff5f0626eb69b2dd7bb9d7a31ac13c910759922ad763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x4008000031000400000800000000000000000, 0x200000000000000000000012800e024084204000000000000000000) :=
  ⟨k 4 7 2 4 12 0x197002d466eb6582428eb520ede1a4d566caa93562f83706235182cd2f07b82a013bd675a28d6116b048f7a1b877acef99a8345e197e285fdcd468cc7265ca9fad8f40b99362c2c99a2d0ef2981264ccfd3536c765bf95d1ab2c6e6085b4a375df2b036eaeb79b5668f26f5b2a976da334b9b335da51fbefa326b7c8d6c79c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x4000000031200400000800000000000000000, 0x200000000000000000000802800e024084204000000000000000000) :=
  ⟨k 4 5 2 4 8 0x269d1f00bf0ddae37c248fcad5994d14e57c37cb5e89ae7dc867c34f6917b3ab3e1e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x40000000b1000400000800000000000000000, 0x200000000000000000000802800e224084204000000000000000000) :=
  ⟨k 4 6 3 5 9 0x25217bd4d1242f86616542db57fb5ef902fda6b58ad06e444386d5af170b2aca6ad1f0ef1da7c22c2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x4000000031000c00000800000000000000000, 0x200000000000000000000802808e224084204000000000000000000) :=
  ⟨k 4 6 2 4 11 0x8a35f4399037ece56caa34cb2afd56b653e6634f99786d40234cb2ac2690fc69340be272b957eb95d59c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x4000000031000400000800000000000000000, 0x200000000000000000000802808e224884204000000000000000000) :=
  ⟨k 4 7 3 4 10 0x3911bc726639a5ba30db84fc6cae4635172899f0d153a560931b4b5465cc538432fc67cd06b32d9c15849dbac07560ede19331dbea23dca93e5ba0723799608df85e57093394f4c80cf0bc3a32ad59e3b2cb69f1156eb7a11132db743e4533da7b616bb1499ae5e15a167b56b72ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x4000000031000c00000040000000000000000, 0x200000000000000000000000000e024084204800000000000000000) :=
  ⟨k 4 7 3 5 12 0x3534dc88e77a655d75cfeaeb77f2208d08f4ed5151af4c6b3a743a4d4672c369dfea9dd47ea1df088381a8d1392952eb24eb5e4b759659b88d4684f541c33bda27bae501a741e78d9ef5a0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x4000000031000c00000000000000000000000, 0x200000000000000000000000000e024084204840000000000000000) :=
  ⟨k 4 7 4 4 12 0x11aac41bb971bd3f884218b72bf1ca5ebc5087a6ef451c743f5539976507032cb97c5b697aed24588c2faadd2bd3e3a020923dad903bacd68fea95d2b140e9fbe341e075e8c5cefadb3b52f625263cca7a8722d79cd355b77f5ee549543a87aeafba08fb79b46d6a7e5a2107ab44e81ef0a19654ecb2bd77ad7980c6fa49f5bf1518d7506f7b2e47c46d866accbd3526bcc79c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x4000000031000400080040000000000000000, 0x200000000000000000000000000e024884204800000000000000000) :=
  ⟨k 4 7 3 5 12 0x314af07923c781fd1e2324b05a54cd9e0d1ef6ac7d1f859fa3c5c2694e131344f2a9cd19c362e5a29220d119c930ca28df874962ca3e35879a8ed20c3a1daa30391d3876497f57dd264525ccd73ea686843a1ad19d26cb09bd651d53d6616a531e72b8f0d88968ce0542146d29e28422645f268eeb83861884de69a4a3493931675bd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x4000000031000400480000000000000000000, 0x200000000000000000000000000e024884204840000000000000000) :=
  ⟨k 4 5 3 4 7 0x396d0c785978a7cfd60f0c4266c948de2ddc276b03a09b5f9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x4000000031010400080000000000000000000, 0x200000000000000000000000000e024884604840000000000000000) :=
  ⟨k 4 4 2 3 8 0x72daa9c880c14e299d7b917d19e81e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x4000000031000440080000000000000000000, 0x200000000000000000000000000e034884604840000000000000000) :=
  ⟨k 4 5 2 5 8 0x29335e56e80647a2534975a52bb57c359a4cc8f460f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x4000000031000400080001000000000000000, 0x200000000000000000000000000e0348c4604840000000000000000) :=
  ⟨k 4 7 3 5 11 0x14aa9a1f08021efe4929816f9167ac8bc5ddaf58fed5260147769346f7dabdf744cdb6c334e78b5efe5806a4cfd619daf13179bf13698570c7274c8b63cc36c2cd7b6728df25018f22dbd603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x4000000031000400080000000000000000000, 0x200000000000000000000000000e0348c4604841000000000000000) :=
  ⟨k 4 7 2 5 11 0x181d839517ba4d42eb2237da4bfcaedb5ef0e6f370b80d81bdf595e6635ef11b578320ec1def09a95e541746f5cd3255da35ca9c334266a0715a635ee2b496e9cd60734ca691601bd67580d1ed7b5e8a7639d044541e64b4cf019b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x4000020031000400800040000000000000000, 0x200000000000000000000000000e024884284800000000000000000) :=
  ⟨k 4 6 2 4 9 0x29375a156c310f8195c06b54b57e024e9687336fd3168b4870b499aa5469d253abe81ce846358a4050d8668f0f46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x40000000b1000400800040000000000000000, 0x200000000000000000000002000e024884284800000000000000000) :=
  ⟨k 4 5 2 5 10 0x15bc1ce8dda9a1296a4bf23c884de19e1e69b311d3f7abb9da847d82fd44a0826703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x4000000031000400800040000000000000000, 0x200000000000000000000002008e024884284800000000000000000) :=
  ⟨k 4 7 3 5 13 0x2ed2241dcb58bb6fb237504c32496663482f7d8a363d856a2d92f7d8a375914c9783c9688277d9999d73361ba2744cff6bde0334c74e495356fa91ec0669afb66b07f5866e419104ce09a3371828ad5fc5d79b49b8247f0c467ce3691ea348f13d24eac76e726789f1c6d94d89aa724193e66bcb649910eb81993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x4000000031000400800001000000000000000, 0x200000000000000000000000000e024884284840000000000000000) :=
  ⟨k 4 7 2 5 10 0x4b6b0352bc51e1a917debbaa1fadd40da99648f7abbc47cd7bd122d9f07996526b8c07c35da9c45a0b56b7a769f26f7c259b855d75911c339522f8ed4db5c42f83134e26dc3ef710b01e2fcd7afb3bb4f9e4c79aa48fe44a0f40188c1a9b87b3610de6775933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x4000000031000400800200000000000000000, 0x200000000000000000000000000e024884284841000000000000000) :=
  ⟨k 4 7 2 5 14 0x45ba901f029a4cf06f2d7bca935f0897e4428dea5284bf79a4cdef41a0b6199736678379a25f6a3370a2ee8981b41c701eb3ac94bb9276d2d4d2680c7fa01384cd8845f8c9ac4f493725f800fef9c6364988b1e67cd520c84e1d6bc526e74849b9d24b15a47953719b3454562f258109bb52cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x4000000031000400800000000000000000000, 0x200000000000000000000000000e024884284a41000000000000000) :=
  ⟨k 4 7 3 5 14 0x27d03b0dae60261280cf9a2d3ef57991ce54c8fc2ecc9fcdfb3032e6535f6edf84cc92bcc9523f08661321b0a1fb4d58d74391a878ad73b931c8f76a2d7e3069b46f62f23409e12cb21ae5ceb85ceb4dcb56bb489cbe0c54eb81bd6893da7503c6c8b4cdd88f5fa4799296fd16d9322eeb59b1b6f7f0dda994f403df7564de6b9e36c0d16bdf579d764e4cc936b371eef7e12d7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x4000000031000408000000000000000000000, 0x200000000000000000000000000e024884a84800000000000000000) :=
  ⟨k 4 7 3 5 14 0x72de1cb499965a99670bb5e6993996433a4bf66e271aeb563cc54461e6997371a3dcd854fb3c5ca6e115bd0feb96c3751a3587bc3386db42bc9f842678c0deb51a673e654bae16efbdb34c32c49a13332db694ff26e541c6b759d19eed637d2c0d89b6d86e4c1bd39bdef37c6a91be1b9306ba64fc6d5670af3d717c8cc7995268bcd56a37bedca49f76293323dec5f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x4000000031000402000000000000000000000, 0x200000000000000000000000000e02488ca84800000000000000000) :=
  ⟨k 4 7 4 5 15 0xe5b35ea4cda803d13b975e6e3498e74a70bdddce59014344acd3638e1260d823428678926644e12eb6efa297114ae7379f089da6b9a3c4deeb512e95e77e41305b14dc982d5e694c36993cfe90eec598c86af7c209ef3784e33052924e09bcd31d2e2769e545372eb34c57346f5c0e17002498eb469c472f0b746bcee9eb852dad5c98e3149ab500e0694dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x4000000031000400020000000000000000000, 0x200000000000000000000000000e02488ea84800000000000000000) :=
  ⟨k 4 7 3 5 13 0x7b5cbccd42cf695317157854fd70b42c56c310f319e614a90cfc213c1824fbe16099a3901c23d182924fbb93fae1472479f772663818aa2d12e1c2bc0e7b49bd092ed20b5635e3304e1e65a31c8e6864c2a60f1d888f99ad58849b43c5e6e09326b32fe0f9c0c89b8dc39b34e0486ee361be1e0729628601c1245fd197eb4a458824d96f370785833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x4000000031000400000000000000000000000, 0x200000000000000000000000000e02488eaa4800000000000000000) :=
  ⟨k 4 7 3 5 11 0x10b6180dc734ae019913300b5ee4066f7becb85a8ddc729464a40e53dda266f5d2403f3119248fcdae426f67f2d721378660cb2e5bd685d670403da39c182b960ba77240c0663c2e166f049b3e4bf3f9b7783742507accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0xc000031400400800000000000000000000, 0x200000000000000000400000000e024084004000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6913947c1bae26cb8344775c422c3cef3a82ea49cdf8966c5d64966f88f31197324e89ee926ca7c69c948c9b28cdda1ab4c2328dcde43d1397322e173242fb6f96216ff4073aa66f2a9dcb7e458a37ca5952cc9ea6b3fc5c6fb59f327ed53dcae37246270b416ae4845b526f5ca740bde764937d8d153f9284d5e8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x4000031400400800000000000000000000, 0x200000000000000000400800000e024084004000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3d528a3af5b4d568bfef3faaece4b6bb3c66d7f27e529e64d94ebda756b8a76b53f83d35da07f9cd37dd46c529685e5743dc98de1b598d14ed1042d02d00815a2e910f4125e0dc69a6dcf2dc7e1609f13cc99724d13cdc79c5f0b4743c16c2d9266cf2bfc42e659410d475e86c52d0b2cb178a4e6f5a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x4800031000400800040000000000000000, 0x200000000000000000400000000e424084004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x667fbe67e9e9e65e925f594c16c9053c7a9193a9ba7f37a492e0bc23a1fe706832ce9f87daaad16e57fabafd37ca9db75f22c9edd7cab88dd18f3924a6d36f1f04dac8681f3294c40d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x4000031001400800040000000000000000, 0x200000000000000000400080000e424084004000000000000000000) :=
  ⟨k 4 5 2 4 8 0xe549ae78a54b739d66a01a9cf4a3668957aca94972b6a42f3e44ccd1b4d8d743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x4000031000400800040000000000000000, 0x200000000000000000400080000e425084004000000000000000000) :=
  ⟨k 4 7 3 4 13 0xa17e907ba1f4903b10154b9271b416bd08c6bacc03a53d58ef93d5d16d76895a7b2af7c973e0b053b1cc8f13d36b0212749d5462fd26894ac79d25eb22ddff59bda769bd664671921f85e3dde98835a522656b9f4659b1a2b9cd88cca9b5de6e199a51a8db4ca6d175e9a9e4421438da64e13afc5ae511eef575d46e2389fb3a8ec13dad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x4000031001400800000000000000000000, 0x200000000000000000400000000e424084004040000000000000000) :=
  ⟨k 4 6 3 5 11 0xa6f64b88ce5327a9ef7aa973d19521653a7c784964368e7435bd654f66cde16caeba3ce39ab79a4e691195f51804d51adebb4b9cd9651cca8ccc39eac3106993b325a9f0c7ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x4000031000400a00000000000000000000, 0x200000000000000000400000000e425084004040000000000000000) :=
  ⟨k 4 6 3 4 11 0x429b7ee01f486a74e2f1e66d1ee006f86177320e7f5f76c5e3decfb5e926cb46cf4252e2fb49a6e6310868f3e982949035b2e635aa70f0cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x4000031000400800000000000000000000, 0x200000000000000000400000000e425084204040000000000000000) :=
  ⟨k 4 7 3 4 14 0xfcd6fdef84c7f41da8dec04dfce50319987314d88be4bfd711a41cfa03b74b667ecc0749d007e4c8ed202f9825dd146272932292034e4733205bc4e92074e52639995e6d9987315a3be54b620cadf628ea595ee426a17b5b376cfd3f671b6162b85e2d17bc0f636c971198570cf06b9ec80ec50c05a0b221995ea999fb30543d25af620dee309b65857c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x4000031000400200004000000000000000, 0x200000000000000000400000000e024084804000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3b5720df54734342723e5318ede3d4b55e98242848436db34a1d8d14c2a55251b00606be0299a19ec50df3e95e18c8783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x4000031000400200000100000000000000, 0x200000000000000000400000000e024084804004000000000000000) :=
  ⟨k 4 6 3 5 12 0xda5423a1dc8368a487e994f88f064930296242c3687252d95e7b30e18d1bdaa5abb673543ecf5794d49eaf57babedb3d8ecd62391b66535b79ad57a6a9c3a95b79aa1a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x4000031000400200000000000000000000, 0x200000000000000000400000000e024084804004100000000000000) :=
  ⟨k 4 7 4 5 12 0x2bedf4873a1d2d760702f1da94cc3d3c7010e395184fba40bf94063b42fa635609aee095ef97826cff97e73495cef9d0d152a26df7f18ce94af6236643149525ed42daa4b5c30e52925abb08a8590e47296a54ad50d29c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x4000031400c00000000000000000000000, 0x200000000000000000400000000e024084a04000000000000000000) :=
  ⟨k 4 6 3 5 10 0xcde4d071ccd73e0119df334128c4eebb48ac995749d3f2a7306c9b8f172be0d02341d262fba5e2d69364b91597149904643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x4000031000c00000000000000000000000, 0x200000000000000000400000000e424084a04000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1277d81c1aedffe1f18102bc56bee90e6535a8da2ec10cb8da8303e2f2911e5db9d1eb41a275dc875cd6c5aed038bf40e2790ccfd40f202b21b35a8dccb813d0ed3ea237a675b6de4b54578c8d6badaf5c1a1c9724e2ff451c96a2a737a6f5a0e76bde632a433⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x4000031000408000000000000000000000, 0x200000000000000000400000000e024884a04000000000000000000) :=
  ⟨k 4 7 4 4 15 0xa55cdd6db361bacc5fc4592255333bbedf17b99fe9fb30a9daf7a506fa3fd24dd17fdb6c37e13db8a873a1d25ef4a15308f4c36fd63ce19da8ad3e2ad8a96d6eb5e70f525963cd6ebac429bbcdecef3a1cd99c4d0da3795649d82e1b7d9f0c72c5db3a1829d7d7659bdb286239186d4a3d7557afae76fb12bb37a1b5379b87957a74b4bf5c8cc4d372⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x4000031400400080000000000000000000, 0x200000000000000000400000000e02488ca04000000000000000000) :=
  ⟨k 4 5 3 4 10 0x5bcb5ebfcc961dc117eb57f70e4f4fd56b9502a1ea5fab8e87f5c9e1cae11ef3043⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x4000031000400080000000000000000000, 0x200000000000000000400000000e42488ca04000000000000000000) :=
  ⟨k 4 7 3 4 10 0x2d0e72dd624f867d82a1cc79db35c91fe82badebde63e9eb6dfdbc1006c582de57be480076ed38876ed7e2f663ced9d66b7ae523ac83079857c3e5b3b4d924e9261288b15c70a83cf96d2dc23d3a4db7a1bd70ce9251d1ac3ce92f5fae0dc22377bf89dd74288b2ae1683216913f521b931749d027723cd0670bf5f0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x4000031000402000000000000000000000, 0x200000000000000000400000000e02488ca84000000000000000000) :=
  ⟨k 4 6 3 4 9 0x9b95debbd56dbad5f9abd1e468b2773ca746f1250d5553439a7837204a1e842da37a0d0268a1c9a4e3d359a37d0e19913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x4000031000400000000000000000000000, 0x200000000000000000400000000e02488ea84000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2b2ab6821edb780f7c669e0d5323a2ec5f6c0e113724a78a6de6f857db1588fa79a0cdeb51b61db6ecce4c3362018e6f3e6bc791735a3f534d29d67d4888e0ccafb8ba30085c8ccb441995d66f9cfac76fdf27e4b574a78fdf27e5b6dd298f32a71cd56a1779b79dbe63de46e40b526c339a09e1687f58379ad7b6d1ef237249a37a3173c3c1c73acdd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x20031000500200000000000000000000, 0x200000000000000000400400000e024084004000000000000000000) :=
  ⟨k 4 5 2 4 10 0x19682a9583cd526b32ecb6cec58735c8df4358bb6f0b669c3a74185a9384c2e5eacd8a19f0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x31000500200000000000000000000, 0x200000000000000000400402000e024084004000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb98ee64db63b997a4c9d9b6df3c31269939212603f4b1fe0e982f118fa6f0df28a3a339c36ccb98570ae4b6f5b41bdb741c59d4a9978549c3307d936785c4dc2e3e8699323ef108f4dedb61dfceecad5390e2e132635ba4bcd0be98d5928355e2c66cc0a325b047f7ce3311c139ad36ca8321303d18cd25aadc5499857c583c4a7061b386ef9a878b4552e058d73e30fd3cd60c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x31400508000000000000000000000, 0x200000000000000000400400000e024084204000000000000000000) :=
  ⟨k 4 5 2 4 9 0x7a52b9d366e9b5ef94a429b38bd46f98bca8493224da6651ddbce904c8f78c119859a47fc62b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x31400500000000000000000000000, 0x200000000000000000400400000e02408c204000000000000000000) :=
  ⟨k 4 7 3 4 12 0x18a9fa7c1ca759844ef46397facb2e5c8fa238bec6444352e75dae762c2817a06ce9de2b739d236d5ecde2a073592a91386cecc0affa2dd7c57fc1c66c8ad28e4f26e873ed5a41223fa6fe3b1da91e3075c2d25d0e3e04921d0f57c847d0366235192e77758ac548b85f3dac338515c76752c93b40eed37b3d93f586713a19a6065953f0f4847d95059a3f29d6c58519683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x31000d00000040000000000000000, 0x200000000000000000400400000e424084204000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1697bd4fc911ae4eaab24a9c2b054f69363d713405d6a34cf2ca8ee846848678a2733cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x31000502000040000000000000000, 0x200000000000000000400400000e424884204000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1634d235fd12b93df5901d568fd4170add6b28dcb7ed9ba4e6e342636a05d9be6d73d046644e92cc52c464369ba9dc9c6d0a6140e19da442cd7beaf81933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x31000500000040000000000000000, 0x200000000000000000400400000e424886204000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2b6a8288ed936697011dd143bb0cf0b1183c23b96788c8470a23984a65d64a9dd7f5a3414fc1a77204774e27066b9c74f8cc18ad5db14aae07f5a53b1a65fc5b746faa5e662d73f95a6d5378562f0946e260ba330e6e3e1a9c273f10138674926f4962de6b16d62b70ef5d6f4439d130cd12c580db391a9bf8baffb38755e251e6e04db24c620ed69d22d19d2d2dfae447a396056a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x40031000500400000000000000000000, 0x200000000000000000400400000e424084204040000000000000000) :=
  ⟨k 4 4 2 4 8 0x7a9b332cdc76f9c88e466e35aed66ea702603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x40040031000500000000000000000000000, 0x200000000000000000400400000e424084604040000000000000000) :=
  ⟨k 4 6 4 3 9 0x2d3a45fddb9de2b756c916fe961b47eb42306fc5a8c514a09c5ef5634e749754a4565c757a0d6eb3b17b64c88b6eb17fd382603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x40031000500000000000000000000000, 0x200000000000000000404400000e424084604040000000000000000) :=
  ⟨k 4 7 4 5 12 0x95b4def99dff207827ebc4bcc39be66b6704c4a6621ae99e3dc5a6de6057d38cd18358ae8f32f48cb18ed463a813cce8f769a99ef5a32c603826ccd128c2e52d53da71c6fe061bc08038e7e34330523865a2a77bccb89b8d4629c1bae938742508e72b4975d01d8865de6d99873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x31000500000000000000000000000, 0x200000000000000000400404000e424084204040000000000000000) :=
  ⟨k 4 7 3 5 11 0x3b616e96ac5c85f24b93a0d6e34222b654e2209f12b2c6cae5df2232276b05f09d4883784d4258c39d0c18eec7f2b1fececba9dcd4076cca6f87573c73d5ae70660b616b131393f1e2337fa2335ae86e311203f5bced52398f3118737513832d75719a3139daa9c880ca4ad63cc2b2660b4062d05be1a993667ecd1e6f279278b4e8c0600d13cddb6e8d948be8cc79857c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x100031000400200004000000000000000, 0x200000000000000000400400000e024184004000000000000000000) :=
  ⟨k 4 7 2 5 15 0x2b0b547e93ee843260764d37db274a217f4da7656998f33e62a399a653b4e9f7159af04cb9e0eab75caba1e759aa4b70dea731e933dd64e69b487f34a71ca774a624c6692fd4e60478305b5fdd58d3629d4b3263b52b8e54a4684d558b0acb3858aa83eea939a17990fba8d4b158183046811e8ea9436f2ce9faa753c9817d50106bc1a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x100031000400200000100000000000000, 0x200000000000000000400400000e024184004004000000000000000) :=
  ⟨k 4 7 3 5 11 0x10a2432bb79beb8d62e6f9fdb85893ea31afc56158d745995fbcdf5c6ba51f59ad788319d2d98d76dbc730e68a74b3da7546ea35fc2dea6196db9ac6bb17d9f7a835d24d61b16f17d6766b0ad545699c8e648e76dd9ac398e49317239436eb76df55a5bf4be656a1bf4badc73b3ef533b4562ceabfdaa90a9183cdc1b271cd1400b761b61b8ad499f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x100031000400200000000004000000000, 0x200000000000000000400400000e024184004004100000000000000) :=
  ⟨k 4 6 3 5 11 0x96d06a86e0e32a4280f7cb998e69bed84ce742e6641cf13a51b4c59d28d96ade9aaead8cc08c56ce430ac16c83697247293383129e16d98e1f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x100031000400200000000000000000000, 0x200000000000000000400400000e024184004004100004000000000) :=
  ⟨k 4 7 4 5 14 0xb6e84a003a51d54865dd161b3980bfe9af3d5b87b2055a3aa39091a530b21efd795faec41ad8af4737d30a09c9cbb9f334e9e47d707ebb13a6c8cf9a8d560be11c681e69a0d9a1f324e8d635c8f8a5d5d9c3309c1355b8fdd2d6d86e16a9e5374dd9b10b30aea3626a3581cc8c5bd510e2b454a28baebe54612eb616c6b6e36af848733ee0b51de1a24c8767b7235d681a8cd68704e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x100031000c00000040000000000000000, 0x200000000000000000400400000e024184204000000000000000000) :=
  ⟨k 4 6 4 5 10 0xc883639236b3006d94eee76cc0cb2233aedba1df8220e16b8d8261dc960bd314f55853168e668e273ad1e2ecdc166f248ad46d941c3301a740cbcdc2d8d7e49bd21cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x100031400c00000000000000000000000, 0x200000000000000000400400000e024184204040000000000000000) :=
  ⟨k 4 7 3 5 12 0x3db25ccfa45177e64e903d731b959546da6f0ce86991d9d0dbcd25d86b8d16f4cc799702b8ac9538e5ed497e6c11a275eed41bd659462f1e66af5d6dadb5c29dc81e2d7693583b82a9263c41af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x100031000c00000000000000000000000, 0x200000000000000000400400000e424184204040000000000000000) :=
  ⟨k 4 7 3 5 11 0xc5781b6282f3e20d14cbc5a8a83599f7772826db5ef320e7637d4c0733c89c80572362d94c994cbb3996232d99c13c5a9c13fd39cab00561941ea2732c39fa81c1127d97bc39b378db9d82b51c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x100031400408000000000000000000000, 0x200000000000000000400400000e024984204000000000000000000) :=
  ⟨k 4 6 3 5 11 0x591a81841ef2b6154694754a48cb9a3d5c334cc7b9a681a3d305e0e94f6697344091c56bc⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x100031400420000000000000000000000, 0x200000000000000000400400000e02498c204000000000000000000) :=
  ⟨k 4 5 2 4 8 0x463874caca1591e7dceb09829edc083c66b3646bd7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x100031400400800000000000000000000, 0x200000000000000000400400000e0249ac204000000000000000000) :=
  ⟨k 4 7 2 5 14 0xf4da5ebc485ec48b544343ec98af3539d8fc3224dc67584e1ba8a54c9ee833cde2b3a12604ea3bf5f47a973d91e6b9c79c73eca7705a85c2e2e9468b29beed0bc8b62604e105b17bd0570cc2751d8bc8f07825333d188c112fea9411b5a31cdbc5bc578aa34078a071e689733e7b37d609c97a5919d6cb68703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x100031400400000000000000000000000, 0x200000000000000000400400000e0249aca04000000000000000000) :=
  ⟨k 4 6 2 5 12 0x630c5f810b4221c5387ada1992705eafccb1703723acf6a1e4a84d0e1b406cde854321a05f0f6a048188cf9f475c8e14098755aa5c6dd9b57b141790d5d03bc66fd1d1f381b9253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x100031000400000040000000000000000, 0x200000000000000000400400000e424984204000000000000000000) :=
  ⟨k 4 7 3 5 13 0x71acdd13b54ce169bbb18b82f8559549ed22e8481b6746838db1ce9fb1b5e9fa4f99d66bf97a0131ce8d96d7f5568d7b5e644b8320bc33f4c173efc3ecb17033a28eabe1aa70671d121c25c999522547b4837eb05c8b19b106b8da45a30ad15881ddca027d990297628e36d5e644a682060b6dbee34ef66775f51a64dc6c1362dc6bd58d7bef3accca3106e19873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x140031000400400000000000000000000, 0x200000000000000000400400000e424984204040000000000000000) :=
  ⟨k 4 6 2 4 12 0x41a0a459ef666e36d96dfc2d241affa9b0ef21eb930821ef2e28cb2f78510b0633301bac906bf899e5c66723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x140031000400000000000000000000000, 0x200000000000000000400400000e424984604040000000000000000) :=
  ⟨k 4 7 3 5 13 0x51aa5ea8549692b5621eb09a80062b23f51c897ee40c66e13d18897d253ba91301d685a00689ad0feaf30cdba72366704dc6977f582ecb9ced982a75a1e6075cf05d499973e6d3bc09dd310e82653f137aed4086597199873b565acfed3472ba731b05e2b1ac08c46cc9d399dc86d67f688b7c96a7a1e0d6cebc2eeed7be09a8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x400000100031000400000800000000000000000, 0x200000000000000000400404000e424984204040000000000000000) :=
  ⟨k 4 6 3 4 9 0x3168373da24c2fc498b0fcb32ba5a05cef12e61d9035a45b3cead512a3aa08d06ad2b7b4c1ad6a8729a04345fad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x100031000400000800000000000000000, 0x200000000000000040400404000e424984204040000000000000000) :=
  ⟨k 4 7 3 5 12 0xe4268f0ab3ee29d63f0b14c1ccbaa6b7f5912604e97d2674a3e6cb56f220330b2ac76b3396e57dd48bb9b9616c5a93358db6cc468b7badc7652ac7b9f3aac72544b6178e5574c8be9b63d52e04c55cbad70c52e7b49d6c5a8c96e0dee71f066a7588f7354ec933e055f5ee6c3f9db550bb265eb489cbec3ac3589cb06baae1f26b2359567cd1ba59e39c1d0d7190c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x900031000400000000000000000000000, 0x200000000000000000400404000e424984204840000000000000000) :=
  ⟨k 4 6 2 4 13 0x1c94ae0a8cfbbae16eac5c53dcb1f80dc11424ca885af46fd1142321a7cd08036cfd04ea7410ab5c2274a203e63cc2b65a8ac7bb00769db5fe1ec82ff1a95f96a8c5b85748fa6f75b3e63ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x102031000400000000000000000000000, 0x200000000000000000400484000e424984204840000000000000000) :=
  ⟨k 4 7 3 5 13 0x114c764c251668b3c6604ecf65398046b3a3cc01e44f646263581089acd0c9f772e633a72f72246aaee89622acc99702073ec9f2ab227594ae3363b8f73ee6372703ecc1f927b4c6f49ceb3a2cf516566818f341b28387d966c7bc19e289c2f1daa5d0ff5010b13e665604cd5b204c54399edaae06a3f54a2cd1e7a93e40d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x100031000400000000000000000000000, 0x200000000000000000400484200e424984204840000000000000000) :=
  ⟨k 4 6 3 5 10 0x84c27bbf2439c0dcbd4d8840664b599ef30f5d070ae7cae67f9d659b9d715031dbdddcb0f148561c71a8c56c6c1e3999077c250d14969970e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x100000031400400000100000000000000000, 0x200000000000000000400410000e024184004000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1cb1c3382b91d7aa8798c2faa35d825ba7e1b5c6a8683c5ca6fec9375272609a3b96171a4e6e741ab5d96a92864c73d93c448897188f96a0dbee19dc2e6cd4b26216a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x140000031000400000100000000000000000, 0x200000000000000000400410000e424184004000000000000000000) :=
  ⟨k 4 6 2 5 8 0xba7baa9654cae1cf7552f86cae7e18b6b8c6f0e36daeddb74dc6a331ae1e993344b9ca6f0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x400100000031000400000100000000000000000, 0x200000000000000000404410000e424184004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2b5ba92875ab66cb85a269361c6cb68bb5bb81bd097eb9ae927435f4420ee4039553e0dfa3ac136483d5f7a9a5b33b635304b101349f35bf51a3ce4f35432af146ec465ae754e06a1c978e2359aa9de8eb43ba233da7097639d4a066a6a34a72135db30809933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x100000031000400000100000000000000000, 0x200000000000000040404410000e424184004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x72dbfcdbf1ff337a2d6283aadb4f933827e3783b20e4a4cfd9d578c6dc445d6945ac56b120e96b57a5ac5fb735826ccec6d9329120363d138c8f26e531326785a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x40031000400800100000000000000000, 0x200000000000000000410410000e024184004000000000000000000) :=
  ⟨k 4 7 4 5 12 0x51be5dd975edba8bc307158bdaad06e5ce756bb5aed66fe4fb2a58d68cff3b984ad7ca1af28e3a9a34e7aaf52e7daf098384cdd174ba487373c26cfe23f90e784a96758e5cf4351a95b5e8f54569d68c548d7e568d7ceb46573b1afb7c9bd32b73eacd78ac09da831482421fc6d5db4199a332c88f668dfd6bb5524e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x40031000400000100000000000000000, 0x200000000000000000410410000e024184804000000000000000000) :=
  ⟨k 4 7 4 4 12 0x12b4e809858b42f45522d1c7b5943b409d9eed66bbb359b85a7ae12d41a72c429175ac0813961ab7a709b6f9b2d6b176db74b6fa331af339b6cff74de804f096364e77836bf2da9cccbe5b7dc7fa6cd07631182f67086f22709d3a0ec4ad9af3505f38ecf96d8da7a743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x31400400000100000000000000000, 0x200000000000000000410414000e024184004000000000000000000) :=
  ⟨k 4 6 3 4 12 0x63a7c0a7a1ff46792d8e18e140894d953c98e70aea9460a6cc5282909e9f0883b526e9405f1d19d78a56275d289d0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x31000400000100000000000000000, 0x200000000000000000410414000e424184004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x8dd1aaebaca18d604c6c6f9c757b9b3782785d40acc2d49dd752b45ba950752b529588df154fc32abadba9d3539aca3b27d93b3b1ca4c62eab94babaed7d67f3865587d2ed6d6905676b5587e1b968a106baa7729198d1bd4e89d6d4d950965c352feabfaac59ab794d23c6b411471b66fc2cc9c77dd6ae35a08a7b2f16d9fde8e7b55229675e2b164cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x100000031400400000000004000000000000, 0x200000000000000000400410000e024184004100000000000000000) :=
  ⟨k 4 5 2 5 8 0x6da7dcc2dfe9aaf4c52930e4d253456ad6b9675a2dafeb53694b19bc3b51629286a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x100000031000400000040004000000000000, 0x200000000000000000400410000e424184004100000000000000000) :=
  ⟨k 4 6 3 5 9 0x2ad3bf568693345ac5a8fb295e0ed5d52d5f6899de6d5528d5ca8f99678ec584ed76b9254a4c8a4916a3e1ae51b873d8a762eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x100000031000400000000004000000000000, 0x200000000000000000400410000e424184004140000000000000000) :=
  ⟨k 4 7 2 4 11 0x7354bc265b87315cef8acb315c296ea4f576fa6426598732670996e0b713f95e132cfd9f2d17794f9cb3aaf874952eaa4c55b79b2eebb40e4cc2c39a23dc53f17c73d9b654f2b54f87980e70946ea4e09b16b34fbade0c714962c9bd2dc4e570921b6d43f69fcca1ae86737696bf9da3c1dd432043519a0a8a352ed7b3c9daee359a04e06ea77c1d15183d2ebfb6ba457b539052c39b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x100000031400400000004000000000000000, 0x200000000000000000400410000e024184004100004000000000000) :=
  ⟨k 4 7 3 5 12 0xe5b3f299f56c605e38752724a7cbf5c72d78add6eceab935bdc6fd0ddbea9f7166ab42b1e7d34ab99c5baad80ad19a0e113dae5137e1daf5c650b2cfa2dd21f9a7da87dfe979bc49b385aec2b52c1b4fe50b286a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x140000031000400000004000000000000000, 0x200000000000000000400410000e424184004100004000000000000) :=
  ⟨k 4 6 3 5 10 0x1c35a98902ca8368670907c7b5e8dee3e2c36dd7c3dad56634e58a596ff22835c3beedae71933da8caa9110ac1f311a4dec7a6ded7f2dc98059ed6a6ca35a8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x500000031000400000004000000000000000, 0x200000000000000000404410000e424184004100004000000000000) :=
  ⟨k 4 7 4 4 12 0xe6b52085b4468f7b4ffa6a9bb783f0f268974af076a72b94ba02ec1f3d9a55e5bd4dcda4bb7212d5349a0502d76ecc5681ed476fb35a85496795b15ae5835c9c76a40ec596f6692a2dc4d54f88975a6466b92a704e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x100000031000400000004000000000000000, 0x200000000000000000444410000e424184004100004000000000000) :=
  ⟨k 4 6 3 4 11 0x93b2994ff58e575202ce69562b196a69360982078a933b5caacb962a301f5cceb2a7d936a67ccafa149392758924c97449c5640165ce150a7ab283538553b570246785a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x140000031000400000000000000000000000, 0x200000000000000000400410000e024184004104004000000000000) :=
  ⟨k 4 6 4 4 10 0x1b6db8b073a5f91608de98ad93f2d8bd29f2a77ea49c0b048327308cd06cb633e765db0eb17465e6f96a9fa5c2d76f946e49da1b25a322bce7c34e6de7feb9f1198921ff7736456a58e74b166a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x100000031400400000000000000000000000, 0x200000000000000000404410000e024184004104004000000000000) :=
  ⟨k 4 7 2 5 10 0x3aade793eeacc46f1c73e9cef6d946e3266cb93408a44a760820d7194a352c9680d42e26a1e241660bc04e84f4c143d9cab94ee36a1a1cd16a9371b0dcae8639bcfcad3e64156a5361b25873dae598f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x100000031000440000000000000000000000, 0x200000000000000000404410000e424184004104004000000000000) :=
  ⟨k 4 6 3 4 12 0x35454b680c6b0eebaa9f6db16024abb12db077c581cea9a9f27681a3e920c3ba2d1640562932acb6b0d6afb46039ba987629326789d76657165a60e3bdcac5bd57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x100000031000400000000000000000000000, 0x200000000000000000404410000e4241c4004104004000000000000) :=
  ⟨k 4 7 4 5 11 0x93733a358535b7d49a2db6ef0e6b7ce703bb35d2708d92a7d33992de3b10b3aaedbb6dd49fb345a51fbee2df0baab4ef3652da18b3bcd877516d50b3c6e8b7bcdc73c2ea3345b6ddc2c672e659bcfe16b6ed1f1027d635b8e76cef3ad5e86bab53edad5c3b76dbb6ea2d6afe86b735873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x31400400000000000000000000000, 0x200000000000000000410410000e024184004100000000000000000) :=
  ⟨k 4 6 3 4 11 0x3919a079a7ca36ca536b30b2598a54ee353cd3c7aad28f9d8d7aef91ce738869ae361953f1792615d8d29b519d9a5715ba983afc726153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x40000031000400000000000000000000000, 0x200000000000000000410410000e424184004100000000000000000) :=
  ⟨k 4 7 4 5 15 0xb6c9f97c6d8fd0fc5f2a1ea94ff58394efd1a46b71a2509f0c83a735cbc382a125ba0aae192d93a51598162aac15c3f056396d4ed6a9dd7eb062b8159c25523b446a344e1129b8c99f2b9d8b3da8796501edc085a531481ed415e8d01e87a0c18a5ab931c6a352cf2c4add56e3a3405a9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x31000400000000000000000000000, 0x200000000000000000414410000e424184004100000000000000000) :=
  ⟨k 4 7 4 5 13 0x1555be1f4b612e5c86a52dd2b51b19c2fd87506acc2d8b52e0905fa423e65454f300bb64afe0832a48c738dd2b9f7319a4d23cd191803ef99e4e573aee3c135f1c3295c26f266a3659bec68b5032dd3d9786d5e5775b1759f775d2a51ae194dd6c5d7358171b66f62eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x4000031001000000400000000000000000, 0x200000000000000000000000000e024484004000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1554ff5b1c1785100c822d6cdc16bd52ad729db0058568a53d3072d572b3a5078b5d2db3b023c401734d66b37ddaf47581473⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x4000031001000040000000000000000000, 0x200000000000000000000000000e024484004400000000000000000) :=
  ⟨k 4 7 3 4 11 0x159550201f5966ea3d1dd5a478ec93a8a180d22fa920e706f23e4b9d09a7519ad02cd992d913348bc83666392a361da86d62ef379be8c9b97c6d326975ce9688dc6a38575367a971b9689aee9c73b0ceb1dbaba785f66a76670b37d3fe7299b9d61cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x4000031001000000040000000000000000, 0x200000000000000000000000000e024484044400000000000000000) :=
  ⟨k 4 7 3 5 13 0x1659ba8d526a61fcd06e22eb49b0e8d1b1a1d9a225a966e45a3fa1ad47335554b51a3cdca77ae70a3bf11b9d46c973ed397ab5cee55c11633ad16175679cfa8872cebe56e1df74e7205992cd6fbecdd1ba92e168d6c4d92bc66e648da59326232a7335172a0036a5481da94bbab1aeda5accf94eba5427a351cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x4000031401000008000000000000000000, 0x200000000000000000000000000e024484044440000000000000000) :=
  ⟨k 4 6 2 4 11 0xb58534c29ae36bc52e1b519bde5b6ce27c4d13d796751ccd2a68d70ebfa8531b3315ae09e192e01ebcc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x4000031401000800000000000000000000, 0x200000000000000000000000000e02448404c440000000000000000) :=
  ⟨k 4 7 4 5 14 0xf4f907be5194bc97d50ef61af8a95a429b3b1bab7cb54a70d815b07459da9136629bb8df2880af99249af149bd6540ee867ec7f67d10af916ddd6ed5522305a939b1395b3977b513a2e59d7d914b8d4b46bce76bd573c96712e66af72a6ccc539791f835ec943c32bcea9cac7ea195e684f9448a86cc1dbd2690df2a5fd12da035b8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x4000031401000000000000000000000000, 0x200000000000000000000000000e02448484c440000000000000000) :=
  ⟨k 4 7 3 5 11 0x46eace4b52983a10f1027d9dc8c6a953e859dc9ef2a06d6bee949c88b02d76bd2227a2bcd998ab13a9ac971ca88125e6e59d6436f304cdece945e7db5d37df4885ad2cfabab2371b3712d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x4000031001000000000000000000000000, 0x200000000000000000000000000e424484044440000000000000000) :=
  ⟨k 4 6 3 4 10 0x16686d61b9e29a6f75f4a9d1be6cf5e733529f237c9625a8f11593c2d4a5e65911a8de68960b6c80dc42225b0da35bbaca9e225a112a790bac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x4000031400800108000000000000000000, 0x200000000000000000000000000e025484004000000000000000000) :=
  ⟨k 4 4 2 4 8 0x1697273db2afaecf186579b6d2241a6d32453⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x4000031400820100000000000000000000, 0x200000000000000000000000000e02548400c000000000000000000) :=
  ⟨k 4 5 2 3 6 0xcacb9ccf357a072e93e9456ba33626235a866ed3b67e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x4000031400800180000000000000000000, 0x200000000000000000000000000e0254a400c000000000000000000) :=
  ⟨k 4 5 2 4 8 0x953b9591d66f46213abee513bf2747b921e011eeda5ce70a37f8dc8ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x4000031400800100000000000000000000, 0x200000000000000000000000000e0254a408c000000000000000000) :=
  ⟨k 4 7 2 5 15 0x1ae394debc73a1112e74248e66b939c36a1304abd189f4c853aeb3a844689fde92fd4f9c2bdcf80197304895d62af0067564ae605bcdcbd0855e70c95f558af7cbc25cc335cdc6e4dd487e97ad6d99bc89dbab2c6eadc26bb66bb23d68353695633449c70a9393d3018a6cba576a77fd60da5612d7a296c92185623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x4000031400810000000000000000000000, 0x200000000000000000000000000e025484104000000000000000000) :=
  ⟨k 4 6 2 5 10 0xdb741b4b7ee771acdc2bad6e5f282699ba48f5024d0749b649791a07a9aa483ba22c47897648e7689e2108636dbb36bbdc75cb666c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x4000031400820010000000000000000000, 0x200000000000000000000000000e025494104000000000000000000) :=
  ⟨k 4 5 2 5 13 0x12224ad68a2305cee3b86f66f0a3dbbefa4f1b4859e68bf52ef7571f51a53f1ec5df0f6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x4000031400800010000000000000000000, 0x200000000000000000000000000e0254b4104000000000000000000) :=
  ⟨k 4 7 3 4 13 0x235c812e7ae6a94bed2cde690f7217304b91cf5cd47d9c51ae8ff5228add23db5e1ad46687a0f17c01deaa6e0c48683b4a071b6ce9335d7302fb6a370af14e35b9e7785d2177ada755cd99ad6e35966b99a2de2f0ac13c46e60b5c29ec557342d6ccfb347b31eb11eab9e0971fd5c3db37071ae7db59bf9351f6dae017aa47bd76d42d06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x4000031400800000000000000000000000, 0x200000000000000000000000000e025494114000000000000000000) :=
  ⟨k 4 5 2 4 6 0x10b87d12e290ac0b8ca8bce8d09360834566e3789ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x4000031402000000000000000000000000, 0x200000000000000000000000000e025c84004000000000000000000) :=
  ⟨k 4 7 3 4 11 0xd3508c72dd043d7a986e369bdb4dbf5febd4c332f878f9617021276fa2cc8350bd7b4d2e6695da69b94ee1ed92e4d568d665b8ca6d1e643ae1b4d8c385a75cb82932dc7c3519ad33c4a418c5a6b733b7cedb0f3361e72b9c9d1c74bc3ead6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x4000031400200800000000000000000000, 0x200000000000000000000000000e027c84004000000000000000000) :=
  ⟨k 4 6 2 4 11 0x32fae1d9baa825898129e43d62e05838ad02ed7a62e04437e9e03600c18bc1bb35c974daab589bd7a332dd324e755ae086135cf4583462a6405e104b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x40000b1400200000000000000000000000, 0x200000000000000000000000000e027c84804000000000000000000) :=
  ⟨k 4 7 2 5 12 0x4546a335e5a42b91655cc946da7749d246b777a014c4b01b15b654f6a439d2f13696ff36d6ff47471065bd6db59919d0208b51ba5de688d4a0938a30d4ae0435b570b5edb519a0e5746b425fa99663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x4000031400200000000000000000000000, 0x200000000000000000000000008e027c84804000000000000000000) :=
  ⟨k 4 7 3 5 11 0x266e573be4ec97be442c227a33e5ad5c5212b3a25847adc6834caf10f4af5e869ccb85cf404f43a254c96c4d3650ccb91a2823347d012cc929a973953d9249719d0efbc8968e46616b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x4000031400000000000000000000000000, 0x200000000000000000000000000e027e84004000000000000000000) :=
  ⟨k 4 7 5 4 10 0x69ae3e683c0b2c3ae7334b7ecdccb05a591ef359648b11d8f74624e8537438c8b41a8e72cc4611193af2a73f0b485a47a0fab31f2a570572908cdb6b3732d32945025ce4c09c49d6f06531b07a754ead6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x4000031010000040000000000000000000, 0x200000000000000000000000000e425484004000000000000000000) :=
  ⟨k 4 5 3 4 8 0x3b4b98a071be8bae5e09ca9dd59bf500feb32c8689defe551aa312c153a5146b971462ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x4800031002000040000000000000000000, 0x200000000000000000000000000e435484004000000000000000000) :=
  ⟨k 4 6 2 4 13 0x169109c18334899dc36fb71da4bfa145e4dbfdd176db63ccc7ea45d3315cd999669abc32bcc269b32e2d68ad264cb7184d30831da134d99a5af006706556135c6690620cb8a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x4000031002000040000000000000000000, 0x200000000000000000000080000e435484004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x332014e5c108018ab4c613546bd66014880a94b5989182913d6f3e4465cd655caf5f20c16488cf3044c13d7da7af32cc033a593985afb2b56a02db1531da679d013618a809ca56a66989813d0a3c5d3a0e19aae5e5599c3b03383324d023e051fa9a5470c1591ad62a478a20d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x4000031000000040000000000000000000, 0x200000000000000000000000000e437484004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x15426e8e1fa896816fe5ba3ae5038120cc68a5e00abad1248fc533cc10fca9405e56b3005e2aaf51539acab3cd15e71b556d79970e5f0d26b2d32c8f552a18cbfcb8674a55634ce35ce48bce4c7b598d93bd38c93458960b442799d8b050185a51833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x4000031040000110000000000000000000, 0x200000000000000000000000000e425484044000000000000000000) :=
  ⟨k 4 7 3 5 14 0x310cf96ed01dd49585b76b10e8570afa7ab55937e67c9dde281de8be9ee44f5c79a83729bc060d0dee714baeb8ea7778a7d3dca779ac3bfe6ebfc545853acefd70ac6b01a00142bda43e8bba9ce6e42902763b8e8575acab1da3b54f37953a2ead7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x4000031040000010100000000000000000, 0x200000000000000000000000000e425484144000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1e94ee0c93f46a8dfcb05fd7e51bc29d97ab5470d5b06da5dd06afb7b8d69dda7285635fa7d20334a0f02975314c32a9d8c0b04d77417912e1474a1b50c048d763f9a0de26c159ff5e690685a8e66832083dfe2b6eb9f48f7f8ac7f4f7233446db6b9d16816b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x4000031040000010000000000000000000, 0x200000000000000000000000000e425484144100000000000000000) :=
  ⟨k 4 7 4 5 15 0x39c3b52dfbb429b6d5bfa69d72394d77064a6bb8308b66379245bfa6a31c906bcf8f28f9a75a8ed87c78a72ae29faf8761d92e3f051f61d1ac80938cf2a1c80f7d0be4d6ef86b933a6ebb5c1653d59b65be2e5b3f8a0b94db3a6749a6f24158b08b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x4000031040000000040000000000000000, 0x200000000000000000000000000e425484054000000000000000000) :=
  ⟨k 4 7 3 4 12 0x39361d50b96c624e66fdef93ad39be40f2ae53a25deacbf0422ade877f2e1bb2daf7c39117c8b4e82c6559a50e0ce1f563932e35da2d5307dd1d33354fd116790243ce806b00663941f5779dbfc9dde6e0db501f0eb9da7b26cc47abd13f1c00e7ab41b4d439d351953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x4000031040000100000000000000000000, 0x200000000000000000000000000e425484054040000000000000000) :=
  ⟨k 4 7 4 4 11 0x434737d734d1e1561b14ff90eda3c2a16ebe9914a44bd1f0a0721c2582b4ce9cebe9910d605a64001267d961b8cd1e14c4f13abcf4857a9beceaa8b0a1e7c3d4d3794c59ce4a7c59c9405951c595b1501a75d6ef2c39fd3d516e157da0bfb199c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x4000031040010000000000000000000000, 0x200000000000000000000000000e425484154040000000000000000) :=
  ⟨k 4 7 4 4 12 0xcab56dcd235fa2c56b3b85ba62f0c99bf299e9845c16a3518a789ac7416dc73aa74a23774af36669983d8845c8dd3448dd1b6eb5ea4c3b663cf86db554c0f30cd1f0791605aaa88c917ed845df7479c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x4000031040001000000000000000000000, 0x200000000000000000000000000e425494154040000000000000000) :=
  ⟨k 4 7 3 5 11 0x8b3722b6e5c51be973f0dd7cec580ca3a3924b1603022c8a652e59a2e47a38cc8456683139c372be830c48d99dd78b0781ee9867aa75d8bb3ad7d20c148fc50a33375e18295fcb8019a34731c8d7681765a6d90cdde6b13372e6f3546c1614ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x4000031040000000000000000000000000, 0x200000000000000000000000000e425495154040000000000000000) :=
  ⟨k 4 7 4 5 10 0x72e7d2476fdf238630f922ad5f7e8918ac33518d742bdb24e69b3a3314070c31a8419ad1ef93105dd42dd313c57bd2861e6a1ecac76cc0b12eeed11981aec9d8a0f0a60b4783c553bdad97d8923866ccceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x4000031000010000040000000000000000, 0x200000000000000000000000000e465484044000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3b78e134ab1da3ce1493f8374116ea9d5a367025595b1d0d36ea965126434c94299d8c77a47f5603d4c9c1bd1e9584d0c864d9d8dcb6b2adb9e2da8f7a1a458334291b7fadb1b702107d7245d8cb3c1c12d2c8f169e1f154b42f1428c019d8ead1ca03b0b3ba478dcd2ec0003351c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x4000031000000100040000000000000000, 0x200000000000000000000000000e465494044000000000000000000) :=
  ⟨k 4 7 4 5 12 0x276813e595136322d9563b7ef53f0ed36cb3be40b6543c03a04b1956dcd9244c5c0837ccdc3816eb29daae4435da813fad1b1c378121ea019f27e81dea68edf20e6c4d939cf0a1d6813cad0d5f4d13fc94b85566a4280990dd6c6b799a8f6bb1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x4000031000000000040000000000000000, 0x200000000000000000000000000e465494144000000000000000000) :=
  ⟨k 4 7 4 5 12 0xe4972e873a45a8de4a01cdd9c4bc54cd9c4b021ad4689e14ab21b6a45c09acd51a3facb289e3c499503351b9c13f296bd1bd15581ce2e53acddeafb6c4d8b12292af6b056494611a9763866bb4af12750ac488c8dc970da43649de6e26e7712e1990d5027da54f218fe0f9bcdc93a2e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x4040031000010000400000000000000000, 0x200000000000000000000000000e465484044040000000000000000) :=
  ⟨k 4 5 3 4 8 0x5ff47b9b253e59551e631deafd9aed52f04ed6ffa0436f6a6c51d8c11199ae68582c019b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x4040031000001000400000000000000000, 0x200000000000000000000000000e465494044040000000000000000) :=
  ⟨k 4 7 3 5 13 0x3b28accc1a0d10a5ced41ad0175bbb3146435b9a1569b722e96daea5af4d9b896ab60be319b8576d8cc4e66b40b8db1b666a73be7e0062351a436f9d0e968d7e96c6d8da19bb1db33c5bbdb46e6a3b1b6d7ce3199be5410feb3b6ddb961b7cd17608895177b666dc9269ccb3b7b136db5db6db0f926ef69cece437428c07f5a2729b4c42cf5e9dfeb51a25ae64b910d7c86d8666dc51833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x4040031000000000400000000000000000, 0x200000000000000000000000000e465495044040000000000000000) :=
  ⟨k 4 6 3 4 8 0xc6a828ea8df66aa37e3302012177ddfada400372bed2d71951833bcd328bb4b6cef990d6af2ccab04683c68b63f35a8b87b0ddf314763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x4400031000000000400000000000000000, 0x200000000000000000000004000e465484044040000000000000000) :=
  ⟨k 4 7 4 4 12 0x51a3cbee08524ba506e05d64d69121f630234c8cab31a23148ba8e3c19f0e193badf6f6766e25c4d1da05e652acea0a6916258d66364fab77d21a8cd207912577d53e28ecec71b6cea00ff58318b75fae1996f9066ad7087e95f712c7683e3e96c919a7ebcadd778b29ed05312cab75320670fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x4000031000000000400000000000000000, 0x200000000000000000000044000e465484044040000000000000000) :=
  ⟨k 4 7 3 4 10 0x5874cfea41a54c8ed37eb5a0daf9ead173bb32ce01dd2e44ccb7cede54c4b0cff794a1e5494f558c8605b2d33fa968c68371aee7248bb6cb4482a3eaec605a2e75bfef31b9c2233e8bb9586deaa1b658576312c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x4000031000000000000000000000000000, 0x200000000000000000000000000e465484044440000000000000000) :=
  ⟨k 4 7 3 5 11 0x323dd8855e5249f32d950fe543a1ee4b2e86db7a1b659965412e17af1da54c0be569a55dafacc0dc0b8c811459dd40867fd6258d6f9a0e3d47365375dad936752cb9c975b1da40819f57c92c82a3b1820cca9c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x800031048000100000000000000000000, 0x200000000000000000000400000e024484004000000000000000000) :=
  ⟨k 4 6 3 5 15 0x1269895b586fc5e16bccd1e54cca69e6a8feb049335c930871b4c825fef211b56f12e69599256f3185caad7a4cbc25083⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x800031040020100000000000000000000, 0x200000000000000000000400000e02c484004000000000000000000) :=
  ⟨k 4 7 2 4 13 0xb7ef05b0cd1fa5329922f32e78d313d1f8f925dd17c6cd70fe92e1e6ccf16b3189e8eab59a143decb51a14c5d79bae1709aa9a0550267f972f0972ed4a34652e4f33a372c07d3493e8dec6917e3688b9cd723efa95ee46ac0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x800031040000100000000000000000000, 0x200000000000000000000400000e02c4a4004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x15cfe1a43c3c668cdd2c84de448385bedc6fb7c92f559edc292e45b4bdda8734d56432a6f368b32273da5ccf6a84190feb653da6dccbea997a678fdbeaca6564b02b458bdd7468973aadf6a0d144b72d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x40031040020100000000000000000000, 0x200000000000000000000480000e024484004000000000000000000) :=
  ⟨k 4 6 4 4 12 0xe4b1ef21df47e378ad6eb7a6785677922d6f4455833950e0dfb457c6df0acec779664eda2f0a064a83c551a58ad1e0ad5dac5c798a4afd214d8cdf2ef9c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x40031048000100000000000000000000, 0x200000000000000000000480000e0244a4004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x167db39951f7dfc60db5bf4c3bd337ca15a7d8cce566b7ac47a279bc33a199b0e8698db5de95d4a74b980da6e1cd8815e2d9a0eea35ef0a1249a51f7a9ae09a2950b3850bc7935e3850bd89ed75b56f0ee89e6fb7ef504b42f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x40031040000100000000000000000000, 0x200000000000000000000480000e02c4a4004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1890e4edc4871482b0419024d99d8c069262b2e54dda528bc8689e81735a61c5adf219425ac4d1e14fd2030a54ad616b4e368b0d99cbefd371685313fcb59a2a8c39a0dd7d7534ce5501578b4ffc7d7494c15e1dc5adf775a2cd4b42f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x31440020100000000000000000000, 0x200000000000000000000484000e024484004000000000000000000) :=
  ⟨k 4 6 2 4 10 0x216a7796e79aadcfe5d2e550517b95143c495eac1bcb695657f9261554ddad41e6af55a15e56e5c2b93d5afb1aad9ce56a33cb9107a44345439f0b95ad7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x31440000100000000000000000000, 0x200000000000000000000484000e0244a4004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x13681d7695319beb25e4681f4357e3b1826cf07fac66c97bef0a51dbbdfab5735e3b397349a7982051915bc09c977e1a4bf95b260345616a0304abd1dd78ec7392da15baa6df608fc68354f561935adcb7ca9d68cba9f00669e6297cc3264f937dc8745ea85ec0059d6ad53bc0455aec8b4f06e9f59673e10fc68315a2c8568f904a2ccbd2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x40002031040000100000000000000000000, 0x200000000000000000000484000e424484004000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6243859f083316b69bb0df2e53b425f2bc7a9a6ee3556a1bf2989833a7ead0e69f331bb5aed5a3273d333da49f122ee634cb826e5dd76ebd5425950f3271f8a66495216643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x2031040000100000000000000000000, 0x200000000000000000004484000e424484004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x32e1413722a59c2ef9966a9f97c5d9bcb9e4a633a01a8dce79f7dd12879d78d89e1f5bd82e5de1adfb92f98aa0f19f35276bddaf00f96879d4dea358ecab5b9fc96390e7280c7747ceabc711ade7192ec167040ce17c6bf9c04c1365a2cdc99d7158d13eeb79f2b6b94ddc75587332⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x31040000300000000000000000000, 0x200000000000000000000484200e424484004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x9a75f05f723aed0bf8993c54504f76993567d34aff7cbbfc72a673264d8f011e870b42912e10cc94b3a31b47cd02fa4869932d5337b960305cf3a09b633a693533a331fa58bc2c36c65ded20c32e2be582e67d1d0d4212ed36733ceb5afc9f30ac6b0c97732f391fa698d5691c2f066f932001583459a2a090ae8ee838e5fa985acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x31040000100000000000000000000, 0x200000000000000000000484200e424484204000000000000000000) :=
  ⟨k 4 7 3 5 15 0x257382cde1c43cd2759f34bb6efe4188194e9e73b55af144383209d16ca1dd4f16f040af16d1e99666993dbc5428f0e0933db4cc29b2d9fe806cab5ece74ce691f2acecb60c819f9f03900d5ac2bc2fc85f5bdd2a3f1f2d968fc7cb1ada66db78372a8673be7f9f20a16625aab9e0362f24d734188dd3b644fa08639daef1483b1ced7ca120feb25bef57f24c9e650ff18339acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x100031040022000000000000000000000, 0x200000000000000000000400000e024484104000000000000000000) :=
  ⟨k 4 4 2 4 6 0x357b9a8a46693362926e95ef1c1e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x100031040060000000000000000000000, 0x200000000000000000000400000e024486104000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1d73987fd2ed223215a0799173aa4648f93275ae3c04a6eb25dafb3c8f7498d11da215911a78f02cbfa2e6c3756bc973930986c126bcb30bbf5e0b2e771d0a5511bb93398ad94f1246c2d2c3f3c314e910e017322d06eb2771b34eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x100031040020000000000000000000000, 0x200000000000000000000400000e0244c6104000000000000000000) :=
  ⟨k 4 7 4 5 11 0xdb4299dd548b8c89e458c33f4f7c2fd116c35543d1ef374e800ac6f9fa2583ed84deeb40b3646c35e7bb4b879e39e486d5d1e237ca6bc823c3231f2e0f361c738da8c0a49771b0525deb31b439492c1e35a4bb1eead7f0c0613594bbb5723a2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x100031048000000000000000000000000, 0x200000000000000000000400000e0244a4104000000000000000000) :=
  ⟨k 4 6 3 4 15 0x4c85793cd3e40be4a051a656f8e78b07886b3d82577a8600d7cb3362c0f296dac3360164c87160bf659f534d9b091996e992f67bde094a73932d6b0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x100031040001000000000000000000000, 0x200000000000000000000400000e02c4a4104000000000000000000) :=
  ⟨k 4 7 3 4 12 0x129b0ef1e2bf9aa70391feb01a25d163224f48f9c9cebf575127c97bc9995f718acd34e62849b948d6b51aa3486cb7699407d941990189386635dfa6300e6c8bed8e90ace6d97ac0bb489f16c167cc4ef4024f1377f21f9e64990e4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x300031040000000000000000000000000, 0x200000000000000000000400000e02c4a5104000000000000000000) :=
  ⟨k 4 4 2 5 6 0xab25d0fc7657133555064342cf6c1ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x100031040000000000000000000000000, 0x200000000000000000000420000e02c4a5104000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7abcdc2f8d7e08f6dc7c8b5daf5a8dcf03564bfae32cff2179fad97635a6ce129f74fb64ba0db2946cdd48e39eb27c2d6b9cc9c9bbaa0cfbbae1685b2b0ba9afe91e6700b75c5b8ddd649816bcecac6e59a9a8575b64bbd4885b67fa16702c728710a35e60b73807d0d5649741a2e92e6c741230c82db28bee84681467cdd325cb88794c97bc89e6ba16a3c2e3843⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x100000031040000000100000000000000000, 0x200000000000000000000410000e024484104000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1972bd92e43bad616634570b05a187a1f359560364e017b86d400792f8599d6b86d9fc98155af0bba05f3c6a1305f0418e54b02c55d3ec05360730edccdd3f55066249a1f87cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x4000000031040000000100000000000000000, 0x200000000000000000010410000e024484104000000000000000000) :=
  ⟨k 4 7 3 4 14 0x69a3e18f372b76b64c3b9b2d6f4e9828f8650f2b1817f3553f5d342bc9d7019ca48f41a8d146ba17b2d1614d7363e9ad64378f860b750f51ba740639270ac740670a6bcde6b9ff6e1c9bf976a4394b5e837236505555a3c286b4cc9794972481cc06ac25038120ee934318adf3c2b89191931ae429cb2ca0d6bc2cc696de0c3b035d62f8575c32cce19ce5f6fd7616b92b483a2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x31040000000100000000000000000, 0x200000000000000000410410000e024484104000000000000000000) :=
  ⟨k 4 7 4 4 12 0xc9fce6613c398ad5260914dc614c1373e90739a09f1caac17f3877161b9a0e5f6b8f0b31a15f524dd6f71897f943cc597602b65ab7a8d4a0dd74b31b240e6166341917ba885bc19758edc2cc6a0e6865c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x100000031040020000004000000000000000, 0x200000000000000000000410000e024484104100000000000000000) :=
  ⟨k 4 6 3 4 12 0x4ca6486953455e705f24a91c5e22a9e0befd14b653a454d5a0e461b52bc71000f86caa9d1816736098be592f24548e4d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x100000031040000000004000000000000000, 0x200000000000000000000410000e0244a4104100000000000000000) :=
  ⟨k 4 7 2 5 13 0x6a9d26bc13af0df6c80da54d094f6086d9ba74953b0a74272f48f6950f692653f0d8926d14169983f83100cf6c9ea7e3954cd76ebc752a705cd653428a7a33552869519538e4d36083dcead21eab97a50eadd397a47cf95b28342ea6a1f0bb2469b1e6aa1ee979d8c0b8ce1e8f52464a90585033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x4000000031040001000004000000000000000, 0x200000000000000000010410000e024484104100000000000000000) :=
  ⟨k 4 6 2 4 11 0x577389e19014950f8e351d8d86e95e41b706779d064528f4582627c3a3b1a65e6d8cf86961a0df275f72418bb2d95cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x4000000031040010000004000000000000000, 0x200000000000000000010410000e024485104100000000000000000) :=
  ⟨k 4 6 3 4 10 0x654a19c1cccb3a8c27f51b47916e3e1869b29d24c54550743641808db2d1f40ce53b4c8d754d96de6e3c76de770653baa2e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x4000000031040000000004000000000000000, 0x200000000000000000010410000e024495104100000000000000000) :=
  ⟨k 4 7 3 5 11 0xdd3e486194a4add30c08c62b64bf149eb90a552eb72d5473ca53b0ce1eeb718f966b8165cf36b9df2535c714a2cb36703d59dadc147c678b218a770fe34e433d8d9251f0e66d1fcbe5c0d06f36cf2991eed2e59c0b650cd5351ca53843dadac302d0f75ab406635e749b234d1f0cf2b19a529b2de3e05246f7220dc88bfca824b51de41ba650727ae40e742e76702c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x31040000000004000000000000000, 0x200000000000000000410410000e024484104100000000000000000) :=
  ⟨k 4 6 4 5 10 0x115b6c8ec22a8f1b381627c7333894a18b670ddf2c903b8df36b989bcd21a4c585665fe65787c47cdf6953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x4000000031040000000000100000000000000, 0x200000000000000000000410000e024484104104000000000000000) :=
  ⟨k 4 7 4 5 13 0x397e967dc852d6aa45beba8f539dfe8b9c3f096627cd50d4a4813d54b9b976aa95488dc84f0291a8219f37cf2645051af3c51be335a9cf6ea4734c92e6b59a65e4ba33919537ca83ad571267c158c702eca33f9b1911d917c118dd571aef648b77cd9819639ac1ceb0a6bcc0690daa61c2a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x31040000000000100000000000000, 0x200000000000000000400410000e024484104104000000000000000) :=
  ⟨k 4 7 3 4 11 0xc5b6de428c472a59f38e24d4253d8219eda6fc79a29dd62ad855e38b58a4a90b72cf6f1d4fa598d63f97880b49ae5c5c30a0663951b6dad9c664f29ab4ec69a64bb67551cc6baccc2edb61afecd724866745852f3753e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x31040000000000000000000000000, 0x200000000000000000000410000e024484104104100000000000000) :=
  ⟨k 4 6 4 4 10 0x3ed95b35ba442139fa49350926e160ce474906f09118ed10934067b66be1f66e349762d768254b73e69a8e52c43b5c8f6a8e1aed9dac4ec97bc29d2f7c2e0b01ac5c8d26a37c29a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x10000031400820000000000000000000000, 0x200000000000000000000400000e064484004000000000000000000) :=
  ⟨k 0 2 6 1 3 0xc5b4772⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x100031400820000000000000000000000, 0x200000000000000000001400000e064484004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x335899c1e2ed2e6ab9df76972afb6749a2a8ea3745ba757a65d9e73d9b47bd614c4b16e82d13e73b1ed324b89d82374c119866d7a1cf685ce1616d768dd682aeab25a8ddea19b133cf2c33323588d6bf6855d576cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x31400820000000000000000000000, 0x200000000000000000001410000e064484004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x7a6e90f4ae4c323e132f4ca3e0438f305a14665b1537445953e9b9de18cdd325b6af66614d96857aa1e7694bd0bc6d1ef8501684194bdc987b986ee4954cd529961b7322c4b79ae5ca159e6d53338274d450a75505896f59cd2bf168f652e452b1452e44430a4ac168b9db2b1452e444341a7916745ee47b993a1b2894edabd068eea92bb59991228d623a50e30e19b73ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x10031400800100000000000000000000, 0x200000000000000000000400000e0644a4004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x52d960b7a28a767c9ab44605f935df5446ace19badccc5159a93ccc5fe37334f942971416615f67e869134def959db6eb4f265c566148916fe3cac968905bb0d8a818a7cebc16f9588dbeedc39ad5c514990cf6bcd8ac0cd9766455cdb6b73c173a9a379cd819011a3179f08acb8520cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x10031400800000000000000000000000, 0x200000000000000000000400000e0644a4104000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1082d2282d7b98d42a3ed3526d33d5530ae534a917b39cd99e3a8e9e7d9d377ae2b2da550cd36b06da9c2e22b5fe48302c8b12d3355e4bc5e5b633796194f507dc1a75bc443bb3079243b556aea9c16459f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x40031400800000000000000000000000, 0x200000000000000000000401000e0644a4004000000000000000000) :=
  ⟨k 4 5 3 4 10 0x497bed7ad7dd05000933cb854a974cc2989925469b35873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x10000031400800080000000000000000000, 0x200000000000000000000405000e0644a4004000000000000000000) :=
  ⟨k 4 4 3 4 6 0x13974d330a23d1755c82f119242fa630e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x40000031400800080000000000000000000, 0x200000000000000000001405000e0644a4004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x10b4521c29eb50cd0e6432af19e6cff4ca7fdde72f9488cbf2f8c92d922a6625ea423a15c8687d2548c385a0594d0e1011bf3d4a243ead4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x31400800088000000000000000000, 0x200000000000000000005405000e0644a4004000000000000000000) :=
  ⟨k 4 6 3 5 10 0x36dd5d2f643e6935d835dc655714258f72c9770af0c929e5c8adf99076bf1970ae24f58cdeafd29952d92a4dc92dc88b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x31400800080000000000000000000, 0x200000000000000000005405000e0644a400c000000000000000000) :=
  ⟨k 4 7 4 4 13 0x52124991e69348a8e64db9a932f477e733449f84196873f1b26f6992aaf69924b7222e69796a541c72ead5299adc45d244f6e664c5b85dee9f9e0deac139c99a14c59e312603649ad3275447a92c6c57ab3587016f9eafd56e197aa22c068343883438a5d50d760bc6dc0a74cf57542b90c3969e20572211816a8a4861c87ce87857e273425d8d9aeadeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x1000000031400800000000000000000000000, 0x200000000000000000000405000e0644a4084000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3671586a735a05eace4288aa761178514b7e60347bc1e0bec815d108db5d66bce7d90a6bb718c344b8adb99ad1bd386b50f7af5403ea5ed0381693526f95564b82af0a493b65d609f187f44588f548f8a46af3200d5ad45d64a8ab33ac668b1158a052d56645b700bc511b99aa714e3526ee1425dedabcf69502995f408f845c530dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x80000031400800000010000000000000000, 0x200000000000000000100405000e0644a4084000000000000000000) :=
  ⟨k 4 6 2 4 10 0x228268ee464e0957c6c7bdad49dafde2fea6996252f4395f222db8a345fb8cd5e37321b14f5e31168535fe44581649702739a15b244f837ce24db3e70ac068a21c8f5bad1ef9130fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x80000031400800000000000000000000000, 0x200000000000000000100405000e0644a4084010000000000000000) :=
  ⟨k 4 7 3 4 13 0x365368969b74fd592466c538c7bf6cf2e1461eed0e01d06f5efc69b15c9302c6681ef69534647af0923df06c97be3f38ac868737a05b2447cc17e15361e2bf78a02f16f9cfb810961b49748dce7236680ec2ab058293062b22d4ed79d58a415f5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x31400800008000000000000000000, 0x200000000000000000108405000e0644a4084000000000000000000) :=
  ⟨k 4 5 4 4 8 0x3249215d59500fb7def5069936252c129eeb771ba549ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x31400800100000000000000000000, 0x200000000000000000108405000e0644a408c000000000000000000) :=
  ⟨k 4 6 3 5 9 0x112ef144a759e602b2af6ca92b0c9bd6790dbb7b736cbb3c69b76f7182ab35201d676ea9b99332ec2aabfd315f8c196ebc52c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x31400800000000000000000000000, 0x200000000000000000108405000e0644a418c000000000000000000) :=
  ⟨k 4 7 4 5 15 0x1a9debdf554643628948b6e016883a4f3c0abe6b6daf598dc9aa73a11b5456ac2da07916147e68a2d2ee05b640829759f32592e2723e6aef19b29b6f6a3775e654db2e752a6ea369b8571678cf6d378dbe38c91f2cf2aab01a02f336699e2a96ac0ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x831400020000000000000000000000, 0x200000000000000000000400000e064c84004000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa6aadd288f6e1adb672cd14f6997566944ce32d7eb7daabd369169b78fa527ddff9e05dee9067ce174f262b00f3daa16b32c1fe5b957acd93f29584cfd203747e31c9d741b0dd46688ceb523f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x1000b1400020000000000000000000000, 0x200000000000000000000400080e064c84004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x6e45957a37d3d58ca438cab72195ed7e728fbfe4490b74f8620c0b8c89701a83618a6afce65f0c5adf98a42bc4d79a8322fd3881f44479774a20cf9a25dc8f29e8de14d18b5859edc52ef0a14dabc5c2fd28df6b12d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0xb1400020000000000000000000000, 0x200000000000000000000410080e064c84004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3f2035afda2a1f353a7fe4985348b8e664e3229326f5c135335c71341d690a2c8b82f152eb34411683626e9e4c22f0b3266b99c26a416647af269968596d93f72a5d5237e281664e878810975eb9dba39dac3325a0c91eede4b35b6e874a21f69db6e7c02d26a1e8186b4a4e8bc49bab7a2c62bd55f3657bee969c6da3873866b347235e9ed3a5d87b963cc94923c2955b0d92d07a5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x31400028000000000000000000000, 0x200000000000000000000400088e064c84004000000000000000000) :=
  ⟨k 4 7 3 4 10 0x42d74b73a4977fbfab2dac771a837e61358e694a0e3f3abd196d6392d2bd59e74a3e6c9615b747f7f5795c2df7f3cad3260b4fbb5342065e690d1266992cb9bf3328515a234ca562b4498ad15a5dc49bf342757c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x800031400020000000000000000000000, 0x200000000000000000000400088e064c8c004000000000000000000) :=
  ⟨k 4 6 4 5 8 0x7b4ebe25fbfd78c986919ad4c927dd5ba1391a64d355ced92cbc484ce1fa4278d86698e14d3aec3c546f2479a4c9696e4de6d248f3a6c37e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x31400020000000000000000000000, 0x200000000000000000000480088e064c8c004000000000000000000) :=
  ⟨k 4 7 5 4 14 0x5ed95b21524ccb9fd52c97399cc86afd4068b44b02e73f48409a5df66b5e478968588f2a2ca86942fc9b7fd16a9cbe87a3a5c648d6bd1bc9c56b5fac5217342f17cefcd92d79edca6c5537cf2a479773a6fcfea8b552aed7e2d5212a4cb88cd0f41a8df14285cd06e8df9d0e944f2a124bb9f34278a5ddc884eacd20368efcd9369a2c61f323d0b4230d0647⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x31400200080004000000000000000, 0x200000000000000000000400000e064ca4004000000000000000000) :=
  ⟨k 4 7 3 5 12 0xddb4789fe901ee1f58e3f1b947ae1452df9c8b55251813ada3dfbb73c6993f53c90f6ab7e78364c28d3f390e3d2eebb6b6342baa1aca9b9aa96f51aa6b14163545d8da3c4f2a37355a8def3a24ea3153f73db23166433dad44dd328b75f7619352db9e575d1221fc577b4e9b16ae95130e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x31400200080100000000000000000, 0x200000000000000000000400000e064ca4004004000000000000000) :=
  ⟨k 4 6 2 5 11 0x193352b9cc2fb3bb43be841a8dda86b7e74be705d195e0ba3c4b0a7abaa67971fb895168c05c6f878901793547ab7b54fa3c6887aa95e8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x31400200080000000000000000000, 0x200000000000000000000400000e064ca4004104000000000000000) :=
  ⟨k 4 7 3 5 12 0x5daa794d2bc7dccbc10f3d4a9fe3b586f980d73c160351be3066b6d01e772a665c06b9e0b1e6f373b857842fc60f73e7e39182da29251c27d3e932b66134f9859cd49d524dabcc829f1b7066e9635d6e3b286a9352e92cb4cbf81ad96953a185341b0a14e19ccd05c6744b5d32e752d2ff2c7d6dd02ccd34590f7265d4f85b45b70d3a59549715bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x31400201000000000000000000000, 0x200000000000000000000400000e064ca4084000000000000000000) :=
  ⟨k 4 7 2 5 10 0x99a39f1cbccd62fcca3e2f51e2c7d12885b223a0a5e8d15ad66acdd3a8d0af0c8a91a974a022f51b7371b4b43d3c669bb722f4cc5ea592d8bf438d468358f86fba9762a2d1c48170e8e99e0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x10031400200000000000000000000000, 0x200000000000000000000400000e064ca5084000000000000000000) :=
  ⟨k 4 5 3 3 7 0x96891f22ff55271955858bd47e38c89ef5a97d913e4ea16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x200031400200000000000000000000000, 0x200000000000000000000401000e064ca5084000000000000000000) :=
  ⟨k 4 6 3 5 10 0x10945ea41d7a9c3c8f393e62903cd61be165cd26c9053454562c6f7e5ed32694e76d771187acdae051f9c64c9bd78359ba775ac37ee7b4c9ce528fde1264c29c26b69130dfbbd24d9188d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x31400200000000000000000000000, 0x200000000000000000000421000e064ca5084000000000000000000) :=
  ⟨k 4 7 3 4 15 0x15516de7e428d554373f4a17a27efa75a13eb13f790c35024a5bae0c184e2f69f296c390f5098a62e8a3fde22f06fc2da9a351c2c281787d5a3cfb82816c345a2def6a936cb0d927d4c56fcd126493a51266cf64b7176d5c2d1ee3bceda4982fb6a52c8bc4e5384ca93b1d435182aedb3fe235c290fc2f09516a314aed726d951e2a9605bd653616a96e0fba648f53897232e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x31402001000000000000000000000, 0x200000000000000000000400000e064ea4004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x547548e78bd2853732e5f45170c81ea42b854307317d16833db134a739c9915da429b0d962f2da14d8e99022538686c2d0dc6a36e70b1796752947515a3d4c290dce4c5e39381a67422e73ad32478ad066b58a0ee9a2d86f598d31b8cc86dd070868e1819ad65960935a10a2c095fdd5a073a0bef98a741b0c41ad6a485c7d8699e1b8fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x31402000080000000000000000000, 0x200000000000000000000400000e064ea5004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1e353b8a546694efb446f7b7461cc569d241ad51c96e724f57a7163c38e4d32e7ada5786f1b311bf34ca8c875b45bd12552ded3a725f0cd2d5151ddb31c3ae92c78814b9ce9c925bf3bda7cfd247eae07a935a2794e91e74cd4d25cc8603439bf3c688fbf56c316edb2296b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x31402000000000000000000000000, 0x200000000000000000000400000e064ea5084000000000000000000) :=
  ⟨k 4 6 2 5 13 0x399391f4898efce72d35c90369a75926549736dae771f8ae837595c2e657e9dbcab8675d5ad6d37c85c83ad28d2b9c8ada263daf5ec7819f39c82587566b60e391ae865dd4643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x31401000800000000000000000000, 0x200000000000000000000400000e066ea4004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2d4e9ab6af5237385b8721ac352cd30149b989c223e430ec7a65db807d0c72749ca96dc49b4385a84d188c87ab8af4c762db9192ee54e07dcd6b11b38c9518664cd428eb65a4794d262939c9d3771c9938e65471b968c26de587cc36b0e811e3c83d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x31401000000000000000000000000, 0x200000000000000000000400000e066ea4804000000000000000000) :=
  ⟨k 4 7 3 5 11 0x155ea3321e9870ba7a525335b27464e65df98361a7a53255446c36eb99341afdd92f585694c4834f6d57a552614c7b416e59d7ca65db23c73ccbf2a53739180d53e86c909b9d386c342f3eed911b96fcd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x31400108000000000000000000000, 0x200000000000000000000400000e067ea4004000000000000000000) :=
  ⟨k 4 7 3 5 10 0x536045f13486c5173465d67dc8697759b15a8fd23dfce76d29b55db3a482d4e1730a6995af0b42a4b453a1522a3169b5715c3107e90aee75a24d6db9cd268535db02a6b2b16a5a38adcb71bb79d2142b450a619927576cd33e180d26e6c23fe31872588ed2c42ef435686de2b53a0d29e85382d33cdca6e8e2f8608ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x31400100880000000000000000000, 0x200000000000000000000400000e067eac004000000000000000000) :=
  ⟨k 4 5 3 5 8 0x169e6fd3494f9e4d3662329bcdf439323d179b990e68f34c97cdc16e8c470ae4e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x31400101800000000000000000000, 0x200000000000000000000400000e067eac084000000000000000000) :=
  ⟨k 4 6 2 5 10 0x15a6c3a0244b8719bc3744c37dcc9516c4eeb46bbbcd2bcf44e73366aef71e4d36643499c5641d02ecde29130deebb45b130194d2117b9cd9a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x31400100800000000000000000000, 0x200000000000000000000400000e067ead084000000000000000000) :=
  ⟨k 4 7 3 4 13 0x3d4969cd527458d16607399a02f41ad52e934088ba9b55e4d8af125b408bb58af462319a19abdd9b5c2d61824417725bacf9e64c9578b0ebc07b44e7405e055ee345e6e05ec6b9f46c37cec5036115d8debc0bee53ba966b6aa06a4dcbc5ea4e41abe6b9c9176b15b966992fcdf445f93726c57aa43f36684da604588e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x31400100000000000000000000000, 0x200000000000000000000400000e067eac804000000000000000000) :=
  ⟨k 4 7 4 5 12 0x266d0d3f574e23c553f4f0a5cc8e59d399605bcd2253ff314d66e978a556eb748b34bb8534b32106cf103c8fe361ccd29ab481da5cec33da15e7387815cf4b29ba5a1841c4629f561811a4b745f5dd86b8aa72719f3b0cf9a2c97f049abd02e9ead2bfc5e14aa75ded68ad8ac29a3602372e936a1dd8b76bd689167bcb27cd19853c441289f2982d13b1715a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x31400000000000000000000000000, 0x200000000000000000000400000e067fa4004000000000000000000) :=
  ⟨k 4 7 4 5 10 0xb4b23249934f24e2c8d2b4a6aa75c27cb927c8d45cc8e8a5dfcfd495a8fd224adfaf5ae16b8d82e16c10f3ecad71ef0b639f8e93f91e699f1a5349b4c3211fe14631d03997d4e50885bd5233a581f568332⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x4000010031000040080004000000000000000, 0x200000000000000000000400000e464484004000000000000000000) :=
  ⟨k 4 5 2 4 9 0x2ae476c30474685366cd9a47a1b9db89b2b073675bbf48d65956605d8d57eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x5000000031000040080004000000000000000, 0x200000000000000000000401000e464484004000000000000000000) :=
  ⟨k 4 6 2 4 12 0xcb5738336b8fc9595b83225c8f82860a070a2120723c481d851e15336ea86ac02eb24bf7daa165cee899e25182b666c0e8157d6ab3901d97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x4000000831000040080004000000000000000, 0x200000000000000000100401000e464484004000000000000000000) :=
  ⟨k 4 4 2 3 7 0xa4fa4ce05b8f243cd2ade001f63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x4000000031000040080004000000000000000, 0x200000000000000000100401080e464484004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x18f92b08b8adc182be6aff5ce849dc7c36ce6902427033cca7ea400e1d4d9159b05cc0be4a1133c2e857448b92d81c8c13072a02c98b4e13652702e4f0c9865893e4a342b8e3c652359910b49a4cf80268f95b6f8579bec6542af138ab2c62bd4f1410b02c540f4276b6dbf897154d4947aad1fc9e18b355b3c6b3a7834cb814d7d2120643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x4000000031000040002004000000000000000, 0x200000000000000000000400000e464484084000000000000000000) :=
  ⟨k 4 6 2 5 12 0x58db0c8b54f24e5224d2ee14f6232a7b12588d56332066b5351fcd0a35736f6cb1a572994b0d28d5cd3e12be148cc719b3b964c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x4000000031000040200004000000000000000, 0x200000000000000000000400000e464484086000000000000000000) :=
  ⟨k 4 4 3 4 5 0x5a884082a16d409a44f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x4000000031000040008004000000000000000, 0x200000000000000000000400000e464484286000000000000000000) :=
  ⟨k 4 6 3 5 14 0xaad493e89325cfd24368a4bd30ce424b6ac0264132c94864a6710134af70da88995b3879be4d62700b9ded13fa486032dad5c972a95e425763eb549130b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x4000000031000040000004000000000000000, 0x200000000000000000000400000e46448428e000000000000000000) :=
  ⟨k 4 7 3 4 11 0x568045a5dd16930a9a8fe6806ae4c538ad42f0b060ed5e5405574c99c0496089cb9d970923802a6a72da015254f08cb91e66cb08132d73c7b3f2839dfacaf6423a9a0b6598e4b84b57049a7ca98791f5a56db6cf509349ba16e5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x4000000031000140000000000000000000000, 0x200000000000000000000400000e464484004004000000000000000) :=
  ⟨k 4 6 3 4 10 0xd62726e8b990dc2cce8b78177469862af525d7391385762616439cb2d0a31352197e985683db252efe960849cc05678614d4883⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x4000000031000040080000100000000000000, 0x200000000000000000000400000e464584004004000000000000000) :=
  ⟨k 4 6 3 5 10 0x286df70e0c7f53249aef26764b0dd4e9f080b45cf53a918fc9097495279cc7337a31f335c09769b71b83630497e85f24974d6a94661cd54d923719637cb855314342cb9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x4000000831000040000000100000000000000, 0x200000000000000000000400000e464584084004000000000000000) :=
  ⟨k 4 6 2 4 9 0x1499a9c99e421e2be5c8f82f2acec625be508a9d266806e97f4b1725dc9d0bada5dd18c5d76e73b2ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0x4000000031000040000000100000000000000, 0x200000000000000000000400080e464584084004000000000000000) :=
  ⟨k 4 7 3 5 14 0x186b0d93fdec364e6c42d89907592c4cef93a5193630a73962ea360f63ebeda7590dfa2593b90eb4664372ffbc52b5d99f780c559d8d7244c56977da0ae99626b9767e912f7caaf06aa29227d73b6cbe1a670e8b0fad14270312cc6c36868b04f2a31306abce6abb389e14d56829c88c5d57eb7c80db38b3c49d25bd56259739cb17467d3e50885a9f3d10b34cdf7d9b2ceab12cc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0x4000100031000840000000000000000000000, 0x200000000000000000000400000e464584004004100000000000000) :=
  ⟨k 4 5 3 4 7 0x149abc33270a78c379d13d2baad48ccc5426c8d33990e627990b3a4a1d49e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0x4000100031000060000000000000000000000, 0x200000000000000000000400000e464d84004004100000000000000) :=
  ⟨k 4 6 2 4 9 0x41b39ba626db7d2c4d5214e46a9259192de180d5482d2cf62e3d80b94a1237a2ed503927117904f8760ee258b346ab89e64aa22c689665f584d13d144faa6a442c29e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x4000100031000040000000000000000000000, 0x200000000000000000000400000e464da4004004100000000000000) :=
  ⟨k 4 7 3 4 15 0x19a57e50b70a11f92841fdd2f979de87b96a96004436db61d46f678b3cef49f4fd68414d0729420b752196436b3785d981c8f1692d0ae2c0e196ab55c2ba9097eb424ad86a373a72d689681694c26d9e5de32c446e84ca5decbaad48a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x4000004031000040080000000000000000000, 0x200000000000000000000410000e464584004004100000000000000) :=
  ⟨k 4 6 2 4 12 0x4e47b55e59b3b8dba42685270a7db4b3a416557d2149cf24c9ac29a9249aad0aca993d168de93842cd3395f0829e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x4000004031000040000000000000000000000, 0x200000000000000000000410000e464584084004100000000000000) :=
  ⟨k 4 7 2 4 13 0x1191391d320348b9965b72f4ac06d914f44fb2453ad0b72e3245d810c96c0e468b9252d057aa54a976669946e2cace1e14f39a53acc256b80836a999aa558c9a3c89b27e96b819ccc6436af13f06fa4d9dd64354bd2d2b1384c5d05313e6aab666a933a5665d98ad1e2cd882781673b1fa7098b90d93d32aba554b13abe4ed46678dd162379ace6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x4000000031000040000000000000000000000, 0x200000000000000000000410400e464584004004100000000000000) :=
  ⟨k 4 5 3 5 7 0x49ad5d082bf24bbe131314aa51999eab54930e6b57b2da93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x10031001040000000000000000000000, 0x200000000000000000400400000e464484004000000000000000000) :=
  ⟨k 4 5 3 5 9 0x196fe48aab8a7639c96193a9db27b0acca832a7b0435270d9d6aabfa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x4031001040000000000000000000000, 0x200000000000000000400401000e464484004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x95bd953d562b549b9e2857d93b0ddaa362297c922659523be32ac226aa77b0e526c18ed9e6c11ea910b9a8f4bc503c8b8359267291ad46c9bab189d9205611618574a32e64320e89e2b44fc25afd24b4971e96178a54d473915ae5d84d253a1aa3949b02bc8ceb72c52b5d972d5bf2e97f981e2d56f02c63374f83dd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x400000031001040000000000000000000000, 0x200000000000000000400401400e464484004000000000000000000) :=
  ⟨k 4 6 3 5 11 0x13b440b734d91d18f4adbb6dd12e3527e570dc1e6ef33c0dd75225eb9ddfd98af0fa5bf315ac72525b034bbaf93159289734c021ba9d7d2cc98af1c069d0a6a9c0aef8ac1e974cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x31001040000000000000000000000, 0x200000000000000000440401400e464484004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x315984ddb391f91ac3136a5b0d96ea7fa7561ead8c292953d8fa2e643ecd1cb693331b67cf753a52d55f8b7985663561cb32edb5c949d4c28d7523d99a5a96eb14d9661d6e59930ce145422cdb6ddf0c56a452d1275d9b115b96fcc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x400800031000040000000000000000000000, 0x200000000000000000400400000e465484004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x5f3baddfd5d4da6f29b0e3495f4b0c89d4e43442925b4d31b2dde5cbfe92eb312fe905bd5db747b828b7627e3be66344f5f75df1a5724e3eb01b257940ca6dc8bfbe5117d5aa3d2d56eba3cd8689663f1a8d51a24fd2496255322d974b153ae4332765fe6ef05816df1efe901a1c899e41449f8d9ca081e092c87d6fcc168902d4a28dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x800031000040000000000000000000000, 0x200000000000000000440400000e465484004000000000000000000) :=
  ⟨k 4 7 3 5 16 0x3140fa4c651925a0e2ae7a07a9e67ca770fa5c93a90d09aaa50c3674b04ff72a21f9ecb15a67ca45b90c56d32549bbf392feb8c91775605cf92a106734aface2bb721a2cecbfa3271494e3c9f1a801f2479b4df3896c2410ed7bf7a10868f72ef659e7ce25dd3a81c4b6bbe663e4d9197c94ae52e304a13e8781965faedba47a1c89bf392e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x2031000140000000000000000000000, 0x200000000000000000400480000e465484004000000000000000000) :=
  ⟨k 4 6 4 4 9 0x32d6c89cc30e3283b5fac14bb91d8f6941b2ab00844fc6c9f99ca2af1ae58e04d0baac54121cc82204a5ab2c3a8de2f8696a96e106d96cf65398c61268911b0d0baca0fac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x2031000240800000000000000000000, 0x200000000000000000400480000e465584004000000000000000000) :=
  ⟨k 4 6 3 5 11 0x44c2d6e45e15b2d9ac2f321517a0d6e61643456cede276e7258247817a3741a2b73a8cb84a0f3f918d46b73a92b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x2031000240000000000000000000000, 0x200000000000000000400480000e465584804000000000000000000) :=
  ⟨k 4 7 3 5 13 0x112e7a531f162fc26bcaf39ec74064e72e7ca85e37d0c1f8d66acd726278a44e04c972615e1d92e7a530e548e2dca98dc83a15c005f84948cd07d5a0daa4be269130c46aed6bcb91580d32bae25857935dbb1ccbf542234c9f50565342b95f44664dcd4b9c9012eec6ef0993719ad0bd29072364e132528c3cf839ce01be90d0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x2031000040000000000000000000000, 0x200000000000000000400480000e465784004000000000000000000) :=
  ⟨k 4 7 5 5 11 0x6240b953902d5665e9b4ab319cd75addbb0ce64c269d4e4cbf873e72435196da0636e709841aea436498fc759339930ae73279c88c8e6b585a7192415a0c9265ce4956b4023af29ab7a091a565351b95e2422f8046ad6c2f279f1fa6d779eab8198feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x80000000031000040110000000000000000000, 0x200000000000000000400480200e465484004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x39ac5fc52f14d32dbee79027e487b415e32c4c59a16c37c077dafae8b65a15d948be3df551982f121e835371ff1853fcb13166158214742488fa6d9fcfac4ac16aa514472a03f198c53a3d87bbe48857c00afe341e928d01a1c2a12eea6e1d0b72eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x80000000031000040010000000000000000000, 0x200000000000000000400480200e465484104000000000000000000) :=
  ⟨k 4 7 3 5 14 0x655a42e9943ad7d7497605716677fc8f329bf5d925331acdc7957b0d700d569cc268971391c8994d0acee41907637cb178e7e599a3ab6f815d145980f39b918e868f23999f1a43020a91c0903337dcc8aba2d3287fd49c15018d5478cc8dba4d46fd7635a0ac5990d8e00d2e05e745a81a5952b6e3f4c16e67dae86db66e6d31e74bc9919ad13ad58d99d57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x200100031000040010000000000000000000, 0x200000000000000008400480200e465484004000000000000000000) :=
  ⟨k 4 6 2 5 11 0xe6d1e8bbb479c56d9dbe468f66bc8e67952389309bb5d171350f136c64787eb7cb96d6158b369b0169c8d6b0d2e767d7a5f6e19ada5aec46cd653b1e241319131572daeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x200000031000040010000000000000000000, 0x200000000000000008400490200e465484004000000000000000000) :=
  ⟨k 4 7 2 4 13 0xe6b2e3770e85865010b18b3152269577e5b38120695f32dbf7a12bbda6c3eb908902f9db6ee3a15f0f0059d56b9c38b70ad329de5ba1057a9a2cc16c56035329580d8a92ed69bdf08662abb38ab92775af330943e56c66008862a4159913beee77ea03ad026d4d22fac967458ac960347bf55578b483256c342b41b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x31000040010000000000000000000, 0x200000000000000008420480200e465484004000000000000000000) :=
  ⟨k 4 5 3 4 8 0x1145b8ab178e6a8b78e67395a3cdb990d16fca3c62e3dace84aafab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x200000031000040000040000000000000000, 0x200000000000000000400480200e465484014000000000000000000) :=
  ⟨k 4 7 3 5 11 0x126804dfad280445c668cd7e7830572c6691cd6c5e4465d65bbf802e113b901f75d8d324adcec3a8aede49a28f36ef4347bf8e2b94ea6428c9ee699bb722df377d912d93a291ec699d222701b992db6a9adce66d33ead5244e5b1e77e86fb2eb7e30e55683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x2000000b1000040000800000000000000000, 0x200000000000000000400480200e465484014040000000000000000) :=
  ⟨k 4 4 3 4 6 0xc5a87bab3fd3e7e88b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x200000031000040000800000000000000000, 0x200000000000000000400480208e465484014040000000000000000) :=
  ⟨k 4 7 3 4 15 0x3e48983db3b974df487097f57bb3d7369b47f822703f3e0093903f982d1612d1e64f168d7efb9b078dcc56cfe3ca683e5bc98cbdc59f29dd74a808959b2ed72b91026e57635663fd439ad4398f95afe523c66f8db99bd6bc598710685a2a2b73ce50d4395079b2d504d8afc61cb190cd24722322327d8748625dd861b9ae5b815be4c22a1e3843f1811f247ca4afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c786 : Box (0x200000031000040000000000000000000000, 0x200000000000000000400480200e465484014840000000000000000) :=
  ⟨k 4 7 4 4 14 0x22add14860ff253a17f1526cf6436af9611643ca5d767050bb2a1a3de2faaf38662f325da978d7cb9b73a50ac48e154cea699322c3969ae11f2b7c64b5b997731a2d5f9c0e6539714e75c42df9a0d2691f1d2c5afdf0fa2c92a4ef681cbbe52abf239a3cf3f10577b439a0c89a2a52768b2afb3ddfd5aa50f59a3f0b7e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c787 : Box (0x80000000031000040000000000000000000000, 0x200000000000000000420480200e465484014000000000000000000) :=
  ⟨k 4 7 4 5 13 0x3e50e6921b918a53be268f24e8345c293a53d2633ab2eb3e90479cd20ec6dcd32142dc86c5293552ef55c7086c5ea5c139cdb357b65498f342d06e77b0ecd4979dabb749d9079c5763f1827d35dc8be16c348be772e07f639a0df9f2f865b3b734492e1f6bfc7c43a2f548bc2d7afc515aade2418562b4c0a43c976bd2ef942a12a0eab35b674af488bea⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c788 : Box (0x31000040000000000000000000000, 0x200000000000000008420480200e465484014000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5354ffcaa74f9252e8bdca9e877252665e16f2a9394a9f61b981365a812b96492bab59b291e2c7a6a7a0dd516604f482b44a5f25277e29f81b6f805d62d08f41d8ec959e2d0c9779232fe2ab9162b69f7ae2cef6e15d6aa1716615d0d23fa94faca1eebaa8b95a8715eca4b9e2bf106a5b9193c54ad4990d72479c9a50684b256729d2f152b65b3d66d7764dceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c789 : Box (0x40031001000400000000000000000000, 0x200000000000000000000400000e4644c4004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x15295d53b90dd6bcce4b9b046a37553c6ab814a6e7914b8ce839b7351b7dfa7eb811a287811174316385946e2335a8df417351bf34655848d46174291294514ceb3b51fa6237525d20b22c32ac42e45c988a8a7fe67abdf7e0b71bf30668b61f46e85c8ba3e442e45d6974eb3aa4d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c790 : Box (0x80004031001000400000000000000000000, 0x200000000000000000000404000e4644c4004000000000000000000) :=
  ⟨k 4 5 2 5 10 0x464d9aa87bf39c83791dacad22c591d5eeb24ce5235d24b9a520d95a3588dd2167010a86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c791 : Box (0x4031001000400000000000000000000, 0x200000000000000000008404000e4644c4004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x6aa57465529a215e4675ad22cad229004e002edf6f04a84cdc6a3c62ba5790a2c6c97660572da45a577e766ebd091e2a8cc9d8d23c5815e96837f259618573354bc5322ebb42b2976648fb2840228d2b59b20890be2d975bd2a75b2d18e7018de89fef75daa529c884ce72a5c06b11aab295e411774f16a2c12939b291916a372fee49ee90b85382d59833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c792 : Box (0x31001000400000000000000000000, 0x200000000000000000000404400e4644c4004000000000000000000) :=
  ⟨k 4 6 4 5 11 0x3675be1cf9a8922e0cf12040cc1ccddbd580445d869782eaa9322dab44f874229e4553a66eb21cf05d2c72ecc3b2dc391653b962b70033aa664c8b758265b1599b15aa9d220a5d530e3f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c793 : Box (0x831000100600000000000000000000, 0x200000000000000000000400000e4654c4004000000000000000000) :=
  ⟨k 4 2 2 4 3 0xec8302f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c794 : Box (0x80000031000100600000000000000000000, 0x200000000000000000000400080e4654c4004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1da9b65be2d096e6cd692b45847b6d111c31833c54bce50fadd06e8c8b42d8695f6343831f92293227459a509c4479a5ab3beaf1116a4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c795 : Box (0x31000100600000000000000000000, 0x200000000000000000008400080e4654c4004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3ce97e4af86699320521d4b2ca30d7066ac3dca1cafdc8718ba19d12a21dd6883dce2882af4ba2c2691ea4ce1d05644c148bad2148865a13450f93749a923fa5119f170adb569ccc6fd2213fca1d86b96087fefe91c80c46e8c6b3586fc79335dbb982d59b572b65b96df1a0422a74c33c1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c796 : Box (0x31000100400040000000000000000, 0x200000000000000000000400000e4654c4204000000000000000000) :=
  ⟨k 4 7 3 5 15 0x272279c8537552c1950dca90b1ceaa17aa27519134ce1d0f99ae43accb14d8df6ebb6ab9171ca2db8434638d92ad26dde0126d3f5407794cdcedb08e937484a1a688c8b5da5ca48d39c26813e2e0b5643306bbfa49bc310855a374a354e280985795d5cf0cab3bbcdb6db7159391dedd1178a43382e084992e45d160cd52556dd13951e50b0adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c797 : Box (0x40031000100400002000000000000000, 0x200000000000000000000400000e4654c4204040000000000000000) :=
  ⟨k 4 7 3 5 11 0x7943b282a8f4b45cf4580c91d06347a9820d0ba7ed075ac722dd245cc684dd2dc1bf8fc0294262b5015292a2086b718e4abba6a9a3c1b24467b5a4d52eacc722911b0d22c165bf111f05e2e660b8a74956745833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c798 : Box (0x31000100400002000000000000000, 0x200000000000000000000404000e4654c4204040000000000000000) :=
  ⟨k 4 7 3 4 12 0x113599ce87831b215e548ee4c968b325b55f95498dfca641c167a3ddb25c5bd57b1a1c16e14d19b163b7876acbaae34b61bd5d76e9c8b21ba91cc60b14d0bd513a1e0a6341b90e69644d96b5f8795be30660a6722e1378819f0e8b85b0b419b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c799 : Box (0x31000100400000000000000000000, 0x200000000000000000000400000e4654c4204042000000000000000) :=
  ⟨k 4 4 2 3 7 0xa499706f49e283cd5460de93744ba331c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c800 : Box (0x40031000200600000000000000000000, 0x200000000000000000000400000e4655c4004000000000000000000) :=
  ⟨k 4 5 2 4 7 0xbb46f7226419a2e4d40e9726f5fe48bc1fa54b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c801 : Box (0x40031000200480000000000000000000, 0x200000000000000000000400000e4655c4204000000000000000000) :=
  ⟨k 4 3 3 4 4 0xc5d395273d403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c802 : Box (0xc0031000200400000000000000000000, 0x200000000000000000000400000e4655c4284000000000000000000) :=
  ⟨k 4 5 2 4 8 0x5648f42ff42e62890011de66877f6ff5275e95fa89d68cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c803 : Box (0x40031000200400000000000000000000, 0x200000000000000000000408000e4655c4284000000000000000000) :=
  ⟨k 4 7 3 5 14 0x9049d62ba403adba114cf05faa534f1498fc62a59a6fe34b22d36cd00d3e54c7d5e0fb294c34583d06c1e45b72f214478274e94c138dc1c512f46f5e0d8451501a2f169fa279ad1225f560cf1c5d3d119c122437ae58bd2f064349b817d206629859bc00dfa5b8e9799a8da6b71d6d6439ad0cf85dbee3bfebd2b12d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c804 : Box (0x4031000200400000000000000000000, 0x200000000000000000000404000e4655c4004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x869662b8522e66a37d074d368257eb4951c5654f5e502fd5a251ba8c068d578ad18a8cf769539ac99fa9df6ba301a4311a142dc8899bad338822e074a2ac4becca83399a0c4a1872e148f4983e69eb419cd52c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c805 : Box (0x400031000200400000000000000000000, 0x200000000000000000000404400e4655c4004000000000000000000) :=
  ⟨k 4 7 4 5 15 0x137cef4edd96916d976fe75dba79163b4ce2b9cdd2647ad9457d2a3604385ba59160362e26e30bbb11afb2339b25267767596670e1f685b9242bbb731a5dd46a37c6053620b31afab7af4f6d6bf486739bd5e677c614cc88b12c16c8ce6c09b098cd924d06c2a5e0b65326f5e2455ab7261fd2bb4c88ef5a0d954b22c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c806 : Box (0x31000200600000000000000000000, 0x200000000000000000000444400e4655c4004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x4ea70e632232dc3a508924ef2414bc53d70b78966b9e43d4678c5529e59e74bc182f13de8305e5324a64452c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c807 : Box (0x31000200400000000000000000000, 0x200000000000000000000444400e4655c4204000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa716c56458b70fe76cbd74951a271ba33ab8522c33b25c88926320efed7a74c827ad86d27ce2c19dea8b7f19cfab6260362826db614bb322e6b2662af4ea2df3841df3a971bdebf52e116035da14a6e47d57764d6c58abab33ada0416f5b42bb105b8d6c34abeadeab684dc631009de4ab47cb9b6abdb631a3322c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c808 : Box (0x40031008000400000000000000000000, 0x200000000000000000000400000e4657c4004000000000000000000) :=
  ⟨k 4 7 4 5 13 0x22d527501340ec4666ab492e18e499ad0394f70bf07c8d7284a6e8348bad372adfcb07b964cb3a2f8a0b31acd914df56aad64876a5d870599645ae49bc66334cca3b2441191ed8d746f8049b82d6bb5b4df159905996f5b6d2609eeadc9bca7aa24654c77aa04f90b5f573b6f324cb69172a27f570a8c470f23f502d6ba7eb308f5561997e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c809 : Box (0x4031008000400000000000000000000, 0x200000000000000000000404000e4657c4004000000000000000000) :=
  ⟨k 4 7 3 4 11 0xada94ba09a3780d26a0e52c5ccb1788a990c86ad6299685e52546ad59a4d61864cf94ab783db267b4d2a643919568b5451248be532e6732018de13569066365975c5443529741a679508b82d59ba4aa4eaaf46592a97b3f88c64302d193957c59390dc60de04adcc765a4d5aeacb6f5224a9ad1931cef5e8a8cb6b08a93996eb216b71933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c810 : Box (0x400031008000400000000000000000000, 0x200000000000000000000404400e4657c4004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6364e1b706a364e435931cd48cde4e659476c81905dce68ff42b12dabc9a37d245bf1e558b01cac8e4998fc7136b225d92320f856bcbb9075afb212d19e301a955483ca9acd16f67b00492f1e680604a44af51de3d73c4426c2470599645c8d13d6f5cca733e31aff25598fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c811 : Box (0x31008000400000000000000000000, 0x200000000000000000000444400e4657c4004000000000000000000) :=
  ⟨k 4 7 5 5 12 0x1b2b982e164eca94e32a5d9509a0de2e0b748b322c171549aa957e325a37b4d26e889006f9d9965a13a86b62779f3af04f0db23470fc5d44cccb472983cc8a5d86a0dc1f8ff2d484e222c0b31c2d8269af427b27d7c41723d19260ff2c67db54bc57802d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c812 : Box (0x31000000400000000000000000000, 0x200000000000000000000400000e46d7c4004000000000000000000) :=
  ⟨k 4 7 4 4 10 0x8a83568dcda6c7029a5a24dd554bc16e5924aa0916523d0d5923c72fac95e232664922ff981817f9755cb97127c3fca244d40966a55074dbc341235dbe1e80ba2c56fe78607f550258e745148e9225e7854bbd60585663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c813 : Box (0x4031001000040000000000000000000, 0x200000000000000000000400000e4644c4404000000000000000000) :=
  ⟨k 4 7 2 5 11 0x2ab955f4ab4b5606740373cc9c1ba50a98ad06ff7ccdd1a8dc62aa11e6e07d28dea3d1dd213d5b5baf0493e19f4a3a18ad360374209f7ef93a50a9fa48681781f5a8cb698d870b8d772e28f4f4a2531d0d30a772ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c814 : Box (0x4031000100040000000000000000000, 0x200000000000000000000400000e4654c4404000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1191503cb699714e997adcc71238c99bac338a0331db89316a8992d862c26739b5260935a4e419989c8f1070cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c815 : Box (0x4031000000040000000000000000000, 0x200000000000000000000400000e4655c4404000000000000000000) :=
  ⟨k 4 7 3 5 13 0x267a053c8025260e20c663649e991dc43ba0c453709a24dc64cf18ab6d378919eaab5b26418cab75dbd46dbe0035f73c5186b37aad54624d69a983ab0a8c60922550ee3cd070ce1023d21023aeb3eacb6810c9a4df532d438ce68f189d7f24c98a91f8a67e510c5659f5c8d568f4bc062db632e6b2ae9402d1802f167267ad39feb1569a54ee9da8ad8ad028e19833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c816 : Box (0x400031000100040000000000000000000, 0x200000000000000000000400400e4644c4404000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3ab0fa75226db4d9f439bbc89c96f366fd2f6344879f1eed9643301f274bc33c70c66eed3670dc72c5b0c19ce6b224ce9a5c6dbe333ef2c96419dafdecb419b167345b9170c060fde11d7a62e0b9af822e6b32f1476a776beb3597269401c3775660f759a03e1fd6a3707e038ea3479f7a7722433bacc789e03922f81d87493662d0510cd86d5316df24be1913b0ee56867d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c817 : Box (0x400031010000040000000000000000000, 0x200000000000000000000400400e4645c4404000000000000000000) :=
  ⟨k 4 5 2 4 6 0x24a059bf445d465e2d43f9d8f85bd4c52c02ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c818 : Box (0x400031008000040000000000000000000, 0x200000000000000000000400400e4745c4404000000000000000000) :=
  ⟨k 4 7 4 5 12 0xe58857e879baf1ca88b35c1d2696edee166bd3e1cacb761bcc6bf73b4cc78a6595771d65a25bfa66599e718b3c8f7e5b99c0b9af18aa8bef598afb42ce964f3455ba8b76bc26c574bb79539c95732baf8663781802fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c819 : Box (0x400031000000040000000000000000000, 0x200000000000000000000400400e47c5c4404000000000000000000) :=
  ⟨k 4 7 3 4 14 0xa37f9c4fc5acc7503916c52440a77dd8680ebcc824f864920b462cf29dc043333e6d75bb42cf186a859f5fe3878f82ad2b18e8c76ab91759c5a25c8f1aaf87ad06b348b529de1bcd7566be703bd665b2f1e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c820 : Box (0x31000100040000000000000000000, 0x200000000000000000000440400e4644c4404000000000000000000) :=
  ⟨k 4 7 4 5 16 0x1122fde674ff63a1750270a3666f6044a361696cb39bcd38c3bb4973916d87d41cfa68538dae7be7f5da9303bdf376c56a3066b9fbc160ba251fbcfdd69dd138c0600d99a249749f0fbe6b32f146fa4b565421b79f2266f7598e3245fe926fd30ee83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c821 : Box (0x31000000040000000000000000000, 0x200000000000000000000440400e4645c4404000000000000000000) :=
  ⟨k 4 7 4 5 13 0x4d11ac9319978c26d3716417b2c4584d23f5255cc1108ba69372ff2fab6ca051ba9519699705e172f5bd418d1cfb7bad4cf522cd2b01a9dc05a41e6e04cd96cce6e660b872999476f364535997a962ecde768f7b6663ead9267db7be0376da67beeb4f664b4b699bb1cf434112dac0999e23776db2ab623182d41873f1fd6a354687722d8508a9bb53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c822 : Box (0x44031000000000400000000000000000, 0x200000000000000000000400000e4644c4444000000000000000000) :=
  ⟨k 4 6 2 5 10 0x153536b6973bafbd946f5600dca76312667d642685ea5a1fa5e26b3e2b4b999ecac1fb8ad0bfab11a251254a4c52fdc097c71fd6037afba608de4c73ce409a31460cf0681fcf29ace25f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c823 : Box (0x6031000000000400000000000000000, 0x200000000000000000000404000e4644c4444000000000000000000) :=
  ⟨k 4 7 2 5 13 0x4d93dcf392ee4375ccc9e40468196e3f8588fd5f29534500f45453d96ed665a1693489f2f299687d96935d7ab4ad5544ed920aadbd473810c9bf32da04b8e8d6871953ab7502e87d9719c6297b260535c665833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c824 : Box (0x200004031000000000400000000000000000, 0x200000000000000000000404200e4644c4444000000000000000000) :=
  ⟨k 4 7 4 5 15 0x10e9ccf22ed348ee106490bc0f23824480689fbb66b21c67a6a1e25a57d5e25c9924bb2e21f1689f35a3948dfb5336cf795017690c0665d8da69934d23c8c96cfd4c378844658160cc2684d118644e6535c8b3d2cdf6a47918332a6f9c4bb722ff569454a1cb92354a1d46910cb12febe4f5ea36ce6589eb5a2a2bb365b75c94a755bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c825 : Box (0x4031000000000400000000000000000, 0x200000000000000000020404200e4644c4444000000000000000000) :=
  ⟨k 4 6 2 5 8 0xc52f2ee43d0bc47aa65c2a5ef5d7d64b697332c1984d03b2d33cb815d9ecb09b9409bb5b12d5152f21d5b0d29b9cc368b722ccbb1b2d4486e567b2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c826 : Box (0x240031000100000400000000000000000, 0x200000000000000000000400400e4644c4444000000000000000000) :=
  ⟨k 4 6 2 4 9 0x9685f44a97a6a9226ed73c6d9ae8aa9aa488f4c4745d94f92da6ed462e86ca74a94ee19d135e530706a9060d6436893285a96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c827 : Box (0x40031000100080400000000000000000, 0x200000000000000000000420400e4644c4444000000000000000000) :=
  ⟨k 4 5 2 4 7 0x9c837b1a275003716d86c568b35a615ce68f1c98dee62406e9946585a615a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c828 : Box (0x40031000100000400000000000000000, 0x200000000000000000000420400e4644c44c4000000000000000000) :=
  ⟨k 4 7 3 5 15 0x68f052bc990a4e68cd7634589b35b1089a2a35a809973932b685e9de6889a642a6886b9fc00ec624e72679501295f4bd6dbbf4250a80359bc30a66dbafa7712056d459a5461fd73b52b94753bcd756b359b8555f7689824c87b74b4ef8029f60b7bb897e8b16cd754c468bea8bf5dd27389bc26b9da4cd268a569b9d26b9f860351833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c829 : Box (0x140031000000000400000000000000000, 0x200000000000000000000400400e4645c4444000000000000000000) :=
  ⟨k 4 5 2 4 9 0x3d6cf00520587226971922a6028b30bea6dd7b3adbd4c3609ede24d12ad2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c830 : Box (0x40031008000100400000000000000000, 0x200000000000000000000410400e4645c4444000000000000000000) :=
  ⟨k 4 7 2 4 13 0x3bd1e3375a2253bc171dd8356f4236774e36d325636ed69dd1589dd34da0505fcb22c77bf5f39db46364b780f32ca1f6063e3c13d90d14fbd6978259b85312f13e92a1970d869b7dacb2040afebdcfd28f66710bf4788590d5bc33630adf2149ac47c9f633761b4c0ac33458e5529de09d336b1134a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c831 : Box (0x40031000000100400000000000000000, 0x200000000000000000000410400e46c5c4444000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb4354b65af7d1e8375b19f2a21674c4cad644ade8b7f252d32a3d502695cab87261e338700a38ce091d3546a5a6507a5da5c8b52a85d9373b7dd48d5af562885f9361a1414c5fa3c43f03b7466ff4b275b6d22504c2b11812244f411547537684990dce29d2b32c06852d775b9dc597dc96a775efacd425683b1a289ece4440a16b16df70218d5189333feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c832 : Box (0x40031000000000400000000000000000, 0x200000000000000000000410400e4645c4544000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6ed757a59c1905df2a70aed865aad16fb27499b2ce67b52d5099394f06d2a7312dad88cf6666a24d2750666785645d37⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c833 : Box (0x31000100000400000000000000000, 0x200000000000000000000404400e4644c4444000000000000000000) :=
  ⟨k 4 6 5 4 10 0x22835dbd8e24b8d390ccb75b420925d674b59a137060cd97ef2223f7c96cb6a44e2c19924cffbc880c01f0ca6de6dcc9e64aa61349419bb3e491226c1c19f0eb3b27de676126ab2ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c834 : Box (0x31000000000400000000000000000, 0x200000000000000000000404400e4645c4444000000000000000000) :=
  ⟨k 4 7 5 5 13 0x1e70037d2cca5faba5de7758d790c890ffa19a31f1e63745b853b0e8560ce1b0edafc8e858861bf9026140cc0b5591a270497321a502e9fe344b8510cc6e0f095ed21759d43fd68b01d68112b06655ae572b5f25460df87d58244b548316a7d521233cc2c7b2d5268fcab926cb4831e54f5d8d9247fafcec36eba15fa4863b644d1560906fc3eaccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c835 : Box (0x40031000100000040000000000000000, 0x200000000000000000000400000e4644c4444400000000000000000) :=
  ⟨k 4 7 3 5 12 0x3544e45e951c658e88518fa3edac72a685eaab11bac89aa44e8463ca8822bbc53a302cd546ed65c018348bebb7185cf47c9bad29ce780ad01e906587d76343854d475b508f9b6cdcaae2d88846c795e48772a614fab06659005c753601fab10d3689a683369ba5e8c173a17de9402f50023523ad33a4e1f7a8d83913baccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c836 : Box (0x40031000010000040000000000000000, 0x200000000000000000000400000e4645c4444400000000000000000) :=
  ⟨k 4 6 3 5 9 0x2d83d2f320c896260f1ee44834c91e65d8d971a2c66a32960b22e72e7020376e6a30eed8d1aefb3950ad071ae9460663b50b82695e3adc0814fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c837 : Box (0x40031000000100040000000000000000, 0x200000000000000000000400000e4645d4444400000000000000000) :=
  ⟨k 4 7 3 5 10 0x6a99226297ca6257e90a00d600cd1305e334cd2b12d021f9902f44a113074ca164aa34acb29dc8b83297463fd03e8519968a7790f5468483fae76b1703db3ef35ba3e9b7dc29a019d243b80dae6a686d5a2ceda62d352d0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c838 : Box (0x40031000000000040000000000000000, 0x200000000000000000000400000e4645d4544400000000000000000) :=
  ⟨k 4 6 5 5 11 0x2a8da211c29576a242dfb260ee7a23678b830668aa7648375a1b782d94b9758a6c2270aa36e7f5e24f20401f80ee496264962f1305cd6946f52ddd99ed6a54563⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c839 : Box (0x31001000000040000000000000000, 0x200000000000000000000404000e4644c4444400000000000000000) :=
  ⟨k 4 6 3 5 12 0x149c51e037117582dabd8659d2c5a8cc7b55e94f132f95d620303223ddaecc8bdda0773a1286d73552e64b6efd0234489cb963aad4689977605764c051a7a555675fa80d72ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c840 : Box (0x31000100000040000000000000000, 0x200000000000000000000404000e4654c4444400000000000000000) :=
  ⟨k 4 6 3 5 9 0x49b9c13a1e534abf5033abed741d0530c837b100941bd821d5e05fa81fea0ddc929a4d22dd5be7d5881406664eccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c841 : Box (0x31000010000040000000000000000, 0x200000000000000000000404000e4655c4444400000000000000000) :=
  ⟨k 4 6 3 5 10 0x295560fac9562b483ac791ba498a3ea0665341b8ad4afeb14877648ab9163aac76be46b0db059e52aab09a94ecc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c842 : Box (0x31000000000040000000000000000, 0x200000000000000000000404000e4655d4444400000000000000000) :=
  ⟨k 4 7 3 5 15 0x992bc66817ca75b2d16fb30437d3e9ef4a0de4c3bd52f55781625f4d4a0de27814a40ba640855aed02d0b01a2902d92e7907429ea486e8d0228722df4d12eabe50a11655d8d12878ed73a8c9bc38ad78374085957f5f576982124cccd2bfeb12766ca042595f22fd28d09e0545d6741b92fd7535f3b58e6d484695e4c11a579a7c4b49be40765bb322ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c843 : Box (0x31001000000000000000000000000, 0x200000000000000000000400000e4644c4444440000000000000000) :=
  ⟨k 4 7 4 5 11 0x4a682f31d2ea9b3c082dc84b0ee8ae89b67224172ae589e195e6c38585aa70b25e4db3f26d939488d8173b1bca098a3173ba5e72991be472ff240c65c454ac4b518a9e6cbd84ad86b96592259dc0ac975e764bbc19e4db39b14ee344b59eeb11953c463ad7932b85c12c9689153461b4a80dc98acf4af7b3faaf76190eeb0dbcb044657712ca8b452c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c844 : Box (0x31000010000000000000000000000, 0x200000000000000000000400000e4654c4444440000000000000000) :=
  ⟨k 4 7 4 5 12 0x52f5e0dc550b2caed320c8930cd1eac31ecd1aa668352b82e960fa9a87ba1e6c42ae46a3586d8ccfa1a67c941e0e90ab42c4b04c19f6712fa4098067d50cf94ceead7f12297f574a6cc08640cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c845 : Box (0x31000001200000000000000000000, 0x200000000000000000000400000e4654d4444440000000000000000) :=
  ⟨k 4 5 5 4 10 0x3e5a68e7e26a97865b3248de5cd0b478b4bb9283083bf421fe72c363b4b9bcd52ec68483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c846 : Box (0x31000001000000000000000000000, 0x200000000000000000000400000e4654d4644440000000000000000) :=
  ⟨k 4 7 4 4 12 0x49ebec853f7e2f5e96defb68d0293851bdd9ca493b04736b3b05e56c8bf0b59f92b66a4dd803d9a5cd03b6cec107890668d54180e19e4d36e735769570c36f6354966c7a3c4af7503b0a3f40120bb2e46cb611662a479d599826ccb73a618c3fad468b722e831be83cd1685ae4b6f73cab2ed10b37632d8a6a37698b74a6a13720d74b695d99575376a19d8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c847 : Box (0x31000000000000000000000000000, 0x200000000000000000000400000e4654d5444440000000000000000) :=
  ⟨k 4 6 4 4 10 0x150a13172671a2655708e99d8173f525a344c3185312f9543ad63b130067448edfad02168943c69f28b99d0a68595625fe5f2602997219ca970c215d6802fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x310000c0000000000000000000000, 0x200000000000000000000000000e020000000000000000000000000) :=
  (s 94 (s 128 c0.h (s 146 c1.h c2.h)) (s 86 (s 124 c3.h (s 129 c4.h c5.h)) (s 84 (s 62 c6.h c7.h) (s 124 (s 62 (s 128 c8.h (s 146 c9.h c10.h)) (s 78 c11.h (s 80 (s 150 c12.h c13.h) c14.h))) (s 129 (s 128 c15.h (s 142 (s 62 c16.h c17.h) (s 62 c18.h (s 122 c19.h c20.h)))) (s 79 (s 128 c21.h (s 122 c22.h (s 131 c23.h (s 127 c24.h c25.h)))) (s 119 (s 128 c26.h (s 142 c27.h c28.h)) c29.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x31000480000000000000000000000, 0x200000000000000000000000000e020040000000000000000000000) :=
  (s 62 (s 95 c30.h (s 100 c31.h (s 65 c32.h c33.h))) (s 83 (s 95 c34.h (s 60 c35.h (s 81 c36.h (s 123 c37.h c38.h)))) (s 139 (s 95 c39.h c40.h) (s 146 (s 41 c41.h (s 48 c42.h c43.h)) (s 153 (s 48 c44.h (s 72 c45.h c46.h)) c47.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x31000084000000000000000000000, 0x200000000000000000000000000e020440000000000000000000000) :=
  (s 84 (s 146 c48.h c49.h) (s 79 (s 95 c50.h (s 75 c51.h c52.h)) (s 89 (s 75 c53.h (s 63 c54.h c55.h)) (s 129 c56.h (s 124 (s 44 c57.h (s 54 c58.h c59.h)) (s 54 c60.h (s 44 c61.h c62.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x31004080000000000000000000000, 0x200000000000000000000000000e020444000000000000000000000) :=
  (s 134 (s 76 c63.h (s 97 c64.h (s 132 c65.h (s 146 c66.h c67.h)))) (s 129 (s 132 c68.h (s 139 c69.h (s 76 c70.h c71.h))) (s 124 (s 78 c72.h (s 62 c73.h (s 142 c74.h c75.h))) (s 119 (s 132 c76.h c77.h) (s 99 (s 120 c78.h c79.h) (s 79 (s 123 c80.h c81.h) (s 89 (s 121 c82.h c83.h) c84.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x31000080000000000000000000000, 0x200000000000000000000000000e024444000000000000000000000) :=
  (s 78 (s 122 (s 85 c85.h (s 75 c86.h (s 105 c87.h c88.h))) (s 134 (s 130 c89.h (s 83 c90.h c91.h)) (s 130 (s 92 c92.h (s 128 c93.h (s 140 c94.h c95.h))) (s 126 c96.h (s 106 (s 128 c97.h c98.h) c99.h))))) (s 82 (s 62 (s 130 c100.h (s 150 c101.h (s 140 c102.h c103.h))) (s 126 (s 128 c104.h c105.h) (s 150 (s 128 c106.h (s 132 c107.h (s 83 c108.h c109.h))) (s 54 c110.h c111.h)))) (s 66 (s 126 (s 92 c112.h (s 80 c113.h c114.h)) (s 122 (s 134 c115.h (s 62 c116.h c117.h)) c118.h)) (s 106 (s 84 c119.h (s 80 (s 62 c120.h (s 58 c121.h c122.h)) (s 88 c123.h c124.h))) (s 75 c125.h (s 84 c126.h (s 80 c127.h c128.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x31000004080000000000000000000, 0x200000000000000000000000000e020080000000000000000000000) :=
  (s 95 (s 117 (s 151 c129.h c130.h) (s 75 (s 133 c131.h c132.h) (s 124 c133.h (s 57 c134.h (s 69 (s 70 c135.h (s 159 c136.h (s 68 c137.h (s 152 c138.h c139.h)))) (s 81 c140.h c141.h)))))) (s 105 (s 90 c142.h c143.h) (s 100 (s 123 c144.h (s 131 c145.h (s 117 c146.h (s 75 c147.h c148.h)))) (s 102 (s 85 c149.h c150.h) (s 94 (s 85 c151.h c152.h) (s 92 c153.h (s 123 c154.h (s 81 c155.h (s 67 c156.h c157.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x31000804000000000000000000000, 0x200000000000000000000000000e020080080000000000000000000) :=
  (s 139 (s 124 (s 141 c158.h (s 123 c159.h c160.h)) (s 75 (s 133 c161.h c162.h) (s 69 (s 120 c163.h (s 127 c164.h (s 122 c165.h c166.h))) (s 89 c167.h (s 96 c168.h (s 159 c169.h c170.h)))))) (s 127 (s 69 (s 134 (s 153 c171.h c172.h) c173.h) (s 119 c174.h (s 94 c175.h (s 84 c176.h c177.h)))) (s 133 (s 75 c178.h (s 69 c179.h (s 81 c180.h (s 117 c181.h (s 105 c182.h (s 87 c183.h c184.h)))))) (s 115 (s 134 c185.h (s 132 c186.h c187.h)) (s 151 (s 67 (s 119 c188.h (s 124 c189.h c190.h)) (s 85 c191.h (s 61 c192.h c193.h))) (s 145 (s 67 c194.h (s 69 (s 55 c195.h c196.h) (s 141 c197.h (s 55 c198.h (s 73 c199.h (s 61 c200.h c201.h)))))) (s 67 c202.h (s 85 (s 124 c203.h (s 69 c204.h c205.h)) (s 157 c206.h c207.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x3100000c000000000000000000000, 0x200000000000000000000000000e020880080000000000000000000) :=
  (s 67 (s 125 c208.h (s 80 c209.h (s 120 c210.h (s 70 c211.h (s 75 c212.h c213.h))))) (s 70 (s 74 c214.h c215.h) (s 94 c216.h (s 82 c217.h (s 73 (s 90 c218.h c219.h) c220.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x31000004800000000000000000000, 0x200000000000000000000000000e020888080000000000000000000) :=
  (s 94 (s 66 (s 120 c221.h (s 70 c222.h (s 40 c223.h c224.h))) (s 69 (s 70 c225.h c226.h) (s 81 c227.h c228.h))) (s 74 (s 100 (s 134 (s 52 c229.h c230.h) c231.h) c232.h) (s 84 c233.h (s 124 c234.h (s 69 (s 134 c235.h (s 126 c236.h (s 144 c237.h (s 129 c238.h c239.h)))) c240.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x31000004000000000000000000000, 0x200000000000000000000000000e020888880000000000000000000) :=
  (s 89 (s 115 (s 67 c241.h (s 71 c242.h c243.h)) (s 123 (s 85 c244.h (s 67 c245.h c246.h)) (s 107 c247.h (s 131 (s 75 c248.h c249.h) (s 75 c250.h c251.h))))) (s 85 (s 119 (s 67 c252.h (s 75 c253.h c254.h)) (s 107 (s 94 c255.h c256.h) (s 123 (s 94 c257.h c258.h) (s 115 c259.h (s 127 c260.h c261.h))))) (s 93 (s 67 (s 127 c262.h (s 75 c263.h (s 115 c264.h c265.h))) (s 115 (s 81 c266.h (s 84 c267.h (s 94 c268.h c269.h))) (s 107 c270.h (s 75 c271.h c272.h)))) (s 105 (s 75 c273.h (s 81 c274.h c275.h)) (s 81 c276.h c277.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x40031000000004000000000000000000, 0x200000000000000000000000000e020084000000000000000000000) :=
  (s 95 (s 145 (s 149 c278.h (s 85 c279.h (s 61 c280.h c281.h))) (s 127 c282.h (s 133 (s 146 c283.h c284.h) (s 141 (s 97 c285.h c286.h) (s 151 c287.h (s 135 c288.h (s 137 c289.h c290.h))))))) (s 99 (s 145 (s 61 c291.h (s 65 c292.h (s 128 c293.h (s 121 c294.h c295.h)))) (s 115 (s 146 c296.h c297.h) (s 97 c298.h (s 79 c299.h (s 121 c300.h (s 133 c301.h c302.h)))))) (s 97 (s 75 c303.h (s 135 c304.h (s 87 c305.h c306.h))) (s 96 (s 135 c307.h (s 75 c308.h (s 83 c309.h c310.h))) (s 92 (s 79 c311.h c312.h) (s 94 (s 146 (s 145 c313.h (s 135 c314.h c315.h)) (s 128 c316.h c317.h)) c318.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x4000031000000004000000000000000000, 0x200000000000000000000004000e020084000000000000000000000) :=
  (s 96 (s 100 (s 81 c319.h c320.h) (s 135 c321.h (s 107 c322.h (s 65 c323.h c324.h)))) (s 106 (s 97 c325.h (s 95 (s 75 c326.h (s 135 c327.h c328.h)) (s 94 c329.h c330.h))) (s 131 (s 100 (s 97 c331.h c332.h) (s 97 c333.h (s 99 c334.h c335.h))) (s 136 (s 117 c336.h (s 75 c337.h (s 145 c338.h c339.h))) (s 141 (s 81 c340.h (s 66 c341.h (s 76 c342.h c343.h))) (s 146 (s 81 c344.h (s 71 c345.h c346.h)) (s 76 (s 87 c347.h (s 99 c348.h c349.h)) c350.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x4000000031000000004000000000000000000, 0x200000000000000000000404000e020084000000000000000000000) :=
  (s 102 (s 87 (s 131 c351.h c352.h) (s 85 c353.h (s 89 (s 123 c354.h (s 120 c355.h (s 125 c356.h c357.h))) (s 81 c358.h (s 83 c359.h c360.h))))) (s 94 (s 138 (s 121 c361.h c362.h) (s 124 (s 90 c363.h (s 60 c364.h c365.h)) (s 128 (s 82 c366.h (s 90 c367.h c368.h)) (s 140 (s 123 c369.h c370.h) c371.h)))) (s 62 (s 100 c372.h (s 90 (s 79 c373.h c374.h) (s 95 c375.h (s 97 c376.h (s 96 c377.h c378.h))))) (s 54 (s 166 (s 90 c379.h c380.h) (s 174 (s 90 c381.h c382.h) (s 96 c383.h (s 121 c384.h c385.h)))) (s 46 (s 166 (s 100 c386.h (s 90 c387.h c388.h)) (s 100 c389.h (s 90 c390.h c391.h))) c392.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x31400000004000000000000000000, 0x200000000000000000400404000e020084000000000000000000000) :=
  (s 130 (s 89 c393.h c394.h) (s 140 (s 97 c395.h (s 83 c396.h (s 87 c397.h (s 95 c398.h c399.h)))) (s 132 c400.h (s 136 c401.h (s 128 c402.h c403.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x31000000004000000000000000000, 0x200000000000000000400404000e420084000000000000000000000) :=
  (s 122 (s 96 (s 138 c404.h (s 144 c405.h c406.h)) (s 121 c407.h (s 76 c408.h (s 81 c409.h c410.h)))) (s 130 (s 131 (s 99 c411.h (s 97 c412.h c413.h)) (s 136 (s 99 c414.h (s 97 c415.h c416.h)) (s 81 (s 141 c417.h c418.h) (s 141 (s 66 c419.h (s 76 c420.h c421.h)) c422.h)))) (s 138 (s 96 (s 158 c423.h c424.h) (s 121 (s 99 c425.h (s 87 (s 94 c426.h c427.h) (s 83 c428.h (s 75 c429.h c430.h)))) (s 131 (s 97 c431.h (s 139 c432.h (s 133 c433.h (s 127 c434.h c435.h)))) (s 141 c436.h (s 136 c437.h (s 81 (s 156 c438.h c439.h) c440.h)))))) (s 102 (s 154 c441.h (s 158 (s 136 c442.h (s 76 c443.h (s 121 c444.h (s 81 c445.h c446.h)))) (s 136 c447.h c448.h))) (s 154 (s 94 (s 128 c449.h (s 136 c450.h c451.h)) c452.h) (s 136 c453.h c454.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x31004000200000000000000000000, 0x200000000000000000000000000e020084004000000000000000000) :=
  (s 127 (s 94 c455.h (s 79 c456.h c457.h)) (s 79 (s 131 c458.h (s 123 c459.h (s 119 c460.h (s 139 c461.h c462.h)))) (s 119 (s 85 c463.h c464.h) (s 99 (s 121 c465.h c466.h) (s 94 c467.h (s 89 c468.h (s 69 c469.h c470.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x31004000000000000000000000000, 0x200000000000000000000000000e020084204000000000000000000) :=
  (s 79 (s 131 (s 87 c471.h (s 127 c472.h (s 119 c473.h (s 92 c474.h c475.h)))) (s 121 (s 123 c476.h c477.h) (s 87 c478.h (s 106 (s 123 c479.h (s 95 c480.h (s 127 c481.h c482.h))) (s 92 c483.h (s 141 (s 82 c484.h (s 89 c485.h (s 90 c486.h c487.h))) (s 76 (s 146 c488.h c489.h) (s 136 c490.h c491.h)))))))) (s 87 (s 121 (s 102 c492.h (s 123 c493.h (s 67 c494.h c495.h))) (s 96 c496.h (s 71 (s 127 c497.h (s 90 c498.h c499.h)) (s 106 c500.h c501.h)))) (s 85 (s 121 (s 102 c502.h (s 123 c503.h c504.h)) (s 107 c505.h (s 119 (s 76 c506.h c507.h) (s 127 c508.h (s 123 (s 136 c509.h c510.h) (s 75 c511.h (s 115 c512.h c513.h))))))) (s 95 (s 80 c514.h (s 89 c515.h c516.h)) (s 89 (s 75 (s 71 c517.h c518.h) (s 115 (s 71 c519.h (s 76 c520.h c521.h)) c522.h)) (s 99 (s 80 c523.h (s 82 c524.h c525.h)) (s 97 c526.h (s 93 (s 94 c527.h (s 134 c528.h (s 119 c529.h c530.h))) c531.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x4000000031000400000000000000000000000, 0x200000000000000000000000000e024084004000000000000000000) :=
  (s 81 (s 62 (s 95 c532.h (s 115 c533.h c534.h)) (s 92 c535.h (s 56 (s 90 c536.h c537.h) c538.h))) (s 71 (s 123 (s 85 c539.h c540.h) (s 125 (s 87 c541.h (s 93 c542.h c543.h)) (s 135 (s 128 c544.h c545.h) (s 105 c546.h (s 115 c547.h (s 95 c548.h c549.h)))))) (s 95 (s 66 c550.h c551.h) (s 79 (s 66 c552.h (s 82 c553.h (s 100 c554.h (s 90 c555.h (s 60 c556.h c557.h))))) (s 83 (s 66 (s 125 c558.h (s 115 c559.h c560.h)) (s 60 c561.h (s 69 c562.h c563.h))) (s 87 c564.h (s 85 c565.h (s 77 c566.h c567.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x4000031000400000000000000000000000, 0x200000000000000000400000000e024084004000000000000000000) :=
  (s 83 (s 106 (s 135 c568.h c569.h) (s 66 (s 131 c570.h (s 96 c571.h c572.h)) (s 96 c573.h (s 81 c574.h c575.h)))) (s 81 (s 62 c576.h (s 56 c577.h c578.h)) (s 95 (s 106 c579.h c580.h) (s 87 c581.h (s 79 (s 106 c582.h c583.h) (s 85 c584.h c585.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x31000400000000000000000000000, 0x200000000000000000400400000e024084004000000000000000000) :=
  (s 92 (s 81 (s 125 c586.h c587.h) (s 106 (s 87 c588.h c589.h) (s 66 (s 95 c590.h (s 85 c591.h c592.h)) (s 126 (s 82 c593.h (s 138 c594.h c595.h)) c596.h)))) (s 128 (s 81 (s 62 c597.h (s 56 c598.h (s 38 c599.h c600.h))) (s 95 (s 66 c601.h (s 106 c602.h c603.h)) (s 106 (s 87 c604.h (s 89 c605.h (s 83 c606.h c607.h))) (s 66 c608.h (s 126 (s 82 c609.h c610.h) (s 71 (s 154 c611.h c612.h) (s 131 c613.h (s 121 c614.h c615.h)))))))) (s 68 (s 140 (s 106 c616.h (s 138 c617.h (s 154 c618.h c619.h))) (s 126 (s 83 c620.h c621.h) (s 106 c622.h c623.h))) (s 140 (s 50 (s 106 c624.h (s 66 c625.h c626.h)) (s 62 (s 106 c627.h (s 138 c628.h (s 142 c629.h c630.h))) (s 138 c631.h (s 106 c632.h (s 90 c633.h c634.h))))) (s 106 c635.h (s 138 c636.h c637.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x4000031000000000000000000000000000, 0x200000000000000000000000000e024484004000000000000000000) :=
  (s 96 (s 70 c638.h (s 78 c639.h (s 66 c640.h (s 106 (s 75 c641.h (s 83 c642.h c643.h)) c644.h)))) (s 106 (s 95 (s 80 (s 75 c645.h (s 89 c646.h (s 79 c647.h c648.h))) (s 88 c649.h (s 76 (s 89 c650.h c651.h) c652.h))) (s 97 c653.h (s 93 (s 83 c654.h (s 115 c655.h c656.h)) c657.h))) (s 78 (s 100 c658.h (s 97 (s 131 c659.h c660.h) c661.h)) (s 102 (s 76 (s 80 c662.h (s 68 c663.h c664.h)) (s 66 c665.h (s 80 c666.h (s 88 c667.h (s 84 c668.h c669.h))))) (s 66 (s 88 c670.h (s 80 c671.h c672.h)) (s 70 (s 126 (s 88 c673.h (s 84 c674.h c675.h)) (s 130 c676.h c677.h)) c678.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x31040000000000000000000000000, 0x200000000000000000000400000e024484004000000000000000000) :=
  (s 80 (s 131 (s 99 c679.h (s 89 c680.h c681.h)) (s 126 (s 89 c682.h (s 99 c683.h c684.h)) (s 106 (s 89 c685.h c686.h) (s 121 (s 138 c687.h c688.h) (s 81 c689.h c690.h))))) (s 128 (s 89 (s 85 c691.h (s 90 c692.h c693.h)) (s 99 c694.h (s 84 c695.h (s 129 c696.h c697.h)))) (s 68 (s 140 c698.h (s 146 c699.h c700.h)) (s 62 (s 140 (s 89 c701.h c702.h) (s 146 (s 84 c703.h (s 88 c704.h c705.h)) c706.h)) (s 56 (s 146 c707.h c708.h) c709.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x31400000000000000000000000000, 0x200000000000000000000400000e064484004000000000000000000) :=
  (s 95 (s 89 (s 136 c710.h (s 128 c711.h c712.h)) (s 124 (s 80 c713.h c714.h) (s 126 c715.h (s 79 (s 136 c716.h (s 138 c717.h (s 75 c718.h c719.h))) (s 144 c720.h (s 139 (s 64 c721.h c722.h) (s 75 c723.h (s 80 c724.h c725.h)))))))) (s 89 (s 119 c726.h (s 115 (s 128 c727.h c728.h) (s 87 c729.h (s 131 c730.h c731.h)))) (s 93 (s 79 (s 62 c732.h (s 68 c733.h c734.h)) (s 84 c735.h (s 124 c736.h (s 129 c737.h c738.h)))) (s 97 (s 84 c739.h (s 79 c740.h c741.h)) (s 96 (s 83 c742.h c743.h) (s 92 (s 87 c744.h (s 83 (s 79 c745.h (s 84 c746.h c747.h)) c748.h)) c749.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x31000040000000000000000000000, 0x200000000000000000000400000e464484004000000000000000000) :=
  (s 146 (s 62 (s 79 (s 124 c750.h (s 144 c751.h (s 119 c752.h c753.h))) (s 73 c754.h (s 81 c755.h (s 75 c756.h c757.h)))) (s 92 c758.h (s 56 (s 79 c759.h (s 119 c760.h c761.h)) (s 128 (s 95 c762.h (s 89 c763.h c764.h)) (s 122 (s 79 c765.h c766.h) c767.h))))) (s 96 (s 124 c768.h (s 122 c769.h (s 142 c770.h c771.h))) (s 131 (s 142 c772.h c773.h) (s 121 (s 92 c774.h (s 93 (s 83 c775.h c776.h) c777.h)) (s 76 (s 151 (s 80 c778.h c779.h) (s 141 (s 128 c780.h c781.h) c782.h)) (s 141 (s 66 c783.h (s 71 (s 115 c784.h c785.h) c786.h)) (s 151 c787.h c788.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x31000000400000000000000000000, 0x200000000000000000000400000e4644c4004000000000000000000) :=
  (s 96 (s 126 c789.h (s 122 (s 139 c790.h c791.h) c792.h)) (s 92 (s 81 (s 119 c793.h (s 139 c794.h c795.h)) (s 66 c796.h (s 61 (s 126 c797.h c798.h) c799.h))) (s 93 (s 126 (s 81 c800.h (s 79 c801.h (s 127 c802.h c803.h))) (s 122 c804.h (s 130 c805.h (s 81 c806.h c807.h)))) (s 99 (s 126 c808.h (s 122 c809.h (s 130 c810.h c811.h))) c812.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x31000000000000000000000000000, 0x200000000000000000000400000e4644c4404000000000000000000) :=
  (s 78 (s 122 (s 96 c813.h (s 92 c814.h c815.h)) (s 130 (s 92 c816.h (s 100 c817.h (s 99 c818.h c819.h))) (s 92 c820.h c821.h))) (s 70 (s 122 (s 126 c822.h (s 121 c823.h (s 141 c824.h c825.h))) (s 126 (s 92 (s 129 c826.h (s 79 c827.h c828.h)) (s 128 c829.h (s 80 (s 99 c830.h c831.h) c832.h))) (s 92 c833.h c834.h))) (s 66 (s 126 (s 92 c835.h (s 88 c836.h (s 80 c837.h c838.h))) (s 96 c839.h (s 92 c840.h (s 88 c841.h c842.h)))) (s 96 c843.h (s 88 c844.h (s 84 (s 81 c845.h c846.h) c847.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 91 (s 90 u0 (s 94 u1 (s 86 u2 (s 98 u3 u4)))) (s 86 (s 79 u5 (s 95 u6 (s 87 u7 (s 83 u8 u9)))) (s 74 (s 126 u10 (s 134 u11 (s 146 u12 (s 106 u13 u14)))) (s 98 (s 81 u15 u16) (s 94 (s 146 u17 (s 134 u18 u19)) (s 134 u20 (s 102 u21 (s 106 u22 (s 90 u23 (s 82 u24 u25))))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
