import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H3`

Proves hypothesis `H3` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x11800000000000000000000000000
private def initB : Nat := 0x200000000000000000000000002e020000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro r hp0 hp1 hp2 hp3 hp4 hp5 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 112 ∨ i.val = 107 := by decide +kernel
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
      rw [hc_ofNat 107 (by decide)]
      exact hp5
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 101 ∨ i.val = 113 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3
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
      rw [hc_ofNat 113 (by decide)]
      exact hp4
    ·
      dsimp only at h3; subst h3
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x29a721b72d342630a2a33aad482f815d31272e5b692b8d3533a63fa19d3b8793578e8fa0a441599c329b94a937863c3956628c4d633861a5368096404c679850647a4b859958779f7e497d828a83739189437c549a537b90889e55954446603e768b845c785e4e5a4f5f42474a527f97923d7245
private def palNc0 : Nat := 0x51a2b7ae2fab2948a32d35273f3b2eaa3781319da6a48f3c323393a038368d418e945d9c405b69619b57a5a939a159874367737d634d969a776456764c58493e89856253448a84607c9899884680837b9f9e91507a827e478c954b78865f4f4e55548b725a5e7f90423d5297454a925c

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
private def c0 : Box (0x202011804000200000000000000000000, 0x200000000000000000000000002e020000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x36d86f996afd2bdece456af5f13b37d16d5a872d66911a81e34e16ab191324911e8a9c29bdab066f1a7a594778f9bd44cd023ac0c0265394c34fbafd9dd08c70b350e9c0904c2b3aec68522d8d82e159d78ac78666bb0d5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x202011804080000000000000000000000, 0x200000000000000000000000002e020000200000000000000000000) :=
  ⟨k 4 5 3 4 10 0xa97e1ada6280e417eda0cca9c56b78f0e18dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x202011804000080000000000000000000, 0x200000000000000000000000002e020080200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x5e6817db726c54d70e14133acf6916d370f61a5a362bb19e4f24b6b99d70abdd59ab0a94e48eb22633466810eb7e705ccd8502e8466eb29b2c722dcb69a834d9e9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x202011804000000000000000000000000, 0x200000000000000000000000002e020080280000000000000000000) :=
  ⟨k 4 7 3 5 13 0x666f53b10373481e1c014053674da9c23b161c42d89bcd3db15e822d1ddaf745b04dcb043b5f750432a68b41bce636d4d566e7c1413cca779a033d670a6ccef348daddcb3270b86b6c11070b6cb1ab72e89ca8718a12e5bf20b9dba7ea99ee590da7f917b572c8364361deda208da1058a6ef21953f9ba3a6c134f457e793509cba27f933eab4fd04382a618f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x201180c002010000000000000000000, 0x200000000000000000000020002e020000000000000000000000000) :=
  ⟨k 4 6 2 4 7 0x5ccd26d063f3c61a6ef502973ed2fcf6b5e74b5c840cdea01e39ee2f37e6d5a2d24fbdedb64b18eaf3c9f9d1133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x201180c002000000000000000000000, 0x200000000000000000000020002e020000010000000000000000000) :=
  ⟨k 4 7 2 5 13 0x213c79deb953b543266c25c6fce4b54aa58f50424bb5baf4b35a4caceef249df7ace9d266884ccc7e582e4d51276ca0f8bc498feb34df0c55e51d73f1745a6d63cd093e4dcd2ab507a5d87ed6ff36fccfd4d775b84cdf458edda066b0226f1cc66f773043cad57d6c50c3edcb5a264317ec9066b5644e374b62d47a3b48b5e28f57498f748314675ba63bff18f26623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x201180c000000000000000000000000, 0x200000000000000000000020002e020002000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x25207a863ee409940ce3695ff5742d3fe70f167ce502650379c81fe8c62a31aabe1ffcc111b3c5a61f162a090d06735c5ad1f6e11f3f9ae61bd9243806500ae099d64a29d2c28efb4b564a14b4ed265e9d3c949998f8b62ed3298213e928c13ee0cfe60812682b95b17e9f446775119ac5f75a7cdfa35a6434c8f2635db37917e38c3e2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0xa011804000000000000000000000000, 0x200000000000000000000020002e028000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1f245c4116a937d511865b8fcc76c9012664358f855cb18cd62c881caaa8ae2a05eaaf7112441bd572ceb22615ca492f455dab84b1f8f1a7aa4b74bb77da24f87602efba49f549260ed51b84bf3719e7cb9b996d3e49bbd633546633584b8c56c90c623f1d0f55ca94467b789d6917a57e6f922fab242371ff3c6bcde6cdef992f1b567b4f688fef22eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x12011804000200000000000000000000, 0x200000000000000000000020802e028000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5ed212b7b53b814d6d5bacb7c65997aadfad39ca4d65be56e79100b3262973df8d47b447242935967f5c274bf1dedb2fbc122c11e265a59108b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x2811804000200000000000000000000, 0x200000000000000000000021802e028000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x86c33730b94aae4dc443392cb23fd96f6b5cf32785d2dd1b365bb87af0b6bcaecbaa463f2d22e402bf39ab558cd61b9326ba2e15bd00e72ba2fa7e6434981794766b3e412ceb926f618bb1a4c24d8c4180678f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x2011804000200000000000000000000, 0x200000000000000000000021882e028000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x23eab7d2ee07234e96cd6c4b91a31696436aa09ca48bf4bdf77a1b929333263981ae588c48b86cee7d17f984d173b66fcaf4b84e9f0a04f5486c5e3932f4b9aed5c80bd190e5327949161956ec0ebb4bd08ae3a4dc451675251464ca68b7007915b23b19e4332351359ad1fe332cd69ad3da1c2cc4187632ce90638ad16d7e31c99703c8b34e9644c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x2011804008004000000000000000000, 0x200000000000000000000020802e028000200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x66d2e57453b7db85437d197df761b9976a9bf0945b960ae465e4961abcf59a3e3019c125265cd854c46836fbd2d33caf2118e0854c533c126fb1da4a8d5d2daaee324994f6a14dbb519654f1e9729bab3fa01aedd63772c088b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x2011804008000000000000000000000, 0x200000000000000000000020802e028000204000000000000000000) :=
  ⟨k 4 7 3 5 15 0x4b34675c883be53a5d0e1337f2cdf40c775dcd2bfd6e86e33d4af0433d8f2cc839cada908a62863957e373d1eaeae97335f99ada8cddd408e86334cb4f7e12b1f404775fa4cbd7747bd8771b88a1e56296eff5de98e578e5205c650bbac89cb2533ecd6a95b5ae759fc7de39551dd6394279a759421862378f2511c70c74341d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x200002011804000000200000000000000000, 0x200000000000000000000020802e028008200000000000000000000) :=
  ⟨k 4 6 2 4 14 0x428f7d147ead032f3b50d3a78f7f3b52c66c56739cbcc6e9f25c93f4be7c68b687a099916668150c98e6cb4941d72b7b6b77d19e489ae4f367acd9adf6f479ed326e58a507acc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x8000000002011804000000200000000000000000, 0x200000000000000000020020802e028008200000000000000000000) :=
  ⟨k 4 7 2 5 15 0xe9d6ea436e04f42612db3e9730d95c6452f4d0b4b456e5176354bfd6eba780ec68b0174e4b6e8c846e515ba90a2c8b0cb9f8a7cc2f326d913e5e2b4cf75a6a65dd761da6497a59a4cf23d16d992b4937223268a4465fd7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x2011804000000200000000000000000, 0x200000000000000800020020802e028008200000000000000000000) :=
  ⟨k 4 6 4 5 11 0x6ba0968cdf2f3543acdd74fbbeff9a3e9f336ef3e75fd3e51e598ad175b974cc93edc96eff1b7fb467cc2b253ee337288bd0d52342268e324464acfce489dd6d97e6830cd6546150a439a98f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x200002011804000000000000000000000000, 0x200000000000000000000020802e028008200200000000000000000) :=
  ⟨k 4 7 4 5 11 0x1135cfaa05f9cc6b9d0fe731ad4d0a86e9f64979ca84305a8233ab0fb315ddb0787cc9367e269f84430ae54b2590005f11074701a20cff390e1479cd325b47203982e4ac7621173e6796e59e810c2b1e673⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x2011804000000000000000000000000, 0x200000000000000000020020802e028008200200000000000000000) :=
  ⟨k 4 7 4 4 12 0x8b60829fbdbbd03c99e2ff21b1f8b956aed96ee438b6264ac78252c674b102374f5674ac70e396430ac15af03c580b50819c5d112d823ad05a6017e39a065d74bab63866b901763c61961eca619fc590eb2c7061e748669ede2f28e3d502fc63cd172f3a8a73e54cf0db97b971544430ad39cb7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x6011808002000000000000000000000, 0x200000000000000000000000002e024000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xe350e3c65a97c4d622662361bf9926245da242388e5982ff14fc9aae587582c9fe4fceb6ba4c6a90a709ac768edd26e41c9f3dcc5359ff1476dd63f968d3bcc93ada658f087a592daae3c3512e2b6ab9182daa62796957956e4c11f252979c33a5b7503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x100006011808000000000000000000000000, 0x200000000000000000000000002e024002000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x683765aa3c5b6951e4f79892432d3e74b51bad0940a88b5d19e5aa6468325a19465d3fcc8ff9f660807c6d2be4703b4b6d22d359532d69a05ecbb1033e59bd894774d5204b2e650c91853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x6011818000000000000000000000000, 0x200000000000000000010000002e024002000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x78daa2515963d774c5a65f17f73e14d11eb6524f278a51968371a24620af166087a5b2d50b4c2264865aabc7462b3d664ae7a04be4197b90cab72625720c7a3bc8cd2668dd15184bfcf86b4866cb7094ec35e8a714eb31ae9a6a268345063138f0351990fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x6011808000000000000000000000000, 0x200000000000000000010000002e034002000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2a0def205d478a9d89699aed313acea03efeba7bf3f9fab9043ee08700a3ae943ff8acc47c3248287baee9a7c97164bc587ad1d2337f9f0e04acd32d53cd4d37e12f47bf44d92a0f9b671bcdffce42add3d92d3e5c80a6c58cd8db2319aadc67e83d3c97822853f2cab266a3dc3f143c2bcfe1b37ec9f7ecff3e3e2d0a6c5af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x206011810000000000000000000000000, 0x200000000000000000000000002e02c000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x52db27a02544cd7004e9a2cd42a58b8b26b5667cc1255d186278544bdca30aef59b152bf8a78acc87f364e0b5e9e9e0e524ebc3ac522cd1cb206c2cd75dc52add2b6da2ce19ff3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x6011810000004000000000000000000, 0x200000000000000000000020002e02c000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x94f9624c68f934cd1852cf9263ce3dc16997a266b9617c946644866cb4c9ef51ec9de82aade19e8f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x6011810000000000000000000000000, 0x200000000000000000000020002e02c000004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x75a595a433a1b442afe21bc8c73e10796a90650d6274d0676b5cf4a1ccd7fcdb98a937225a766ff251d912eb74bc98adc56f93d2228b7b1fdd88e37ac56b3ef456eab649e9663d1ae4c6c3330b92ae52c5c97469452b32cc3731992ad067cfd4b2a32a15abf4a2bfe7c321ba74bfc9933ce06a5373ecf8d47bc79650d02f9dcc2b3abeb002ea24b05f2e19a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x26011801000000000000000000000000, 0x200000000000000000000000002e03c000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1cb40f25aa01843b498d46e264615c1fcad22b416440c2b3ac9568f4fb49988d75fe0172cd2b466b035d499e8c7baaddc02daa48dd4eb81c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x6011801040000000000000000000000, 0x200000000000000000000002002e03c000000000000000000000000) :=
  ⟨k 4 7 2 4 14 0xe34ce1407b4d56ed4dce0fa5993eeebfcf3214e06af7860f72573c594cf9648159540dd6f8d02e1355e04337e785dd2ee982deda21f30a052ed51b73cbd4817165b0aba26bbaeb6067cd46a8cc6892af14c5694dfef039c9372a7c415f661e2db9872474b641a68be268915ded7aa248e0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x6011801000000000000000000000000, 0x200000000000000000000002002e03c040000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd4947654098f7be2b37553e100f81dd7040b81e158b4ab8528d1317dde15fcc183dd059ee4c055a77f9b8d166434490a6f75f4b8b666236124c3afa7b00b21a77dd7f25e66b626d6ea66935e7574cf6f118c29d28b5ab21c8cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x6011802000000000000000000000000, 0x200000000000000000000000002e03d000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd51ef0ebfaac66fa790f93144cada67d334bbac164f2260a47b3eede1b3785aae2f3a81ce41aaf468cbcce7464435aafcb25a5233810cdd40fe3fe6d302b866981152961927458774fa7dab3350a55ba5a2d73464a95724ec6e9fe31f13429811d6c919a44bbe66d9655e462ceac2f3ba78b40f94dd386c966eab5e6925e9ab379b24ee9d8c99cb0cbaebcc49a9e19df53fcf4f1464deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x6011800000000000000000000000000, 0x200000000000000000000000002e03f000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0xa5b75c56dd67df12d342b9cc55d7fcc76ed01755b75e280bc5a2b6eb0a51c0e96c9c7699e2b16729fee1b4afe3350b6e1f32139f3cd62b32cd6bad72d2e4f55d9243fcc76b5333ba7f98b53e1c5703045749cad86e60f9a27c915f8102a6ab5a9471769d2386d23b97002bf2ba763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x4000012011800004000000000000000000000, 0x200000000000000000000000402e024000000000000000000000000) :=
  ⟨k 4 4 2 3 7 0x18996297ace9a69ef97e85e7abe3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x4000002011800024000000000000000000000, 0x200000000000000000000001402e024000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x1092be33a5def2a33f8e19d97491fe1f295dcdcadd20cbcf8cabfe3d6b471b449447f89672b4fb870c28dcafca198d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x4000002011800406000000000000000000000, 0x200000000000000000000001402e024020000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x3566e4b696ae0b54fd0f1cfab4495eb310cab35a45a15190e266a979d2ab1caab9d776cbcdac78a66d8e724063d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x4000002011800404000000000000000000000, 0x200000000000000000000001402e024022000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a973f13368edb2da939929570a66fc94a0a6a433ce70a1e4a8792e9381ca59b95086b4eb681d384b0cf818fa6a1e150580f738e0abd9f5e99982dbca5721f104facdc18bcd39ea98df2fc6db766ebce86d9309666ac9fa715ead13d7c9fa2f20b42eabb47825c1d6940345facab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x4000002011800104000000000000000000000, 0x200000000000000000000001402e024420000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4bfdd68f951ead28b81e88cf841b47912c7934ebe0dd699e41831f2215615c24fbb30a3b1795033e182d44e8bbff26b9a8d7691f60cf8525d3c23d768cfec1d7038aca3bc3853beb345c1cab75f089a3d2999ba6d247e16ed6a3664cf217f8b1d6649bd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x4000002011800004000000000000000000000, 0x200000000000000000000001402e024520000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb30d1ef78564b434c8cf15e541c28d4cf3e457ad152c7b67734f994cf27dcb2f7fd651d715dec9158e45a8fca7ae06a3de253e8cc759dcbed269a07a3fbead2cfff72a6731deb1d44332cf131d418f936a95f54d37032ac86aaa3d5a10ee2fc4fac1c789cd08abe18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x2011800044000000000000000000000, 0x200000000000000000400000402e024000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x199eee534cf7a7095552064744bde546344f0df3071dee972a56f9594d3ad19ca606e8fb2c308e545f29d603c4b531d99f642f63a8f4534a6f760921d85efb66b319e7cbc68933850ef78aab80e1c3199aa4ce8c5cd10567933cd785bf30519f7c24cb12ed87dcbefa2e669d77360ef4d4ccd96f24eba215a23ceb304ab4b9e759c0c2b51eaed9055aa7f89ccf9ba9e479cd785933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x400002011800004000000000000000000000, 0x200000000000000000400000402e024040000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2d2f93adc80f865a428ebe079574b4ebee26b755a0a626cf3700cc8bbb436e75f71fcfb3bb547ae33ac4598c06b341beeda2cd8a95a35737e4de2427da14034c9376a750668c5e655d0dd69d7c88e02f5531820dc2803a5a84bc8a4c8502b559e01d7855ad28649ddb15c1c28d4c38ccc5ba3c0a5da99b2a61d0f3e9c7aa77d320f71bf598e86835d263026a7e362⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x42011800004000000000000000000000, 0x200000000000000000440000402e024040000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x28f6c3f8403e150adb55e1bf956d1a0072d96f01ae5901ff35cbd21bc17aa45e8976e9fc99b9930b14bd72200c86d432c5578499600da9409374d1b54036a0976b3e47a1a320a19926e9695da39b23d0eb699f7401f9765fe573e383d96b966959b059f04ba43867e409040e5a3b1b74e99a65b255fe407f3d526e5790df23de63a3dd78ff2f799f38d4dc6f9e8ea3d2a1a68cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x40000002011800404000000000000000000000, 0x200000000000000000440004402e024040000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x1322b6dd326759adb5eab7fa795dd324532f775ee685e4d41b45751ccc61906e8ac34531f168350698631f8eb34c04efee679cae2cabec8f3ace17222661977fb23af2beb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x2011800404000000000000000000000, 0x200000000000000004440004402e024040000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x1ac376628d0a5e6d4f9baea8fa3975dda5bf4ecb818e4838cac182863e736d96d46bb4eb6133aff2bb64847da7cc97aa795acd1aecc3257f5986461d574cbd654985745e6dcbf54c9a1feb1788a7da72ebbb7455515cdaa0675913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x2011800004000000000000000000000, 0x200000000000000000440004402e024440000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x3c256952d0c6db3b5a7cca7d9dac4e4dfa112cb818e74663a5b692a69088c6b494ff32a466e35cab3b65fe5aa625d72e0655d5c957e39bd321ae6abe12070c69d2d32fe0d247b52f0aa0a8ba5a099ea722056b9d19d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x4000002011800440004000000000000000000, 0x200000000000000000000000402e024004000000000000000000000) :=
  ⟨k 4 6 2 3 13 0xd519a8b342cdb9e54cbe88ab3cb773c99fe33499217a59e4f3f4fa6f8dab95aa5f5673052ca2b0dbaa9342e2b19b44b966eac31a64f2b2cb56c319b948dc5fb978af64b61c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x4000002011800040004000000000000000000, 0x200000000000000000000000402e024404000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x18b5b62fd2f2a73443342b0cdd216dc5e54bed92d8bff265e339cbac5f3932c0729d3d99c53f26793c80f56886992d660cd620cd01a333ce37c0ede6226599e65461bd63340f6b4699575b4f204ecbff9a3de924c6715ee71b96406cc6afa6e2618c4f960333d2dcb31ae362b59a3db1b39f1599d2cfc1c69b332bbee9917849f5a21bc200cb3552c1a745d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x40102011800040004000000000000000000, 0x200000000000000000400000402e024004000000000000000000000) :=
  ⟨k 4 5 2 4 12 0x2964bfd22f11a346659fd886bf8b59bb93e57aabe5915d2c37b21820db97ca3c9e71b4c153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x40002011800040004000000000000000000, 0x200000000000000000400010402e024004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x57f493022f9e2b32215024d613b58be18a6eb4c80992df067962d3f857b17e99facec3607a5b25eb316406b73148a599c3dde8761b1add6d1a435b50bba7f9fccd3603b628834f0437f91adc8dc9e673241b86fe1c6ca58992599d86ff327ada348adc9e3375b6b93fd4dddfd695f4defb7d34018debca5a465aa19d1729a23cb73cc9965f450cd7203c2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x2011800040004000000000000000000, 0x200000000000000000404000402e024004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x8daaf0bded4bb596c73d0daed726eecb639e16e4b11ae7d17cb037eba5e1a2faebf8dfebd0e7c0c16273fef65a65e5699c2f0959ac4d66e6f5ab01b9745fe65649be7fb952abc0d01b2589bd325ae7d1715893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x4000002011800140000000000000000000000, 0x200000000000000000000000402e024004004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x28f618998ae87b11147f7f3fdb1455f170d47a7dc46f8e49f32ad19a27fbf02ac4f73694c3e6eb552c3f251f660fa229d2d46fc1f998d680c1147759e48e7eb686f93a1ae5b0f728b6599e4c32de055bd64b7c86761d8ef29fe705813349d792668b21a7507c56fcc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x40002011800140000400000000000000000, 0x200000000000000000400000402e024004004000000000000000000) :=
  ⟨k 4 6 2 5 8 0x7688d8a2b311ba5e98e58cdfdb27a0c8fb3b799d1f84e5eb334e9782728c6cd314e53c33e63b64fc3eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x40002011800140000000000000000000000, 0x200000000000000000400000402e024004004400000000000000000) :=
  ⟨k 4 7 3 5 13 0x1c6b51f7800974b9df9c96f367bd3344a5761b4fb56e456dfb5e99ed51bf07aee961b8ac547ba27cbf26b9c53e4b8df2eadee9d775d64fe55ce0604ceb21b45dd40bbf2075b6c345f45fcd68d465d577331561bcc9df278af26fcfac46ff725aa20fe402f1431ccd62f134345ffcc8663dd86ef5fcf082bc4b773cc1fc804e28558f742f5a7d924fd14574481342dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x2011800140000000000000000000000, 0x200000000000000000404000402e024004004000000000000000000) :=
  ⟨k 4 7 4 5 13 0x12981ba381bf5e1206e670be940af928cc06ab7fef552cd19d6c361bf2d572c2ae10545badbe6670bc91f3f10993c794fb19b6b6e3f75f0479d32e9825484ddca3a04e6a8bae39799d0eb87bab0d3e68cee991316b5675daf5bb912ebfd227eb0bbed72e8b6a32fd40f2afe46787d99ac1bae8b033e6794da05f8416435bbdf7e8a066b65985715bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x2011800040100000000000000000000, 0x200000000000000000000000402e024104004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x206c1e234880972f475b2ad1bbadbe70d16aac16159ad8ee29d7af0cee6a361925dd3c9a679d6a62ff211daa37fae99cb25e972af3749b99a4ea72f4659a60889857335cf1da14c66c51f334c158d0a67c2a353f3ba78b74f6ab1b15c8e1b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x4000002011800440000000000000000000000, 0x200000000000000000000000402e024104104000000000000000000) :=
  ⟨k 4 7 2 5 12 0x17bd02e336099e63bd2d027a78cd51c205c76b00a8e6f5bac564be7b9ac382d0b256e1a63be7be254ba1eeb0cc09c24d812e02bdcf171ccc75b7385904b96aa6107acf66b505375af7c9e5942a2e2b2a0b5a15391addd93add0f8982c46cf392d528cc4aa4a8a4d0b44babd6fc5e604cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x4000002011800040000000000000000000000, 0x200000000000000000000000402e024504104000000000000000000) :=
  ⟨k 4 7 4 5 11 0xa3d43ca8792a15013ec9e74a538ff32c09c9056a3d7a8ad1fad1ad1790d7bcab02fc3b583e1855d7307856eb1dc39a8d723ad9c2ad19f2d93ca6933b5b5cd533b51bc373054d96e64c655813b5a202fc3220d329a0483ce4f31ce730c4e19eb350f8640c098563b4a8f7d661bbcd80797e3d685813e1b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x102011800060000000000000000000000, 0x200000000000000000400000402e024104104000000000000000000) :=
  ⟨k 4 5 3 5 7 0x2d3a6b5bbc56b926659d2f96b6d8664dc6998d500a0594d6e743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x400000102011800040000000000000000000000, 0x200000000000000000400000402e024124104000000000000000000) :=
  ⟨k 4 6 2 5 10 0x213bb74b7cd1cd255a67f82b6c374ae5bd6a3d3ab0ce4b4d2d0bada236331dc0ba3b31abe2dd28784c3f1ca3b120bfe3901153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x102011800040000000000000000000000, 0x200000000000000040400000402e024124104000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8db4c2abaf8b783ded4ccc46d1ee788d52e49df3af386416a9867d74375bf5e86bf1aa9ff4c8675b780275be31cfa1bd6f34162b9e34ddcc8dd483e048660a85b97a334eb71e7a5e174f9ac05598ed418a4b3f4b40bcd186df205f191ce86a360ffaa396469ab60f8aeccdebe1933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x2011800040000004000000000000000, 0x200000000000000000400010402e024104104000000000000000000) :=
  ⟨k 4 7 3 5 13 0x25287a97c5b87bd3d5b2d75979a0fa1e62da0eb6ef755b51152a2dd2e89b9a87d0d87d368e55d73dc8a8140cc6ff1a83ce96d0f0b55ba5cc34a9574c4664cd86b5437427a5298da3c331e7abe4659077fbb0dbaf43b6ec1199c0c8b4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x2011800040000000004000000000000, 0x200000000000000000400010402e024104104004000000000000000) :=
  ⟨k 4 7 3 5 10 0x4268eb5e97c6e97dbe798d462b546919da69802f8ba51a29f490b15a3c9cdd3e5b85d080f50e28654c332aa09baa608ddc89ae6062b479dd28655dab7750672a3ed8ef4461a44a4c32e58172c4cdd2099ca5c26e655a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x2011800040000000000000000000000, 0x200000000000000000400010402e024104104004004000000000000) :=
  ⟨k 4 7 4 4 13 0x48d12dcad5c54233f6a77395d72b6c362fc21ad876b6dca6b9edf16a53c26fcc97b47c3da8898bf40f9ae4bad138b5cc02a785933e48ac550d47a671e40cc6ff2e9e4df5c2ddff433c5a5324a026615e972a54e21a3add1899578b46be9eeb87bf3a12983ff8f44c907e2beb02e9689a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x4000002011810400004000000000000000000, 0x200000000000000000000000402e024044000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x116fa977e2273f3ead13385df8b466ac3c7906f284b15952a855c345f89e7508c7218db6b1d472519c33f5ae3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x4000002011800400004001000000000000000, 0x200000000000000000000000402e034044000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1d518a18430010d2cee46f937dbc8ea8da2c934fbcb862f3ccb9493f1ee6fbd2df1a8e58abbe09cbe9be70a75c8de56cccb3bc473f935cbbc65c5557648f5e650a38b4e1864c93e7d3e66b071435c30c8de5765a28b5619b56eacdfc033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x4000002011800400004000000000000000000, 0x200000000000000000000000402e034044000001000000000000000) :=
  ⟨k 4 7 3 5 13 0x18bd1e35164b20269986e1307bd42632648e6b4e09298ef8b8734ed30fb56ccc7b77934b53339499394950ab12e86612f75fada59bafcb4b2c99196e2ed2b14dca6d72f0c3fc49a3894987f898de698bbb5a61879a6618d58f6e49ced920cd1cea566cc134ad394e13ccc9332633792a0a814bed92e46c73ee4ccc95190cd72579e7c729aae18d5f65c187c2995cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x40002011810400004000000000000000000, 0x200000000000000000400000402e024044000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x624b324cf3e72262b95e88cfe7461278bec99153ce39b2cc37ea765967948b65b739c5dad45f38b634d98dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x40002011800400004000000000000000000, 0x200000000000000000400000402e034044000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x124a839db0fa17095e428668370ffaf0c72e4aaba4b44c53b95e2ae3767c93ad923acd74472cb6d2db8db90032d16970c62914c54d998ae176ce12d7e29ac5689b9e4960e006d5d87473acde496594d1efc97cb72b8092f69a6a4fe4c9766597b58cf6cf2a73b584df4472eb6b5197c9e4d7ec5355a2d9a3678bf7d32893524cc7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x2011800400004000000000000000000, 0x200000000000000000404000402e024044000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x53b55e069975e59ee48b5cfbada881dd76c805574c9b551789bac0b9317ee06accb3aad1b2d03dea1305fd624070fae39e09d692f54f2bb4eb17ca3220d25f9a4af634e8b226aa3bfacfcd2cf92a5b59f82a66db4cf92d1834dcc6e2f1553e78aa867767b1c99773ba5e761d93fef9da6786724fc7cadb619ee61bd97946cc92cc9da75acf433a5be7e23192f2d66f9506b4cb3f7d115664d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x4000002011800500000000000000000000000, 0x200000000000000000000000402e024044004000000000000000000) :=
  ⟨k 4 7 3 5 11 0xe75c8afec29f5f7a9addc28b4d533973f8c76f0c15cea342cb68564acdc949696b8fc6cc3ac16c53d030c998d46c051b797ae04f78cb031e544efb60994b8e499e50af2c3c26336c7f04b35575b853d9d7e42d336b40bbcd71eb30a20c46ad33ac12140acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x4000002011800400000000100000000000000, 0x200000000000000000000000402e024144004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x19b77e939d55568814c19a2c13f6f8f89824188b789d2d51b45d0b44c1371856bb5bb924e9c7c58d774bdcd71c1c2955d3a73f9e0b1a153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x4000002011800400000004000000000000000, 0x200000000000000000000000402e024144004000100000000000000) :=
  ⟨k 4 7 3 4 12 0x133c70a12d66ff97ac96956540a29354d8d2a627dc613753b82aeb6a8ada347aca90bacba95199a65ab2a4e6bcf12678cdd7e2855a975e37345aa7e06b54fc069c12d261829f81564acddc7248b30c2b2e7a98aec11855cc69851d6d19b05cd875829c32615c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x4000002011800400000000000000000000000, 0x200000000000000000000000402e024144004004100000000000000) :=
  ⟨k 4 7 3 5 12 0x5a68bdcd9622608abfaf61d8a6dce5257a15170a7aad7b8ed6a82cb309b7c5c949bf3c6e6592a21ebc2bcb85b50f2a136c96f115279f67cec4252be79c5a3319a0d76af722ea8708a4db7da55e96a173cfc761d5e2133382e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x40002011800500000000000000000000000, 0x200000000000000000400000402e024044004000000000000000000) :=
  ⟨k 4 6 2 4 15 0xcd2dbc7ee4b805e0ff587f33c3209ee4cfe39dbadfe8cf8b689957c9925a67596686cd65b5cee3448c32adabe4b902d3086997e7ecb514744cd692f8d67c953d1381f6429c9333⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x2011800500000000000000000000000, 0x200000000000000000404000402e024044004000000000000000000) :=
  ⟨k 4 7 4 5 13 0x199a3cea103e38eb4ebebd1784fc6c920617c4ec73a23ad8edda84b51880585213379b38b4dac499a77f16142ad78335176f89a55c166b4c683c6e32caf732664c916fd4128ceb1d624cf255941ad7e6310733689f9032c95e5ca2124b7867d644f96c37b3e969866170a976da7f19d2d9167d1341925d69933382c96f1197fad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x102011800408000000000000000000000, 0x200000000000000000400000402e024144004000000000000000000) :=
  ⟨k 4 4 3 4 4 0x259e107639ea82c518d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x10a011800400000000000000000000000, 0x200000000000000000400000402e02414c004000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc9460a42fe0e340fa2c493305ef4ae79e1394eb2bbb5188368bb5e7bade17b2cfddc659d8e39d14afa8eb8fce55d0aeb76ebe0cef5a6d92f1365951fee20dab2aea33226a96385117054bf1e8c54cf0cfe33ce30ab266a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x20102011800400000000000000000000000, 0x200000000000000000400000c02e02414c004000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1e3d7699d49e3465edf0d42ca30ab21be59ce59aa5462f41711cdad0fe32e7392bf6698fcea114ce64debd54bdf84aa4eb2f5c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x102011800400000000000000000000000, 0x200000000000000000402000c02e02414c004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x54a30d9d9e278de6cf31da358ab6ac278b6a4f322679d3eb354db4c7744cd46cb5390dd576ff3973558e3abd6ea8c8665c31a6da8e9139eef35c7e714b89ee04e2d76811479b5cfda026968c0a2aff2a76264f4af4dba5fb863fcf08e217e321b6463e4df1967b922af5618f8beca33c6683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x140002011800400000000000000000000000, 0x200000000000000000400010402e024144004000000000000000000) :=
  ⟨k 4 7 3 3 10 0x34c1cd3bb6077fb45ae7cedcbc48831e78b64716cb6584a5ce19f5d2dbfed2dca7238aaaee16bfffd18cb263cfba55619ba7172c8e6a9518b42b2eef9da62d31a26c995246490ae55c9215c3346013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x400100002011800400000000000000000000000, 0x200000000000000000404010402e024144004000000000000000000) :=
  ⟨k 4 7 4 4 11 0xb5ae5cd3e996ab4c49b0b0572b4fbcd6adb9d647f1b2cb31d028cb369d34fee6086cc2f8b71aed21ad44b6dbe359cf5ce06a934e57436019341acd7551dcfb279f1f1705864d2d5d97d7b5a670bad5f582c1633c5b5973d736a81c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x40100002011800400000000000000000000000, 0x200000000000000040404010402e024144004000000000000000000) :=
  ⟨k 4 7 3 4 10 0x32db0facd567e50785a240f61b4567a30570b9e784d12436399d7d4695f2c65b64acc16e1f03829e7f4e54eb0655b9175871e55d134cccde5f591c1693962b3dac335b608c7442e5569715c3ed344cab026a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x100002011800400000000000000000000000, 0x200000000000000044404010402e024144004000000000000000000) :=
  ⟨k 4 6 4 5 10 0x59c7c5dd780dda8e7553adedec6a93b4ff8d02793c26c371339e8a06830585239aedecf882dcb6bfa68b76facc8b2ff315bad90c15689aeee4aa04e78a361a493ac0951cb329ad4aaf09893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x2011800400000000000000000000000, 0x200000000000000000410010402e024144004000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5b75ce25e0e1dd86eb361ba0d924bd4e29e7327d695ca6e9e5a1f9be61be2d8a1a68360206664c25056664c91b8d66790ad91f8f4ba5bc715b2ce8b41a45d2ae8f02cc95f7479d1959e6c309384bf3fa759cbed3b14c0889cf775a3ee9592c26e4451a2db9ad4ee7d91e68922ca209a261a27c5aa519f5925c69332f1e635d827b92e19f8b24d87f2f91f5f8f4b72f6f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x40002411800100000000000000000000000, 0x200000000000000000000000402e024444000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x1505ae9bcd86ecf3c88c137960434674b7c4d7050be1bd60a5517d77e5932487f3d1ead2278e1e65bb5deb339aa8f6c3695d119645c3fcb3fe670bc8dabdcb7732ecc57f20f72248e28eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x100002411800100000000000000000000000, 0x200000000000000000004000402e024444000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x4a48baa711fcd6989d6c641609fee54a79e126a905b93ace172dad43cff35196d11e32abacd774cd16a73ac2259f0d1ee5c539d6866ea65ceb113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x2411800100008000000000000000000, 0x200000000000000000014000402e024444000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x7c970785b4793ce128df83de3ca3c871362ad578f7c6d9affc7bc868cc962f23cb988ef3f7913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x22411800100000000000000000000000, 0x200000000000000000014000402e024444008000000000000000000) :=
  ⟨k 4 6 3 4 11 0x3fdf3cd7e3c37b5acf99e3cd5b1dd8057c463e520ee9de9a2da2f958ed4a0cf11e13ebf985147a7910430a2d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x2411800100000000000000000000000, 0x200000000000000000014002402e024444008000000000000000000) :=
  ⟨k 4 7 3 5 15 0x3123d2d24b9365bc1efa6ff46ae7d70cba2f56bf37533b4d22fff31dbc324b25ebb23ad947487e61928678ae09e1a8cb696569ba4ce8dd69e2698317cb1ea18859a7f99074bbff186431182dc23ac3721a5e44c8bb53c965ef2c99705a738649a22e6bcc5668930c4db07a73c6a906fe319f0de6817993e050f245f8fe6999bc525df4456b4dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x2411802000004000000000000000000, 0x200000000000000000000000402e024544000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x31bcc1e8dccbeba2d4ccd11d943345a39f3c1e39327f5d140d96ed19f95ea7929423bcf9317a58ed95e19922b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x2411800000004000000000000000000, 0x200000000000000000000000402e026544000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1ab6ad48c9cc33c7c9d00592b0d91b37d3c29d962a1472d96de58fe5e371be3cf0a69923e4867dae53e188f1467069a54270a7a99a2a6ae2bb4c5e2712eb1ec836b88388fac16273f2bb2ed9e232bcb81b69a465697e3c496dfe08f1b2d2e2f9cf9669cad198d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x2411808000000000000000000000000, 0x200000000000000000000000402e024544004000000000000000000) :=
  ⟨k 4 7 3 4 11 0x53798005daa30560f54f1a8c95cbdbd163b8134f44c5116c9b8c2b8a91794b8c0b4ccde8c84171f8d551804d52bc72f453cd46758243baa63bb6d8bfc80985354a156d0ae04d46239cc312ffc95797db48f1a457c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x2411800000000000000000000000000, 0x200000000000000000000000402e02c544004000000000000000000) :=
  ⟨k 4 7 3 5 12 0x89a2fa41dd0df69cb76f0bd4e63e0d3436a56518f369d7c08c69c7207c1c79ad395dbd73f481a60a9c63cfc6395da77f135c89f4aafba455b161b409a3365b39c2f5351bad0ebee046c5f0c69d655bb919ea93bc0b0bf1257b1eb974b7335bc4ceb755d63e53698eb02d19ce5184923c6915dadfe11e9c2ae533b7f984dd5efb5a9b669ff0eb63b4777d3de447188d8be1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x400002011800000000000000000000000000, 0x200000000000000000000000442e024444000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x9b429d48f9270c93e38b05f397351e91e3b599b5363c46ff7e263df1f2d4c76d3fcf9ba7ea0819955a9b3c60375ac5cb985ddbe9f1776a496c9c2e39d5ac5da8c5913b2d33c78a4f77cbe483785eb6af2cb2260302c06f1e09e1da6eb6318f2e7843b79867e5316e17713ceb6e96039ad2f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x42011801000004000000000000000000, 0x200000000000000000040000442e024444000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xc546e1559d05cba678b51ba8e2b4ad332c56e815a78ef6b3f0cf0ba0421ab972c068fcb4b08659283c5d33666299e52dfa78459af4d1993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x42011800100004000000000000000000, 0x200000000000000000040000442e025444000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2d6cff3962e4a996abc662a99f7cd9204eab3c90d867c9b3fd6815d311a87ff0cb666c4c3bb27d32cfa67d308b9cdf762316eb599ad3469b7c1b27249fe273464bfde19917c9c4e8cc9998cd73f2855ad0470c25dff8a33e78150670cd72b8fd33d19e322fd0d9ae8760a3ecb09ac8b31a8f76fa7c397adf6e8c2b950f43742b332c4193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x42011800000004000000000000000000, 0x200000000000000000040000442e025544000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2f9129160b6d3ea7029c9e54645ad304dd7de96847f0dc6c9ed64883fbe8a26c9763f8696b963e4bc33058b2b9ca331bd2d22785dbee61b875fd225e28c47e3ada64a5b4b6cb92f1c6519924923bf6666411a2ff7c9172e4f39ca57acfb332f29e319a6c466c5dadbef2b0c36664e1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x42011800100000400000000000000000, 0x200000000000000000040000442e024444004000000000000000000) :=
  ⟨k 4 6 2 4 10 0x3ad73eebaa59b91173a5b4465f919264c96bde5cfac14333ceb6b119e5dc2946e3466974dd01746ccf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x42011800100000040000000000000000, 0x200000000000000000040000442e024444004400000000000000000) :=
  ⟨k 4 6 3 4 14 0x2c6a8fbd010da7f9f32488fe62bf7d66066034f9acd3e194b446e9ba60379267d3146eb5ebd1b331da23628ccdd2c5af311b14baea3de19b30553c33263975b74cab1c8e5eb51ec1197e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x42011800100000000000000000000000, 0x200000000000000000040000442e024444004440000000000000000) :=
  ⟨k 4 7 3 5 12 0x5c748bf849efcac451e85629f01b79bdcc37d15b76fa6f84c8b755dbae5c3eee9b4e9a6d938cef37cb8422dcf3227d9f00be467e499622e8eb79265e8d99dcdda5d70bf878465a77f99b39cab741fdccf05a66a961ba3faf96890fd7fc402322c73fce3a2ff0a82b326a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x4000042011800000000000000000000000000, 0x200000000000000000040000442e024544004000000000000000000) :=
  ⟨k 4 6 3 5 9 0xc685173cf3b48f663531a0ed63c09a796d63eebe180da5b2c0270be7f845a3702ef9f240995a74b78819e362cb980d6a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x142011800000000000000000000000000, 0x200000000000000000440000442e024544004000000000000000000) :=
  ⟨k 4 6 4 5 10 0x192635eff1a31327ca6ff445f401ec4d96b850d4d92f9c263fd454a7c5f7e82272bc524dbfcee3e4a1e0a122eacc06a37f0bcfe693351973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x42011800000000000000000000000000, 0x200000000000000000440010442e024544004000000000000000000) :=
  ⟨k 4 7 3 5 11 0xcd8d14f946e51ae45b2da8c9e645c0b65aa9a63532cfd17351b24836516dbbc9bf85889b9d1417c7de5cda8a365ac5ca3b25ca3b95cf324fd4d709b11bbe4b9b5146e596d22fc3ef75b6a346c997f5b8e19ef0896cf9fc9af09b163b7806d9cf16a36c81353c205f3aa787f78ad92f0cc97cbd5a45dd5a6e9fc39cf16e3aaecd6c4d55d599b5362ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x2011800100000000000000000000000, 0x200000000000000000040004442e024444000000000000000000000) :=
  ⟨k 4 7 4 4 9 0x4215d987b3e5b33dcc1e52eb74fc99d73b44ee22f75a2c8b02729a2c5a672e50d33cd0ab3ac158357292cb0c29e4cce29ced06f04025a5d3ac063333510f91663c5be5f8b078889a8bb8568e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x2011801000000000000000000000000, 0x200000000000000000040004442e024544000000000000000000000) :=
  ⟨k 4 4 3 4 6 0x2e3acdcc3f292ef0c72c8e2b454b6f938004ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x2011800000000000000000000000000, 0x200000000000000000040004442e025544000000000000000000000) :=
  ⟨k 4 7 5 5 14 0x176daad3359290c7f2f1ea70ffc9bab6db1f882c960348453ae6036d362c71a73371b883adf6c247876bc66cb629e937dbf923b163335b14dc9b96a993dd2840b88f2eb35be5e832c66c5aa4d347db6f0f6d64ccf221d66f4565ea41f1b16fb786d6595a1d735a8f6e88b34c1c631e8cfb3fc4609f8604cb9825d6eb6b6cc17b5b44cf8c5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x4020011801000280000000000000000000, 0x200000000000000000000000202e020000000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x188b79a8477096895b95b7859bca21807638cad9d2fb654b1a166f28866a05b7329a2dc0a5685e95aacf2abbe6d328ae6ba9a222853e61ae3b4fb3859b29af5f2b2183344e520daac86d54575b7e6c0aad0723c5b8da8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x4020011803000200000000000000000000, 0x200000000000000000000000202e020000080000000000000000000) :=
  ⟨k 4 5 2 3 7 0x1e911a43e595a840cc8e34c46a1f0e400b9562370f292a10e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x4020011801000202000000000000000000, 0x200000000000000000000000202e022000080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1f344c60e7a6c73167ca955c5be1c1813022ae86f42f0530655d16f94dba56794dccc4d62beb716d96d87caade5be55d6ab6e837b95cd643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x4020011801000200000000000000000000, 0x200000000000000000000000202e022000082000000000000000000) :=
  ⟨k 4 7 2 5 11 0x148d02909438770a22e0e15bccb27296ae6b050ee2b51ce78385685ed16a26e6b5595335cae6bb6723c5bab2cff2a924fdd397a9a8dbd6290a0f311a1dee68efdb8792bdd6e9afc68911e6869a0d16b77a211aade6b0a68fc687795a792679535b2e50726887a246c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x4020011810000204000000000000000000, 0x200000000000000000000000202e021000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x18aa6b9c8a1be754b139a6acc6da91319a07aa689b32686107ab496850976be3867b5c244e59b5e8970cd97bb98c9b091198ae63fde3e5ba72cf68344c8d875358e75b4be50b3bb4c7ce685aa33f1015e26590ab3b2031d4195589635d126270e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x4020011810000200000000000000000000, 0x200000000000000000000000202e021000004000000000000000000) :=
  ⟨k 4 7 3 5 10 0x336f0876bc66d5a62dddbcc6cbb7b026c15f56fb4496f39be95a615c263e1358e728390ad06947f6f43830cfc6fb76f6efc58171374690ff2bc738bdd4c477e2daed2537eb4b8118ee68cfee91dc2b618b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x4020011804000280000000000000000000, 0x200000000000000000000000202e031000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x1d943b64a846d375bb1ca84ba69fdbccf0add2daa13dd17d97bfb2f4f7345f64460cee7af7d521cf6c5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x40a0011804000200000000000000000000, 0x200000000000000000000000202e031000080000000000000000000) :=
  ⟨k 4 5 2 4 11 0x113480ad816598107bcc6cd7b3c4cded9b278ecbb7f8f9d56e956683a491c58022b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x4020011804000200000000000000000000, 0x200000000000000000000008202e031000080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcdb3782f7884ffa350f0c65e2eee9cc66fb50ed545cd6c355b836cbf459105374d59e5a8a6f16ecc1a3c1fd896ae89e2956833e63981aa790c4fb4e8f7c981df6883d0ab84909af88c4c5223fb5b8390fa4f15e8cb24a1d574bcd6d58cd6ac1feb7f5b5bbc6f57dabeb8d3945b0c0fa22dbac10655c2505d7e3cdad55fdd0c32a35165df0913e88c33da5588cd46761613d6915833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x4020011800200200000000000000000000, 0x200000000000000000000000202e035000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2ca1f0e94d9f4e1328ccb87121d6c7204e86d55d62cfe1d6b6fba9af87896be9225f020d11185305a8719ef9d06e1c7957914d7ab6eb1b3dacf36df002729956b9702b447758b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x4020011802000200000000000000000000, 0x200000000000000000000000202e035200000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xbcd7e21b54f0f8e1ceb755d876f8a52c8769dc5eb56052ce9c64c22b4eb6d2679b76f5a1278dad2bdab07095ac099651c27691225117ebb7946dc7ab5ef8a6a02fc5e9dae6b0da592ce131edcd10f87eaab83a5b879ac29c25b9a5c2ae3bc4cdfc10c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x4020011800110200000000000000000000, 0x200000000000000000000000202e037200000000000000000000000) :=
  ⟨k 4 4 2 4 5 0x2f6c3715d2fab6d9e0c158f698aca82b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x4020011800100280000000000000000000, 0x200000000000000000000000202e037210000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x1eb2046c8367b3498831545af5178ad2aecb66c0bde365dde64c16dba58e55b362fa2ea4432cd8e4a85bda90d06c374005913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x4020011800100200000000000000000000, 0x200000000000000000000000202e037210080000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf5b292cde1c46c8121d6ea6e97da1b715c39562cc102dab26c5f2b4c31568b719f4c371d6d73d1fb7daab046daef371c562a558e6570e41d3b4fb698e2b2bd82d11874a1c90c08d98ae8c6c59fbcb8e5295a24596d523c6e0df4866cd860cc738ddb522643abeb522d42ef2f7e1cab74b0dc7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x4020011800000200000000000000000000, 0x200000000000000000000000202e037300000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x14364f6de6f55f1d8f45fe698bc0bed55659d226b30ac520ce9bb7b0e1a6982b1aeede69819d5f6a3aace1cae6b15e26436cc4d2069f067fb7282b118b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x30011800004200000000000000000000, 0x200000000000000000000400202e020000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x62d72e83ef804c29a29067d62582f9fefa9bab238e6ecd56c0c2f5c949665be5701cb84b9107df74227d5ca6d6a1c5294f46b580dcbea938f5f5756c36bc42ed3b5caa3bbb08690e06e25916cb35ed7117b4b1e4ccafc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x30011800000200000000000000000000, 0x200000000000000000000400202e020004000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x72cb25c86e78e4a6b1627e14d78e1ec962604f126605a99bd400d73c8ea306b1f85358f6fa6bc14f8f52e5f080b52c948eb36400d62f84e581305d39336489f358178ae2d7d37768774e6fb48b915c2cebd7c48b54e148c09c0dca73f5706e96bd39f819b23229ac93a781f4e5e2916f83e20ca312856a991be7ce872275c02fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x80060011800000200000000000000000000, 0x200000000000000000000401202e020000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x14d1653e03ba46bfa5722ced2c5bb3953ee036500f5ed635d16e0920c4c0690de190d0bc69ed56d239863c680cc4b0574ba4199a85680466af4c0715837416f2b59bbad6e862b826ab441328980dd8a344982dea80955a2ccb3abc0221b96d356bb9a1435d06f8304b73acee4652b4c932188f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x260011800000200000000000000000000, 0x200000000000000000008401202e020000000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x2d0167d32d1681dd50b0f2501bb0d99aad61f1564446270cc96c4d62f65c33eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x60051800000200000000000000000000, 0x200000000000000000008421202e020000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x32fd78da800717e249506e1e002bf5dbfc7bcdb6d501f09d88345b3587d931386765d9af3ef75cb13c4d93c576610920feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x60011800000200000000000000000000, 0x200000000000000000008421206e020000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2d4021e8f251ae39ddee0362433951af855dd2209c59865467b4b34452dee821992d160394b005ac580d95a17a086755db2a2c06436068336563a0ec985ca44f2b6198668b6264332c1566fd7a376f510cc46fe7c66a45adb7100ceb3d6eac4d9be1890cc7345997c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x4000020051800000200000000000000000000, 0x200000000000000000000405202e020000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7ad70174f2459c516e44c18dc1eeb91c0937ae96e5f5cd867b55be4643e244bc0fad3207f0e980076e78419d655ee7d586b0ca315edb86b7e9af354f69d7e399af78f219965b87780dab11b034e2b486ef70af568333af0bc4c1c869d78903893d3d6dfaee90a00d078b64dd2dc010c6ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x820051800000200000000000000000000, 0x200000000000000000400405202e020000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1a8072f0dcd2d5d2d13d6bddbd7b5f95e2c97c5c5ea02c08eacb1cc00b3ec91cf6db6ea92472e4769167d752f1b215bb91cbd186457abb5b5dfe80312419ed0389357033dbf5e182785f66f167d7149b786785c654b7ba2747649570836a01eedeaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x20051801000200000000000000000000, 0x200000000000000000400485202e020000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x5f6e4de4e2b746db6ca9f36db6c7b6db61355ad4e5fd6437ebbac17ea866e473f470325ac371991ed6d87c9b80d4bd9b8df16d8c1464a15fa55686ec6b29751c80cdb991d8eedde96ef756735950b3b09536aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x2200020051800000200000000000000000000, 0x200000000000000000400485202e021000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2185c9ba429342c95a7b6cfe75a46a3057ad2fb991ed62bdcdd9d9f6f711e43c2f5c499df78f5b133dab9266040371ac192c4fd2a42b64b3ab29ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x200020051800000200000000000000000000, 0x200000000000000000600485202e021000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1452dcc48735d44bcdac4c89f2cab73b2eb85648c49834480113e0f59ed76e2b407d4c4ae7ca6941cadf6f279dbd425bece09075ce468f2d7482cb733491325a75ca810062c123d6c374a0d0e90ac1de2bb2d9e2a1fc7ea39d3adb13c574bb3626d64b4068960058c3b2d937495718b3f6e8c0ec924fc4d24c33acf62b40875b2cf73766a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x80000020051800000200000000000000000000, 0x200000000000000000420485202e021000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x10b6dd018af57c57adab34e2d572678ae4dd2bc26fd5dd24ddc809eb25aae4b7a7d7534d3ecf69ef19af4b2cf6d7e2bf81dd8a3d1d875e9f7eed5e5576af2b91af7ad6ab4fbcad87c53eced3a25c88c34c9f780076e782adebb5ae5d59b37d9bd2cb1cd87de87dc080eab5d9a8da8eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x20051800000200000000000000000000, 0x200000000000000008420485202e021000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x31224d38207763085eb2a5075c6d85d1c0d9569835eb826ae369b056c971b488a5fdeaaddd4ef9327ac56fb2cbd9675c8d3a729221a077657f40eec7ad470a8928165e8eb8cac5f333373b5f601fa579c66492371d27669d654c28d5b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x20c11800000200000000000000000000, 0x200000000000000000000405206e020000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x766f681751f2f28508887721d6eb0c2651603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x80020411800000200000000000000000000, 0x200000000000000000000405286e020000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0xb58ea016d2d8aca32276f166390bd698d311b09b27a639b3c8b90fb50b1be89d5bc5625a2de0dc3ef29948e63e30d16ed615f0d74c13a228c73a178308609a20530188d53bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x20411800000200000000000000000000, 0x200000000000000000008405286e020000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x25a278be5349c8f8091c3325b45e3179668bb4c5e272612d4007a2debc7ef227c33cc8a4e47d88cc23da80c16b6d25a17b56614039d64b7b8a1808e18571d16658ad43f66ab1591a4c3ae199130acf3f5c296b1c8e0a0b5c88615b58d315639ed6391c698958e96a9f4447e0c4c28a1d903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x80024011800000200000000000000000000, 0x200000000000000000000405246e020000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4b7a836fe496d8fab19e369989d404dcbc5a806bb17b5291a6cb86735aa446f131302c16cf1afb7da6684f618b384a025a23267a35e82de68f6f56a30a52de3a9dd990dc1f90ece437a8ea9ff4c46e330239ff9b02ce13070ec4152dce0805f0d050ac99bb30b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x24011800000200000000000000000000, 0x200000000000000000008405246e020000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4ac7f08765c29192d3db85270553d89c336a25be00fb4c2893135115d24b3238670321d25c052db1af561311b6fb7acc838667b496c570c119a5bb867a90ea33db4b4f6966eef6e029238192d86ea79ed023ac898570a24d4a36ad2276a7a656240e2be1b4d7677bdc4d3ebbdc370c865cbf520764ebfb9de96e13d6d5dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x620011800000200000000000000000000, 0x200000000000000000000405646e020000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x31ae791c2b8828c5c95bbbb39595dacc6b4d866d340b23b9785c217e0d9bcaf69c86e4ae5ed385817d59ad3272f6d9a6d2d0ac801603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x420011800200200000000000000000000, 0x200000000000000000000425646e020000000000000000000000000) :=
  ⟨k 3 3 3 3 3 0x228a619c0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x420011800000204000000000000000000, 0x200000000000000000000425646e020200000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x6dae361823d5aaf94f68b20cde19639514b50f6401b646275fa435196190e281a06d6270df47aa87b279c180b0dd89d7e6586f236a2545626b486fa3c66e592b9437a5b231586d4a0cb2489f08bc90db4b3bf3448b3f54f0803915cd540f63158654a2db703027ab61bd1265aba8eb139f0df4735bad9f2bb1e66c87db0cf6bc55a557c245669c2c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x420011800000200000000000000000000, 0x200000000000000000000425646e020200004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4a87c5c2c432e1008672b031486529a4dc10d14986c95c99330482546aa0702f8682e93eae066369abca8dd7c2a9c9b64de96930a6f5edb76b32e6ba5a6444b4c0faf0cbdea395cb29a75ed7cb258172b49499917659ca7694196ca2097ab8181359aa739a4db15a2dd255661481c6d6245ec2cfd4658131eec1d13230652d2260580c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x4000020011800004200000000000000000000, 0x200000000000000000000445646e020000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0xbe0d692917a344d1f94ecc21e7f983d543e0cf1e65709570d03a8c8b21a24efa2c3e569b28f8c833619e60e55a24ef55839022d47d93be33e763e5644c2b94b566d21c5517b5117c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x4000020011800000200000000000000000000, 0x200000000000000000000445646e020004000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x24002494fb8176e7a344dac1f41e6068c66e5810864a05cd68b92e185233caecc799a49bfab17ca58373c551f2b8caa2c0985659b9a83aeeb90172668cf24b409d72d20494d7381827464399b61b5489cb1e7cb49b87f6c45e892ad40130afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x400000020011804000200000000000000000000, 0x200000000000000000400445646e020000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x19af7f6613b47cd86833514b72fa2f380d83f79e7b07cc1994d329dc01f755ee1578d468065b31e679ae637b59202c8659c6e04f9e5f09941c3049ebae30df6e53cf045198cf6aa967e01000f59e4e85bdaccd3ac0bdaf56d1e742dcab34ad71628c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x40000020011804000200000000000000000000, 0x200000000000000040400445646e020000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x7da8345b803e679de78c66c0a3dc80ccf2a3c284fdfa2c3b9c34d8622ddc7e05178368ffacac5325db386dbb0741d1f94e9a2d1e5325d3d8f64f073aec3b9ded4cb0b777db6fc0cb3f45924f303cae482be5d0e9d7240b6ae4d1d17cbbcc1863⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x20011804000200000000000000000000, 0x200000000000000044400445646e020000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x14b72f0caf7b6d459e65815c0dc6e8790456b71fb5ca21d163cf66da42b7bd1764b0ed1e74d5dd32cee17e1bd1fa325a49d23ce9abd00d933c91e472a1b40985703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x20011800000200000000000000000000, 0x200000000000000000400445646e024000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x12bb774a8b6e03873bc9d4129133bd7325ead1615beda20bdf69dfa3d5c3d13a187a4cc6b9860cd69a0316517c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x640011800000200000000000000000000, 0x200000000000000000000002202e020000000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x250209b87b11cf21e0dcafb4c5bcd8600c698370ad58806035898d0cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x240011810000200000000000000000000, 0x200000000000000000000042202e020000000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x2a66f2daa31c81f3525aa88d6ae05b16195cede058d73b5569122beb462a654b46b15facd86384cfc58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x240011800000200000000000000000000, 0x200000000000000000000042202e030000000000000000000000000) :=
  ⟨k 4 7 5 4 15 0x92d866f374e344588237620160b51b973d2ecd4639a2410a9cfca698184305aa301eeda8d0c9ae00599a92c4d1cfb95106d86787a308765a2a80292c26b1715766043586516cb1a1672a04e521a2d71ae64fd3a8dd92116e8866033675fdce53ea5ba247297e4300e6ce7393619bb700bcd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x4200091800000200000000000000000000, 0x200000000000000000000006202e020000000000000000000000000) :=
  ⟨k 4 5 3 5 9 0xc1b634e8c4e531dc29ca40787c586f09b2f01e9158167946e008608345e176198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x4200011810000200000000000000000000, 0x20000000000000000000000620ae020000000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x1cd7546fd443b5bb7b5702d522ccf6bdf4429a0b48785fcd6243305a9ad629c2ca90e7b3066b946abfa9e1ff3438d378baa5e51723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x4200011800000200000000000000000000, 0x20000000000000000000000620ae030000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1d656b5391ab4e9c5235c861cda2e2b8a6b548305bce409cd0256feaae767dc3d171455a32902fa8d700245bf510b9ec9ce9d4e8b0b8a2af130de72f79d22b0a88e69ad9eed3153c196d64873aa1e75fdeaf23e29adab65a6a0585b5096e1350d68bc19e516980e6172352e06993542588c9badd7f66a0863a25166a61d9d54ffd4cdec4e199e7381b42b6a71b62fb1b0cc0fe074c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x400200011800004200000000000000000000, 0x200000000000000000000406202e020000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x18366914ab09a3de0ac61340fd9b44f9c2dd90cd7344a922e7cfb69d7c1980cd9d2db3ca9d845fa6cf4e76deee179b00b3ce7729a1591634e56fd226927c0acf950cc8a1b39f70a00dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x200011800004200000000000000000000, 0x200000000000000000040406202e020000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6c9a6d52cf8f73135a835bc348b0ac86946d1670bd40d08984d36ff7c54a5f355dc69b1a8e9f5433caecfa8a6cc26d9fdaba2cb3a51f09ad5632a623efd9067d951a2c326b5cd159caa69c05675e0d73836bbb5554d7894fb22b63c2e16076b637277e0d7a70081106894f46192bec41dcbfcd8adab99a62d57365c0d1fe644cd6aec70cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x400200011804000200000000000000000000, 0x200000000000000000000406202e020004000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x18ba5d0a9f0561ef3b2902ee6b0d03d08c65c56eb59242f82cebb4d2d6a704c35a975a974b60869d2d7be9f357696a0f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x400200011800040200000000000000000000, 0x200000000000000000000406202e024004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2d6dbe796a59077694b6ee8d154bbd116bbc5514163c61a458133bec6d57439a65898277b9dee4e5d177bb522b24d5704b970cce9b168bec62ec9f20d369ae9c2d163bb136e6835eb910275c0b71a443619b530cc3702ed5ad7834c68d0e915d1665af5643392d54098419b8209b9a2c3ecc26df02b3b5a44cf99e6cf5c9d699366f7a28af326585603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x400200011800000200000000000000000000, 0x200000000000000000000406202e024044000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xdc2c1ae5da9f9526a8665b4e8c7f0c2026c972f0c9ad6b458cd9eb50cde94b7e8d7f0c291986ef98c95edb884ecd8bc1c251b85189634cf24b1763708eb52e53a96265c11a77e16b58174b40bfd5946d02f15b0d3252da6baa16b0099d67502e0401b952270b97bdec56e33ac32aa75b90176af0e03a2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x200204011800000200000000000000000000, 0x200000000000000000040406202e020004000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x46dfcd9ee482f2375b2e73708afeec91e1eda6ab2d7767b9ec175649fc6d6e0ae9f6090c81e45d4b34bd7222b3d1ddf7dbd3fc2f9ccdf6da1589cbd1af39ce9e26d8e1479e66d75e6b3e87ae86e57c1b9cd8ff93e74fb6acd6b26e6fb3ce56e7bf969f6acf06e9d79b5313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x2000204011800000200000000000000000000, 0x200000000000000000060406202e020004000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x146ca649dab130a0a95f0471b07c91decb60f52dc9c50ae9f1525c46b130a5730261985623af4fa2b21ad9c4b13026a349b6e4dcb55b25836d589ca5cb7273592603d0eb8a626f568b1372609d104c2c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x204011800000200000000000000000000, 0x200000000000000000260406202e020004000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x38dafd342aaddef33ee64f85d8e170f6a2f34cacd0271b66baee2b37db6ca693615f278d80b2569b65c09c6d7582605e170aa1c20db3c12164fe4c09c8dc202da99d7636cbb0d91dd0ad9dcb02f8ddbad149465a6b70b8a82655db2f2236a5316e951c992b53b58aec74402e07f9ebcd20474dd8136fb636b381f0b5bf72f0b34c1d5bca8108b1a457a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x20000600011800000200000000000000000000, 0x200000000000000000040406602e020004000000000000000000000) :=
  ⟨k 4 7 3 5 10 0xdb472b36bf7549194d0204d02f074b48619affa666b2225b0a74e410dcbafeda9d3901370f21a9ccdaae134b8c472e19b174b60986dd7db58f5df09410daef036a91f567915daf07d9672f45e4c9496e333c81372e1586e17931586ed4e581603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x600011800000200000000000000000000, 0x200000000000000002040406602e020004000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x38ddee2af5df7633bdde9cb2268af4bccf2e7e8c26b9e6df06b9f75cb3bee9cd919b006d9fab1bb96134d203b6ec13a81dd923b18a90dd4f977180ce85c51929e647d58132dad796d5e6e5c069d6867037cbdb68ef85f5189ae33035ca09ebb1bb5d8d51da626a1e6cd72bc91e1719824674b455cbde357a972e998ef8592d8cd735cb9755e199d302ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x40200011800000200000000000000000000, 0x200000000000000000040446602e020004000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x8dd75e2b67ea3af7277a9ebfa77c9ec7d44b4af364260998d325e6778ad9d29e1f1545e4c560b84d36677e0dc2939df6384f575cc09c66411d8ace3936f61463936e54a701bd5865bb9a6453a64736e6b23b1e33b5aea193a1b32a51f55ad239b7d591d8c09b966b783105212e61e1421b524a3948beb3c8e0c966debba043bc848ec62ac4743434f929f356c4eae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x100200051800000200000000000000000000, 0x200000000000000000044446602e020004000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x920742e572f2370b5e6797a7e5c970f720177cd9f885995be5017daea018cdcb61b0c257202619d8c940becde2316d4dd4d8d342f36433258ada8c36191523746c3320644d6ac0603609d5826ce636cee4d8981709a28ac225bd459fcc953fa775d452a79584e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x200051800000200000000000000000000, 0x200000000000000000054446602e020004000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xf98a34cab959644d382d73ec96786769d92ec2cee7c376ae4b5caad9266c5e3543784b1f25d515e56199becf36f3364fb26ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x200011800000200000000000000000000, 0x200000000000000000044446606e020004000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x4496d3ad320b60e45c92299c2833058664675dd016b368acf6b5abb920e4b586c0e19da40bc2cd745917f3514c65c0a8289a290ae4675e2970ef85a83de8bba6adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x204000091800000200000000000000000000, 0x200000000000000000000022202e020000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x18adb40bb170e0234c72e701a578b8752c7fbe028c5c9680e083402c96f1dd588030da34c878aec1a0f0d48bcce57f91e4248b118b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x200000891800000200000000000000000000, 0x200000000000000000000422202e020000000000000000000000000) :=
  ⟨k 4 5 2 3 10 0x139008d87673901b6399a51aab8863ec0af8166ecf0b2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x200000091800000200000000000000000000, 0x200000000000000000000422282e020000000000000000000000000) :=
  ⟨k 4 7 5 5 14 0x13995dbd89cf00a5911a60ff9d3bd74ad120772ea5b0d80a7bf346af7269715c2d161c524cd2e4f637c480044e392dc1a57658e5d6dbb8302629cad88a7911d64a2df4e7b4000d00473516623400d146ecd1b2ecd652bfb730b00c5a4cd438018939c2747180d767834ad552f04b7731948ab3e244facec564374af14614d19ad7702e4c81a9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x2200000811800000200000000000000000000, 0x20000000000000000000002220ae020000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x594cb17a37cec45cd32c7f801d8d9104c35581dfc6c5d5a645980df0b5e172e67d8694e58126c26f732cf5f39c2ecf6134eb7393a91c1491656b9ac069ad4e7e3a9540725e4f61a073a49fa58ef7afc2cef8bd1dff329fe74e4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x200000811800002200000000000000000000, 0x20000000000000000020002220ae020000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x8593fd252d6d749016418ce6c973acac49b5caaabb300e343be57561b56b118a8240b3152221b0e86d8efab1b67126b3d923d5f4986a58d07a5a2d03d9dc6f5e1cc482c10a32ced9e4f8e4aa86afb5c2618b451669992219d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x200000811800040200000000000000000000, 0x20000000000000000020002220ae020002000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x7921b27fa70b21bd5acd561f341ce7af7662b9f9492d6b4771dd3f06c96b4d4ca6810ef10db55b8b344170eeeaf47c162b7490edb747635f9c9674c26e2e055a22ee7bd5f8d7ad3f0f55e093a7b4f26bb782723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x200000811800000200000000000000000000, 0x20000000000000000020002220ae020042000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc9705428e935fa4582916eec45bb78135314d114643ab39a420a40ac16d301ea40f910474c8b21ac342cdcbfe9a9ead04dd6ea9552abce0a48e99cdc1a7419fed2084ced717a455419dc136875c8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x2200080011800000204000000000000000000, 0x20000000000000000000002228ae020000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x6d73ecad6d9dcf92f0f089e336c784b596d72f27b28073e0456a5e556db3dffc0093bfec2b9f5c92f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x200081011800000204000000000000000000, 0x20000000000000000020002228ae020000000000000000000000000) :=
  ⟨k 4 5 2 5 10 0xa4e2a9ef473ccb0db0339b075cad6ca95d977903f528cd2591269474fe6ef18ae31134b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x200080011800000204000000000000000000, 0x20000000000000000020002238ae020000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2962e591a2dfc093ead21a7e352bd4d2a6258673bc1de9896581bd2cb3a18d73f0f64824be52269763349a7e8640b406dd7dcb92f2b0649ca8024d56c5e0d559627b2f8d2b5cd9cd295a7220968bd78f4b927434cf2c807af6893ebe351cad0ac572f02c6e35cbc012e2b01a27b8df19d395ebd6b0bc4ab1cf72e44d2d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x200080011800005200000000000000000000, 0x20000000000000000000002228ae020000004000000000000000000) :=
  ⟨k 4 5 2 3 8 0x18adb406772a0cee52940bec3a59f922b26b12c7337853331cade01ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x200080011800001200000000000000000000, 0x20000000000000000000002228ae020004004000000000000000000) :=
  ⟨k 4 7 3 4 12 0x17972aa16669cf06cbdad114d518b0260904d8f4f04e0c931424ed54f85d23dc69580c13a056ab04f000366809873072b7b693721b25c2867e05c38e5e0d173debb1c97f9f04a243adfab8fd4aff6c26f9662da1b44bee6d3547b5358a4b6b504aa9f2e9ed55c82604c0692c25cf7af4496a34668d77668f96b91c40e09d8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x2200080051800000200000000000000000000, 0x20000000000000000000002228ae020001004000000000000000000) :=
  ⟨k 4 6 2 5 8 0xd22439aec82f7ff15a05ea9ad613666d3eec68132aa980d02e1c61aacb18939725ded123b734d9c48e4ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x200080051800000200000000000000000000, 0x20000000000000000020002228ae020001004000000000000000000) :=
  ⟨k 4 7 2 5 13 0x246b515bfa41b2eb904f5255da8192aed419ddcd3aed5c28c7cd6d394fd01dd904d4bc9a59f76f05cb3a37f4ef6df41a94ca8acec65b64bb9d8fda85700386ce1ceac126eb590d167e3f5dbc292ac7c207a8026d4dd2458f6b978117fd01301d25d559d8d99ba9d08be632846a777658cd2c79d70a027737c42d9f14158b3a49d7c2aaf4963eabf5457f52933e8eab125ad11774e62cb9ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x200080011808000200000000000000000000, 0x20000000000000000000002228ee020001004000000000000000000) :=
  ⟨k 4 6 2 5 13 0xd6ecd0da3db5134e5c9669c709766a590d02e4374754b59e558ec4af2873e77600126e36f245ae365900c4dcedba29b0dd9625bfeb320b916ee37e96e7a335bf444f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x200080011800000200010000000000000000, 0x20000000000000000000002228ee028001004000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1b680f491301b55f0bae7b9734e9725c2892d785496a8be4807a3e1a6700240cad703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x200080011800000280000000000000000000, 0x20000000000000000000002228ee028001004010000000000000000) :=
  ⟨k 4 7 3 4 13 0x5c7416c540c169130c99e73568490335b64242261994d968f96e37491240d9489c73b6dd274401aed424f9fab06d7ab6b16f343dd16f34e312d9409d53f4b0db2fd5ab82d66703bcd9ea089c13d5b3e102d2cfdc6edba77913d2ed4ebaf5c966ab996d373915a964905a44c499254f9533c89a566b48be9603b1b55e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x200080011800000200000000000000000000, 0x20000000000000000000002228ee028001084010000000000000000) :=
  ⟨k 4 5 3 3 8 0x248cff3bb515bc2808261358697a1b6ba5ef76d4c3d897eacb2a4c01a96b58503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x2200008011800000200000000000000000000, 0x20000000000000000000002a28ae020000000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x84f9bb71be542cf8530749a281e4d460096747184de264d438930e4821c9b2d22c96a3022f923a65b64f41f0e58cb4e84113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x200008011880000200000000000000000000, 0x20000000000000000020002a28ae020000000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x64c5ff533693bddb827c57f443b513d1325d79f5b2659f7c2d87dc8478f652ccb72fd70315a90ecb24925798b35cae5198e54f8a8180d31a9cf0675d26cf1b68b8e9c718392e1707a8c224053d2979aaddef598cf8179226b90cd736e62580d9265218b3c623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x200008011802000200000000000000000000, 0x20000000000000000020002a28ae0a0000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1e342f75f1b276f7ce16bcfd6e37dc297de0e4f365e0ce6a96de44c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x200008011800002200000000000000000000, 0x20000000000000000020002a28ae0a2000000000000000000000000) :=
  ⟨k 4 6 3 3 10 0x3359263123e78b8ad5232c934fa49be64b79bed3398641d6ee06917064d934165825b6dbcb02bbcad375b3ec9fcd52581ff83640ad06c30db64c5ea42d125c5a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x200008011800000200000000000000000000, 0x20000000000000000020002a28ae0a2002000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x32df6f7f8f28c1c92ee1769af335a45e53072260ee0992f5281996625dff58e43a2856915fef661eea3a4bf9498ee76b994c974a6b9f64b312d49ded648e487f9ce5904d13c913f66b371ff6bdf66949609764c2f8db6de581791e85d1ec97b5d0b6cc2b5e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x2200800011800000200000000000000000000, 0x20000000000000000000002aa8ae020000000000000000000000000) :=
  ⟨k 4 5 4 4 7 0xb1e8efdabc6dea56e61d0dc7c27d61a4d6a6b4e1622de259a4684fca4b74b8d624dc6b9f35259d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x200800011880000200000000000000000000, 0x20000000000000000020002aa8ae020000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xd267d5753c94494f33c73bccd188cf691c6ff898d5beab9ff911ab7d18938da434886be225a968d2b71a69d1d91cbf288d96d83bc49b8dd389ec84f4af07db6e7e24479d0d7cb03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x200800011802000200000000000000000000, 0x20000000000000000020002aa8ae0a0000000000000000000000000) :=
  ⟨k 4 5 3 5 9 0xf55a05b69f2203b512f51ab5b33e575eae92b5d27f3a3edaf4f47e497666f34ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x200800011800080200000000000000000000, 0x20000000000000000020002aa8ae0a2000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x4698d3b9ff2335b9817f9ea56fa70a5ac48335f8435396379a07c252e9225cebc180d5be497359980e1e2897adab58d702f205a7a481f03f5301c2a0d645c6d44a91168d6f64b9c32090195ec1a57e91ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x200800011800000200080000000000000000, 0x20000000000000000020002aa8ae0a2080000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x21b6a47fb9fab149ba91f7af23d4ae76e37f2f5ed04feb24e4d59c3b4667a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x200800011800000200000000000000000000, 0x20000000000000000020002aa8ae0a2080000080000000000000000) :=
  ⟨k 4 7 3 5 15 0x5cf76bd274f7097913337da03aac332b691609c656e6e4de25b0fd55be2c356bc3d06c928bc0d82625e4807d4a5ecd038973ad160bd6625fa2db1a73212649bbfa8fb6d8eac8b19b67bc93651814ad12f6b63c221f51274ee321ba71667b56b8675b36c9557911f01ae00d323e9edd675b95707f436ab07ea4d2f1a7a356f226e7494bc97a47b4a6f312c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x200000011880000200000000000000000000, 0x2000000000000000000000aaa8ae020000000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x35a435198d625029749c39ed51a25f8e19ed1ae7b44b467ab4471c4f21a570a03439e561e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x200000011800000200000000000000000000, 0x2000000000000000000000aaa8ae0a0000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x4e5792c62e4bbde59e745668d6c4ef325e759ac4fd9a16e35d2858bfbac1c52d140e5cf3ee778a4b231364b534acf3abe7c1c96f5ce49bf9f5579b26e697392e0a8267e7dce9ecce73bddd8bcd2bc9baaa4ccc49ecdd225a1cb2c6f22d07037491837acd62f83d1aec05ea93a5ef7d5cbd2c41f8e1b3f4989e4de3b534ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x20040011800002200000000000000000000, 0x200000000000000000020022202e020000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x19308e707c0075372944dbd860dbad8b59b1c13fd76b63e6b458ffcea973dac0b2db67a3745c72fd70b7b7a8fc6e9743ca99e47889213180e57128524c36a96c4e189bddeeb86d9a9ac362c4b3a10f1f55c88f0788d6b90665f75a23574fc31fab646b29bb3f5c38f7486031a0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x20040011800800200000000000000000000, 0x200000000000000000020022202e020002000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x948eff682931f292fc97aeccc4df135d86039c8f12ee8bb3d513b8d23eed3760130e1976a00b8636c82669c1735e16d22c3267db61ac06b8dc2c86398eebc01e8c369ac1170977b433dd862460cf1e3a335692ec18edce982e76a66b346b343bbda00d003431b13356da2cd1b1e34441487a34a461348f399aed3342cc6835e8dce11f9419b5006c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x20040011880000200000000000000000000, 0x200000000000000000020022202e020802000000000000000000000) :=
  ⟨k 4 5 2 3 7 0x59b8714a9d16b1c839e05a96237b68b71ae18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x200c0011800000200000000000000000000, 0x200000000000000000020022202e0a0802000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x9c99c1ca30fb269f600cd4695ffd5060b0d460735d28da44d9ba961749038e58aef1a666d4c068b06980d39ca924d2ac36d9fa4c5dd3b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x20040011800080200000000000000000000, 0x20000000000000000002002a202e0a0802000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x59bb966fa4c3fbb36544944c7b333822a813179ce1021dee8c0ebc1a66e3424b062deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x20040011800000200000000000000000000, 0x20000000000000000002002a202e0a0882000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcb6b6e1773ddae878d3007b50fcdf92fcc3b3b2a430833e7b3413a325d3cdf74bccb6e26d44fecccb7657f44e0992624b2619b5767a3da687e280d2a7679cc19cadb9a077bf4647d2a6650d66fa4eb6a4d1a6ecee683618a70f04f0f06b9e698b79a57e161c069102a5b8c06d9618529018160a5dc090b0f11a039573f0fb480d4b21b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x4024000011800000200000000000000000000, 0x200000000000000000020026202e020000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2c3a4b740500bb28170191e3c1264b78f8419bbc48d9eae458968b785df8a3422ccb21b2f56592bc9b9b3570bdd6243574f8b2ee9ab888c22e128723c698b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x80024000011800000200000000000000000000, 0x200000000000000000420026202e020000000000000000000000000) :=
  ⟨k 4 7 2 5 15 0xad247824f436d62619c2fd473e33c5d99c58911b6bb29d8d72c59d4c3adde65d9d27cbb103bf8e59aa588a96210c52e7f1ec4eae12443c127a5864d344f46f577a7a56d72e6bada6c1a795ba78e00542800eb7a99af0e5b4eb1100bd515dac4bab549d790442cc998ad7a5a76a9c9d192c7975d9adf9ae13ead222eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x24000011800000200000000000000000000, 0x200000000000000008420026202e020000000000000000000000000) :=
  ⟨k 4 6 3 4 14 0xb341bb504f662956db5e8736cd57231e12db22f38f8704eb110782cf33d593715819ed36f2cc48cb60eb34999160fe4af751dc4d936cf2ab2dcd72722aae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x20800411800000200000000000000000000, 0x200000000000000000020426202e020000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xedb391a6aba4c589e37daa3af638483701b2b512fd89e247bd1ad56557a335a07d5f2aadcc65644a5635eb4b0a233b5b0f90daa33f43d08c93a1e9bf246274be1a65188b204b35a089eacda80783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x20000411800000200000000000000000000, 0x2000000000000000000204a6202e020000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xa4daf1e4689b2f2146e562cec3a07b2d3c88e8d69ad72dc691697a903a1557c3e2a332672c52c96f65ef25d811a5bba129334bd3cad0751db1ef1d18f58f201141e69802df2ba2cd65b930b28a318be027dab136501c1623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x20080011800004200000000000000000000, 0x200000000000000000020426242e020000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x193479e4b3e3dfaba9b85c536731e0998ad663d60d92ab54b97aa54d9644bacb35796745558e0783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x20000011800004200000000000000000000, 0x20000000000000000002042e242e020000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x18a91e887da40b29bb4c1dbaad13d177108e9f8e36e265e38d930675361205b0cf861988c28f3a3c13513c2844c47e382f32f5c09af79baa21f8ade5874cd9bcd9bc18293a15efb6a16f3579896cb2425c6c8ce1d04258f11e56ca63f1dd72b4ce40c8788c041afd9cdce76912d009e2b74c7713f5e09d6200dc4bbac8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x20000011800000240000000000000000000, 0x200000000000000000020426242e020004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x993be49b394192264cb54c9336c91331eae65c98444c87d5a64b39931f56fcc8691f956adcc06b9f24d5cc0e59be53bae06dde448cc336996f7597304b9f779648bca21a979925ae315aaf13a5fcba732b8daa47bcd28393cb2c5faaeb4582d3274c796b6c0515b80df1b9f49ba32e46e4c55cbc003e9e12f527c1226476324d901955e545783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x20000051800000200400000000000000000, 0x200000000000000000020426242e020004040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x96749bf5f45ee70994c9c9dd6f36eb68ca0baaeb9763d4b3c93740edd887363baf1cb94d2620c4b05bc741b5c962b7a6e37522cfb8726824f54b97c282cebb6ea1f2b61afcdce80cb97d2f277da47cb9485b28524f045ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x20000011800000200400000000000000000, 0x200000000000000000020426246e020004040000000000000000000) :=
  ⟨k 4 7 4 5 12 0xcd35b2524c0bb24c799cc9df244cf32fcec69973ccf15aa925fe97272e66033445982cb24dd59958f3656a72ef459a27f8cae12197a49156d3724837269699aa7e775f57034db91377bbebd75e14c20cb73b531dd62a657b7a846d87f0b73eeb219afb739ac483b4c0d12e29958bbaebba87d3c32c44ce465cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x420000011800000200000000000000000000, 0x200000000000000000020426242e020004040400000000000000000) :=
  ⟨k 4 6 2 4 11 0x19903b1071323c65138b6e13079b09b6c7e6406e3c50cdd6ca54e962d84163c0278b87d2e592cdbba73bb7742f105910f2c6590da25828b671e76aeef41a85e76105a6479a90d3ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x40020000011800000200000000000000000000, 0x200000000000000000060426242e020004040400000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ae8825a35adbe207b7886589936d1414400d8b0809e235838148ee9962d920335b45c3345c069962d16f092c384db4c9f703ea50b35a6c0a3091813b1ae78e5c3ce0e103d8e4f8b874616d03c8e1aae2702e45a970b0b55834ca332e496a31cded3ade2990ee7c3ad86d519739db043cfa6977a4f6d919965b44b26d8af66c0f3d531ba43269b2e72404fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x4000020000011800000200004000000000000000, 0x200000000000000004060426242e020004040400000000000000000) :=
  ⟨k 4 7 3 4 15 0xd91e05f493f232e08dda10c577ee5cba092c78ec84ab732c5e0c4e4d56a0e47958335a00fbb131bc2a3451e08d132792d2ec70c1f69da0e09f75d8d13ec1d48fab25a5b5894052eb21badd8183661b5cbb0d32d061e476452d16ecd31b101039f3ebd9690fec31f70a58c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x20000011800000200004000000000000000, 0x200000000000000404060426242e020004040400000000000000000) :=
  ⟨k 4 7 4 5 10 0xab68b7327e260b3ac06ddf0557db54282ec64b05743ceac467358aefb499e5c8aec3bd45b4eb91c969689b739b75d5f5cbe9117837dbb97d232e12079272f87d2919a92dd68c9645d91850b9a979b48f39b0447d8cd6d97d461739b778f13275b11e0ce6ddf246b7ab848c9317917a5ea91692976db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x20000011800000200000000000000000000, 0x200000000000000004060426242e020004040404000000000000000) :=
  ⟨k 4 7 3 5 15 0x272ddc05aa3724e9fc362ff3a7e2916d9cacf22aa5c65932322d2ec78aa40a97ad5640f2b2963c190db245d0e18c18e4721923daecc6234bb0a325ac072b350b300dda8b34f9c06230badb23cd156e6517ee507450523abed8e3582e892b48fb54431917d58640f241c34cc370b544649f38708f52c32a7e0c860d8c3e658698ec69621464db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x2000000811800000200000000000000000000, 0x200000000000000000022022202e020000000000000000000000000) :=
  ⟨k 4 6 4 5 12 0xf509b278d61d68099069aa3e502c598aacd6e54b1c3d79d10e37fcdebce945e29d049e4d6a1ac9fa7d17562a03b180d86c349f391ae0bab21a74c47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x2000080011800000200000000000000000000, 0x200000000000000000022022282e020000000000000000000000000) :=
  ⟨k 4 7 3 4 19 0xcbec16b72da412b83704806ae24dde53240386190043d66acc97bcdd3294ec9c8dd3d130b075ad4a2bb23a65439ae1635c2b9792ca9ccd49acb97b2bd53a82ec3a37e4dcaf73f1bdeb19a5ceab41c2c92d691d39335a2cfc68dd69f39caccef0eea4b0db87e01400c9166bce2d6e234a9a1c13876e61635866cb49b94659d70db2e2922ae2bd32dc85ccd6c1715b80cbd1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x2000800011802000200000000000000000000, 0x20000000000000000002202a282e020000000000000000000000000) :=
  ⟨k 4 5 2 4 11 0x1f356f22ea46d1bf45572cca923582c14b9fa6eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x2000800011800000200000000000000000000, 0x20000000000000000002202a282e022000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x7a755f9d0d56e656379ba32a3363fa6435c57ff3bc6569f2873e9d8602f17a64509900f97e90259434a955e50d699adf9518f6c2e6434ca3308736a0964a6dd82d335da501463b4d6a79cc93059f086a2a40443ddb0345fef56561606f45ad4681f834ca970a297194e7d77e754c86e8d491f9465e011dcd321ae327ce48e9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x2000000091800000200000000000000000000, 0x2000000000000000000220aa282e020000000000000000000000000) :=
  ⟨k 4 6 3 4 14 0x52e58701a41d13c5f3b7b258cd2a36db63dc1bb74e6bcf970efc01f2e561df805e0d43808da35c02376610c086b95a2dc8117cabdec349fa9502c119ae0d16e231aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x2000000011800000200000000000000000000, 0x2000000000000000000220aa28ae020000000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x3d375a92e6c73e74dc3d1ea4275a3ce1eea4b31a75e4d2e6c4c4691011573ae5b70f62fc36a86da35c4939814aea4465cc8ad77bb5bb8102d2e6455bb61a3325a74b4a792db074fc93f2906f34bbb2e0e170f65a275d167358ea0bbb4da3f87742c11f8e16604d13a0f1ea7c89dd982b44fe3caccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x20000080011800000200000000000000000000, 0x200000000000000000222022202e020000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x52666a054b972e675fae052e1a32ce8a49b973ebe368b7b2c1a9516c9d09584d5ee004f5214a0f18506b54a5e3502eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x20000000811800000200000000000000000000, 0x20000000000000000022202a202e020000000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x948fd38ad45bdabcd069463ed6bf7ebe6a1eef94167e32caa89e88e9d8f2b5a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x20000800011a00000200000000000000000000, 0x20000000000000000022202a282e020000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xa9a091dc378c6731beed10b5a62fb7aa4bd948bfc9144d1dfa5f75ecfa6e3ede5d1ed22c4bbcdd2d3067a3f4fa66bafef1d6fc7e8374ac87cbbcd86cb000500bb0c4c9446bd03235caa849ae340034ac06a92014d1dcdcde834b5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x20000800011800000200000000000000000000, 0x20000000000000000022202a282e220000000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x366b148bf56a58f532dceba08596e17a0afd91ef174f966511e06f0d1403df2c4ad9247bae73d421d6eba9b66599178faa53d754358960912e3dd960d721a2d8e58d47add09ff4dbbdb76e7fb912f7425e26a93924f135fb7a64348faab49434d486ba4e10165cf513e931fc08e6adcf50e763d4a8d2681675ee3ba72384d45a2588c2b22fd6cf8fd0bc8b01a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x20000000011800000200000000000000000000, 0x2000000000000000002220aa282e020000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x34fbbc6da158e7c6fc6da75a9f0370fbacaf66a00bce80972f2c3aed5f9a9e8b7c817a77c42f96795a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x11800200200000000000000000000, 0x200000000000000002222022202e020000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x11b59f2224dba3af8a6cca6ed34ba1c3689727ced36eac11b257494dc83cf47aae4195ac56d7308e487724976495a7f0d44b965d160b64a892b46734bb8666f3ac5c9c937e1b7000968a1d289baf3c635c8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x800011802000200000000000000000000, 0x200000000000000002222022202e020200000000000000000000000) :=
  ⟨k 4 7 4 5 17 0x1b34f231d0e40c160e5c61d6eef7a57f822a755d23f85f73fc9accc48d99359bf2aae50d625ca9b33ce205dc9c40ee88f02121706a54d9d6ecc7d9de7ad6620d938b86f12d2689e74ca9d57cb5bb80f48de09a6705d67a4e69797af472a63787ea95c700458a70f75daec006a5fa9d65cfd205d284f197e775e2b52bf0666b648d345c4d3ec3855faf54d781a31b0e0977936635d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x11802000200000000000000000000, 0x2000000000000000022220a2202e020200000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x63566b2483704747c95936cbf793f126e13498f4b3e8688d79d16592a65491d7891755b2b67c6945cae44fb0c23b272cff6ed2b79ce32cd99279a79895dd59319a75559b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x200000800011800000200000000000000000000, 0x200000000000000002222022202e022200000000000000000000000) :=
  ⟨k 4 7 4 4 10 0x326a295e460b204949dcf7696ccb6c9c57b9d8d938cedd3079389293c9b27a7c0cdb2d5cd99fde5adc81de6abda5cbd1c8f59ab3bdb7359759a936ae0ab43675bbbdecd72e5b764adbb5492bddab0af7f9d21f393953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x800011800000200000000000000000000, 0x200000000000000022222022202e022200000000000000000000000) :=
  ⟨k 4 7 4 5 14 0xa37cbdcdb1becea293de7042b7bf2a70345f4121de69b363ba50f735a998eb76e95a671ef06b3a3461e4d339f341b2d04b738cad1269d377e083966b3c4a031b5351af7cb1abef01997366a1cb6eb7de42bd703054a1d723c500ceb9ea9391a0cdb36b03a9a8322e967d190411c861ca977b0c7b56a6fb448199ad91eb3d1ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x80000011800000200000000000000000000, 0x2000000000000000022220a2202e022200000000000000000000000) :=
  ⟨k 4 7 5 5 12 0xf685f3429da6c326b0b3daf2cbfaee609d97b3fd549a6d933adc9ae6efa1bfabfd6f776406f7ec3b2ce929b675bdcd26e4461ab721a4dc8964d2b850127c6d53c88ebb5440623f5a3956643406359b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x100080011800000200000000000000000000, 0x20000000000000000222a0a2202e022200000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x18b7bf2efe3778acd787b73b832d307b4973026899265972e5dc49967488545c85707b1d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x80011800000200000000000000000000, 0x20000000000000000223a0a2202e022200000000000000000000000) :=
  ⟨k 4 7 4 5 16 0x45e814b25dfb904b6fe248755a53dcb96bcb1b9dcf930512f8389b80b9c3055e113b2ea6af09ba3757bfaae36d535392cd2814bd6cb81c293731ab94a7603965e1529e86926da5d5765d16ab6065edb4af7b1062b74f44b6d7bd834d2bd832cf757dcef4fb31892c9ca838790c1459e055a44c3c07a70fae62b72ff9af4d07a5864869310703068baac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x11800000200000000000000000000, 0x20000000000000000222a0aa202e022200000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x334b21789e8bb2e5b6d7291b3e3c68fb261796d0be8fee7559ad5a2da178bf42fee30ca894cb689e8fb2683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x200001011800024000000000000000000000, 0x200000000000000000000000202e020000200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x10a35dd97cccc119df225b33c6e35d8d79f3f9a1dd959599c7fac782350d4fd3f9f4908e0812e2b1e68c94fb90cefca27125d28ac635c482b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x200000011800026000000000000000000000, 0x200000000000000000000000302e020000200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x3121367690d922733e713309582050a24b5c2893f2f36d8f4f918c79e233a693b6868344be2f62768d7d9a2598e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x200000011800824000000000000000000000, 0x200000000000000000000000302e020002200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x48dd3ab795a15df8d5cad30fe53415fd46d571afcb71af5c86e8c269e5aba930eec970e5520feb0743a278a35f4926ea9d6d1aef9d179695a8da9b55e0797c9a26ac2a0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x200000011800064000000000000000000000, 0x200000000000000000000000302e020802200000000000000000000) :=
  ⟨k 4 6 2 5 8 0x18b1c8e33d6040e9e0df3ccf8b50690e09861cc36cafa47767321c1056698af2cbee179e3cd9305a374db6bb7f3ee8b59f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x200000011800024000000000000000000000, 0x200000000000000000000000302e020842200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x9b7cf2ae15fe936e5ef98a126ab47b1de25c39f7f9416993bee99d34cb1c3b81f58eb5f389cdaf330499ba6b59df33ab78772a70cf9ba53be67649c3e5122d416732190d4bde69a55b9306b5a1e77482caea928bcb318d3c1a34f3c36f110ff7a57aa15fe92ae9ad7252fa38d08689bae15b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x200041011800020004000000000000000000, 0x200000000000000000000000202e020004200000000000000000000) :=
  ⟨k 4 4 2 4 7 0x71a75e121b2b25ef99d3128ad46f9feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x200440011800020004000000000000000000, 0x200000000000000000000000302e020004200000000000000000000) :=
  ⟨k 4 7 3 4 16 0x4a6db567c154959d03a2dacf81d8989e2f40f3a6807b650930d36b4dc66c5c2b0b65dbea690e9eff420da85da675a3161cdcb04a534beafb0a6b1363c027334d3732ba754d32e7a90b6a8c00ff708a68134a6934dacac5804e7cb59fc4c9396623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x200040011800020004000000000000000000, 0x200000000000000000000040302e020004200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7271274a51fd3b4e9854160be5c93f3aed64cf7d5ac5daec06f0f3feaf9ccdb5fc1e44e96a9a3cf5e7c9e4daedb6f9ff57cc6faf952f0591392625cac978bfe816c34ffd165fd6cb5662bd3efe15bdd3497990d12927e5fada7e496dd4e24dd0acf4bcb41b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x200000011801020004000000000000000000, 0x200000000000000000000004202e020004200000000000000000000) :=
  ⟨k 4 6 2 5 9 0xd504e81ae12b5c16af90f78295a7c5a266bb81356b5d8e520b46ff2f92d5ade25b0d73f36817094a1a74774fcb078d3c937dcfa2e94c4a0b52f16cacb730de5b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x200000411800020014000000000000000000, 0x200000000000000000000004202e021004200000000000000000000) :=
  ⟨k 4 5 3 4 9 0xfcc575a52497cb2cc575a693726135486bf8d661d2c69ce14c3609d19845a4d8162b6917c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x200000011800020014000000000000000000, 0x200000000000000000000004242e021004200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x62a78cdc18f3f22599f1fe539ad78e1d06d24c6b45af198cd84c95d16b2db45e0f1c916a58cdcac3d6d92ba2d78b700cd1282d4b09b7dc26b5645d145371b27e1f168cd2231ad16ba9ae992680d302c4c6fa9cd4ba2c66e5fa6883b701730262dd23cce1474ab76af1f9748d76ad6bc0bb4486845f0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x200000011800020004000000000000000000, 0x200000000000000000000004202e021004210000000000000000000) :=
  ⟨k 4 7 3 5 12 0xf51a4ca96458a9e336e98395a04379176ad427b56ab2c49b0de5566cc99a0527dd3076bd53de905bafcdacd2453ec874d26e8c8b1aec9771b51a46a734dae4f494bc55ad3f9539d8dd39dc0e9b4cf823a645893f5f2d5b07896d5b0e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x200004011800020010000000000000000000, 0x200000000000000000000000202e020004204000000000000000000) :=
  ⟨k 4 7 4 5 14 0x34d714e994e013e4e2d9ee4d869bb326b13b1f2dda2bfa9f93c7e201386ab90625b3cfcfb192de4bb362c99b4d03e14eb0106982608c4dd8a5825d8c422e16f6b0d0834f9b5069e2589e27c9d9b56eadb46bcb4c926c634fc70984c270f69b5af0aa7da6d0ab5ddd305a0aecc1e0d53cf954fcb666db49bec55c7e4154d26e4dfaafe59275b955f479e236abc1604c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x200000011800820010000000000000000000, 0x200000000000000000000000602e020004204000000000000000000) :=
  ⟨k 4 3 4 5 3 0x19af963c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x204000011800020010000000000000000000, 0x200000000000000000000000602e020804204000000000000000000) :=
  ⟨k 4 5 3 5 7 0x2d752a5be55bf01ae75bdda44a405cae12ed03fc783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x200100011800020010000000000000000000, 0x200000000000000000000400602e020804204000000000000000000) :=
  ⟨k 4 6 2 4 9 0x1bb143acc796d02e35c46b160b1f83454b51a2a7b51880598d26f1c6229b8379a75c162e348e74926dc1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x200000011800020010000000000000000000, 0x200000000000000000000410602e020804204000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2d6094f03ef3eaa5a8cb2cc03f0b07a976e601297a8d3363dcfdf05dde0897dad8e5367020937ce2dee783609e0da9cb62d3245d2f71a45c48a33acdb6cefdc76bb1a8a74ad8bb2ed6efe3f92f4cd8f56893d5b83d5c6265f9932cf0b838e7c981a4504a5d8d75a3cf2f32d59d0298849e002623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x200000011801020000000000000000000000, 0x200000000000000000000000202e020004214000000000000000000) :=
  ⟨k 4 6 2 4 9 0x66d10c4c1996650c76bf132991ee23fc9f75ac09d8cabead1c8d76650f1569e6b73b1856095a66f8b6fb92d0a826b7de60b52e56c1f4973d4814b5d8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x2000000118000a0040000000000000000000, 0x200000000000000000000000202e021004214000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1a94a1262d7ca56246660348ba5e3cf1e2d22e45de4d36a95d539249a0364be560d2ae992d2235a3424feb52cd314c5d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x2000000118000a0000000000000000000000, 0x200000000000000000000000202e021004254000000000000000000) :=
  ⟨k 4 7 4 4 12 0xa4b9e05e36a563c69a7463dd2c7f002f24d8974cb237d27298f1dbc009fd603786773005df26354b3adc5624f5689e36a9353ad539202788d71260358b817ba76b40b8f35af32179528639523de7440e352f2ce89352e93cacdc26a9695b4d1dbc00f43398938ad86817c3d2a57a2e98f2a6c5f25c789525d244f17ad6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x200040011800020000000100000000000000, 0x200000000000000000000000202e021084214000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1107d42bb3e8d7262f04f25c4db94341b4762225dbe36da0752c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x200040011800020000000000000000000000, 0x200000000000000000000000202e021084214000100000000000000) :=
  ⟨k 4 7 3 5 12 0x5262f4da35d988752f2f06d0f3d66b31cf82f2419f34cdcff6bd26f99d395b037375f382313ada0937fbe29d24dfef8a027c7c1d012c94268168358f00b5058ad5bc69162d4bcbf19678b8551df2992cc27d0b5fe44fb404e49468b516ed65953cb29422cc614a701e2e901f2de2013fc891d6f03e5d9b163376f92f294e5d1998ad62ec58ed226d39e69aa00d4ba1b15f445816c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x200800011800020000000100000000000000, 0x200000000000000000000004202e021084214000000000000000000) :=
  ⟨k 4 6 3 4 9 0x5dac7d9ed680d92c06855d3c1ce58f048575dc8b21b6df11a23ddaa7fd624f98518ba4915af1301b630ac49a664b0ef912644c34ebfac13130a52c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x200800011800020000000000000000000000, 0x200000000000000000000004202e021084214000100000000000000) :=
  ⟨k 4 7 4 4 14 0xf5cef474db35d3944b1cad04d8c2bd4a3435a6a42be26ca7c7cd573213ba6d7ed4a5b96b4db6e8fc82ecfa9bef8311bab7008e08135ebeb126c5d2b32095b6b371b54fc0eab5df3f4b731bebd20bfd0937dad58178b640bd32b4246669797c944ad36ae94896b46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x200000011800020000000000000000000000, 0x200000000000000000000084202e021084214000000000000000000) :=
  ⟨k 4 5 4 3 9 0x96b733bbedf1c4f3685747000a67c849e851bad30990aca963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x200000011802001004000000000000000000, 0x200000000000000000000000202e020020200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1391115d6faee05291af8962c4e24ef3b7dd5bcc822798d613473b241eddad1cedf369b67d11a6e79a6d20f9661ccc5a568ba4dbc94ad326358a6cf74b57ddef6953c4535ac26e02e5d23395c269d6cc771d3a79cf89cf38db6cf82695873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x200000011803000004000000000000000000, 0x200000000000000000000000202e020021200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x49a846083f4936f049b54f5ac14cbb326948a9ecd32e836f9cad2e413e1a4bf4ef35a1614f132eb953c0615c2d32f87a29596392b305eceb359b4ca5394e8dcf91a9926ce588d4bd2e4a024c04a2972a84f388a65ee8e7e8dd2d5e92d7633499753cd2b5e90d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x200000011802000004800000000000000000, 0x200000000000000000000000202e021021200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x8531e112bda901a7ce7e49424acdd256ad7e4034092b1ded9fc0938a765cad32e0352b95ab5f2f53db9e69f774c49f3656a1395a6cfd34ffba75ce56a17e5cee64e56b32e9bd6c3d4d6746ff2e156fba78b58f0a1b38739e975354fc5124af0fb04126836efa835eb8937990ecaf19371bbdeb77b7366848afd692946ceb2041cb3b6d22ea78534e7490ae0902f399d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x200000011802000014000000000000000000, 0x200000000000000000000000202e021021200800000000000000000) :=
  ⟨k 4 7 3 5 12 0x2e648d39525d5eae37ae4d59e13748014f068a0d3266cc5a634cb9b186f59a4cbb2c96d5c662bda52d068edaeee37566ee2898a6ce0b7c663e5922bfa71cfae59f39ed2d65b7c0d6495c95ec8702cc12d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x200000011802000004002000000000000000, 0x200000000000000000000000202e021021210800000000000000000) :=
  ⟨k 4 7 2 5 14 0x179a4a5f4463855bf152ba2ba75b4fbe1f4c715a0d3063407852ea6dd3366e92bc64cb6ed3ce5931ba7529cc0dc8dae595252b566e4a67936f95de3315a0d19a632bdfb3426d58d77bcc97e70a31417a3476996e74ee39a6e438c60e862fd214ca90b79f385287020b12ee6a7701a7ce57cfeb8b62b62cc6543a6634c673⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x200000011802000004000000000000000000, 0x200000000000000000000000202e021021210802000000000000000) :=
  ⟨k 4 7 3 5 16 0x1236480fa12b672af2aa415a0dba59cc715d2997cbc8bead1577c1ca633058969a9cfc197c154c1203ae6db40b52f16e965947c053851dbecf523bb94f9253b2c49dadb385253a5bad9da6853ee6ebe2cf5358b8a7b4b5d2d28100dd3e0498b4ae16f73b6db2fbf04f13cc0fa3bdb67b482057f0a58d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x200000011802001000100000000000000000, 0x200000000000000000000000202e020020204000000000000000000) :=
  ⟨k 4 4 2 4 5 0x5a8975aa5beee0c48b4e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x200004011802001000000000000000000000, 0x200000000000000000000000202e020020204100000000000000000) :=
  ⟨k 4 7 4 5 17 0x64d8ab3e5285e5264c987cf1335804b74dab54560a136a629313c44da74b3b15db74b21d87f54be50c851b3ef052b62b8e76698964b89b73c2a69b6ab888bcc6b57a414027894af5a2706d8bc116dbb99f38262f95097902688af26b5454172a14e03b209b8e14abf2d7a026ca55e798e749beeb679c17b3cb227c2d826d5f73b54219396b5715873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x200000011802001100000000000000000000, 0x200000000000000000000000602e020020204100000000000000000) :=
  ⟨k 4 6 2 4 9 0x2d4fb856247e2d827e61350bbd190930271facaead9ae69f244f8213c5f8e96b965eee45e49ae44765b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x200000011802001000000000000000000000, 0x200000000000000000000000602e020020304100000000000000000) :=
  ⟨k 4 7 3 4 13 0x2244b9920828d40e16d9afca478d1c7812b1de9f7822e52f12dceaa1b5c1d3556a35714e4aa47e9604e56b9e692fa027f244e2795355b24bcc904e2a798d62902dda97e90d4df8b62a26b2cf33a70a994af077331b8c1ada05b5301aedca7e409ce6099527347466b12e55967981039b524b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x200000411802000100000000000000000000, 0x200000000000000000000000202e020021204000000000000000000) :=
  ⟨k 4 2 2 3 2 0x1594c913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x20000001180a000100000000000000000000, 0x200000000000000000000000242e020021204000000000000000000) :=
  ⟨k 4 4 3 4 7 0x4e7ce1473c52deaa3b40b21d39f1bb12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x200000011802000100000000000000000000, 0x200000000000000000000000242e028021204000000000000000000) :=
  ⟨k 4 7 4 4 13 0xe6e911f2585d7004b5a536dc6e44acf825f885e288b1cc502d426b5f2d13dd89598df26dfe6c1669acfd705d5c2d5670db35c655867fd21f14d3692608d8e30e18d4b050f73faa6b4b31ae70e4ab9291f10b761a4d3943e6d4c28b5aa88d73ad3537625774d0699f748beb6993ac825ce613be8e934921df559ee99116b05b67224178ca4cb2209ee74ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x200000011803000080000000000000000000, 0x200000000000000000000000202e020021304000000000000000000) :=
  ⟨k 4 5 2 5 8 0xbcc2d240664cf2a7a501c734382f16a9e1b4670eda267c43f9609d8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x200000011802000080000000000000000000, 0x200000000000000000000000202e021021304000000000000000000) :=
  ⟨k 4 7 2 5 13 0xf4f5f7902cc87347366d73ed67482c6699267b9a0d43f931dc4ee33a60b656b9d08c9bd6caf7f52b3034273ba62d82e4a2b94ade24f571e976320ee92c9a14f24d139575a9cee915b53149d7b235beaa5c57ebea9515dd35681e9dcc9f842e562f6a603149f7044bf5b44ec0a6cf4adaacc571cd13e79912ae83982dc743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x200000011802400040000000000000000000, 0x200000000000000000000000202e020021384000000000000000000) :=
  ⟨k 4 6 3 4 9 0x18b60db8e7c9f27c8ac49e2b9f0926a77d1bbc01d842cc9fac5f8505aab4d6390e3e663c2570be24b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x200000011802000040010000000000000000, 0x200000000000000000000000202e020421384000000000000000000) :=
  ⟨k 4 5 2 5 9 0x3e40be2dd18dcc6d654a264d2e34d4adc78d133f8b1a676004e0963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x200000011802000040200000000000000000, 0x200000000000000000000000202e020421384010000000000000000) :=
  ⟨k 4 7 3 4 14 0x7a5f36aa58dfd56ab5e8d53e33f5e8b4daed3611e5264bb94a9e7c04937ea982fd6e5e092466a125fc7729a75dad5ad0b4cadfd454c32b781344e0827cb1525d8c73041cc11c695e3f5b1af91bd09ed79e116f9de0926b0ca9e7c14c77d277cc3275f82603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x200000011802000040000000000000000000, 0x200000000000000000000000202e020421384210000000000000000) :=
  ⟨k 4 7 3 4 11 0x12b58f2b7db9d139a1f5b50f2a7a373bc3b4b9a54deb55ab7d336a6091bc29c29d63ef63487e4442c061b4369076cf4401a168af7d2699dd742353459ee6356b5505a8b608c342c06a350bc17f1a6dd4bdf8952ee9e258ed46cda9e93c1d250887d26e8c15ba5ee392b952422562442c060b74bab74be122ce3f1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x200000011802000010000000000000000000, 0x200000000000000000000000202e0200213c4000000000000000000) :=
  ⟨k 4 7 3 4 9 0x47d204d556f1a78b7169b3c1d5fa46f84e0c1ee69933b8dafaff1aed1bf0e0973fd2e8bb6a90306b585307002dc5adc6188d8afab85bb36075921a84f06c35cab8dccc690daaebc42ee9ad70b4e987450f95a54ee9c9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x200000011802000020000000000000000000, 0x200000000000000000000000202e0200213d4000000000000000000) :=
  ⟨k 4 7 3 4 11 0x305e9237dd3afe27e94ac2c53d7f8d166f86690fc1827d335dd30a67343204e888a79618266b0bc1de756f82a6fe93a66e610b0739ca668d344e0a4bba76329b35e0876ed4778238d3222480bce4ef10e3b1a387d650b0a74355a3973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x200000011802000000000000000000000000, 0x200000000000000000000000202e0200213f4000000000000000000) :=
  ⟨k 4 7 4 5 12 0x119d2e8476f4c828c89739a3a570989ac38a052169975a0a08d22c031aef305432e38ca6ad7a76b008b76f1dae3eae4bb730c135b98cd5a9aec614c1c4d9be7335d98e36585a03318d7c91ccd0c98edd24ad1dbe4beaa1a168b278ed8e68a534ef71ed7471a713⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x220000011800006000200000000000000000, 0x200000000000000000000000202e022020200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x44bf0896a4cd5994b9ea9271b4d885d46c174c4a7ae1ecbb0391d664883b2fc6c1c7865c8bb00483ccacf2a5ea6ef3413435dabf349b412bbcc8deb4da8a57baa34897918a9162bd1e0cfe0b55a3c2dc1a56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x200000011800006000200000000000000000, 0x200000000000000000002000202e022020200000000000000000000) :=
  ⟨k 4 7 2 5 13 0xa3526d56a356b2bca468f351a64e96af91c6d955aca89aeb94dacc9a9315a64aaf49c0f268bee4b1d12a3aae662a2ffe4a93e4c84a72a2ff0ab2d8e9ccf9e295c8f716df93ddd2bcd1398e7d883529a0d9a6031cd0c863b5cee4b9b64f555ccc16defd0ed4c1aa5d0fbc3260b4d58b6b91a7312c16997125e703a45b5a8aae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x200000811800006000000000000000000000, 0x200000000000000000000000202e022020200200000000000000000) :=
  ⟨k 4 7 3 5 12 0x212e749bc4e1748ab60877fb6069d7da7f5c170f378afa409ac7b6e14d2b92f452aa87c71ebb9aa3e6633beb766aaecc1a94d36e5e73bb1369f2b3a94cac48ab24eb77b5aafde25ec3f2b3b95ea8d69911e6df662a53219d3cda51f004dd540b0370b6cde8d5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x200000011800006080000000000000000000, 0x200000000000000000000000282e022020200200000000000000000) :=
  ⟨k 4 5 2 4 7 0xf5a1b456c77903e81f6cb61e265ce9b8d39c2a3ecd28470a333⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x200000011800006004000000000000000000, 0x200000000000000000000000282e022020280200000000000000000) :=
  ⟨k 4 7 3 5 17 0x1c6dad736f7cbd6d4259d2d3abb44724f1a45dd2e64258ed22c94d3bdedbe1169a664f14a9195dd7449986c51222dc605c34e8021359fe4d9e25ed446b534f66e5129c0f26a64e9b326bf6d03b30e894ccbb1cd28⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x200000011800406000000000000000000000, 0x200000000000000000000000282e022020284200000000000000000) :=
  ⟨k 4 6 2 4 10 0xe584dee359446294e70d8e3288e6999329a24f1453f5c8c96690a0b718a49b2279adfa8d66bd7f5d64491cc96b2f5d6609abca11f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x200000011800006000000000000000000000, 0x200000000000000000000000282e022420284200000000000000000) :=
  ⟨k 4 7 2 5 14 0x18a9de6f0eecde54719cd0a016f90eec70dbb943f95f78a69cdacf9195ef5426fba66b92771ff944e7f5cd70ded34f9869aec6e9edbb5816497a4db55e1257baad27a913e5555968a627b3389fa917ae564495bb4db54d1261f32f942451ea75d405ed724dbfadd26b50b01e258f2a31ef30474f0693600d588dc783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x200040011800002004000000000000000000, 0x200000000000000000000000202e022024200000000000000000000) :=
  ⟨k 4 7 4 4 11 0x5334610b5786c9cb8eaba4987f9243b1188f4834f0cfda3270a7755aafd688e729de735599f818b5c993d457e1bddf4bdae1896334cb891723df9e38c529dc7325e6aa9c0d826c321a619478d179a9249697439cd26468471b941b467739667f5aacd2cf61a52c8265cf173a77c9bf5bed223283766bd56206b0a019d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x200000011800002044000000000000000000, 0x200000000000000000000004202e022024200000000000000000000) :=
  ⟨k 4 5 3 4 9 0x7353bc126beaa9253046f92d699237891694b6bd49d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x200000411800002004000000000000000000, 0x200000000000000000000004202e022024240000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1c93381cb8c9caf4460ebdde14c30f6869c27cf9194a45cc39d4d33cd3d6907e2ba938609ce7eb51a0fd70401b4d5a50d920b6c74199a179985a4ade34e29f8da5138d577f4d379165bd7a5ab9a7f92e0ad96b494d87b4e30506cd04ee3f5a3994829af96dd0b9da1b6b345b976345019d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x204000011800002004000000000000000000, 0x200000000000000000000004242e022024240000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2b23b4e888f2f9dac95a986eab6532a7c8a17aacc70913cc84e45d64913426ca277ca1d09cd3659e51148c664c73d41432e3ccadc6135856486a93b9d15e3243ae7696c209e64c995f5b310b550a5a8d3ccb4d30b412da68d3e1e64b9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x200000011800402004000000000000000000, 0x200000000000000000000404242e022024240000000000000000000) :=
  ⟨k 4 5 2 4 9 0x2e74b46b5fe52789f68574b718cd5199d2d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x200000011800002004400000000000000000, 0x200000000000000000000404242e022424240000000000000000000) :=
  ⟨k 4 5 2 3 7 0x214b8ca5c53db6c960d6839ccdc3c267a963b6cfa5ad1d10b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x4000200000011800002004000000000000000000, 0x200000000000000000000404242e022424240400000000000000000) :=
  ⟨k 4 7 3 5 10 0x16d2db14eae174bb51ca970b25d942ad7950a679714fa4c92d64db44a2d0bc69b244998b5c530e6a341fae082accdf6f0d5269931f5a2609c6599e334c8ceb54aea433db365ea827ab2766714d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x200000011800002004000000000000000000, 0x200000000000000400000404242e022424240400000000000000000) :=
  ⟨k 4 7 2 5 13 0xf38761a5cc195ef6d30cb24896494a6a5e395a3d5258cdd2d1852db55cb6c1361ed38e1439ad7aa8b64bc3eae1e48470b2a50cbd53550e2a870c9ea44fb1fc162304bbc96a5e2e724a17a5b2b1e0e561a763e68d71242c668d7120e6b5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x200000011804002010000000000000000000, 0x200000000000000000000000202e022024204000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1732396ded4a7d349be0504d395cc1e6e95e76897d6f594dd2e245dcb6e536ae93012bb2fdef5c646f80444165a2d03e46e1dd9a389a4f2e6d5f73ccc108f60ba1186e4694dc6e34eced6c2d1acc36634c8f21fadc7494499f7755ca69cf6ba4ad7a648798cd2e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x200000011804002000040000000000000000, 0x200000000000000000000000202e022024214000000000000000000) :=
  ⟨k 4 7 2 4 13 0x1b933d8a511ba82c0e6757a26d9bd78d8c54c8dfcc980d31d8ae719e6e95deb61e8db275bcc65eb9811175a4cad3f345c2d598486bdae164e0a3cf4bc40b566baccde358cd7e7f5c395ccba2db5d0465ef6b108f99a664fa3ded9acc3761ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x200000011804002000000000000000000000, 0x200000000000000000000000202e022024214040000000000000000) :=
  ⟨k 4 7 3 5 11 0x1a366f50152342a68c665e9337e56236c72a378c365f9903ec6d37e87bd041bb7e500b31b53c1a0360b8edcc80a0dcc06d2b735188e971bedf24cc6b376f9a1ef232bf5aedf4a2be52f6bd48dfa1efa5b73eda237061535d8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x200000011800142000000000000000000000, 0x200000000000000000000000202e026024204000000000000000000) :=
  ⟨k 4 6 2 4 13 0x1f68977e12770e3ce5baccaf04e1fabf043738a71c870e3c76e534c3744f33a58b753259f6e196fb479854d687d26bba2987e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x200000011800042000000000000000000000, 0x200000000000000000000000202e026124204000000000000000000) :=
  ⟨k 4 7 3 5 13 0x42e98273d0d16bf2bbd0cd919b199be68fc35b9831e2aa97fa6628dfa6608e3982b9f4aa347874df315e69464cc4693f0524d94b92fd778ede16c032666b5a16bb56f3ab3e2baaa8c7bc045c38aadf1c818a7b82951a2e963cd83b32ceb0c1aa36af5320ed91c733be769f715fae4ba1c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x4200000011800402000000000000000000000, 0x200000000000000000000000202e026064204000000000000000000) :=
  ⟨k 4 6 2 5 12 0x5f75cf44acc91def5aaa2b8ae68a02dba97667d3b1eb61e67cb4b4545b244ceb0eb01c928cd6c1e55d439dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x240000011800402000000000000000000000, 0x200000000000000000400000202e026064204000000000000000000) :=
  ⟨k 4 6 3 4 9 0xf593ee64fe5c99075f4d4293b97b5ee4cecc93a500f93f425d286bb8ebd16772f1e7b9cafae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x200000011800402400000000000000000000, 0x200000000000000000404000202e026064204000000000000000000) :=
  ⟨k 4 6 3 5 11 0xaa2378e85aed30c4d8c7c9b3ec6b9747d6457a8ecfbd14f9a0b2d2bdad16be5ced4dad5598033aeb2e48b5712e967789c510b267b91cc934ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x200000011800402000000000000000000000, 0x200000000000000000404000202e026064604000000000000000000) :=
  ⟨k 4 7 3 5 13 0x173aa45ceb22eb9e4bcae91673aa997f23ad564bb2f15a95b50b71ad5c76b9e743b46ab763b6cb42c89cf7d5123e6d863c1a36592f71b67eabde7591305b24fcc130fbe50efccac6b1aed9ef91ac49b8f6bace8deb9aee75e5f59d51b95aad179624f5776c934ad06ced71a29b341b534cff5a0cc9c1565e6bcdbadccdc1b8e4b61aedc089de033235e52325b8f32d4dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x200000011800002400000000000000000000, 0x200000000000000000000000202e026464204000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1144c8fa1e1d314936c3a2d1ef4981ad7635c1d66b7483387ba1ddc5130dbf59177efb60f362e72b4d5f86e1d6839b26fbe51c6ab0e0d2bdadd9de4ca4811e70069d6529ce236d74b3cb9ccb884ac8ba67893e18f056aae1e298e50fc38f04990de095cd18c07cb44ba52de1b64ba9a081255f330d99126e7adb244bc481cf6bcce374a9a73aac9704e88d2f45abe94b0e6c5973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x200000011800002040000000000000000000, 0x200000000000000000000000202e026464604000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7a96dc3d938eb6a560b588192e24c167b9173a4b53dac26b3116bd097522eebb54869b8ceb29aea4dc3b82f91e2773074d98d4ef2e72e7b5c27785de098d7591bc788b1f683bba6fb98719736a49779b3f6f73b516b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x200000011800002000400000000000000000, 0x200000000000000000000000202e026464644000000000000000000) :=
  ⟨k 4 7 3 5 11 0xb36f3a5d4bc3a2f2d2bce3c3896aa6744399731db05d8b695676871c0d64ae7237ad62586d2e7c331b3dc16b16b4537968f0b8c5aed654e64ba09b8e26b1ddb9d10b0a7499ca921e9424d934917daa936cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x200000011800102000040000000000000000, 0x200000000000000000000000202e026464644400000000000000000) :=
  ⟨k 4 5 3 3 5 0x32c65f9b1e3b7690b69b3c45a2742d922762d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x204000011800002000040000000000000000, 0x200000000000000000000000202e026564644400000000000000000) :=
  ⟨k 4 5 3 3 8 0x1b6d3a79bedcf7da4ac1add041e0716b7c8930da5dfd225a1053⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x200000011800002000040000000000000000, 0x200000000000000000000400202e026564644400000000000000000) :=
  ⟨k 4 7 3 5 11 0x61b278813eb37c0a6c7e3392f9beedc82d498f7e6eae9b0dc9f4f63eb3e435dd81463c46e91e051475d83dc298b2da14ceb1263341320e4b80fdef5c97c305acbb58cdd2e66bd31f684fc1a67d6a778212c2b9c89e2bed17362d2b1c85e3cb1a3dc39b29958d928260c725cdd25c760f362c3696ddad24af10e3f31270fd58fa414d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x200000011800002000000000000000000000, 0x200000000000000000000000202e026464644440000000000000000) :=
  ⟨k 4 5 3 4 9 0x599ebb5a1f8358e9b4a3724ab37376e85e0d52126a639308b6b22452dd9b5039b1614⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x200000811800200400020000000000000000, 0x200000000000000000000000202e022022200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x216a7a87760b50c6579ad51372c33b2742357a9b218fe238c299cddbc13b475ea56b8186d7045a049feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x280000011800200400020000000000000000, 0x200000000000000000000000282e022022200000000000000000000) :=
  ⟨k 4 6 2 4 10 0xbc81fa91365a8d66217b0ff269f62321aa54492eefb4f96889923248dcb848712bd436a52932bda38414ef3e5cd26d4da57bd4c8dc6c16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x200000011800200400020000000000000000, 0x200000000000000000008000282e022022200000000000000000000) :=
  ⟨k 4 7 2 5 14 0xbcedea3428b5f25a94951be5fd533a7d97d4a0e39e0b48bbd4c36d9edca9f73399a4598f5592ca99e493edcdae47c951a7de88e785246b5e0c72b55364ea5d6f0ee3971f0d46a171da31847071c48fc8e68254b3666381f24134364b2bdde679d0d5215fcd8e12a4743f49b3caf36bd63a5353a67535c3045c25493f487391ea5ce735cf0e76ac34aa7ddd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x220000011800200400000000000000000000, 0x200000000000000000000000202e022022200020000000000000000) :=
  ⟨k 4 7 3 5 12 0x316ecdd9a45b80bc4273344af0976e35c6a274ef845b809b759c8c97ad4e56f3752f64ba5f19247d822fe2d81b5331d6d4396deee43fd60cefd4ebd6d4192ffd5ab872b3b78112b116b342cc67783b1cd885d6e190e11ec677745267ce7341294ad6c68993a91109310c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x200000011a00200400000000000000000000, 0x200000000000000000002000202e022022200020000000000000000) :=
  ⟨k 4 6 3 4 10 0x1b4521b76ad98a629e0c53b7b1373a1437170edca19cd68c34592b5b2446bb4e80763580736b3e749f4daad2955326daf04153⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x200200011800200400000000000000000000, 0x200000000000000000002000202e222022200020000000000000000) :=
  ⟨k 4 7 3 5 10 0xc5452a4b61a05f696b8536464a9ccd36e63b1a1ca2a2679b39b0f69933e6e5d66cf2da75adf635c2f701a585339a7b56b81d6452b786deafb95bbe5acb8c06b9e1cf94c6b8e668734a1dd9cd62ee754fd3caf5d3179aa9f0c00d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x2200000011800200400000000000000000000, 0x200000000000000000002020202e222022200020000000000000000) :=
  ⟨k 4 7 2 4 12 0x2acd755ca7636143bb53061973c49a30cd0c585c3e74a7c61da9d1ed15c3f0ce6b34a999355e3ad62ad5d935972d12661cd1e0e3a125fa993c8476cc121dc164fe557d1dde921d2f67b19af5e0cf6a2dd2564776a4eb36df48f5d0cb833b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x200000011800200400000000000000000000, 0x200000000000000000202020202e222022200020000000000000000) :=
  ⟨k 4 7 3 5 12 0x334049c78036ab8ff6980349b68b4fb8a6c474941258f1098289d488dca7a35591e735593c2d41e83e664cb6a17a495ffcba9a4b8cb9d3339516684d23d6a0e5b429d8d02fb4a588d53c290b032268d09e674193b6694eb284bc9b772d54dbc0cce3364fe454d1277f9f73d91fa937fb924fb429a04268939b25e0f2331a7419e95e44d9edeadbea43e6833276ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x2200000011800204000000000000000000000, 0x200000000000000000000000202e022022600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b6e4d8e713e50db03ee7256fe4c8ea98ef46f32fe4bcf862b66f12aae89b2e4e6c74d6fc1579993c1e6d74ad26b32f43150da54badfcd9167b15adffcd5e6e598d81dd3d4f12b383ac9f772e1d01180⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x200000011800204000080000000000000000, 0x200000000000000000200000202e022022600000000000000000000) :=
  ⟨k 4 7 3 4 15 0x9a979b709a318c71e8567d099a6059f4c918abdf9b76b649d3326b94bc332336e5347708426bb6e6d97b474326a4f9572e503874129db709ac9a094c26a9342fb9aae436b772304537cdaef69171ae39d33269cd46997e3e03ae791a32e45c76a20fd78f595660e848feb854dabc22c36951cf366134c9dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x220000011800204000000000000000000000, 0x200000000000000000200000202e022022600080000000000000000) :=
  ⟨k 4 7 2 4 11 0x1a9920920febcdca6c025ddf339e243bcd18d943b8e497ec5a0dd658e22faf26bacab05f2ed32e24f7ef206bc42ce980de226df523ec40c26af342e162b98da9c2d52f0b5a88474c268979220f3225e46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x200000011800a04000000000000000000000, 0x200000000000000000202000202e022022600080000000000000000) :=
  ⟨k 4 4 2 3 5 0x8426993367956d3123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x200000011800204000000000000000000000, 0x200000000000000000202000202e022822600080000000000000000) :=
  ⟨k 4 7 4 4 12 0x1cf2dee0738cb538cb0f1514c156ec754d79919fdf17883549fed4e19eabb56668a60c984d6a42a10c96cc54a6d0f03331ce155763b59a0eb26359bdf0c6b379e133ea9184dba759adb75da99d10f29bdcbdb677ae2bed564e9c9039e335db8b439950c6e21cc8b153a193d270347cafb82629a8db6e3de41d3a9bc5d26dd73a78b80e453ee116734da1dc5bae2698b6a30e26a774dabcba685853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x200040011800200100000000000000000000, 0x200000000000000000000000202e022026600000000000000000000) :=
  ⟨k 4 5 3 5 10 0xf4fa6b9edf645b593b37069dd98258e748cf322962bf5ad4d73953d93f5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x200000411800200100000000000000000000, 0x200000000000000000000004202e022026600000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3e429340b4e9c61c6a22b52405751b678041e24efb293e57d63cc26d87c0e2354f0a08c16cb4532ee5e8df3c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x200004011800200100000000000000000000, 0x200000000000000000000004242e022026600000000000000000000) :=
  ⟨k 4 5 2 3 9 0x22e728ebcd22dde774e85cd75b62bb905076a96241cf16a1149a9f0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x200000051800200100000000000000000000, 0x200000000000000000000004642e022026600000000000000000000) :=
  ⟨k 4 7 2 5 9 0x2f6e70eb37316bf70a72b53b9504f9aca6fdf74b9a4df0a64bd93df0e8c26b42f76e53f28b8e583adaaf79d92e29c37349bc9735a962a74fac39b4d9124e7a0ccbf7baf2029e25b69d532e99264a46a5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x200000011800200100000000000000000000, 0x200000000000000000000004646e022026600000000000000000000) :=
  ⟨k 4 7 4 5 11 0x6642be674f6a82eab75ca9b5385a2b479dad3ad236ae1442c76ea6cf8ae741e6f36e987304b7779b49919b2e9b0c8fb15dcf7e59c78f3746db497106c6e3db328b6e9f7379a3d9861cfab0db6b39ae3f1c6db64a2b87352e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x200000011800300000000000000000000000, 0x200000000000000000000000202e022026700000000000000000000) :=
  ⟨k 4 5 3 3 8 0x14f262be2409d9cfbe674f7e04dd21269535a163dd09b35bcd1163c0e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x200000011800201000100000000000000000, 0x200000000000000000000000202e022126700000000000000000000) :=
  ⟨k 4 5 2 5 10 0x457cb8e73bb6cb9265fa4f73ac8535b2b8d2baccde2932e85b8c1ba6696b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x200000011800201000000000000000000000, 0x200000000000000000000000202e022126700100000000000000000) :=
  ⟨k 4 7 2 5 12 0x1a689732fe4950332d3549f90509845bb50f7135ce70e4dc89166b02759d5b65b29d7b27384db29ad2ba13cc6bacce52ba0e7152bf8cf7ef41f921e1c2a3f2c70b3c41ad404acd9f021674e6b92fa6e9e87bed6bd36f967168d7c530e6096bcc6812298771da8e9685828b14fb9674528db8cf98edb3912aa1e634f6a82793409b530dea1ed433608278a744fa1bcc43dcb2cdc539ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x200000011800208000000000000000000000, 0x200000000000000000000000202e022127700000000000000000000) :=
  ⟨k 4 5 4 4 9 0x39b87a10df3789213196e7adc2943a4e670f0a4d62487aa3925b543e261c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x200000011800200000000000000000000000, 0x200000000000000000000000202e02212f700000000000000000000) :=
  ⟨k 4 7 4 5 14 0x73d7b4da1d670292d22d4f16a1614f16bd12767944ceb457a56af169f712ccb31e6d1ee87dc4a399a67add3471e696bb62b9f7a3b56e345ab928dd8db1b647bcc371c8a685d8eb6ade8b54857b9b46cfabcc89769a8b3cf0637d958d42f59c1ad614de69321223587d59a498fc92f96cf176936b1a4385b3d685894576533b0d6bcc893b1873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x200000011a00004080000000000000000000, 0x200000000000000000000000202e022222200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x14dee7a6b7727bde8d7c5b8599355156a6ab85853d1b6b8329cd822d9f7973b0e47e425d2aadca1260b64f745afa68f6b3e4ba0d5a4d695c66b29cc47cb95a3361b21c35df6cd635ca8911643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x200000011a01000080000000000000000000, 0x200000000000000000000000202e022226200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x5649ba9529b128466b5ca8fb58f75425f595097d9767d33d4f36e94e5d6633e49ccb823218e68b900a1971ae36b9f75d86c0ecee9d221f2354f325d7f28275921a8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x200000011a00000480000000000000000000, 0x200000000000000000000000202e023226200000000000000000000) :=
  ⟨k 4 6 3 4 12 0x13354fb3a1fc35a9b4d0ae3471d8da268b603ad326aee5d2acd6a675ed6aa15f16b572e51362d56cff9baf675a2974480b5fa4afe450a85b0367a7cb1190⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x200000011a00000080100000000000000000, 0x200000000000000000000000202e023226600000000000000000000) :=
  ⟨k 4 6 2 4 13 0x2db9b5a6b0e46cd473e1ac756e53506e544e07a97716ce721d0dd287f0e46b9e4f0d10a6b8cc9de58b55e1896a42a2bff4f4d03e466c61d2609b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x200000011a00000084000000000000000000, 0x200000000000000000000000202e023226600100000000000000000) :=
  ⟨k 4 6 2 4 10 0x22aadb0a92b27d9eb2258d2cb8a7a9d4c9d97392cf2c8773353bd9c4a29b9e33b5fca0967a085e97eb6b7fe455d34c1cfd3276e38ecf8b52f1250cc8c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x200000011a00000080002000000000000000, 0x200000000000000000000000202e023226604100000000000000000) :=
  ⟨k 4 6 3 5 9 0x52853939c31a35d2d27cb3208e398adb3d0a5028e62a59b92f5342c250a90feb7f4c7ae1429a581374dd781675ad57e6ba6ebe8b1d134748eb49fc84b24ef37b387745c614d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x200000011a00000080000000000000000000, 0x200000000000000000000000202e023226604102000000000000000) :=
  ⟨k 4 7 3 5 12 0x336cf273221e245b4545774ae70e193d4b170a5c3ef0aa5a176ce95543963a24012c5aa591050a9e2db3ad517f49d59e81f345b27d4d8e664e5827962586d0a719a5f2c468b67a9a87c12cf44e0625ce942580d73853ee7659a5022e1d6a4e25ad18fe0b993c17f4c9082238dd2a575fc90bb18aead43d29548767cc123b639d13a194758f0249cd96dd10c7811c614f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x200000011a00081000000000000000000000, 0x200000000000000000000000202e022222280000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3bd21ff2d21dbc20ffdfb34af7ad19bbcfd98cc7776ccb3b8c1512c5507b4c7244f356f8ae40ac97acd0fc5afdd02df2487caa801caf714013150df90eb62718b7ca1e9649ed67ce73024e8c964424bdb077252fadd46896b5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x200000011a00480000000000000000000000, 0x200000000000000000000000202e022223280000000000000000000) :=
  ⟨k 4 5 2 4 9 0x39cefeae3bcb2e33e262ddd387dcd8d123121ed4ac428d36faa1779bee24dac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x204000011a00080000000000000000000000, 0x200000000000000000000000202e022623280000000000000000000) :=
  ⟨k 4 4 2 4 7 0x44dba31d6879caf7442c5bca74550900b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x200200011a00080000000000000000000000, 0x200000000000000000000400202e022623280000000000000000000) :=
  ⟨k 4 6 2 5 13 0x34d949df8d362b811cf0a34d3e7834a5af4c17c9a7cea6b1d0b4db24c16e8d46d36569f32bc509761982e843bb0e72b6453012848b95e49e8da609456876a1753409d8f430c0b44fd0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x200000011a00080000000000000000000000, 0x200000000000000000000420202e022623280000000000000000000) :=
  ⟨k 4 7 2 5 13 0x340f4bc8bd2278518e2a27811c2160973c36742e143e08e00944c5429aab1fd323d5b5bf820178acf9b16e96274a101345621670b6ceb5a8c13079382dca371ce9c4ac57969f65303a9743616d8d6ba4c264397258171915d66f7a2826099ed69baccf68eec8768a7c8a715fa458a30e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x200000011a00008000000000000000000000, 0x200000000000000000000000202e0222a2280000000000000000000) :=
  ⟨k 4 7 2 5 12 0x17b6729cbee95c5fa789b6dd0f85166b581dd24afcba56e277a5d2d2f21b17e911c02966cd975bd92832779f3daa33534c9d0f86eb732e234a8f599ac2835b2de68e25b5d28b33da03d1e2b16c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x200000011a00000020000000000000000000, 0x200000000000000000000000202e0222aa280000000000000000000) :=
  ⟨k 4 7 2 5 15 0x1d2b789ee36170f4fbba7b95bd938792d09b5f0ab7890fbe8df630ee6d290619934180d824722bd9c68035156f0258f06293e31e5cfd21dc77ae3e192850ef72a1f2da3d2d6e8e6b3a50a62ce15431e36c57b387364b8db6e174128330ac3f4a56022be62cc868a8b149ac3869a1d9fa6b2b8c39c392e4779bc8b7cac451cd4d6cb32348b2461b5c11d4bb19b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x200000011a00000000000000000000000000, 0x200000000000000000000000202e0222aa2a0000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1e93ee4ac56cf7b90d3eebceefabcb2213f3f46f97d20f26cdf42fbf1e178073148b76264d1c392315f2d0b5593915ac8f235c9b37eb34e38f863964eb3601cd17ee0473f2a7345c3b0d8b94e02e2567cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x200200011800080020000000000000000000, 0x200000000000000000000000202e222222200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x465781952da9d6d174429c246ff7cc3d66ef087fa92bde1ee336ddab2bda68b548c763049dfb4891a6e9a1c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x200200011800040020000000000000000000, 0x200000000000000000000000202e2222a2200000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb114d32f044c9909367598ad9b4d458e7594e7f9ce6a4e976b91e56f5360992ed7c3d79fe64bd2b2617fcda63977a3cdd2b2e72b4bce4bcba53505b1464ce685d59b39544c35e7d5bade534ebc2d7277d0f56c108756c473459b948e7275b3b8a9024ed9009e17d46b6866992dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x200200011800000020000000000000000000, 0x200000000000000000000000202e2222e2200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x217197aac930632e33271932fc335b25e1264d4747e1bc4921b73536f9b5ab3270e77da1849b0349ab4431a68926f8eeeac599ed9ca1614cd6fe5ab02e6b548c7791af39221d6a524f2b07aab77985e64f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x200020011880000020000000000000000000, 0x200000000000000000000020202e222222200000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1ab29174ad7247520aff923b8e18d6eb979d09d069af0c6b8506b166c94ef9c5a093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x2200020011800000020000000000000000000, 0x200000000000000000000020202e2a2222200000000000000000000) :=
  ⟨k 4 6 2 5 8 0x6a2dd68fb7abc5cbdf7918580d7238d2e25c24a9916f81b71d0cf6ad076c65c743b9b15dc097c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x200020011801000020000000000000000000, 0x200000000000000000200020202e2a2222200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x313edeab135545a91ed4bce69d699a8c628b25b0a5ef3a9bedd3bdedaad0617baef729a3c26edb56bf669dd06a1129a256f2655723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x200020011800000020000000000000000000, 0x200000000000000000200020202e2a3222200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x836a8f6c9cd882862a43fabcf68334a1db3b5cf580d41a14b4c8bab40aa389597b9b65ae7af6bbdaa5d298f53d36552f72a5d0689f8f5743798577b4f6baa7712e875293c4d10e6db3c1d55c8e2ba4e65c6705983d582ab34f59044286a3a1a6dd0695ffdbc8d028dce6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x204000011800000020000000000000000000, 0x200000000000000000000022202e222222200000000000000000000) :=
  ⟨k 4 5 3 5 10 0x1ea73609deda2e43a8d6e9634f53eab4e6f055ae2c1a6d5e26cd49f6d5eb7acdaa4ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x200000011808000020000000000000000000, 0x200000000000000000000422202e222222200000000000000000000) :=
  ⟨k 4 5 2 4 7 0x56d12f6cd7b95035e87992bc035cbdb35a70914d5363d6825c244f04b17c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x200000011800000020000000000000000000, 0x200000000000000000000422202e22a222200000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1ed41a4deceb7b6d83ceb61b673a6db05a508f0b4556ee46dbe9739f3167d59ad1167f254ae9c33c974c984beabcab185d219ac108ea9f8df5566470a3ed4bc4b5274391b547789c582b646f35cbb809a6cd4b8535b3c40d31270345aa7b38b0130436581a103573a108e87a93a7337f30b55f2b71009e163be008c1354b36bb88ec96b4489e48addc84cf0b15b87a29de2287a58f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x200020011800000000020000000000000000, 0x200000000000000000000000202e222222220000000000000000000) :=
  ⟨k 4 7 5 5 13 0x3233fd620dc3dab19ef8d8bd49b530d6ad66736ab367c368e034e6c8261a0ddaf27a1a0aad1cdc88bf6a3980faae6ca60ee4634e50e9317ad3f1b7354bad38261a223165649b052dc6b02678b4733003ad12b1c90a1dcdc1fb0d3ad708ad527a7c5be38a2c6bc2c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x200020011800008000000000000000000000, 0x200000000000000000000000202e222222220020000000000000000) :=
  ⟨k 4 6 3 5 9 0x132c93a75413467f434af0ede5c2c2bc5239d3527534e833d15da52530785e7417ea115e15d84dcbda9361a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x200220011800000080000000000000000000, 0x200000000000000000000000202e22222a220020000000000000000) :=
  ⟨k 4 6 4 4 11 0x6426e0ed33ac39b6db1e1960342681361d9f850d828ef2543a48d5252b852260321a7de07eddef058b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x200020011800000080000200000000000000, 0x200000000000000000000020202e22222a220020000000000000000) :=
  ⟨k 4 6 4 4 12 0x366db745b4089a5e1de481bdedce6d082c57709d10ad9a93f1b27de15e3a253a9bede0a294bf8dd18a40f60e9dcec33ac3a1b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x200020011800000080000000000000000000, 0x200000000000000000000020202e22222a220020200000000000000) :=
  ⟨k 4 7 4 4 13 0x92f78de3af0573692a5debc7ded0269b3695581f432c9718b05f6c9b6fb913274ee766c64b242f6c961a458db19b61b2cddde225a9f7a238d3337d1057a67967c88e4cf69161345ff6b61ba5c2166f3ea7186d71c3c7d84d24fa11b3526aa75fa6b972bfddf5ef8a3a78fb74a2ef3d1b4d29db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x200020011800000000000000000000000000, 0x200000000000000000000000202e22222a2a0020000000000000000) :=
  ⟨k 4 6 3 5 9 0x154e5f725c19aa4a12ec1de8d21c835f397bce12e367b99da9ce2f3e6a4c1647de9901a842ffadfc10b34e6c3a4a8daadd2a5d399d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x200000011800080000000000000000000000, 0x200000000000000000000002202e222222220000000000000000000) :=
  ⟨k 4 6 3 5 10 0x26c1cf9240e3af5eea77c90098b2c68b76f02227e859ad0d32594c0b572c38a289e67eb8264ae79cdb3c0c57eb3661346877c67ab25d01c5aea6adfb587baf5704c968bc124b80c694b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x200000011800000000000000000000000000, 0x200000000000000000000002202e2222a2220000000000000000000) :=
  ⟨k 4 7 5 5 12 0x9c38cd7e675f0ace0982f0ba239c950f3367a14ba481f57cb733991a741c8f9fe6062cc55cf802aace86dae3db24e9f39f87907592d8d12422c069b732f3467f6bbbccacfd387f4af2475d9fb69d7a00249c1649ebce68173aff384b5d9d737919fdedda665de6998d00d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x4600011800080000000000000000000000, 0x200000000000000000020000202e020000200000000000000000000) :=
  ⟨k 4 6 3 5 11 0xb5eaa4ebaeec0ce69575534c57367800b47a8a68136ba28dd865402f8b95f22207f5792d5fb9b2d77c598c92735dbc4d2a66463c9b6d7ee14b5db1039d738cb17ebe8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x600011800180000000000000000000000, 0x200000000000000000020400202e020000200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x152c3708cba6752aa57a945666a395a15c239b572f9cd19e5246d17220ac0b24a5ee7ea71aa3e5aa7ea0ae26c97b2d274a75a4581663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x600011800080040000000000000000000, 0x200000000000000000020400202e020100200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xdae402fc533744900bf11d7cac7dae06927ea98e5a0dda0578189de58ef962316eb7c36e75d877e8945ad19fe757ab25a1c01a94d6b29ae00bb12abaf0eb95a9c3aeafac199a426adfd494ecbae477bcd5adc9864ebc8d726535bde6b975bb35a75ed69bb97c59cdfac32744acc603566f577fd72ca2d68b923bcceb46bba512a99953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x640011800080000000000000000000000, 0x200000000000000000020400202e020100240000000000000000000) :=
  ⟨k 4 4 2 4 4 0x4993af1d6bb76dac4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x800000600011800080000000000000000000000, 0x200000000000000000020404202e020100240000000000000000000) :=
  ⟨k 4 6 2 4 9 0x40dc04b72986ea9dff57fb6ccb3f2714d172fe5c969de6b49772ca2ae604e56b17ca8aec3409f5ee35dba3147db446b9289d9fa69915ca9d8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x600011800080000000000000000000000, 0x200000000000000080020404202e020100240000000000000000000) :=
  ⟨k 4 7 2 5 11 0x6ed33eabb64f32333e99d5eed31a05d897265ede98a3ea919d709adfef298eb27b0d0a1c93a15738a70972f09ae727027235f9ad7e999bd7f2a8f52edfa839d6d3a18e476b7e99108d3e08d63d0bf4b334563d8988d31a2bb763fa8398aa175310a9d8f09cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x200011800090000000000000000000000, 0x200000000000000000020040202e020000200000000000000000000) :=
  ⟨k 4 7 3 4 10 0xa9b3d8fada8a2dc09c98bcad1586c500f32c7910b3c1a3c35a0445d8df9e2b9efc8aec78ed55a7780026a334d6d4a785271e58f4b41a948a15623a8267b48b01b89c01b50fae6ecc1254ec64b40b5ae55a69deab1df0f44e548bae76a6c31a9cf38cc8ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x24200011800080000000000000000000000, 0x200000000000000000020040202e020010200000000000000000000) :=
  ⟨k 4 4 2 3 6 0x4e6cb9ed1aecc22697d287059c28b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x20240011800080000000000000000000000, 0x200000000000000000020440202e020010200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x60d312aa00f2544c1681e1b6cfdbe46495e60b1751c40371bcba4c59df75f9b33c1b679280c18a107d9b92bb316645a8d5e032bc5a4cf82cc6992d25a3bb33c974ab691361bb18b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x20200011800080000000000000000000000, 0x200000000000000000020444202e020010200000000000000000000) :=
  ⟨k 4 7 4 4 13 0xd6c9e469b3c1a609285cdb8f1c99eda2e18aa295ac732066a923dd9c66c3d7011b40fe222cc6e5f579936126c98c3e037b57a0d700637632d725111eccc59e663203dc9b71e3d3eae469b7c1af7917637e73b4e6d831bb1c68d2c70e522b6362c135ae4f0a4ef45e28f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x1000204011800080000000000000000000000, 0x200000000000000000022040202e020010200000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6092a435d863b1acd42f2199d676680c569404bf0ab94de9b942a60592d17f92e03c570f62013162b78db23421331d8c56fffcdcd3655bb32c1abcd1914ea94d99e93e5be12ed329ae3579b0de2d9986d0ca8e09b4d6e65188ec79ae473e281dda6b97e2c085863b1e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x1000200011800080000000000000000000000, 0x200000000000000000022040602e020010200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x8cba4efa235a6cc89d1cd6b91b7ba71bc5275e1df659901a8ebba05ebbc9cefb1e970c2bb3249b73491663b52a719220da0ce15d9ce6369d66dee88a28c78cc769579c9b71e4cd22e42f1cb24d91b71e3f3a27d59cd45426824e30f8456079dd3f3167b9365a86dc679343bd13eae32e7b5a6762557575de169b78ac0ba8e9f373d7b8ae7142cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x4000000200011800080000001000000000000000, 0x200000000000000000122040202e020010200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x93a038747631e01d40f7962c098e413335b800d9f1743a59481fb68136678a45dd3f133362e3375d3af0e1b46a8456eb52b9e605c648a66bb7e2317290483302d53335799538c873eae166e2acc3618e95bb815f347a996b17cb246674cce6e11535180d21b5df4f94a53063c3ac06f5656a93622a4fe8fcde6b100b0e2277e9666e33f32a7446363315d149763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x200011800080000001000000000000000, 0x200000000000000400122040202e020010200000000000000000000) :=
  ⟨k 4 7 3 5 15 0x635af7a02d8ad2f4699ca89582c71ace6d9f955dd8dad515a50ebabec561c12a18d5192f687233bd52a0a845979dc1e75729a3d96ab52bc500f4b94a530e77aedc3b16d5960b6e8d9d58317924efb24a7872201bf375a640728e8318a36b173003b2d2ba570cb697057704b84acc60a3187c5d6d02d1c3d5262bbc575654ed2040e635ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x4000000200011800080000000000000000000000, 0x200000000000000000122040202e020010200001000000000000000) :=
  ⟨k 4 7 3 4 12 0x332a728ef1f894025ef31825ef567ca0461aa40867d1bcc61816ccc12cdd88c72a3164b56f1611603712fdd8887b4d0e6ecc322fd5ae4a72b7c90131618fa69865dac5b0ca3b3dca3a04c94c364b7096f5da758b229b02a763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x200000000200011800080000000000000000000000, 0x200000000000000400122040202e020010200001000000000000000) :=
  ⟨k 4 7 4 5 14 0x4e530de58acebc4af08bb5683bf66b54cd02a6765ccdfcb1299e87a6b5c25e877e6641de44e87f92aea0efb2624478038a9e697ca0b5e998d625334aed592f4e159805adf6b6bc588dc202ceb31ac5ed2a48f3a50167db4c251ed22c06fcc9692e31aa4c6bf6d8264b4ceccc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x200011800080000000000000000000000, 0x200000000000020400122040202e020010200001000000000000000) :=
  ⟨k 4 6 3 5 10 0x173834a8d5bd30f8b64349e45696d9027975ce57c177d61dd573ada6702d6b05ba096bd325a35c8a99af12b05d8c5ed40f2a30c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x640011800100000000000000000000000, 0x200000000000000000020000202e020080200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x15358bcb76dafce469d7bbf85117b0fbadc602d89c2645ee3b6bf33b9759bf9b89c4b0dcb7e553a67f3633199adb6d973cef37e111180cf8b65b847272f5406f4403489b13edaa79a33b102b32e0699193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x640011800000000000000000000000000, 0x200000000000000000020000202e020180200000000000000000000) :=
  ⟨k 4 7 3 4 10 0x4903d1bbad63a8d75a65235e3b375e203e6b0b31a5ded2bcea68738b2db09d34672a8c6264372e7697775af9d2737be5c68d8e33e9954dd6bad9134f964ec353dadb1fd469adcb766db655cb4dac7a6e07a3355766c4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x20240011802000000000000000000000000, 0x200000000000000000020040202e020080200000000000000000000) :=
  ⟨k 4 6 4 5 12 0x5ad0659f65dd1ca5f9d6dc2f6bf9ee44dd6b667bd87d736b8cb42761d9572cc9917166af7d9f2c79b37aa66b95684c8b868c1a02dadb67d9794993f3c278a85a5d7f40f5490ed7f59e27621644d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x20240011800000000000000000000000000, 0x200000000000000000020040202e022080200000000000000000000) :=
  ⟨k 4 7 2 4 14 0x136d9f274da5790b80ddae85ef01b82cc7be99a3edb1b529ce68e0088068d331c8d54a81bda8d24fa0c6c3e2d16d676eb38f0e597426340665cebfac942e97c96a84aacb6d9e6524e47db6cfaa9214d29a41b06764d72b97e333225ca9d8bd1bb359aeb4897834d1a3354807624d9206e34d7345a0c99d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x4000000240011800000000000000000000000000, 0x200000000000000000022040202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1929340b9522cd42fdeeeb64f4729b355bc7acd7a517a0c9e17ca470272f17c066b37d3a332e62b3981a359b381a65d99a3dcee7474c3e6ece06ee4cb54d519f458a59be97b3488f4a66b9aa8a75accd79a301c64c847e3d1833518e9e3c6b02eb3393e735f86e91be89984403adab9d1b1783699b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x800000000000240011800000004000000000000000000, 0x200000000000000400022040202e020080200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x156e299ce9ba494dbc8a1b338b25c3c0173157ae2bc5a855adb54fe5a17326174a5cca9e81aebd259e7c668bd0334db9d3466a9e08405b45f9036bfde62d168c32eb257a17967b9d1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x10000000000240011800000004000000000000000000, 0x200000000080000400022040202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x75aab5099b2cf81b67d338b05b19e2c2a87c393a03274366c9504a5cc8b46703596d338ad3d5428dc186301ce6cf9c8d73df162bca151d2c7a1a85f1ec903c0684c33c7aeda200d99b13a585b54c2c03d754b1259993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x240011800000004000000000000000000, 0x200000000081000400022040202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x46d225d778b149d249864d8c555dd76c3f0b459d5f708b854f7235ad62a10c9bd3150bea574293a13d232eb6c9fc9e94cd96b3178e5e9b9ed5a7a759227a31dba18aaaacf05a545a7a70b5568d665aad6653345d1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x200000000240011800000000080000000000000000, 0x200000000000000400022040202e020080204000000000000000000) :=
  ⟨k 4 7 3 4 13 0x7a41205c5bad9c95730cc32496085eab78b1ae861953f02e767d7af4c3268e3d5786c4c948f2e00d8e613d35c8d6bc4660b698eb74769da8ab3ea9f9ee576bf7b2c6b688999176e1de980de6e6d64a73e2db68085ba1f90b699f166349a35f0832fcfe6d332a68346889198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x240011800000000080000000000000000, 0x200000000000020400022040202e020080204000000000000000000) :=
  ⟨k 4 6 4 5 9 0x16bd7be53bcf16ab9cb92d3aaab7a53c1b27915a642c89e8fd6c5e07a5029a7bd7835daa171c096b7a7837e6f968b66989b2de225a45e4b59a358d365ab78d2ad3fe28060445d33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x240011800000000000000000000000000, 0x200000000000000400022040202e020080204080000000000000000) :=
  ⟨k 4 7 4 5 11 0xb56f5386dc2920cd972a35993123324bf77a066cb9523c688cd89c2d06f2153cce29290be36bd38b1ae8609450be9ab35b9c8e2e558e8cd8806d9fa7fcd8ab3df999125e98339c856ab54603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x4a00011800004000000000000000000000, 0x200000000000000000020004202e020080200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x36c0238d7004348e140adb6f8dc3dd6a12cfb64c6990ca9864268eeeabea870868cd98890bd9863⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x4200011800004000000000000000000000, 0x200000000000000000020084202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd27dc28779a9ac8f0356ea6793b33753591ad0d37cd7fd0a4f826bfc91fe81bb519309aa9b4cf3709b57993ad99b34e8f5ce695ed5993d4b910d8ee439ae1355670069d7307f28e1654ce80825ef91c58031abcd46fd7221f38c9119e1b7e8d590dcb09a3b6cb32e0a3069b2d366ccfaff3d36cbd3ec1abccc9ba4ce45c859b2199c0e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x400200011800004000000000000000000000, 0x200000000000000000020404202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x22586c54161939a34d98843a588cc66e929b9279bd3fcc4d83cf835ce9c2ca5aac1b0e9a330c8d0cfa90671966615b643f3919f8b74850e68333615302e46a666b09a55e0db1be54bbb72a21375d6e672a1b32485f2b878333606602d6ccd0b34fd3b71a57760f5bdd961c9ea698edc16ad0d34a645c248f363b704e8959e6a9760f71cf1fc371833b9b23497f44e906645c285ecc82cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x204011800004000000000000000000000, 0x200000000000000000060404202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x246c51d093b672a3beeb0be4b5e2a35d18c34c6c9d7285d73c2d722b54d7894ceb54da752bd8e1519bd382e13cb29ae35767b75a4b17e1356acecf91b1435cc698e4b333a58de990ed28c2bf0f0a76a95dd9b0d8a954235bd4c3e4655bab9129136c7184a3b322e12a5dd7a92315063974a3b3666ea7409b65fc635027c9db6727098aebba94ec703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x200011804004000000000000000000000, 0x200000000000000000060404602e020080200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x6c98b4a2e11d9fd6ead460b3b4254c62aecfeb85a3d669d77503226a9fbcc6d93c9a3c338302bb49528f91ca55699517f46cd66d52551294e8b8b042bd198d6cb1e2a06b360b6adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x200011800004000000000000000000000, 0x200000000000000000060404602e024080200000000000000000000) :=
  ⟨k 4 7 3 4 13 0x62bd5757d4b93e5cae6e622bf2d5694cefb4d9734c0ada85800ae8bacd77e5fbda8c8e4eb294f069d306f97ae2538ab2c33837ef824a644f06fde42962bcaed2879f78dbf5be41b9a6b6ab3d1f928d73dab92591c9c64e95936ea422e135cbc661343244fca0b4a6836ab90d3e7f505159d6a9c2e74ecd83bdaa0b55b2766ebcc2fb90719906227f5d1783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x4a00011800000000000000000000000000, 0x200000000000000000020004202e020084200000000000000000000) :=
  ⟨k 4 7 2 5 11 0xf9b1b6b3b01e9993b5a7c25a43352e073a542f86c9aaf81a6864b905dcb56016c923f004d03f81b36610c125788f1ca1a332dae721a65d55586cf0016194668d178043482b0192d1db75f9bc8e64c96ad6f5ed7a1dcd6d561900179d0c9aafd00fb55ac524362764d12aeccc3eb36bda7de17509d318992d019d0b8d5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x400a00011800000000000000000000000000, 0x200000000000000000020404202e020084200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x9973adec5e570e8ccb6b10e8d4b785365acb42a0f361d63972dd51925d0d56ea60f36017c232c74cfd18e56b7e673e6c5ea466810d9a16c5c9267624cfd38cad3d3466cb7d2a5de8630ad569665bc96851b337ad5c7355b04d46c9654ec66b5f300dbc13132a59fab5542ea25a190aec64b747512d4658cd9cada6237b4a2d82b0630af0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x40a00011800000000000000000000000000, 0x200000000000000000060404202e020084200000000000000000000) :=
  ⟨k 4 5 3 5 8 0x1f9ddb64ecfac71aecc7a64999b6724b738da85fd3a5ea7a66cf96cf0183⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0xa04011800000000000000000000000000, 0x200000000000000000064404202e020084200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x212a35af72e36a1734a8d19ae5b2df260592da7d693a7f4dab8534853b5ea33e05c1a68ecbd9b0b57b2db3b97a385d487772cc69d149d66fbd3e3a01ff4dab81b2d3af5b589bac0ce6e7346c1299b56d36ebb8cec368d36d9381ba10b4ce276fbe07c0c96b5e14e39bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0xa00011800000000000000000000000000, 0x200000000000000000064404602e020084200000000000000000000) :=
  ⟨k 4 7 4 4 12 0x10c263b542d1407418ba2831124b6db00630ac36d9ca9c28455faf4c9d3b3b4de160ab94d82e0b50b0ae874a77a8d42f0bb5a6b6e8a6d0d9805a330a3e4a8298ee2328de369b02b3ac0783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x4000010200011800040000000000000000000000, 0x200000000000000000020084202e020084200000000000000000000) :=
  ⟨k 4 7 3 5 13 0xd78f627ed4a1569b48e15951d59bc678f19b15e80102b31f65d9d64af626337a8a9a164b71bcd75f241ce94af0aa57efd361243bb0ddf009ae547440e0266bca5db4a3391b9817d90c936b4fa45932a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x10200011800040000000000000000000000, 0x200000000000000400020084202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x159d9bd16bbe0e82cdb0f99f99c3d665221c140aefd5d27cb80cd776e0c8925eed45f275ddface6bdebcfa226b945a4df450262a64eaeb9a967582dfa22489cf331a04f61df644981f67801d49f5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x10200011804000080000000000000000000, 0x200000000000000000020084202e0200c4200000000000000000000) :=
  ⟨k 4 5 2 4 8 0x79a77cb20fb581aa6d50ba1a779130dcbc9a1cc123535c7865800d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x10200011804000000000000000000000000, 0x200000000000000000020084202e0200c4280000000000000000000) :=
  ⟨k 4 7 2 4 14 0x1ae2a162378840d5c749c3d0b066bb54bb9592ac39d65cf43b4a1e9971cd66a0df0908c634c52bdf300d98d0d264f06c0826ac468714b22a492d82f2b01b132632a4d6aae4aac4a531906ca84361f1fd9e20a4b983711ae7aa63245a361871d98a9074871ec30e211538cb00e5674e19367c5950c7e4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x10200011800400000000000000000000000, 0x200000000000000000020084202e0240c4200000000000000000000) :=
  ⟨k 4 7 2 5 10 0x33278244168d48d99f666b8f1ef81ab358084fb30a17d77e7b95e11369a5587fc913e3e151fd7bb5f82a44dcb3add3536a9ebbaeb173e217c7f03573e005689355205ec442d32e7e3ca869820aed330c89993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x10200011800000000000000000000000000, 0x200000000000000000020084202e0244c4200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x665969b3b5a1ce3c8f0bb77caf72e23086a31563e12314e759adf2e40d5cbacbb72a84afeddcc716153580d4bc5a4c9c4bb3c752a664f0f31ac4e192d0bc060aede1a24120361e1233218d66b666a9e35d246fe2c2a120411b21d9a31464b6668de1cd0b878351bf7bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x8000000004200011800000000000000000000000000, 0x200000000000000000021084202e020084200000000000000000000) :=
  ⟨k 4 6 4 4 14 0xc683119acc6830ebf9a84d98a415c19380d14478579d6cc46634356bce9d9300df063ce2d163ee72b55161fb369bd5c7e5616ca360c0ace6b1f8fada14c1bd974dba93a6d5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x4200011800000000000000000000000000, 0x200000000000800000021084202e020084200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x6a65c541bb505153321f94be03e72a04a5a267c72e95ce6b7ab81bcd72b4eecdf2675c052ea6cd7a4ced31b41a673689b6d2ad868443e2cd2a4ece94836d23ad749c1a3354b52961e1387523271dc86c17aca16b5d668010131dae7c0a8f94d9ac86ab599853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x400200011800000000000000000000000000, 0x200000000000000000021484202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x10a6c54a1ef4c184d7aea4ea59e0f91aabc7a93c18133be32a9c1ed609b1c78278f2ceb77b1a16ea4df723af53e3ed3b5c7da4298132e7494db6743fd98876cea4d46b9365b6b549634a605ad7434a8aa0dc106057c5bb3ab9553cd364656385b4f5345ee253b49ad6a466f902ec5ec655d0d3bdbbda52bd130af066b54ba8e68512ffa9c1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x80204011800000000000000000000000000, 0x200000000000000000061484202e020084200000000000000000000) :=
  ⟨k 4 4 2 4 5 0x12cb60bb2d0bec605a8d2e56fdcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x204011800000040000000000000000000, 0x200000000000000000069484202e020084200000000000000000000) :=
  ⟨k 4 7 3 4 14 0x25aa7d939f6dad683c5a3096e3a2190bb2f6359be5d4b81df74960f6db4262b97d3a749626085675f64d6b13326b9bef82669e4dab6da77f9609c2f2420ed928d668adb6dcac68c83acdf2f2f2cc560f754cd96db604f933aca681018d5b9309a14a74646db1c1c5699ae60bae6a9af0ebec9de65e5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x204011800000000000000000000000000, 0x200000000000000000069484202e020084240000000000000000000) :=
  ⟨k 4 7 4 5 13 0x10cd38f33b324ec36b2bce471edccd4d7ab8b505cdd9c90a2e251c9c94ae17a25a8a9d8dd8c354f3a45a55e4e84a4ea75d8dd95ce2990dd9a14e4bd96154a6e43be127c5eea4d4c8c9496d8dc9c6d4a70345bff9d1b394c978966a9f8959850ebae604d72bdcb8947241db3498a05674a66c357bb56e58ed02233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x4000000600011800000000000000000000000000, 0x200000000000000000061484602e020084200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x12ac77658740fd55e664c89aabdcb9a7a2f57faccb51a6df00e679edc0f966bb769799d64b6548f75acdc1d33a8e9d5cd3a3936ad72646df0467a9be4cf72603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x600011800000000000000000000000000, 0x200000000000000400061484602e020084200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x84acd5240cc6a8764af166596dfae7255cc53329b5953d88e6d34d8e6d5738a7a98eee5e49e5d66ea639ed5739ac10be0bfd29c56149b7848e7a9d4a32fb73cf69d6131cfaabb92d8ef7dbb5edf7d4b91339be4f96c17ea6e7c581675ba95797bee9adacdd4f9827e4d72b981df644acdc9cf475d66f2694d12b932efb124d3eb98e7e4dc981603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x40200011800000000000000000000000000, 0x2000000000000000000614c4602e020084200000000000000000000) :=
  ⟨k 4 7 5 5 13 0x47514a74715eaee4bffc8d9db04ea73590d172ed354f6129e4dd64e6cbffd5f5eb913efc18276afff806b74304c4d51c66fff43ae63925a7cfe8a6f970a7359d66b95d4e05df2a7764d7d5b64cfd05c9da855df06f535e6e5e66434d4a79345cb02f237cbdf693cd603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x200011800000000000000000000000000, 0x2000000000000000000654c4602e020084200000000000000000000) :=
  ⟨k 4 7 4 4 15 0x264152799b6c1df9551b03c264bb4da35b1dba0d26dc7923a9a6529cf344c126529d736b3be1573c5e2a8c2bc8a96465b5dd02f1b40bd872f8b8cbb1b88405d468a54e682be6a1fe5f53c55239eb9f282c12bcd3c5fd694dd6b9f75e0db2eaf9366f5dd4d877d934496d6386db4e3302e2d29e8cd6a24efae6d5b9769b4a8b18ce330477dd01644fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x4800011a00080000000000000000000000, 0x200000000000000000020020202e020000200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2d38b1eb765351bd0e2e2dc1979c4e8c0bb482e802f59e6d05f26802ed34ce198d59eac6639ca8518bd6ec0524466592d06f6916e6313eab35b9914d006302eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x4800011a00004000000000000000000000, 0x200000000000000000020020202e020080200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x16bd43ab732bef6bda23cf97a0c9a6d33a6dd5b669b4eb18cab352a723b5bdeeb7c6704620dcb54af05bee54c8634eb20723e4da38d35ba1f932ca1b4cda88655a6d4591ad55775b544312ff384472a735ee48816abcf9064e56f124f8454d1814f7244d7a256b8cf48e25f974b4a00ab1291b298cd696c706f769f9097a37e033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x4800011a00020000000000000000000000, 0x200000000000000000020020202e020084200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1131a54634a92ba182d66a388d4be8e348e757d3ee97a6d0ae3fd3e775e16e9b9b4cf39e943f97cb94d5b0c8779dcdde4414c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x4800011a00001000000000000000000000, 0x200000000000000000020020202e0200a4200000000000000000000) :=
  ⟨k 4 5 3 4 10 0x3506e7c62e29206b8c26ff77da318ac1312c9688d62f40f9830a9ba50e65e06997f3c46610b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x4800011a00000000000000000000000000, 0x200000000000000000020020202e0200a5200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x77a65c53b9431d515f7922626d344f45884372b35b5fa1cc9b4dac91dc71caacab15122a56fa37564eacd87bb6af939b3cbe545ac73571897b92acc9833148175521aa8965c32c86b6643571c354db55a10c8bb75467eab6eb21a948f0b2a614ca6ed50df2d064e32872bd2ba382c77abca6a5037d1cd78fdf3ca6e8ea80b2481ef264a3c734221ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x880011a00004000000000000000000000, 0x200000000000000000020420202e020000200000000000000000000) :=
  ⟨k 4 6 3 4 12 0x696ad16b4ceadea9ab9542953f28182da2ec6fd6e72a9bfd50ef7a670609fa34ad184ce840c13ec07f5a9a9c0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x80800011a00004000000000000000000000, 0x200000000000000000020428202e020000200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x62b5e0f635cf65af40025e2fd6290e032d2075a61b51990d2bcdaadde955dd689e001e0adda9a9851941988c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x800011a00004000000000000000000000, 0x200000000000000000028428202e020000200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3d3e965a95ab3c552e27c6b3ea306c340017d1e903327f4835eb817e44a26df75a665bcd7af6b4a96885d0cf2fc81de56b07e5d292446ab4096b6adc689d29eba678407e7036a9698d1c801de6d1e03d312fcb64aded583346588729a214bbd206ab5f28cf86eb7c1a56d4d56b95280219b3058399d18d5c17a35736426c41b508d288b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x4000800011a00400000000000000000000000, 0x200000000000000000020420202e020004200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x6ac255b908e753dc66900488f60b0a75dd717787f52b51f02e6fb6b215c19f2f925e6451aad12fbe97e910d578603b9ba4a474b8cab9aad3cdac7439b14763419c6576e70b9a9d69e5fe40bf0d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x800011a00400000000000000000000000, 0x200000000000000000420420202e020004200000000000000000000) :=
  ⟨k 4 7 4 4 15 0x24e179a8144eb6dbaa72afad2b29b27d2eb2c7d272df6a843da63bc1720eb9c9de04cb6a9c29a7eed03f839d0a0b74d501f39aaf228cceab40f9ca8f4759dfaec4d2b99b0755a9599301be6af552ae27fd393577b5c6e13a6685435af967e5194ae13652c7e6e3455eb2e68d2e4b7cd33cf2525b2c73a0341a2d53c8f0bb55e4b46e1898a9792dc7cf967807291e9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x840011a00080000000000000000000000, 0x200000000000000000020420202e020404200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x9408ce0918ce3f68118b41ba702d96adfb5acd96e0d0a7c5d381663566cb7429de6a334017f5a2878ef5b9bd3469a54aa98172bf5ee5131a30409891980ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x840011a00020000000000000000000000, 0x200000000000000000020420202e020484200000000000000000000) :=
  ⟨k 4 6 3 4 9 0xc5c388d628406432da47622da058731a4e55b8e55bb1ed9a3066bbad61f965deb3a8756f6b817cb7a31c06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x840011a00000000000000000000000000, 0x200000000000000000020420202e0204a4200000000000000000000) :=
  ⟨k 4 7 4 5 13 0xe52a358a317ec8332e68b69d1824fb9562906173e5a673e2aa11f70e0ff4fb9d60e12ec9247d18cf79fa44fa5bdd5691d6bcb148cd21cad61873460cdd6d57c17569339f3472312d8b7491dc689c1befc906643bda61f5279e85973152a6eb69ff27bdb4ded6833d182436fbea423f2cbb80d4649d39aa2a0fcb2ee25ca6486fb83301ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x800051a00080000000000000000000000, 0x200000000000000000020424202e020404200000000000000000000) :=
  ⟨k 4 6 3 5 12 0x66c1196817e185016c05bd47bb5956b90adf96812b76c76c996c58ed024092849b018a580c06d9fd26ca7d493a8124c09e8aa89a0cca687365ab79d0031c261cf92c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x800051a00000000000000000000000000, 0x200000000000000000020424202e020484200000000000000000000) :=
  ⟨k 4 7 4 5 11 0x39207c9e1dc36a8625a72a0dc8f270a62993d650e7dd0b04bf39756c26b9c8e6b14bf212c342066c596d90640a62580dd4b0d96cd3f03980d466ed6bd8e54c0b3562126e64ac7122a217a9e0c37531dc395594d586d5beca0654e476306d6986d36e732bd18c99563c70ab461f39553f4829d65c806813a8edf73120bb831c70558160cdf803⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x804011a00000000000000000000000000, 0x200000000000000000020424206e020404200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x13962f675a5a65be1312eb31ac5c5ba540e18ece3dd52f614703dda098389f23f2063f009e6c832ba71f244f053ee55ec685f0d13a4c5c24e09625a70f2d885cdd36a7c61addc0bcb0e76bd2396d11ab78512aaf74d582d578553cad570e72cf4bcb61a33d1b77b4d83d6fed718db38c0f8f2a8cd96b0c978013f20e63566e365bddf0ab781b568bf451b07960168b077a6c465b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x400800011a00000000000000000000000000, 0x200000000000000000020424606e020404200000000000000000000) :=
  ⟨k 4 4 2 5 8 0xcd65b0780c0f0da7dc688dc36f0cd963d2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x40800011a00000000000000000000000000, 0x200000000000000000060424606e020404200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2a4719a434abb520fa24763c599ad4cb85b5c353464798d2adcd240fc3c9973c5b0c7c205a9c0ec6e8e46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x800011a00000000000000000000000000, 0x200000000000000000064424606e020404200000000000000000000) :=
  ⟨k 4 7 3 5 15 0x62a11af03266c7db192a6c4b1a2396d5703c06c34aabbf92d62994d02eab8240e442321c0f14837097c805c0a07a3b1a07c0d2221b9e6a2381ad5e4bbaed307b64afc49148238330a6d95a70903a281d6845dad83c8ee9465cf158e1cc698096a361170c700bc52076b2cc8760d6a248f8201c0d92c80168cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x20010011a00080000000000000000000000, 0x2000000000000000000200a0202e020000200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1ca97ce71b9a566cd3d095ed749621004d4eabc40499f142f860a95b7a8e86936cb282202a558764b1a52d880b044b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x24000011a00080000000000000000000000, 0x2000000000000000000200a1202e020000200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6aa2e37a2713a38a89387c50e33550be255b2460291f21eb7e18c5985149b6d5ea439739d66e626c8c645a1fa6b0b2f82c4c16b9d06844ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x20000011a00080000000000000000000000, 0x2000000000000000000204a1202e020000200000000000000000000) :=
  ⟨k 4 7 2 5 11 0xb28de54dba3752e57174645fac2b9e4dcefa2a1ae54f235c8697af87034b52919a516c3ee4e888bc2c282e4e8a87a24725c37bf15567840aa3256e7ab463ac4c79228ed4cfc4166b36d6cbe87ade6d3302e86a0d199ed5da024816bd0b342dc68aa16dfc41675ddaeeb0d000d46337940605d0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x4080011a00080000000000000000000000, 0x2000000000000000000220a0202e020000200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x1aaa3449e6d12f9557d31a0e5699e66e921c49a2d6385f95d33951668f96c3aacd26ecbcb8f4a080bc30a5939cd774169caf43567b4280dc1aee0a0f865964b8318174bc4a2e24670aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x180011a00080000000000000000000000, 0x2000000000000000000224a0202e020000200000000000000000000) :=
  ⟨k 4 5 3 4 8 0x72e91e6af6a3cd5facf552be1e89b961b5c95c6a75d3f5862ab12f95d6d970ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x100080011a00080000000000000000000000, 0x2000000000000000000224b0202e020000200000000000000000000) :=
  ⟨k 4 6 4 4 9 0x46d04d97c1a4a054cda6d9331c0ed3aaddcba5086b974a056dcd1eadb241f28d2addaa0e44cd34c6da83d0add96c99332c8569743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x80011a00080000000000000000000000, 0x2000000000000000000324b0202e020000200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x5e603648929a3a565166028b25abc152acbae68ea129ed7eb87e0c5e960d56dec4acf96733ca3f2a8dcbdbcd313707a7b0d0ae25a362f730b565709d18b3bca500b52a1aa733b169e0a972355bca98f4603a6709804342a0ea5838771a62ebb5b67924250703d2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x8010011a00080000000000000000000000, 0x2000000000000000000220a8202e020000200000000000000000000) :=
  ⟨k 4 6 2 5 10 0xcb85d150c7d977ddadf9658f5159d739100b26253a4f8d22e07a0ccb5af957295d4b1292d5394870a2919f2a87aac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x8000011a00080000000000000000000000, 0x2000000000000000000220a9202e020000200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x1768df57e28847546bd6679c201c6ac8451332d0e1b5019e25a5e936cbb509ea9adfe928d33f59891f093adcf9c384d0d32c6b41b2746a9731aa50e65bad52e671a91ae4d26c912ec9e8d6ae06b5a2d7a503689725c252bcad7393f0f001aef8565f13598cb1ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x11a00080000000000000000000000, 0x2000000000000000000228a8202e020000200000000000000000000) :=
  ⟨k 4 6 5 4 8 0x92ac4526ab3a26a9befdc41a5f2a778865a0780e546b52e152bc972b391abaf06c2d1392dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x80080011a00004000000000000000000000, 0x2000000000000000000200a0202e020080200000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1aed6b2cf064ed61846706627ef338328b7ca9d2b767934af59e278539bb2b0c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x200004080011a00004000000000000000000000, 0x2000000000000000000280a0202e020080200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1fb6f91b554eb7c34eb4d634b677b5e948ecf12828bc66bd5d01539db87d17570660b7ded3a579d6cd4af1a6bb5c1a92fcab9dbdce6b059af1830c7a9e6e5931b65c2f6db799a0c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x4080011a00004000000000000000000000, 0x2000000000000000200280a0202e020080200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x164af45306a257952a9cdeab4af3ad7a3579553a1f8d668759be465e8fa9b54a385786db47f1acd12bd14c668381da74cf95ebdcc537919c0cc07aabcc4b5cb6da38520c29d657301095ceabbc91a70b4cf9554e28834a218a483b142bf07be4eccc9893eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x1000080011a00004000000000000000000000, 0x2000000000000000000284a0202e020080200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2156ab91b4cfc16fb2ed8b3eb383f2c956f2219fd2440acebdce1feb7268a3e5e536d3aff6950c8778570b7568972cad6443aed55b9dfe584f9365a285f2ab766341d670bd574cbfd113b1828b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x80011a00004000000000000000000000, 0x2000000000000000001284a0202e020080200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x159438530f8378eb79377a213149304955d96c2576dae483c19932bb3ee1e09c99609e986d419a5e956913b064d1abec533a2d86d9797aa76e24b912f892215fab79b98eaba1a5eb9c49372230df2e67b184ecb0789e1d17f5fab905076d7772aa9d577e8f592d571276b6b214c89d0ceb22⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x80001011a00004000000000000000000000, 0x2000000000000000000200a8202e020080200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x10bb0688950c1d62b82401b89ec37ac470ed19713c686aa30da34fbd19a563b583aa1ecb05367a9fac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x80000011a00004000000000000000000000, 0x2000000000000000000200a8302e020080200000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf28dd0977dc9b2decb51e582d1250f20cc168b6bb4cad0af15a6c3b4ba83229e2837c5698530deb7c89e8f15a82886bc2c156815c46b3cdebaa406a3327c90bc4f8c85fc44305b489eb48a6437d985da4cbfd09e14c37acd241dd219f880ff590519a482ed23f97f48cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x6000011a00004000000000000000000000, 0x2000000000000000000280a8202e020080200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x30fb84bc99b4fbaced2d16831a32ee486159ad43be666bedb2c46db6cff35ed720e59acd05a237541d5624c124caa43ad7d9a6e795ee25d2bad2bff28cd69ace944b41df7708f9aab8e98e6b21a566c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x1002000011a00004000000000000000000000, 0x2000000000000000000284a8202e020080200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x30d266eda3ce8478d13ad0ac6e89d0b02527834689dd084ff4c49a2e5f0bb38bffa290474bf5d0760686bf5de815993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x2000051a00004000000000000000000000, 0x2000000000000000001284a8202e020080200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x8344b8a6c6035436cd09365ab5e334581b5defb3d35bc480087eba35198bacc8257f5e6d61aecf284b853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x2000011a00024000000000000000000000, 0x2000000000000000001284a8206e020080200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x5e608d6e2fccb20424d944e95fe6c41e24b5a8075529398110ea9a65f23ffe627702b5dbe6166bf021d17533ca0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x2000011a00004000000000000000000000, 0x2000000000000000001284a8206e0200a0200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xc41692ed1a34c186aa34af76e3e31cf042c49c2d138971da27fa59e97c2da7c64c4b5513bad56e2495c2d13993218ad84b97c23ae0b25366a4d160ffaf3ad21225eaf4d118910639e1928649761c05a87fb74041baced5921e25a0d020a615acd83eabc2d16fc72bc9b14b3dd70b509590ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x20011a00004000000000000000000000, 0x2000000000000000000282a8202e020080200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1da748499a27cac87650f2501bd69943ec37d0899ad2bef39474b4f078a1ff47a6065319081e8dbaf95e29ab4e8e40c0d73b50a8fd931f04a1da6370f4a1ac866b68b7983359bf4422bc27810dadfeed50e8a44f588d3214e2cebdca97a3ee5cf2278a1ea84b85724511c0e8b4560b36a996c364bd13a5133b270bd0cf6abcaccb61b65266831ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x20000011a00004000000000000000000000, 0x2000000000000000000282aa202e020080200000000000000000000) :=
  ⟨k 4 7 4 5 16 0x32dc7c837a560917d93ca17474660b5ed1d19acfd48697a4d22f13011905e28b47a546780968e358d337a42d270e20321a560c1f134382ec9ddf601921f079077a6a1f4cd2ee34837432095ef3a5b3f82d32fdb91766b7f6435f8d1a7ac0bf28cd2f41f8e46a0ecbd763bcd4610f1c178c1116d5e29b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x8000011a00004000000000000000000000, 0x20000000000000000002a2aa202e020080200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x12ab798d82c76d9dd80b80406474af28d76f5551c17e3d4a97f4e1e020ed281291305d9361c291c6bceb7a6d73f9f5568cff4c0c87c20b6adf680c2239b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x11a00004000000000000000000000, 0x20000000000000000002aaaa202e020080200000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1da9c2bc879605e0c7565af782d3375a3d811d978eab2cd94cd83c0d4069a98f588ec9e347e0f7c06ae8f2ca1f72b9808311b6d4390d4a293a660b67dfa761d7a7db50b0bf0f1fef9d19997cb5e8594674a2721b57959e5520a236ad26d51921e972886959b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x80040011a00000400000000000000000000, 0x2000000000000000000200a0202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 11 0xc1bf786486fb706cd3602aedf6b7c97721b96f92ee5b519bb196bb18b0cbe4b99110c46437481919e2dd2677676bdcef235db9920982d0d22da30c761d33fde643e71906734ef69f2f80c059ae2c52676e3b371e3e7da8aefad1bd27582176f32c3e0ae5fd6ecd8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x80040011a00000000000000000000000000, 0x2000000000000000000200a0202e020084600000000000000000000) :=
  ⟨k 4 7 3 5 11 0x29241c071d68afdf6b80e7335541ed60a5c35c027b160342ba532eb4d86f935702363ebbbb35369b39015bb28775b4d1bcd44fe5c87529a0086b4c96cd01d0bf16eb40febe7a10471972d8bd2e2699fb44724a13ea9264cc716eb23507177350fcce3c027302f0b95b4ecd1810da6e65858021e27dc39eb4362004721a9dc0bf2e1624da033ee475db24a1a0d0e017f5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0xc0011a00000000000000000000000000, 0x2000000000000000000280a0202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1c9d26ccd073ebca71a1c03c468334c38475186d92f94c5977f18a4ce1c23810bbdd616395aba65aafbdf375b1784ecdd655d449ce68bf933192fdfa555b2d5e39abfc6ec1afd6cf14d5345b67a8c15082b21d0e268de29b3d474b82734cc68cf4fb5cae40944d0ab122c8960cd2f97a01635d5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x20040011a00800000000000000000000000, 0x2000000000000000000280a8202e020084200000000000000000000) :=
  ⟨k 4 4 2 4 6 0x14b0b10925dc5375ef7f2d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x20040011a00020000000000000000000000, 0x2000000000000000000280a8202e020884200000000000000000000) :=
  ⟨k 4 5 3 4 9 0x3adbe2cdb27e7c72a9bf97390ccd180d7837f3f90e7e360e91a0d6595e6e5e2cd7f399683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x20040011a00002004000000000000000000, 0x2000000000000000000280a8202e0208a4200000000000000000000) :=
  ⟨k 4 6 2 5 10 0x10b6268efecba644dc2d49b0fc730e253a1b85dca6652b42398707f74349b01d0b8da0269f272bd1c720361d67668934b8e5e2dcf4b9ed64a5de6b9977483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x20040011a00002000000000000000000000, 0x2000000000000000000280a8202e0208a4204000000000000000000) :=
  ⟨k 4 7 3 4 16 0x12aa046c94f789a278e7475085badd259ae368abf7d3779f95308882cb1aa3d28d31db67c939c9439973dac12bfc57da738e66b5139c2ee702c1b61fb9ce7226a2eb41a7c43bd02bb3c1b17134afda73c2e7a8e86de7cf8c0af066b45b535898842f722106bca1a2497191040d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x20040011a00000000000000000000000000, 0x2000000000000000000280a8202e0208a6200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x18aec73c0686401777628fcba553b13b187099f9367932c373dd128fd11cb32ecdd01f85437680790f8b11a7c2ef59e2dd8c5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x6040011a00000000000000000000000000, 0x20000000000000000002a0a8202e020084200000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2c850e57b9f356e590a56f1340f59b21fe4736bf3ee43fcf8f15eb990174a0946615ba9975a68335a08deb2b4c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x20002040011a00000000000000000000000000, 0x20000000000000000002a4a8202e020084200000000000000000000) :=
  ⟨k 4 7 2 5 12 0x592da8ce87cd01b2d1cd5303a973945b8c62eb2c7db7ea9658674a808e8b1f6e0401a0c06a8055a7a344f67f251dfcd107432cb1311a17a9f0b022ada45fe5990b018650e042db4269a33218e50f0bd1947f5063166ac780c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x2050011a00000000000000000000000000, 0x20000000000000000202a4a8202e020084200000000000000000000) :=
  ⟨k 4 5 3 3 8 0x12d23bd759bcc59a03679cc42e9f7b37298650f2389623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x2040011a00000000000000000000000000, 0x20000000000000000202a4a9202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1c6d9eb5a3486adf8588df680df6f658b00036cfc211867c09d6fda51d5301a395a28fd385f93d1a2705b61fda567085e25c102c4dda21a2bd02f12ea9b2c16354e2689cb9f93a18edea4d04f94595e704395efe4dd40f6510f421e2a3aa6cb67c4d119ab2ed754e868cf15ebe0d5ae48d54ae3b5441d3301a8cadf88f07e91243af2cffc88f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x60011a00000000000000000000000000, 0x20000000000000000002a2a8202e020084200000000000000000000) :=
  ⟨k 4 6 2 4 8 0x92c5c56e343c49968342e4a090ae8b4533d8bc6d5ef5415864ab8f3e22b5d874bc415a0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x8040011a00800000000000000000000000, 0x20000000000000000002a2aa202e020084200000000000000000000) :=
  ⟨k 4 3 2 4 4 0x109a99ec7b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x8040011a00000000000000000000000000, 0x20000000000000000002a2aa202e020884200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x358231be7364d3e65aff16d7ea4c5b359f21a978e96e8d9a5305ac34b8354ccb6d9f4c7a6eb7ceeb6877505a9593c5f3a2a5189e24b701001a978aa7bac5a501e3b2705996094ae5de72b792d532ef43cec432c33c7dafcc6ad793a5d3e892992d045e3c8bd13133619765a64bbfa68153aa9ce57f079ccb11d775f69972be75a55635aa4479d886780e97170b1b9f06b76683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x40011a00000000000000000000000000, 0x20000000000000000002aaaa202e020084200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x366951927bf319b45d2e5f64b48321a8dd8b1387f1f40bbb13bdec2a5de959e364c2b19b44a35e95982d93f1d3334a1df80a23cbccb2553c0e4a34f08cd738785789ca92a1e4d044566c688705a7f98da38011d931ae46def74bcd106659b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x4011a01000000000000000000000000, 0x2000000000000000000200a4202e020084200000000000000000000) :=
  ⟨k 4 7 4 5 16 0x79b010e4351364e99ba51bb56697e05e0c32d150ed9aa60876a2a66bfb769d974523da7c4faa4ccb62e0a7ce06a1f983781357c5d8760921325b1b419a8d52c56a8d819d703508ea83ea71e35ef0c982900bc14ce0c81b15c08279221609c62990cbbe23b60b3e4108056a37616d3552ff46e60b7dd32158168cdd48e048dc6bf2c7681226abaf009b0dea41d0bac90d4e6a55c2ac723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x4000011a01000000000000000000000000, 0x2000000000000000000200a4602e020084200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1a9762a5d8c4e13d4f53c48325a4781b7b6ab23a33d491e682bd4cf755a65817e5f26124441ea9172388feb25a55ca885f7b5fa0dea1ab0c198570157de59e64b4a991f8b1ccb78145c96cb7ca100dea8866b6bf0605335e2c2b3268b601031a05591efee67996d9a187e6b21a90a48e6a64c53442af559acf0ab813418535da4443957a3bb314d5e4c2bc0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x80011a01000000000000000000000000, 0x2000000000000000000204a4602e020084200000000000000000000) :=
  ⟨k 4 6 3 5 12 0x35a435682c002ea304bb30a7d1deea7780b19331491c56cf720ca7018240ea7c5ed0cebd2e56c0ed023ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x20011a01000000000000000000000000, 0x2000000000000000000204ac602e020084200000000000000000000) :=
  ⟨k 4 6 3 3 9 0xd5a63679810efdaa38ed0bc82ad0ae8a5795146ab5eaeb548615d0c47cbf44711b8403e79b4758ed52e234499c800d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x11a01000000000000000000000000, 0x2000000000000000000204ae602e020084200000000000000000000) :=
  ⟨k 4 7 4 5 11 0x3e67b9de41148e097ccf014099d7454311e217a6d31a23c409d0df9ae649944700cb4a6856759a9d0032f548fc9ca239778a6fc11a972a4b65b81e7588004b519cb2ddcb104336719a5fadcf31a04f9a54542da85a5a8d36c642b0a0f75ebf2af39e68547522188eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x14000011a00000000000000000000000000, 0x2000000000000000000200a4202e021084200000000000000000000) :=
  ⟨k 4 5 3 5 9 0x6eddbdf695e65c99cb28f8236cb77526e64e8e0186394017809651e9666ede24f86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x10000011a00100000000000000000000000, 0x2000000000000000000204a4202e021084200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2cad28f39939938f634cf9d527cd0f35e4a336264c98c1fe379ba5c7b1e3a4a3b6e8134ea5b8f95185c53d4e4b63a0c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x10000011a00400000000000000000000000, 0x2000000000000000000204a4202e021184200000000000000000000) :=
  ⟨k 4 7 5 4 12 0x5fa5cc1e6490759663b8104629f2ac89f8c1615f8d2ae047e72582fd1de3b76f1165f9e0b756ed6c95195193a9a64b3f6f8526e75c8c5ba3b5ef50557fbac8d33bc5ba4a557fb11c17f983ecb9a49b99379bf5a8d13fcb92d0b7c88b2f3e137ff8eff477824470588db3c8d11c2df2c1c96f905a235eb224041dcd5ae15a3326c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x10000011a00000000000000000000000000, 0x2000000000000000000204a4202e021584200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1b5dbaa89727a289c49f1cb6fae0b3dc8bb8a9131dc3b3daed4ef10c770edc09a8d3315f006d71eb5efe3e042fc846b2d12fac1e88e7197bf071f44f392d16a87084758ed115932f021ecb5d64b10c3027336321cd46a1e04e0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x4000000011a00000010000000000000000000, 0x2000000000000000000210a4202e021084200000000000000000000) :=
  ⟨k 4 7 3 4 16 0x1315cbbb291615d12bb489399c2eec434219af9edb6b32132eeece0ea27b1714c12c455ea7879e44bc02e89f3c868cc49826eff3d08346cf9e84e1ad6d9621a8537cddf19d5aaf3cc944fe9d9b178315a8361f4fa6b9b910fc6b9b3ed6a6489bd685c53e5a535698633686e97606229e3087e74caf346763b553fd247f8766c9462df63e4be51bc3e37c8f7e8804d4b2e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x11a00000010000000000000000000, 0x2000000000000000004210a4202e021084200000000000000000000) :=
  ⟨k 4 7 4 4 12 0x7696d026a7c2b914fac9940c49be4c84b96dc1dd3e5f9bcdc26c5e0d8af87b0a2554f01aedd8983daed4c593efa6688ca37dacaee886e59ac1c4bd964b07ac996a7965126454ecec93ee8515d83136489684fc9b6e0f3d19bcd62bad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x11a00000400000000000000000000, 0x2000000000000000000210a4202e021084210000000000000000000) :=
  ⟨k 4 6 3 4 10 0x225d656bd6779936cf9db3e7619b3eb31bc5e1f2c3439b109fe56f18d3ce397744d8f368d287593600fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x11a00000000000000000000000000, 0x2000000000000000000210a4202e021084610000000000000000000) :=
  ⟨k 4 7 4 5 12 0xa489722f391db369aee5b7c2d22990e726789385a65fe84f7660d8bacd27cec44301fe7cf598243ce51bafcb3e7f923833f565027802be1f24d413c364e3355e00cfcfbacb2e7e0f90a5a10cc9c900499aad7748338703783820159936c956a9d20ec859bbcabcb82e86b9362d4116686374cdf38af4b45df24361d9759fa25a4b779e33ace022715ff2c37af92b7e9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x20040011800220000000000000000000000, 0x200000000000000000020020202e220000200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1e36afb35d28bdd113d33f2e1139d6f59e11623c59d776bf677a6304a28f46b3548e980daaee05e1704b49a2dcfb9568349b43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x20040011800200100000000000000000000, 0x200000000000000000020020202e220020200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1477cec49ccd64bdf3dc724180a6525e4734d469b739a3748dced3a6353e8ec7ba7930c70d141bdcd22e0cf1b2e174572d2e6bbeef9f18e31dae05967daa9a763f30a3b5ae5f4a6bd8fd531dcc72305899ed20fb53bad86ddf6537c334e52e6a451a280d0278331c89ea43913c99b4c154fe5f8f96ab09a376ba9633d065dfd4f644ce462b656aa7a9ab349cadbbda9cb6f9ecb5e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x20040011800200400000000000000000000, 0x200000000000000000020020202e220020300000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc985a8a9723acd664b10dcc6bb77fba5520ee0cc361c16e8f026ebb48be7b7cb31ed7e39dbb926ea9e498d4bafef57e23278321a670ccf7327a3018e45bb253699c598245823d1f2f032c8ba4f81481c56c7fd4038822fc4d31c81039973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x20041011800204000000000000000000000, 0x200000000000000000020020202e220020700000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1a36e836dde75fc271366963f24ee0656f936ab31dde5423⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x20040011800284000000000000000000000, 0x200000000000000000020020302e220020700000000000000000000) :=
  ⟨k 4 3 2 4 4 0x1d33b4cf24eef⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x20040011800206000000000000000000000, 0x200000000000000000020020302e2200a0700000000000000000000) :=
  ⟨k 4 6 2 4 10 0x56e551f7394206f29b9788baf29f6418a9066d61c51a65a5f2935f95d60c8bb3dc83fa471c4e4d8f489b8dac9285c6fba8e79b70bcf77177954d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x20040011800204000000000000000000000, 0x200000000000000000020020302e2200a2700000000000000000000) :=
  ⟨k 4 7 3 5 11 0x515bc73a7843b6cf649d3be7ab50f51ba3899b4c67cc922b14f2987ba151a3183315bc7aaec9c68c61cc4b59a1de85ef50fe437cf0f9d5f6ff2971bd780cdb381c699d074c421324655e6daca1287c2b2548a27926ec983ba4db443798fd70e8e1771658c627eadc2ee0cfc109c8eb2e5c4d300ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x20040011800200000000000000000000000, 0x200000000000000000020020202e220024700000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1d93e4d2a88decd938f07e303964c963dacf973dca318dcf59d2b2cd91ad3eeb755d266d931cd629f38a44bc1f0c52642a05ba4d982f9b50b1ac18ee23b1e99f069438744c765d64cf9435ed7e3acf248b6de6305a4cf8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x440011800200000000000000000000000, 0x200000000000000000022020202e220000200000000000000000000) :=
  ⟨k 4 7 3 5 15 0x5b7c137fa557010b770e2adcdbbea32c370b4a9a8d8b0ce9d1961f120188fcf2da8ede2349bfc537c2d71dd754c55cb11c94663bde2d3a1055cb1def9e84b1e81311a8f0a76a9f89b6f9e458cec36a8dcf46db7064a8cc0665e280de26e6a9b1c63d3993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x40011800a20000000000000000000000, 0x200000000000000000022060202e220000200000000000000000000) :=
  ⟨k 4 5 2 3 9 0xb499fa709a59d06e749e6f5d368304f3b502f31ac5b893cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x60011800a00000000000000000000000, 0x200000000000000000022060202e220020200000000000000000000) :=
  ⟨k 4 6 2 4 8 0xd5a2985b9ed550198c5229abecb3dae089e2f70cbe1828df8344524ce39d3c41b9d05be17a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x40011800a00000000000000000000000, 0x200000000000000000022062202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4e4e939e1aacd31fc0b9f2f1cc0278f8504c12e0331ae16f3751b4f84e0ccb294c5bdd70b4cee7120acd75a34d0137a093fa49be13cb3182d577cbca63582da3d92c54ce4f8309bcdc6f06e1c16eaa1ce183a7b17a3aad9234e7c109b216d575e48f963b8af826faac73aa6bc55e39801db39ad9229baedb873b1ea5116465340789084e069d7eef16f35e5af3a80cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x60011800200000080000000000000000, 0x200000000000000000022060202e220800200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x42ddca1158e4f4f93679d1422ab37211d2e052e9416e1376b867b69f00f8bb88db751a0ec7ad3547a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x40011800200000080000000000000000, 0x200000000000000000022062202e220800200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3e688b264edee58a74e03bda2ce9bded8cdb70618ed69ba93d123e591a3fb69ad4d9219f9a67ca15d8fe4a63360b91353acda4d16e834272b74f80b6dd2132dbe36cd5752f4df46f109101933e5e52a466bcd669b707c63596dd06347f6c176f9d0bb4a70598ff4f68ffd81b3466accf6a13c20fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x80000040011800200000000020000000000000, 0x200000000000000000022060202e220800200080000000000000000) :=
  ⟨k 4 7 2 5 18 0xf1afb50bdb329b5cf6e8485b6ccc9964d864a624d91e875b73b535d6a5a8d99c5395e12d2c6953c0bef4699d495cc738dd7842dd268b72a71ced9c6473a594f1a73aac3265c3284d89e2d37abd19d8e⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x80000040011800200000000000000000000000, 0x200000000000000000022060202e220800200080020000000000000) :=
  ⟨k 4 7 4 4 11 0x46f1e0b52ba4daaf6b148de8539026ab6c4ae69e6557b5f0d19ac2cb35972d36cf3dbf1026a31db875dae32aeb8faf3596db6ea301eaa1790678ac908aaf550b93179e59918b15aeb4c8d9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x40011800200000000000000000000000, 0x200000000000000008022060202e220800200080000000000000000) :=
  ⟨k 4 5 3 3 8 0x796a55e641b6af6268cc6cd7e51fd966ff76ad4eaf91fcde51fd92d9a76bf25a85993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x20001011800224000000000000000000000, 0x200000000000000000020024202e220000200000000000000000000) :=
  ⟨k 4 4 2 3 6 0x163de5de18c4fb9c9d69ea6790efc46189c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x20001011800204000000000000000000000, 0x200000000000000000020024202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xc546d69cd222c0f3f5e182f5e2491e2397ee3cf1e1a1306c6d97f0875bb1bbcb1e94d3e667eaf08833ca976a66dcaebb7c18d86bb7b8c0cf6378765967f6b0b48aeef718c7855aedee66dca6d588c6baaef51cd1acb30112f7e9c19a6d515fdf1df6eafa0dd86f574206ef5da4c7bcf17ac4690fcc4acd1707e1cf1c37cda98775efca706ac4722eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x20080011800204000000000000000000000, 0x200000000000000000020024302e220000200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x39467e44b1d5740ae4c9e826fc9aae8e0905a6305bc326f63a2eb355893af9109b8365feaaae8b34ae4676bc32e4dc6baf78cfd9669d56831ae12647aaa43ced7af64e5f33a8332e3b44bbaeaba4432f59dc2e44aadcbc0e36ae5ebc9e8aa26f1b579d16c583dcd57b27a1d093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x24010011800204000000000000000000000, 0x20000000000000000002002c302e220000200000000000000000000) :=
  ⟨k 4 5 3 4 8 0xf3616f56db489e110f81d32ed561facd7df65aac2623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x20010011800204000000000000000000000, 0x20000000000000000002042c302e220000200000000000000000000) :=
  ⟨k 4 7 2 5 13 0xa7162dab560096846a22e7bf309249da27bfff244f3a2534064e06d7ea6356846a4f371a95fa93b79895cc9cadafd4c6ad0881a89cc1526361bd5c272455ae7da70982e06cbe5965d526f411aad13913326f3509a160d52264e4889a8d34cc913ebd960ef7e0c142f54fcd29ee556e0e16fb1154bfb30644df88321aa35ef51af7e1329ac59936a81b24c47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x20020011800204000000000000000000000, 0x20000000000000000002002d302e220000200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x44e87c4e135e8abc22ca8f6ae6a8c21395feab29c2937a3e29b0d20da4d0797bd4bf9fca0663453ae3b49bd5517c335a241145e7d0a34371f73ce578d0785536c94797695e3d1aba1c8d1045de9e7c5288a21287589347893ee77e520fc815eac716579d4dabc180742bf9007403ba1b3a61613dc933139a70ba2bdebce4f53267b36aba2c56a12ab33a5fcf09bdca43e78f9eb9620c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x20000011800204000000000000000000000, 0x20000000000000000002002f302e220000200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6cd83cb2128c59af41aa12441a385dc9ebc0a2f2bb9bb5d48f45c8904511ad41f8f14afb1e09bc9314af09be309b6326f24c6614f2f175a5344e1c52641bd21e4478d08358f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x11800224000000000000000000000, 0x200000000000000000022024202e220000200000000000000000000) :=
  ⟨k 4 6 4 4 9 0x6a5af13eae2d78d775ea8d0f341a15fd57bfa4ebd33c26635957e93ef6375a4dc48271bd78259b3cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x2000080011800204000000000000000000000, 0x200000000000000000022024202e220020200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x113d5eafb7ff5e29732726829509b64cfa65732b31a0c9aec3abdff581f7649f70e6db57947c055b278be1b6575c0a9a30fd2cb769335e5b329abc4e735a0cb2d4c6bb1e93743b97eb9475d29a707a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x2000001011800204000000000000000000000, 0x20000000000000000002202c202e220020200000000000000000000) :=
  ⟨k 4 5 2 4 8 0x72bdf890ae275a42664ddab514da361574fbc0427c339aa936fa9d188eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x2000010011800204000000000000000000000, 0x20000000000000000002202c302e220020200000000000000000000) :=
  ⟨k 4 6 3 5 9 0xe4a57e511da756b771df89d6e56811cf391a65d089cd36829f312f3d524dc76877e24a68109f8c56f72b7faab9b6e1cea982d32e84e2d0e2b546e509b9b35caad7acc988c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x2000000011800204000000000000000000000, 0x20000000000000000002202d302e220020200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x6b70fc0c6cb06b49b55e07e7b0d650a25310816682a73e1b6487f1d0d12028fc1c3a1b35fa9bb477b43ca517191dfe57e027dcd0a623c5684dcd367f522a74ba77bfdad2abc426dfed68f5cb178831acc99ad1a32e9370e19c39f312f2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x2000011800a04000000000000000000000, 0x200000000000000000222024202e220020200000000000000000000) :=
  ⟨k 4 6 2 5 9 0x39e5f5910331d656b2bced52fcdd055e631ad86a4df023f4b9745dee4de58a5c460ccb294eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x2000011800204000080000000000000000, 0x200000000000000000222024202e220820200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x28d0c89fd44f4559bdcab3bdb57a0e998315a88288cc996449c0fd6cfc2d1d65689bcedd0fdb75255635a36df8ef5475be711829371aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x2000011800204000000000000000000000, 0x200000000000000000222024202e220820200080000000000000000) :=
  ⟨k 4 7 3 4 11 0x165b384846c9334a7d93188d5b30ca73aafd45499b8d0ca826f3cdc6c8a055993c47bc8d3264dc9649f8c76877b1c0fb264906b4339589d69f83ce2699713ee50635f6419d9b6f426b25ca61906e9cce62b5871350bc194dd9b2c059ef84d158b11e2578de27d91a6d0678e26a164cd0975853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x280000020011800204000000000000000000000, 0x200000000000000000222224202e220020200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2ada9a6791b2b9c7698c4fe389a543a6d9c5cbcf232b15a38ad13c0e8b2ce54b0eb659ae549dbe315fa76dbfd9f3d5fa1d31aed9f6d1fd5c153e667eebc22c9d35a273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x80000020011800204000000000000000000000, 0x200000000000000020222224202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 13 0xd495e6cfb097f8cf1f2dde29dacf9dad121d35a0ad1bd122ea3acd36573d33dd0d7a112673ac759adb6fd908deb31a6cca222a741aee6d17a02f663669fb3f5c2f6b46b10b37c5b6e66fb09bc8d099ad16d89d3dfecbfdf66a6cd661bcaed9f6d35acb45bde84f1b65ef3a76b44a8f3a066b9d7b315be7224263b659c4df3e578a457344a69a10f9db3b5be73a5976a32b0f989139a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x80020011800204000000000000000000000, 0x200000000000000008222224202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5ff5d36bf1fee5149a7329abcc51e61fa949833fda3ff89b6bb74dafed9a349b890975edca6b45269ced7ad9b2c3bd5ad0b9a0e74b3a4dcd87dd1429cf36cbdf1379bdaec76a1625a93066238552e9dd12a5c19d1653400373a071b263180de07135081b8536cd8f607893084cf9a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x20011800204000000000000000000000, 0x20000000000000000822a224202e220020200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x41b995ca8bbc4894fd2235267444a97aac291c0dafec0d2ba2a34e844c56d54b2eb11e56e9222adf552e85ea889f8f52246cc93233a1d6a364e2b5cc56ae72bf0c2e4c3a76a15d4b99e190aeaceaf55ef359aa5cd9cb0463584dda34d5ebc1add34364a8d2bd9a6818f28b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x200000000011800204000000000000000000000, 0x200000000000000000222226202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x396eff5e3ded7bd0e3591ee90a2d7234f96348883bad09d8f4cfa76c83785a55853ecd8818f385baa34d4ed60f75a772619ea68d9e934ce25d2b96491a81d174b609be0a2a6f999e00b6e57b66dba73c64df144b1ad0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x11800204000000000000000000000, 0x200000000000000020222226202e220020200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x638dfce14c4a0f2f5af4d2f9c6aeb0522fd6d67c79e6666ed60b75a73c5c641fd389176ce96ef4e694fa6f9f547bc4d1aee829dadd0960cd09daa12ef6c8306b367334d6a0e8ac58d1db55d96398f38986cbec54a1c4909db3526ca885306723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x20000011800280000000000000000000000, 0x200000000000000000020024202e220004200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x216c914bbd2efe5918ad63c8b5e0cd225e36586e148c8979a5a928c56a908de1028b41270593e50f3b1ea9298f80931cf9c486b67277b93dca928bc291ee50f25eae324d0975d0db23c301dfaf54c2dbbc788715a23f1d0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x2000000011800280000000000000000000000, 0x200000000000000000022024202e220004200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x6ed7a655289c6bbbcc6d119237a0e4b39afdc9977fa7879b48f05bad686b79be731a871aeefa1a139cf538d552d553d8bc1badd3f86390efc4ebd0f84359d46676a0dc9c7a4d3242e7404c725443e56e9b183286d34898b4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x200000000011800280000000000000000000000, 0x200000000000000000222024202e220004200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1645fa2fdccdc964519a6686cb7732d195eed7292c7982dd391f240aadfaf2cd0eeb4270b6cf1e1968ebcb23c32b205ba7e502f8c89cbdacc6d0da20b6c96cf7fbbdaa715bb5986d0ec348ff7fb4fd0e5c970b5ca8b98d41b172364a1e4f39bbdf849a18928b886c893c1120c2884c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x11800280000000000000000000000, 0x200000000000000020222024202e220004200000000000000000000) :=
  ⟨k 4 6 4 4 12 0xdadce085e92d9ebed2c5ce6c797c2d163ce66f5fa7932efc7ce145acb2bc52fd3ea9cc320cd8835a1387cec560169b7b0c4bccac2d5728581db35271944c77a2ea55ce8819c8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x4011801200000000000000000000000, 0x200000000000000000020024202e220084200000000000000000000) :=
  ⟨k 4 5 3 4 10 0x935ce040afc4ab870af57d02e37a33f2df6d67a98debc427a9f3ce83cd40ad02757ae29c2923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x80011801200000000000000000000000, 0x200000000000000000020024602e220084200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2b7968aeb06f933e8ba53e96f902ea7e225d2c8877d0d577343a5418e6dba0dbe68705ebedb8733e716006bc51bf0e614b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x400011801200000000000000000000000, 0x20000000000000000002002c602e220084200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x224ef10c454a86ee634f0118658a5475f759ad0187c5301b5471373d1dd6a5c7502ad004d635993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x20011801200000000000000000000000, 0x20000000000000000002006c602e220084200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x35b15f333788d5e28f89cb0da79d19e479933250388f3e468873f470714ad7e21da07519d78344d0d6efc5a83bee906c701679ea7890b54a8fa67793311aa0282378f31a14e3992ea9330b6ab5eb6a3be393cc474311bc7bed0e6aa14f5335a29660ae0019e38f65c614ee6b174dba1abe2e869b79419ad7e2eac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x11801200000000000000000000000, 0x20000000000000000002006e602e220084200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x8c997d51c3698da19adc0bb4ef5e0170493007a5a8c97abf2c269d2106ba50daca0dccf1e2d3ecb5e846eea3eaf923c5af092beafab4e2427431aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x10400011800200000000000000000000000, 0x200000000000000000020024202e221084200000000000000000000) :=
  ⟨k 4 6 2 4 13 0x10f5e0901eafdf63dca5a196643a063e58ea719a1ccc7a3555381e48b9bed63b89bd52b463825ce20e7d58d60993d460d1538cd5387336233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x10000011800200400000000000000000000, 0x200000000000000000020064202e221084200000000000000000000) :=
  ⟨k 4 6 4 4 11 0x72d02137ebc4962884409acd17b1e957719e344eab04ed5b31cc86e10ed070111208fadc78bf4807b964b9871e496896a22ce693722fbe46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x10000011800240000000000000000000000, 0x200000000000000000020064202e221084600000000000000000000) :=
  ⟨k 4 7 2 4 15 0x12a5299ca844ccbc0d81f43cf96af39a44e462441b0441a65b2757ce7c3a1d619d8a95f35bf3eba5c08d02aca8c4d1e14a74ae1562ba5b299f65f968598d1ee41d1ef23b2d5dcfabccc77a1af78f09bf5136e4b0e68be3eff2c38908a338791b0c36a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x10000011800200000000000000000000000, 0x200000000000000000020064202e2210c4600000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6add5ac3b4edee92bdf314e6b14f1654748aedfab35f8e16f92d32a217ab37f9e869f26fe2d86292bd83cdc20f7d26936266f9c3cd7e30e7d5b4db0f89c6ba75f4a690b49ae328ecd2107307c369a4b76fbef347ce2ed309e2e084b7efe1bd94e312cb41ed7e324bed81e58e49bf9f87d6aa235c08ceb19342f92593a420f307ce8cfbc798792d8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x4000004011800200010000000000000000000, 0x200000000000000000021024202e221084200000000000000000000) :=
  ⟨k 4 5 3 5 8 0x85628aea34e3c24e66e899cb01361171b853649f3c1a33cb1da893195762ba8e1a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x4000000411800200010000000000000000000, 0x200000000000000000021024602e221084200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x19315d469d48cbea40b94d62c69968d297f584dd3b1f996251f0d5a47b5684d951b81724950bb8ed6e6a31da4dc7b8ad4663b4084de598362c56f0fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x4000000011800200010000000000000000000, 0x200000000000000000021024642e221084200000000000000000000) :=
  ⟨k 4 7 3 4 12 0xa4b772e567b29b5863cf33491adcaebf196d99af7d10b99519aaeeb62ed6d4c8dcf4e6909b55993cdfac93e595079e648919f0b1c288d34e37accb74245362e16c96f93619009a96a37cbcdf2f93f43580d36f09a7f953cb92ed6964d9fd5d6bb5c8af348ed267759a5ab32783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x4000011800200010000000000000000000, 0x200000000000000000421024202e221084200000000000000000000) :=
  ⟨k 4 6 3 4 12 0x2508788c12e8b83acc94f7c3f0e92c5d66fd684ac89556ca5364b6af46bd3513384c25883fb71cc84ea8fec53594f7e63964b69f66454e2fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x411800200010000000000000000000, 0x200000000000000000421424202e221084200000000000000000000) :=
  ⟨k 4 5 3 3 9 0x1b6be72b7e129872b2d18f0d397bf119a118f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x11804200010000000000000000000, 0x200000000000000000421424242e221084200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x2374ef984996562b6db4965cd1397c9f924deb925e0f95a888c1191d8f4cffa1499311a5c4aed5f16f97eee5e35175a259e2cbdcb15adc57bd65f0099c65f98f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x11800200010000000000000000000, 0x200000000000000000421424242e225084200000000000000000000) :=
  ⟨k 4 7 4 4 11 0x1bb6efd137a9f49fac1e65f9d26c3f309b2d26f2c9a049649b8ad026a304d17b9fd3e62f0789c03c46137b1c66cefce4b15b2c53c537792d323668f2fb3326f9612362f962bcd31fca2b679936b1d651d1a8effac057f2381aa7bf1ab92dcbb2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x11800200000000000000000000000, 0x200000000000000000021024202e221084210000000000000000000) :=
  ⟨k 4 7 4 5 12 0xaa7c1db8771e35a71216f26ef1e756f9d024c76b8fbd16aa7eb6e7e7f1b15faa8b833c1b16935f857b1727e91ec893ca6e3f4e9e0dc09853f55a7384dfbcfb85302d013e1b27cf5bc8913e733b4d3efc301a7425b872adb999311af90a7598222d8eff5f8c79d8d26e9e536cb7ce5e59b1a7d97963ce49f3e706311ef8ae9364a7baa409b17be15664f56cf72495239c919715b25d455dd743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x28011802400000000000000000000000, 0x200000000000000000020020202e220200200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x8da215fc4ddb73679bde2759a27c49d644dc70b40ee0af89a47e261a560bd43bd2aa6bdea90afa68af311e179b63bb84aeaa9af7bd7750188e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x28011802000000000000000000000000, 0x200000000000000000020020202e220600200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x17943d1e750be7cb036e120f07adde8acf1582789529cd968ff180c553f2a2f02de82421c0e53e4b7ca689c659bde9e6c7734e16d974144e30dae10bfd1134af87c953d090b7e8465340e0b40b05a07fd6aa07f2d2bd4a0d6e716a9018561783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x8020011803000000000000000000000000, 0x200000000000000000020020a02e220200200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x12b654ab1ce1dc017bc90fb2bc7a50c46ade4c02f8b31b2a54ce72b687a48655d8d102fc78100d16d7f7dfb6b1d0844503399a9571db5f8d107b5db4a887c5ca80c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x8030011802000000000000000000000000, 0x200000000000000000020020a02e221200200000000000000000000) :=
  ⟨k 4 1 2 4 1 0x24d⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x8820011802000000000000000000000000, 0x200000000000000000020021a02e221200200000000000000000000) :=
  ⟨k 4 4 2 3 8 0xb499fa91ad3b9511d1360294369badc19c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x18020011802000000000000000000000000, 0x2000000000000000000200a1a02e221200200000000000000000000) :=
  ⟨k 4 5 2 5 11 0x1520a7ce3ca8e3e2626c7d54709a9df69c98055d910e76b9c39c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x8020011802000000000000000000000000, 0x2000000000000000000210a1a02e221200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3f699f9dc17ab8feb6ea42ae9749a2cbb563c533b953d6aa546bf4058d046a4d32d04324d0c69c5f65cf61d32e2c17e9f24941e0d768762181603e562ed36915d694e7b47a2af1365aed123a735f8695a22bde184db24e6897ab4d87aceb7380d655a2bb56a4acb86412b19bc741a43c4e0d1e38d06bea11873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x8000020011802000000008000000000000000, 0x200000000000000000020820a02e220200200000000000000000000) :=
  ⟨k 4 6 3 5 8 0x1b2db488ab0af61269142a7334f161cd12893af0e6910470a52d53d906e040a7134808c6bc2cd428d526d9710c32ae2e76bd1570d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x8000020011802000008000000000000000000, 0x200000000000000000020820a02e220200200008000000000000000) :=
  ⟨k 4 7 2 5 15 0x44d681c0943b16b4b310e084514d4810de9342bd8c388c39aa6c222093a871035832a9dedbdfc13c2cd373d43bd7d68d131db0421a909312577355235a1fabe4d3fefbd9f40fa8de7e8d21da0e2b1dea4d8e717f2439a2da380c2c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x8000020011802000000000000000000000000, 0x200000000000000000020820a02e220200208008000000000000000) :=
  ⟨k 4 7 4 5 13 0x21da758556eb42c470d9e95aa4cf85e2f2818e9347335286bf5ba3fbcdced521413b9347a9ca75fb21b7fb42e1407e6abdcd0e7c5a0c97b69a8e00d394c9dc4d23b9f5bb0af0b24df7449a42b8d647d4dd685c13178580ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x8000000020011802000000000000000000000000, 0x200000000000000000820820a02e220200200000000000000000000) :=
  ⟨k 4 7 4 5 12 0xedcbc68d6a918d1ac890688d47709b03facd237a95ef7270dff5c246f81c2f52d08c39a250e77a2a90a08feb84c1d4bd9ad7c244689f6f092676b78f026410635e1639d23b288c6fb0ed875cb8b49ae99a7c3f0c5f5a57eb945c9374a15fc5152c7eae874a870af81cd8a41c16289590e8b64e295a4d13e57eb50f5bf0640e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x20011802000000000000000000000000, 0x200000000000000800820820a02e220200200000000000000000000) :=
  ⟨k 4 5 3 5 7 0x1177b84d5e688d7041de50ff567bf6fd293d278c2d0c2f14ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x20020011801000000200000000000000000, 0x200000000000000000020020202e222200200000000000000000000) :=
  ⟨k 4 5 2 4 10 0x336cdf137380cc5bdad7a63a1f40af6474785bb930d8a956e129462b340bc0cf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x20011801000002200000000000000000, 0x200000000000000000022020202e222200200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x14d29bb5ad719ec1d0689e23166a3a69b0a6b1e89eb38bfda8a50969344a0513018154d00a9024da47a2f5a69cff2e321e2f678b7beabbd44eeb4d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x200000020011801000000200000000000000000, 0x200000000000000000022020202e222200202000000000000000000) :=
  ⟨k 4 7 3 5 11 0x66496f982a77251df89628ea7741df35a69360f991aa261b46f4a219d311a9c1ca974ee83ea2d7fc9df4487e2cd9ced23a8b055fa69e546dce2e461b4690731a35e012ff369839d9725b3e60a6b3f15f8d4395385492f4069cfb317c13a262a23d4ee2cd86f31380312c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x20011801000000200000000000000000, 0x200000000000000020022020202e222200202000000000000000000) :=
  ⟨k 4 7 3 5 14 0x634268521c54c6f9694d39baf9f04d538cacedf66e6891a749d03c3db8c61adcc69e5a5384cf75165f2693690f4763b09a87ea69dd16c7f9956e17a53f3f86a510a46a12b3d1c135a74b47fb7c0c87d12396b9fc887d027853a47361a95944344a500ec7ba780eb95f16a4edbbd6cae5f92acc56c9cd44bcf2ae74b8e8aff48e5c26957c5f678f1ad2949db349a137cbd107ec90e09a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x820011800100000200000000000000000, 0x200000000000000000020020202e223200200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x65a541e8dca1343d33a0583ea82f4583d69e0f92f5f13a34ada6de56bbd2110293b4ad21497e2c0ace95588c92f4bdb04b1dbedb4913d71b509a9375cee8b77025a2d21d57793ef44e6eabc7b6757a0c6bbeea2db6fd502fae6fb712159d14baed70ea2ceab118284da3c8ba20d703249252f11ba8113685e05c0d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x820011800400000200000000000000000, 0x200000000000000000020020202e223300200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x36d153dba4d36896b4752a39df6c73e6755a2e4d11c38ca97aa420b7c78654e8695e52e93645568b058576cfb3c34a969d0dc2ff0d19d8560cdf6ee56815c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x820011800040000200000000000000000, 0x200000000000000000020020202e223700200000000000000000000) :=
  ⟨k 4 5 2 5 9 0x7dbeb6b7ec34ee89c0a5fc8fbf2d4e05755ee6f7a17c0f41d3beea0dde74983e8a2fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x820011800000000200000000000000000, 0x200000000000000000020020202e223740200000000000000000000) :=
  ⟨k 4 7 3 5 13 0xbcbdfa7422275e25390b419a97aa11967452e352ef78a9f029398aeb7da1f744e01ab669caaf86ed23e9726d923d3247f3e27319dc7341b6dff5ae2efa33bcdb51b526230662cfd433f63fda11c6fd08a6a2cde9a4da2c548e1b4296b81babdf6dd4b9ed28c7b6cbaac47c36c86d13997a0a6a0d1a11a8daa4da9cc1815a0d2a62cf11488d0671cc06cd27744e9c295b91e0cd86b4fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x60011880000000200000000000000000, 0x2000000000000000000200a0202e223200200000000000000000000) :=
  ⟨k 4 6 4 5 9 0x14768b439d54f335c3845bf221cd7a92ad3f034d56d1f0b489f1d566b80509e35b294de625717e8337ad69a33cc1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x60011800800000200000000000000000, 0x2000000000000000000200a0202e2a3200200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x9924d1fb37ce1435d570ed213d1b436f6a17adda933cedeea55d56835cd9e4cf3966b73df89aad07f5ecd1a69715a21e8a4f76d9e65ee4a86bf2ed2ea2dc8f1a420114ef6e724683361bdfa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x60011800100000200000000000000000, 0x2000000000000000000200a0202e2a3a00200000000000000000000) :=
  ⟨k 4 7 3 4 14 0xf943b1c189b60f74cf30f69aab2e94167b46484f1f2e8bb435a2f0cc9ebaeee09da358b75cd11336b3241f8d14829167798835a60a2deaf323daf5c47960a358562fd63cf7da7bcf6857895a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x60011800000000200000000000000000, 0x2000000000000000000200a0202e2a3b00200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4b3b74ea7da166c9f19ed41a61fe02de382383ca6f016e7cf93c36382dca8231cd9e5619643d57af898cad72a05273248b2d9a93b9ed3e55b5b940b3aad06fb42b4761d64bdee35efc9dc2cb6493351a83f1fd743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x20020011800004000200000000000000000, 0x2000000000000000000200a4202e223200200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x12b6f8d9e6fbcc1bc2daa725148f73e5ba58e27fc89c6b23d86933d1b0d21fd6ffd6bd75483365ed939b14ed93e7f953dd4d757d9ae0cec1077150bc543deb43e83610740f2361f160b52bd7f509068f662835c0aaf46d939094a84765eafa85bce0b05ebfb2bb488c3b6ec538e50cf3fb7c6a1e57fb6771d2225352769afdc881a249822b3a24831adeb0542f697ac48731ca1dd7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x80020011800004000200000000000000000, 0x2000000000000000000220a4202e223200200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x12aadb3ee93bd8ee46ded0671769b3d86dd625a13a9ac79a7e6e72178b4344b419cde3d29db729a279d4852ec7a8e81763cd14bdfedf6b2b1e6845d4d65c630e69034a60cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x280000020011800004000200000000000000000, 0x20000000000000000002a0a4202e223200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3a89eb762db6dce446b60e3c44850966b50803e1bc340743c4e266f9a6541afc8ab19e8dfe4757b5391952745bed038f399cd36b0daa9e61cdb6661ba5d64138f46da6a3df6da63ad49ae5c9a8d56a4d5250eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x80000020011800004000200000000000000000, 0x20000000000000002002a0a4202e223200200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x4cdb22bd5b82d3bf2a0b23e98d2afb3b5a1339a85d6975b248a078d26e63713f7b88b1aed601d6ebd7e57536296b4f9d5e8d12d09db3b0ef9e85fb217c16f56dd2bc53471c8d301058a576e07c9b6e9c268484d398adc5a1a4ce68965675a36db1076294325f3f5684ed9a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x2020011800004000200000000000000000, 0x20000000000000000802a0a4202e223200200000000000000000000) :=
  ⟨k 4 6 2 4 11 0xcc957b4ad34456c2d11e0a1a6448cb45cb94d00235585a55a53a7d03ae6590a8419db2b76cbe932e059689ebdf689775ee54688c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x20011800004000200000000000000000, 0x20000000000000000802a2a4202e223200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x20d61b47a52e7e0ddeb35b0582d757bc4694149166580940ae8b51a57ed657fb668a5c521455c53b2231ad26dd659eae6ceab5c9a489f41aec55f47a52478a44cae4d978929e8db6e4a65fedfdb072bdb64887cd29d572dc265e4af549dc195fbdcda6a9c9d4dafd07124a764fc64913c0297aa72e6b71499a5391a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x20011800000010200000000000000000, 0x2000000000000000000200a4202e223204200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x7e7aa168d79f46a1712ed9ea99e4c42e73517089cce6db381a53d5fcf50d673509d570b7aff5af7d5097f5d246bfa91ec708a4abf3dad51f5745fa8d2d1f6d27944bb8d8b09b8dc6f1270c4b35aee4cc6ee3395cbf4b11333a634b19671b8d75623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x10020011800000000a00000000000000000, 0x2000000000000000000200a4202e223204210000000000000000000) :=
  ⟨k 4 6 2 5 11 0x7e6068c4857c2cf8b89821a709d67bce990e1686907be0806a3aeefb3ce547394d52f6dfebcfa106837150e55b0d95021751b05f96c943a97b6ef785743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x10020011800000000202000000000000000, 0x2000000000000000000200a4202e223204210800000000000000000) :=
  ⟨k 4 7 3 5 12 0x2c91e16cde7584b9001d8f7566f21c7d4dfbf99e31c856f582fd417d5e65ef5203be49bd71ef82ead476bc7facf7e3d440d336dd3815b2e24cbd043b1f8d73955777c6e910e559337ca97cadef755a29743dcd7bfcef4fae0bb6e80250393351a8089ccdd5c0cf588fc6d97ea9dfcfc44342743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x10020011800000000200000000000000000, 0x2000000000000000000200a4202e223204210802000000000000000) :=
  ⟨k 4 6 3 5 9 0x26bba9090954bdcd5220c284f5dd4395fc2889d0fb249f3953a6ed63310ed0c89f566a247cc0c57c8566998de66592a15fb483c53a6caf7d2db34e21c2baac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x20011800000000200000000000000000, 0x2000000000000000000210a4202e223204210000000000000000000) :=
  ⟨k 4 6 4 5 10 0x146db77be09b3c0924701e24058fc78fd52f6ddef0adf2f7b1ce834d32091a7ca25c67a04c06a36541ab4fb2a2f854427fb4af51b537ebb6fccf1e87ac2b76f67cff5c1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x60011800002008000000000000000000, 0x200000000000000000020020202e222200200200000000000000000) :=
  ⟨k 4 6 2 5 11 0x16942ff58729bc366b91c598d61499754e70366b8b13b91d29e344bb487f7388e55e6982d6fdd2f5d90b3aac190b45957fd743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x6001180000a000000000000000000000, 0x200000000000000000020020202e222200208200000000000000000) :=
  ⟨k 4 5 4 4 8 0x5200691952fe505b941d0ed227b4daa41bb5d0c874aa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x60011800002000000000000000000000, 0x200000000000000000020020202e222208208200000000000000000) :=
  ⟨k 4 7 3 4 12 0xc9a5f3c47892271dc5172ac912b2d96808febbde82f37aaf7267d139c8760378e49b4cf0cb86034469ce1378625ded63a873817ed9ee006b87439a645d951ac7fb5bfae21f6b91ac305f25512c0596e454da917a273f136b65b2ccb4e684c16f7f67b4d75cafea0b550295ee60b5fdb3dd8f528e70e5735502b2f6b7c81725295ceb730d39cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x20011800006000000200000000000000, 0x200000000000000000020024202e222200200200000000000000000) :=
  ⟨k 4 7 3 5 14 0x734bd594d569f72015dae17fa13ad190e5cf134aba18a8ffcafb2e24ae2b7c41e0d72b9418d69b50ef90611129dd7c9c27d2571e684ebfa85e9656c6ade6fe9a4ff394d07736cf1912789897235af49b79be8831e7b94a0572cce68f7200b49758757844c26f132a11d2ae5c6134aba2c569e508a4cd626a93aad06b9cece784ab0ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x20011800006008000000000000000000, 0x200000000000000000020024202e222200200200200000000000000) :=
  ⟨k 4 7 3 5 13 0xf5a87f5bd474b1c84fd6a1c26dff4570ad8eed9c2137a9a021dbd789d5acfcd2c762ba1c9f8ad4190ee0b6aef6f310fc939a74b6684f1487f63a59a534cf260f853a7ccd323ff1dcc7d67260fccdd1d3de733a1a2b4e9bde84b6763bfad566bba48760cef685312899a789cac7fba5e0b55cdae78a0eecf9cd48ddae86d9ca73b52800e8aa9b404d3cab6643c5b18adc5069439a74cbc635b30aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x20011800006000000000000000000000, 0x200000000000000000020024202e222200208200200000000000000) :=
  ⟨k 4 6 3 4 11 0x49ca39c0a26d5fd3419bd6a2d2e79a239d365baf36a57b1fb0ec7a936eaabfac57b2bf5aaed1d39bd57fb419fb5cf432134ed6e68eea39005a3e01e3568a27c9ed55160cdc61b5afb190ee0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x10020011800002000000000000000000000, 0x200000000000000000020024202e222204200200000000000000000) :=
  ⟨k 4 7 4 5 13 0x24b003a2a6485737212131d6c3f891360e00634b1f66cf344921a9699b1ea13e3bed2ad3243fc9f8e7d861b35e2eeab4d3990751569d0d8a655b0c16a73320a14f5c163b5d6ab2ac4ea35ef83c1586990ac89b8e86ea57e64296bbed6efabd1e6402a0f7cd8ff27a879043b7acab618edc1e92ea1c2146caee44dc7d59cd0da4ced3d7d081dedc9cebd401c755d8f5e98e84b4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x20011800002000000000000000000000, 0x200000000000000000021024202e222204200200000000000000000) :=
  ⟨k 4 7 3 5 11 0x52c57b3e954769b9bf5c174b05ca690fc19ad3857bf13fb529fd50df380ef01956c942e69ebf2becdde43af1252db3c3ebece5e39525521385bf5e0ce69cd39a9cd09b28d169c26afc9fbe659850ab1ada6d9e16ad069fad5aeeb5c83dc625c4d722bfabb5b8311873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x60011800008000020000000000000000, 0x200000000000000000020020202e222202200200000000000000000) :=
  ⟨k 4 5 3 4 8 0x45aa5058aad96e84d1a2e78d7858a41935d088f0403b4cd742b3d43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x20011800008000820000000000000000, 0x200000000000000000020024202e222202200200000000000000000) :=
  ⟨k 4 5 3 5 9 0x10d52e29c3e06d0f471b54bf57467b9001154563b36643787e78112b791bc370b967a31e033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x10020011800008000020000000000000000, 0x200000000000000000020024202e222202200a00000000000000000) :=
  ⟨k 4 5 3 4 7 0x16b60fa280ade9a57d5635a66399cd1ee69820acd343e5ea0d6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x20011800008000020000000000000000, 0x200000000000000000021024202e222202200a00000000000000000) :=
  ⟨k 4 7 2 4 14 0x256c6a70e9342b018d31c015f9381b22381d0d10bc0e34c5838530e6b67b8011d0f56c2d6aa1ba80ce9a06b61ead23ed52484d67354873e590dd1af3d523bd309a9b4e8bce539501e9cf314c520f34c0cefc3f6638428e236cc052d66c57c62d637d83a1228d5c9d288cd2b5e8db99ad14a9603867bd1e9335da745a669f8dc2f44ea6431af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x20011800000080020000000000000000, 0x200000000000000000020020202e22220a200200000000000000000) :=
  ⟨k 4 7 2 5 12 0x50d4a5afdc6d8ffcb91bf352be1e95e5c844c57a9a5c3e892929dff70f8aeabb0e81e2f0e00740f4aa0e06b0b96655fed8a8db17ea70f927c40c9679cd723cb380a3d2b114f9f8391b15f92a781703c2ca6a101ebfa95e59038ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x20011800000000020000000000000000, 0x200000000000000000020020202e22220a280200000000000000000) :=
  ⟨k 4 7 3 5 12 0xab67a3f0b5269ba691626624b38f30c8571af1bacafbca1782b2e836fbc2c2d7ee0f960f36aef6a7297aa1daf34c2ee909e8db357a10e99b24716198a09a3caacaf250a61fe7ee46f0ae74e421385bdb831e61fd505953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x2001180100000a000000000000000000, 0x200000000000000000020020202e222202200220000000000000000) :=
  ⟨k 4 6 2 4 9 0x5728dc3da23569a0db6e8b5b9f178354bed65b6783b5bc7b73ca010d67b4d688d11e0d06c816e0503bced1383fd95bcccc32b7527a911b15d56358570f1f8ed05743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x20011801008002000000000000000000, 0x200000000000000000020020202e222202208220000000000000000) :=
  ⟨k 4 7 2 5 11 0xc54541a29df4bd0c3685e0e29ea53b8a406159cde1b35b73bce4ff9355f2deed18ae8b62f6015b71598ed6e4de61b3da8853726b4e635aa53689e39ed0d50c53a3da2829d1ed8cd19ad16d0d368d76fbf14b34ac7689c76b563b606a5f246bea4ac45b83fa10932e922384f53a230da2c24cf8ae59a1398d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x20011801000002000200000000000000, 0x200000000000000000020020202e22220a208220000000000000000) :=
  ⟨k 4 6 2 5 10 0x3946fb3ee51af20ec314f462cee7a94d3a1fc5aa632c3c4e80e6095e6d8aea91629298572df53edfcf520bc26c4d0ae066b5d7cb523da5413dabc1e217d0e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x20011801000002000000000000000000, 0x200000000000000000020020202e22220a208220200000000000000) :=
  ⟨k 4 7 3 5 10 0x522dd412953a9b7de8847fae2cc6c5702f4931c9c371ba6ab365352a714cc373362b0fcb83f11ee6cbdd45081adc7b4e143c052606a9c1d0449381c9d7770f4046bd78a661b31a67e0a183d0adc7b4e36f1e749a70588d23e25c9b5f06ebb5d58e389a2dc4f2a18d71a134555167c3477ec78ac1fab70ae59e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x60011800008002000000000000000000, 0x200000000000000000020020202e223202200220000000000000000) :=
  ⟨k 4 5 3 4 9 0x11684d4da1cf3ccb3c81d49c17ca2de80978a24a5f27456766884031eea728643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x2001180000c002000000000000000000, 0x200000000000000000020024202e223202200220000000000000000) :=
  ⟨k 4 7 3 5 12 0x106ed6adc542db2c3c51dedf79e50f19c0c03ac79a5e4f714857927342a3d2e0100382f56ed51f5686d8a623b56cd1d06c53b5dc7312d26a10e6cf69d39910a48fa29920d6c67a43b8ac97bd5e49b580c97690a6a8643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x20011800008002000000000000000000, 0x200000000000000000020024202e223206200220000000000000000) :=
  ⟨k 4 7 3 5 13 0x1a981b74a34fc34d982d1daf5a84a78a43f1da9cf829342e57405701ae290a6937690b3689e39d0fb6db6112b34b5cdc8e7d5bac0d39a94f072b3da3aed74adc9e6eadcc6871cd06f030c8580d368e6c4cbebc29c346fa1dad07ddc21c07a0858708715f6d2a1ca7363a151d49420dedaf5b1faba5420e10e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x2001180000000a000000000000000000, 0x200000000000000000020020202e22320a200220000000000000000) :=
  ⟨k 4 7 3 5 11 0x10745ba51edc48f7a2fab14c5e88b304c5e2c56fb46181c2b75abc5bf4d9afc70a4ace9e22dd76c81a8af8b88b3628ad2b0729b6efd2ad22118b3baf36a524d1380167a916256adda69c61b80ac4bbcdaf54b8de9c11ee628062dce6824470d1695c5a4de6f152ae39556e9c6185743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x28011800000002000000000000000000, 0x200000000000000000020020202e22320a208220000000000000000) :=
  ⟨k 4 7 4 5 12 0x3a6b012eb5790af8af2837079df18489fd303c043b523e071aade262cc4b3db2942c88299edd5a43f16f1790dc126071c7874f890681f29fda2cf398560341adc3cb011bb4c1eb50796adc6a90ae1812a8b7652a6aa15c5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x200000020011800000002000000000000000000, 0x200000000000000000020020a02e22320a208220000000000000000) :=
  ⟨k 4 4 2 4 5 0xbcb9c4f94b2c5273acef13e40e74e69a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x20011800000002000000000000000000, 0x200000000000000020020020a02e22320a208220000000000000000) :=
  ⟨k 4 7 4 5 14 0x21b17de6298bc5e910708e43629a222eb46bff158b394ed7bdd2994ed3bdd83b0ad1743539ff3c3c58bf95298570963c5622de2b89f2b50b70a718969ccd68fd5f94e4d046de40e35b5e76b0d1c8a1f538f89c59e6548788d629e3fadbddeb669caa732180ce9a4d2216e14e53a27389baa2dfd687323dd30c76dd69d0b3da543af15e0ce68ed709a9cc5b951c625a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x2000020011800000000000000000000000000, 0x200000000000000000020020202e222202202220000000000000000) :=
  ⟨k 4 7 3 4 15 0x42a9de51ce82ce1b66160944dfeec976d662182c55138e8e6a74d36d105214ef6aed13f5566c08436e6165344b92aacaf45a1ce4cd787a4d4e097d434fce1eca1cdb9b2877e18f093a2de397de872563d8cf53cbccf16c35a767db21cd3ada2d3aec0336cc529cccbf54e013d17983c70f1e7c3769de27556145acdcc9d655f74e62cdf6e33c7a60515d0e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x200000020011800000000000000000000000000, 0x200000000000000000220020202e222202202220000000000000000) :=
  ⟨k 4 7 4 5 14 0x12b47f5b6c9afb44277b7a9268b7a1956fb6cfa871e0e66bc1eb42bd9e500f0f9d0c682344bf2cf27b68939ed0d4794716f1c2ae46ab48956d0d06f56934e6a735a615a4d2bc085b8702b86d12ce9a0d9ae3dd95483c2bed994756ba10cf49a3cef9aad5034355aff6ecd4195e35a5091d3e4aab9269b64d7882835ad15723654ee2b53bad30af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x20011800000000000200000000000000, 0x200000000000000020220020202e222202202220000000000000000) :=
  ⟨k 4 7 4 4 12 0x3ed751e2f73a7798bc793b7aafb8920b3ca1333fcbc7cf83f799cd1e54d36ecb15aa58e147452d49d7ea683e49d179ad33cf149cd429471a796fb4486b850e9a13526b37d7cf3a05e64ace1ea6b5c0685fe7a270f75a1a0f52443a705b2fad1c69e59e647a9d491e077474d09a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x20011800000000000000000000000000, 0x200000000000000020220020202e222202202220200000000000000) :=
  ⟨k 4 6 4 5 13 0x5cd3a217c4d1f84168ad3a9b07856a943c53a51749e5d1f0626290fdae15ba8970c89d4e9c17c93a2f744f0ba22fb243fda48d09d8f566c9ce87350f1443b09a4390984df242f63b2ad49db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x808011802000000000000000000000000, 0x200000000000000000020022202e220200200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x10698201484980da67abc77b1dc396ac36aed77e97ae0276a00a02fcb31bf4f5d26eb466f96a7c99fc9b9bd21339500bb3cabd08f7414e92470adccab8cc60381da54f040bdcc770ac16988ce36b1efb8370a65ce556f4489112b5b8cc6b2b8c38f79710bf2469a57c3c5ebe2c9313ce6957abf1805cf2ceb29b6bf55a54eaf79b64d0996d00a34b824cb688fab835743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x48011802000000000000000000000000, 0x2000000000000000000200a2202e220200200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x310da45e9bbf11bd94965995afe8fffc654c64ad7734d025109d11e4b335d021301b2708c7b256b952daf4e1f8b2e16fe699c962b4694580df3a96eb4468f32cf9242ea403b27f99af55debaad89b2c62e836d01a1308465915be42e66b75d97e59a58f03d934254cee38f61b4263465b27d4de273b95ce62c06c9087e3b0ed9efc8db4535c9980c06b658b810d92c40312feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x8011803000000000000000000000000, 0x2000000000000000000200a6202e220200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xec88d9e71e0109f651b90dfbf8b3add4ef0489d5215c920d553ccf3c404ceb2afb34445bc5a13a19e5eb9e67bb717989e26bf7a201d8621abb7cb65a05ca95391a159d76354d9700899546eaa5cdab3ac7691c46a5baa09546ed5ccde3cbbbf7ecb920765da90988db3caa33f2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x10008011802000000002000000000000000, 0x2000000000000000000200a6202e221200200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x64d73e97c29792d146127ceb05a5ea7ac476444eb78a8e5ccd64f15a23a3d2c0ead56f8a102c70b68e59eaf8bb260ae5b8bb788afb26f4e17689b44f652667463f1b2d22feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x10008011802000000000000000000000000, 0x2000000000000000000200a6202e221200200002000000000000000) :=
  ⟨k 4 7 2 5 11 0x11a238eb354898d559a36fd11792ea6f9e7843b188db3f82bf6babdc917bfea900f12d5c563affad66d93e993670074f73e4bddd48b522af16ce4bdf3d0f0171ab11c2f51af9f860ecb14e1e13d9abdefc2e92ef3f93577fba19d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x8011802000000000000000000000000, 0x2000000000000000000210a6202e221200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xecd377e49e84fcadea52564ea3b0a75b46fe992e18cd52ff4c1b10cd53cb9b57e483616d9116ef76e796737ebf4b1751085e17561bfa357e3ecdd6e7c82b4519bd2f304b1ea791cb9b250bc2dfab191623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x80001180a000000000000000000000000, 0x200000000000000000020022a02e220200200000000000000000000) :=
  ⟨k 4 7 2 5 12 0x355bcd449bab9c39c331bf912eb46580d41eab40dca829d93c5e097fd684c15168172d96fa4c3f20a675aa82aad972ae014c49b24cfaa0aeb5916aa97c0d6da958177922bef0424c73c20add6e9093795a41d3ebe63dd2233ebfe0cd19daf26d76d347721e472a1268b66f827a9157fe9f5f3f55a33fe9098330a6a5c2d0af4902e3685765ac3d4b8c49aa89722dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x20008800011802000000000000000000000000, 0x200000000000000000020022a02e228200200000000000000000000) :=
  ⟨k 4 6 2 5 9 0x2c7bb925deb01be3c72a6ab8ad402cd759c306f198c80c0f06fac23a169cd130a430da47bd38740d52ac6ad76354b02f1e38d779b1bc3f54a02c0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x8800011802000000000000000000000000, 0x200000000000000002020022a02e228200200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3e6e6866e6bd6d3c4368d742ea69d5654d93635bd2dd55e0c2a6ca9371f5b331af5ed3c5e9b77bd49894da54eab0615764eb3b471a64d177543717292f26ca18d5d5aedb3436d76c96a6d3a6153abcd52f125aad70bc2874bc7bacd5a8006bb2663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x8000800011802000000000000000000000000, 0x200000000000000000020822a02e228200200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x5252849e7b085aff8cfed7b73f756e364868ce15fbbe6ebeca642f0afdb268934b1fdad46d4989665b2db007c779a0efe96eb46fd7a35ab61ca8de95a953eebf2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x200000800011802000000000000000000000000, 0x200000000000000000820822a02e228200200000000000000000000) :=
  ⟨k 4 7 4 5 14 0x7aa52ad126289724f56c777aa03475e2a4d73aed73aacd6958275ceb5f0c15cfc7e512d8b46327440c239dd4a91cec70b341cfd23507cda47906059167348fb3aaaad21a5740d3a3a80b367aa25cd52b55ab5866863bda64ed9db95a4e9863b52a61b78741ebb57bd1b866866711af5438153526aa545a819cd3391355d6c955339508b6a5512e75aa8704b1acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x800011802000000000000000000000000, 0x200000000000000020820822a02e228200200000000000000000000) :=
  ⟨k 4 7 5 5 12 0x52a1edb5296391324ef3014bf5c6c7d54445cd04b648efcaf2acd38ec5ddee77638d9d27d294a5a5d7f4d95bf439cda1b63120012c8bb27081fddf6bb658fbcf0c8f3aca12feb06b7e8ab46c7ced37bf6d600cc8b64d09a25764cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x2040011802000000000000000000000000, 0x2000000000000000000200a2a02e220200200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7674b7bd874ca5996d96028df1c95b9ecd38604d11a01ba688b5956f940c593365a8765bf58d36c81ec4e9c621cb687087c335f3d0fb387d00305b840b7090665a1301a2006f8c92e5fb28caa60352e76a1126e90bf8c166b82d3e2aeaf960d68ac97180c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x2000011802000000000000000000000000, 0x2000000000000000000200a6a02e220200200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x116902bf52c457fe4b9ea493034b42624cb365a92ac5695e5cd6b15a57cb7d4973bae2684db0dd3eda2e4249bd515e49c084d6b64d839b75a39589bab72bf94c909ad6230e66bc7b0393a2170b42926f0ec16d4221624e8b65a4c524242dc3f650f2e640724dcaf522ee0b4f8afaad19f6486e1f42f7427635af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x2004001180a000000000000000000000000, 0x2000000000000000000202a2a02e220200200000000000000000000) :=
  ⟨k 4 7 3 4 14 0x767080e34465574893df9869b9ca58d00b9da1ce1ced429a5dbfb72961b71b1761d0ca13979421d0b5ed975650db5fd9731ccb0da13057a54a1e0a0d099962b4692a348e63782a124b1da65739cf34c59250bc9087e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x20040011802000000200000000000000000, 0x2000000000000000000202a2a02e228200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x85294ded78f6351835c71974f2ae38bf67b9901603c512219a4cad7b9924884b4262f66eaa1e98579862fd1a21734f1bd6691a64d7bd01178be3348afee6a0be4d362c80280db58e61c15d964c9ef9a6d412eabc503ed7a83a8d4e1b116404ed6a70ec376956e45db36bb522012d92c5395245226036a60f50665a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x20040011802000000000000000000000000, 0x2000000000000000000202a2a02e228200200200000000000000000) :=
  ⟨k 4 7 3 5 10 0x24c6d9eec7c515fd8746887665deeec3b65e7bae4cbaae76a51efe6587d55eff3f012f69e2596d87e79b962a57e62b3daf4ae5739144febb7996cf8b6261c2d1bc46987c46f16038e4ac28524e103f821321f8cab348012c4f1c1681645aa58e55a8dd2f6c64cf3b0f8910d32d09e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x20000011802000000000000000000000000, 0x2000000000000000000202a6a02e220200200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ca09730727823781f608b35c17791464e6d822f2bb25c0aec5d9f1915d68588e1c9ef9cabf5ea1bc8f7aea8b945925cbfa88db2d9119cd09c2c2f0db38941b65c9816636a67923e7796e84a584af30e7a2b7046431abaf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x20008040011802000000000000000000000000, 0x2000000000000000000222a2a02e220200200000000000000000000) :=
  ⟨k 4 7 4 4 13 0x2d548678ff051de1eb305b44d069363825a9028a6ab8852dd6f1ee84b62fd5eb9641e1896595c817937196ac7c2a27c5a0e66e9612960345baa9df7263f1ee4ce03d5f3a139f889dca6ad63268c6c5f8d49b236cfae113c22b3f5f6296b9e3fdbd9e9dcc20c0b2c890731eef778a64d0e7c395bc7e1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x20008000011802000000000000000000000000, 0x2000000000000000000222a6a02e220200200000000000000000000) :=
  ⟨k 4 7 3 5 10 0xf498d02e45a3147ad5691fa5a4d5bfd367fb3a8de36a8d90a4588c39c2f51cd41a47e201a979545cad9d8b1666e918d4bca6a67356886f002f88cb2a9cd8baefa903dc9dd65b6bbd24998d428166c45b541abaf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x2008000011802000000000000000000000000, 0x2000000000000000020222a2a02e220200200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2c6d162803b9475a9e0e4f91b84d5eeb49a203944458adaaf2459c3e811a4d92c4d336a7891fed57a585ad624⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x2000008040011802000000000000000000000000, 0x2000000000000000022222a2a02e220200200000000000000000000) :=
  ⟨k 4 6 3 5 14 0x16e2973baa1a0b6964bba90c0cdc9d8373806d3eed76c381bd4e06a17a016d530f11a0596db5f8929bcb00ff1c241f03c07c2aab364305a9364956e910e8854c16f1ed4c5eeb7e1ad68301a014b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x2000008000011802000000000000000000000000, 0x2000000000000000022222a6a02e220200200000000000000000000) :=
  ⟨k 4 7 3 4 14 0xad15ab7c955566cd56f1a6895be49b9a4d49b24a7ad577418349b8a47e900b1c87331828de3b7696b92e1b53b1ac24f22a2cc682d70bbb71cfc5ccd2ee14d1d16391bc50a636e0160b69903471f60866cc2e84cdea2de34db5cbf516f1ae2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x8000011802000000000000000000000000, 0x2000000000000002022222a2a02e220200200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x15afc5be4bd24423e5daeca9449a4573f3620f8e29b5ce38e3367b8160331c8d9a028927244c6825ad78ca695e3ffb5fb2cd3a525e8feb3d7386b419534ac368cd46cb4ae8b31bc782f1f616b54dd785dcdda5a8646b1cf0c140b31fa83806b21a14baca9b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x11802000000000000000000000000, 0x200000000000000000022aa2a02e220200200000000000000000000) :=
  ⟨k 4 6 4 4 11 0xa6e15e5818d48adcafc54fa48d256f59ad5336e7395ad5cc665c8df3ab2f2cad4cc74bc12f91b7595755de5812e43f3b99ebb52f318299eabd1d8dc2cee192aea9ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x2008011800024000000000000000000000, 0x200000000000000000020022202e222200200000000000000000000) :=
  ⟨k 4 7 3 5 11 0xfb5af51b9aff91fdab567847d31907a60b41bcf7354e6bcc69da4ef95a1409200c9e7431a156d93206e74c4980dd830de2e40c3fc0af6f4c4b0db037f33cde98158eaba94872bc69b94ef35f8b9d31289a61f13cc7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x8002000011800024000000000000000000000, 0x200000000000000000020022a02e222200200000000000000000000) :=
  ⟨k 4 5 2 4 9 0x311a65404cf2695f9cd67dfd926fcab4c6ff025b2f821a5619c6e14fccadb190c496b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x2000011800024000000000000000000000, 0x200000000000000000820022a02e222200200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x12688fd8905f71af42f2b461fe025fa49bc0219b75900824d5e09755fe5891237cf04b362b35a68360e41b2347affb4fbd0f895fd8a3ee8830d94355a25cf3fca5ff9a6e978f04e4cc6b1c901a78db2a5c0b5666b5d7a837f81a63bd9e0de25bedaa1a8d7ff3a9bb8d841ad2b15b47bacb2b59b3368df87aad84a737c89d00d7431e6a340baacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x2000011801020040000000000000000000, 0x200000000000000000020022202e222204200000000000000000000) :=
  ⟨k 4 5 2 5 7 0x15a6c3ab09354beca67732ced7e37b2daa7936d296b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x2000011801060000000000000000000000, 0x200000000000000000020022202e222204240000000000000000000) :=
  ⟨k 4 5 2 4 8 0x31355aef956e6b6ab2ac79824af4489d4886bb4a98720b1becb752eddd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x2000011801020000000000000000000000, 0x200000000000000000020022202e222244240000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3f255c5c285dc36e6d2ac6bd48709bfa52ba4c53bc81e137c36073c9a0ccaf2a013c1b6db3dd930acdd2a4322ef544da0c1189697a2d45a7c0a4936e0d1a96b81b74bddb6dd4a4292b56627a8dabc16ad634c6b81b692eee96e69788c00d296436db44378d721a6cdd214adc1237e55c672556578f3b4932ebc5769d657c1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x2000011808020010000000000000000000, 0x200000000000000000020022202e223204200000000000000000000) :=
  ⟨k 4 7 2 5 12 0x12aa0153f02182756afc2f9788625d40d39481f88932af194c9609caed6d1168614e412bc5f9b176963d2ffcb244e04d924312625c244af7a83d4ba6bba4362d39e32463618af49ea4138762d39ab37cd5758b3511c93f009c9ca58f12011575dd4e5de952cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x2000011800020010000000000000000000, 0x200000000000000000020022202e22b204200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xcdbe719b637e25014aa879a839688ec6c4b5c646b01bb404b025d46ed5afd31582487ab44bfa4ce431ac69b66155863d3eb6321f4d78dcfc62b5cc55e75f12e4073a672381386141ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x12000011800020000000000000000000000, 0x200000000000000000020022202e223204210000000000000000000) :=
  ⟨k 4 5 3 4 8 0x1183f725c1274b67d2e01ae94691cd2bc5ea1779666d72ff4116505a66c6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x2040011800020000000000000000000000, 0x200000000000000000021022202e223204210000000000000000000) :=
  ⟨k 4 7 3 5 13 0xecb1710eb4a4c80b81f070341be0372e64395ab47da2557c118e874be73652933c552c0ba4caa8f1821fd5eea47cc18c7828715aa54cfc65ccb26ca196d81bac52aafea5cd07f5043434fd4b2c44335abe594312e69fe55b84de2ee372a80002d39fe60ba4ad34da2b5480bc6bb44e34cb9d2b1096c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x2000011800020000000000000000000000, 0x200000000000000000021026202e223204210000000000000000000) :=
  ⟨k 4 7 3 5 10 0x273015be2ad69f00b980d85ceecab4d5bdcf6fbb52735ac1361e688e4b9665b4095ba704bb298d56d8f769704705ea54f2dac7a6407836583e4a866b4d9871ae552c0b19b2aea7c019ad7a7643482ec60b69207a1f4f172707825555b2df7b60df6d80cc685cc49c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x20000011808020000000000000000000000, 0x200000000000000000020222202e222200200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x20cd1996bf0ea04e8a8a2db3e73199baf38cdf398dcb3241a4d23c4b0e7398eeca1ce2b25a6e6a25ced7bf1a6fe3b26e371335d4605a33513cce7de54c0e54e04c921bd0733512e76c70cbf1a0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x20008011800020000000000000000000000, 0x200000000000000000020222202e22a200200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2344f5619ed44f8427f70cb6556e434f9ae406a77fce1e2bffe5398b756664f4c088986d5cac5fb5d5baadc0fc722ad119979b418cbc5f698ce16f44f5e529405b0ce9b2a2fc15a08970f173a623166caa3472fccaf0b319e88afebde63b5b1b0e8b1fe86d30f8e4c35f7cc7c04b75b57d33e2f6bfe57a698fe12d49da45b8d166817c0e9a57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x20000011800020008000000000000000000, 0x200000000000000000020222a02e22a200200000000000000000000) :=
  ⟨k 4 6 3 4 10 0xeb2726dc687b9a8d554b2ebc2d9439c6d560de0b97c509359a35552cbae5235c8b02166b34f8959ed048be45d2b0bea77070fb5fac97cbcc10e866b35c07e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x20000011800020000008000000000000000, 0x200000000000000000020222a02e22a200208000000000000000000) :=
  ⟨k 4 6 3 5 13 0xf36bfa5a5da78f9952f1e115aeeff68cf36bf56356c745aa2ba4b2a578a45b1ef3ac32da9dad8ed74a94af71792dfeb57e4056f15cd34729de76a2dc4f6a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x20000011800020000200000000000000000, 0x200000000000000000020222a02e22a200208008000000000000000) :=
  ⟨k 4 7 3 5 12 0x650c91fc78d9f67a441dcdbc89e3cea659418aecf6da7492b01845912cd97534cf68df3b506f3c6754b846cc89268b712da9f4d23c4f8acf22b74b4ba977362b45a2c15a0b24e874901f9f4bd877ce35dcf720b5bf638bfeabc625a564346b8de3cec696583504e35f2e905f2570be7da69717c0321b5bb4e6be3de62d4c4b22deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x20000011800020000000000000000000000, 0x200000000000000000020222a02e22a200208208000000000000000) :=
  ⟨k 4 6 3 5 10 0x232871075c3bd2ddec732c2e572ff39658aeb2216679521ed34a9e05f03a6cba3edb5bf63d7fe76e5717a502fc6834ac26b1f2915e6dbc9179f29c5c59b66948ba9312564405b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x2000008011800024000000000000000000000, 0x200000000000000000022222202e222200200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2cdeca732bd57d96390aac78c8b86812b7fcb1273a1a0c2ae144fe396657cb7133de984d02c8a2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x2000008011800020000000000000000000000, 0x200000000000000000022222202e222204200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x75a645c79b2ba3bf3e4d1aface4bca05ca12e53850494fca11ea5b3b5f58adf54cb0667c9529b55e080348624fd72b65b1aad0ae27d011b0df6f0fa377256397309ab422ec01150738ae14ab8295ffc61ded4bba9cb34365b1b0e8b94ab7a59ef6148a9e30b959ab9e74214b619ae204ce67952c39777a0960cf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x2000800011808020000000000000000000000, 0x200000000000000000022222a02e222200200000000000000000000) :=
  ⟨k 4 5 2 4 7 0x36d240fbad16b1dcf86383591769be2394c3444ec92195073126637d48a88a78d186a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x2000800011800020000000000000000000000, 0x200000000000000000022222a02e22a200200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2330765bbc4887cac9364fa46dc1b6de5a478e077b054e060b24124965e695bcd903253a1170e100d59c64abdaf5858fe1566a4c26a73ea6b4da691fd5bda4a98ef6fbd37a7c9b526eb3fced35674b4a2df08f99532aeab4db5fb3bc2a7329b042abeeb5df683395ad5f69e2ad773f164b61ab3b5aaf67cef2b6fbddeb4ec9cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x2000000011800020000000000000000000000, 0x2000000000000000000222a2a02e222200200000000000000000000) :=
  ⟨k 4 6 5 5 11 0xf6811ed5ae192aeeb7da541dda925ce7b387aa4b919a387308ab41ba4af4568541cda969abe8e57ad05988c6b09b55d2ee7441b503bc96f35f6b0da8195a225cc16598d7458f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x8011800020000000000000000000000, 0x200000000000000000222222202e222200200000000000000000000) :=
  ⟨k 4 7 4 5 11 0x78d19faf336a9e7425aad0216ea4f37722788e2b91b53446a4cb15857bccf6e301ebb704f79aace2bc5829674e26e5ea50bfb559e2a79d2f30acb696dcbc89d084a763b6980d23db0d068943c28b74a11ced1a21dd5d6809ae834ad4b85139d7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x800011800020000000000000000000000, 0x200000000000000000222222a02e222200200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x2f22481baa406f7a257893389312ff2acdc893b1b2bd25eb4b5e1444b352d952fabf738d5e0c4ac32a5ad33671b73bc2ad3aae504f6ad3066142594d6da07b0d6b98d23cac73aace9916c352fb11b6f83398f1b58ea44ac8b454f4a36603fcd0db1fdf312affe35ffdaeb429b844712e56e0f48fd2afd895f371aa70a11e24c3d1f8dd65f712f55a1a6c741973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x11800020000000000000000000000, 0x2000000000000000002222a2a02e222200200000000000000000000) :=
  ⟨k 4 5 5 4 9 0x19a4a500ea90e4fda86b4497d56633da6292c386f2a56bb4a4b391a8159ad79da97d57a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x30000011808002000000000000000000000, 0x200000000000000000020022202e222220200000000000000000000) :=
  ⟨k 4 5 4 4 10 0x24de03915922afab45475dd22626ca0f927e76bc280d70911a938ebbb94f78adb2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x20040011808002400000000000000000000, 0x200000000000000000021022202e222220200000000000000000000) :=
  ⟨k 4 5 2 4 7 0x46b1e2bd21ed1505f6a3fc5b4e30be83755e2d8f74d8fcc0a83321cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x20040011808002000000000000000000000, 0x200000000000000000021022202e222220600000000000000000000) :=
  ⟨k 4 7 3 4 13 0x396bcd7184dc98f101b67b8de39db0fb9c098ba513c53c4531cc39dcecbfccab8d58a62bdcd8b05bbf8b7af134a2962cc7a5cacf72ae06814d71f943b70ed357695763d96605873fcf903be241509917172ad9c2f6d98b20ec9724f838f6b8dbe5c9ea69b62bb1e043fbe5ac78176db3debb9cd3a9ac7814af0daca90643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x20000011808002000000000000000000000, 0x200000000000000000021026202e222220200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x6c950ed21a66eb06a1920346682d1fdcd08714ff6db139c7956f35b3d7b640b1ace681107ccb07b5b64894f3520f9960d4683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x8000020000011800082000200000000000000000, 0x200000000000000000020022202e22a220200000000000000000000) :=
  ⟨k 4 6 2 5 13 0x3183f085b2b85dc1f870467b7aa8b22c6bcac5748b3b9b6c1ce9556358e78695a4dc5d64a3f092c1488e0372287ee2c19239552cf68cd926e354bd7eeac4aeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x20000011800082000200000000000000000, 0x200000000000000800020022202e22a220200000000000000000000) :=
  ⟨k 4 7 3 5 12 0xbca095c41bd3229e66d506c94af6bb2ebba2dd2f92aeef04be4807d4a3e5bd5478045c786435a5a912e951c149628e4fabbac36815576eb39ee6f1d5844faaebae7eab2f6b29b47b114bcd1fab6bd2c557325d1e028cf6a17926283abbaeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x20040011800802000200000000000000000, 0x200000000000000000020022202e22a2a0200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x43d415a84db691057f558aa3c20be9a61a2bed55765ba68fc19233f0657ed26c57dade77b6b7e2ffaa41a93d649abf66a07af4bb4d30545709bcd1bdab7abe997059ed22e0c7aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x20040011800002000200000000000000000, 0x200000000000000000020022202e22aaa0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5cc8328416e16cd4cbdafd48831b0b947e130fcf39a166fce4d8685a39bcff9216a4e49e299afed9e90f5ab3e1a2dd08abe04cc93579260f05aa2ab266a44ac318db21873577b25adca4ed70bfb78b1f9fedafea50982ccc90684e191a2bd1ac43bc3e662b898199e46f55e19174bc099a93d603c4e928daaf6185994d11f0850809733c166358d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x60000011800002000200000000000000000, 0x200000000000000000020026202e22a2a0200000000000000000000) :=
  ⟨k 4 3 2 4 4 0x5aa176cd4dc1dcf1eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x30000011800002000200000000000000000, 0x200000000000000000024026202e22a2a0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x193d20fa128d51e4f50ba9b58cdb4dd95a76cb79daf7a8c7b4d654ced76f45462bfadfa4db2eab75a2434c7ab23eafac9eae8433f51bccf177b37aba159382eaba35fb3e426795ee68f25d2c8ed46f52deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x20000011800002000200000000000000000, 0x200000000000000000025026202e22a2a0200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3324942f55d5ee44b35821a7ab8cf5e2412c950b86d23f3224debecc5751bdc97cb82d334af5dd68588f552b889024d513dac84a68109a4d23c164755e30751b939088f6523d0635fae570a8791bd6897ef82d3aa2d77551b58f4afcfc84705a23485e48e36333dc39c72369175085c8929b8d11ee507d5907768f35c9a0afef909e0bb9a45c18f5897758b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x4020008011800002000000000000000000000, 0x200000000000000000020022202e22a220200200000000000000000) :=
  ⟨k 4 7 2 5 12 0x1ab8e20b744870b19ed2bdaa16c1cc88783d43f8603bcf6d42063d77933ec7b64f51361e6091ebbedea58f61bc1b8d56f243e18960b4f6b8d15e8368b33a2afabe4b1f163895a0d06ea2b3a0c6bce9ce40ab86d7ac089f13167a92bf7b9a68ac9a1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x20008011800002000000000000000000000, 0x200000000000000000420022202e22a220200200000000000000000) :=
  ⟨k 4 7 3 5 11 0x5a76e889f82979ae302f26737c81cce699f55e6778b6bd9d17868921c6d22586b3e0e06d513779ad5c287ed7fda55bd74351b6bfe4e57541cdcbf705a44dc7992163eae8b0dac5b941a25d8bc3b8d17d6aa69a73878993c69ee76fdcbd7db76f51fabcdfdba4db29cdc7eb61a142aa6558b35cd3714a72ab99643a1a357cd7a55ee29aae226655a6de27180d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x20040011800002008000000000000000000, 0x200000000000000000020022a02e22a220200200000000000000000) :=
  ⟨k 4 6 3 4 10 0x6e7895344c98299afc3e4bf1e693047c583c4a93d70bfb7a1335d5a26d724dc6a1187ebb790d7ae2d0b54e1c53a7ddefcac59d0ca68d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x20000011800002008000000000000000000, 0x200000000000000000020026a02e22a220200200000000000000000) :=
  ⟨k 4 7 4 5 12 0x5cbde741af21ee44a4736ebf5b1fa7106a931e5cf529ab5bbb25f7442a6b7763b24e88fcd6eec8e309b4cd5add9adb260a49dcddd8ed769d71e2bb61bd75545c28d216ddfb94237385b83dcd16d911f561cd06cd70391c6f23e94146b7be462b463e137a80b5ce248b88f1345f6d7bd0795c8df2c79ea4004dcad86f9720498381b351dc176bc70ee372ba186dc38d1b186a133a7758b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x28000011800002000000000200000000000, 0x200000000000000000020022a02e22a220208200000000000000000) :=
  ⟨k 4 6 3 5 10 0x6cb6529b2dde8389beb85bdbe368deabc421996496ce0ca718b3a3eaa1ce8259268fc7b9c0695ae5f93912419d0269a917943ca53a71316719c4e945750e305e1a1623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x28000011800002000000200000000000000, 0x200000000000000000020022a02e22a220208200000200000000000) :=
  ⟨k 4 7 3 5 11 0x1b961a0cc73c5d1f57abcceadf106e402ec02ddac6c3e74c93d58739da044723f2a123cd955394e302bac59de75c0e7878a34b659ec36ce5d6daef3759e91b87c7db8fd40bca72ab91af01d7ba526936eb72004acbd232d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x28000011800002000000000000000000000, 0x200000000000000000020022a02e22a220208200200200000000000) :=
  ⟨k 4 6 3 4 10 0x1aa2dcebaa8b73ae2f14a33ed7f2008ba56aa04831ac143688eb3a8713890d649a57c39c8504817abbaec76cb67a2689ef5de70779aaee2fdefb220c6bbc996490a2a5ce2dfabbaeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x20000011800002000000000000000000000, 0x200000000000000000020822a02e22a220208200000000000000000) :=
  ⟨k 4 7 4 4 11 0x2dd24bc44e416a93a6709cafa37492f22b3dc4db26a1fca4d0679b2d275ae710a4c4bbc9b0f6a26c6de6c36f0f49d8d13da9349b812fb3d9d3bcb9248a4140573f577943d0c4aeb9ce235dd0f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x20000011800000000000000000000000000, 0x200000000000000000020022202e222222200000000000000000000) :=
  ⟨k 4 7 5 5 12 0x2afb1497f28df52fc2add90dd4df313d80d4beebd9a168a271e77926f393ae4699a389ec7b45f182e8ea515d24480cde0e172dba590d2b2da97f511c482362f944be375ca68ff921a9329058240ef452f3de45d0d1570e17e4f8b220bd9ba2cfe6eab62baacc62cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x2000011800006000200000000000000000, 0x200000000000000000022022202e222220200000000000000000000) :=
  ⟨k 4 6 3 5 11 0xc591bcdd0e7cc6643d6420cce003fad0cf9fac800791a64344a57b3f684b65bad09f6506f77dae6f7ff44a53b2f17887de9486a3a52175d56d9e6e6557e67a9cde680ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x2008011800006000000000000000000000, 0x200000000000000000022022202e222220200200000000000000000) :=
  ⟨k 4 6 2 4 11 0x3721cf59dbaae332e86abc433c872a9dc2bf9a67dd6c344b87079c4dabfd79be6798d584d28fcd139e0ec923cca4f37543d2b5ec32ad06fcda18971311e66aba43b6bec73b50b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x8002000011800006000000000000000000000, 0x200000000000000000022022a02e222220200200000000000000000) :=
  ⟨k 4 5 3 3 10 0x6e5abd2940b75cd385b471a2d2552dd6854c2af1723ad0aa38934a09b75a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x2000011800006000000000000000000000, 0x200000000000000000822022a02e222220200200000000000000000) :=
  ⟨k 4 7 3 5 11 0x32da71f26d4232d36957ca8cbccf29b64fb8f371813a44ba551fa6db70610ee9ce6ae784a8e2661b9a72a00cf39a0307fb5cf434daadeb31f7c5218f3a5bad39de7d44e75830bea928f00878a7c83da68e14f14863ce96eb51a0a3decf35781d6cf330dad58f70a4a767d06684acc554902f3d5d00d6136ebaacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x2040011800102000000000000000000000, 0x200000000000000000022022202e222224200000000000000000000) :=
  ⟨k 4 5 2 4 7 0x2da3a2a17e065c4d520d1960118a511a323a38eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x2040011800802000000000000000000000, 0x200000000000000000022022202e222324200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2ac77b3d576b1ca931c82d1094edbaab159e95c199734cedf39b242e94c19394af559969b419759d156696b14d05ae5ce38d06b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x2040011800002000000000000000000000, 0x200000000000000000022022202e222b24200000000000000000000) :=
  ⟨k 4 7 4 4 12 0x4a4bc36b79a6156a9eea49e50b755629b714e23074bee3161b58886a57250282529a60cc865b5d335c57054830d8e50ba118ca6957d5dad46f378a0d08a2773d75bb595086acdc6ea884a773daad07bb4411e0ba180dda45bb7b8c0a85254fa4658d0d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x12000011800002000000000000000000000, 0x200000000000000000022026202e222224200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x628983e49f9c8d321ee22a899e66135b84f05d0c56b4d338f7d2d46c360f599683de49a6b50f78105d8e16147bd8760847d5d77616cf647dca0e4b5545419d78384efa38083e16b1d76c1324b98011c26cb2188d63ed297a3e2f032c4b8024d96009796f8933f5f590e3aac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x2000011800002010000000000000000000, 0x200000000000000000023026202e222224200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x206c97cbce6c0c9324a5b6615aaabca93ce6972087993375ad952f33744cd6b81a643cb2c56c0dc274f9afc9b55ee9af81558d6337af122e609200dc60f653f2deac99a25de9225c5347a8a9af7e6c91a11f325ddc1575635d5f528d7b0c0472ef080d63b8c4b12623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x2000011800002000000000000000000000, 0x200000000000000000023026202e222224210000000000000000000) :=
  ⟨k 4 6 4 5 11 0x59a85e59035097b887fe9566b5cc03a7b050b5f33820bb1dc1339aa7074bbeed97cdfd786ed3e618b6608f2168cd31db35a719d1fa170478adf9995694ef6a509669f0e1a4a24d69c1033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x2000011800800002200000000000000000, 0x200000000000000000022022202e222222200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1a8e68a4e5b803368e6fb314e3987326f663b8722b15c94c36cf7da00c384a6b82ee3515a558747295fab0f0806159aad25f1455235845696c5b6533e942785ff4d52b74772033b91f670b9bde58629d3e52e81cdc5603fdac0af70358b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x2000011808800002000000000000000000, 0x200000000000000000022022202e222222200200000000000000000) :=
  ⟨k 4 7 3 4 17 0x2a8c69e58ee1ae149a2eb2888ae16aeaa3615d36ad3f531ad788e0b1581fad4742b951c755e945699750024e8b04ade43d2b4c061655d30ff311680c2f81b63fbeeb4d2b451389790475a0734c8248f3495a10718b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x2000011800808002000000000000000000, 0x200000000000000000022022202e22a222200200000000000000000) :=
  ⟨k 4 6 2 4 9 0x15a2de2bf29d7f684bfae57430c987c38dcf533dc32033db1c29a61b49a24f868de1ce2beda2bb4e64a44a61b45738d32b6e61be512f95a5a1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x2000011800800002000000000000000000, 0x200000000000000000022022202e22a22a200200000000000000000) :=
  ⟨k 4 7 4 5 13 0xc6b9f170b1db4ab5c4c927b4a9430a719a99e14e7e26d382cc6fadaedb22dca8d916ec5a342ff6a2e4f70f66595fef22df46c3854b89fd6d915a6dd094b447a0bb50aeb1668b3c23b718b9662358f9fd8accf94ca4cfca0b32a50c06aad4216775c179cd55330279c816f4794a57603bb116f3cdb975b4d0cd13998642f8acf68242b75566c31acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x2000011808000102000000000000000000, 0x200000000000000000022022202e222a22200000000000000000000) :=
  ⟨k 4 4 2 5 5 0x12f62fe54bc979ba160345befc3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x2000011808000002000000000000000000, 0x200000000000000000022022202e222a22300000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa5eaa5c251e6615180d4689c29811299e97de4cfc2d32999115d11d6d9c3c556915b573592929defb782d705c0f4e1ea70dbc3218d32ce81713e1e014e14c90c873593c53f05667cc321c8a81850ab4da048ee9b486490db2dee76a46a5a6c365825e08064362f6a2502f44ca8e6c5e84b4d331780c466a2725bac7691d4eb5e16fb7d6f984aa19e4ab4a229046034ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x2000011800008002000000000000000000, 0x200000000000000000022022202e22aa22200000000000000000000) :=
  ⟨k 4 7 2 4 13 0x952915450794d8bfd50b94aed2ae6a0f16743fc8b783d16ad785a27abc6f8620f3da24c07258a85c68958651708e6e10926b070f0e5134261936643bcfa6f247118d617ab1485d5bae2430ce8b9db55f745126193180d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x2000011800000002000000000000000000, 0x200000000000000000022022202e22aa2a200000000000000000000) :=
  ⟨k 4 7 4 4 12 0x1cd74d0e54cfb6281661685da691db2a31644d16f4382e53028bc393f21d59d52b9dd26cf619a18fd527eb73b5667b40b801e9215c5985d04e72cc56e91315ca68ba562c126175b919567ac94e5253acc8305149ea6e772cc331c29b03a2f8a14eab2ac93152a57d0e9317a10b007abaa20ebb9e88ca52f0b82c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x2000011808000000000000000000000000, 0x200000000000000000022022202e222222202000000000000000000) :=
  ⟨k 4 7 4 5 14 0x2f3fb52bd50966b53935ee68f791e51c69faa57aa04ef83d4939ea891ab9ac0881afa8d30e6b4f86b1d08af74c0a4c045a87828094ed9a2d1a09dab45bcdff33534eabc2d47499a0efb9d28bce687391a95896c59aded91a85dedb0fc138c38404b04b1655c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x200002000011800800000000000000000000000, 0x200000000000000000022022202e22a222202000000000000000000) :=
  ⟨k 4 5 3 4 8 0x156de54bd0c468fe01b279a6ab70bc562abc21d996aa1ce399d66891698d6fb56b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x200002000011801000000000000000000000000, 0x200000000000000000022022202e22aa22202000000000000000000) :=
  ⟨k 4 7 4 5 12 0x20d83e94ab6cc0b677b454abbcad35278ad451d18ef6d9e4f0b6f9a6d4eedc5a665aed3bd6fa54e2f7a5caba7a6dc118a9ad9ae869604fb68be27cc998f355a6782b3fa53bb70eb0acf6de4fb9015a14cab9dba9266b4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x200002000011800000000000000000000000000, 0x200000000000000000022022202e22ba22202000000000000000000) :=
  ⟨k 4 6 3 5 10 0x5205d93047166e9fc936c42f05bf563fde615e2dd921cc29ea75377b42eaad5de4ce841a70b56904df6b8a1a7c94c8c59956a34fb95e341e743c5c0711234c55f6b88ae8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x2008011800000000000000000000000000, 0x200000000000000020022022202e22a222202000000000000000000) :=
  ⟨k 4 7 3 4 14 0x5350695e27a7c2cd091439c891b99b615f34d5e27b5460c28ebc5694bc2cf337fa5468e51b335ba4ab167d59af5525a8cb80258a995ed820a906afabb1ebac055b6dccb4a649238f1abc2ec624eca24c3bfa9b22335a2108bcb677b4af4e694cf3d42c20e3446fd35e095811b5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0xa000011800000000000000000000000000, 0x200000000000000020022022a02e22a222202000000000000000000) :=
  ⟨k 4 7 3 4 13 0xe688d5be4617a9159aeb452efb656c762bb4dab4e10d94e9c332e33098248e067352b52e356f59a65a8f0b39a2ce4aebf505a7dc80b315c2c16a5724aaa7e0ddfd50b52ef411d0cf6c244e2de8a87d97043fd4ad10b1c43549c13c5eb81357858f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x2000011800008000000000000000000000, 0x200000000000000020022822a02e22a222202000000000000000000) :=
  ⟨k 4 7 5 5 13 0x1ab6211fe8dec7fb34c3da52d984d52e6aa5c6f637d6af27749bc8d742020921e0b139c8d8218d133961e3245ac2e336dd0b6c8b344873a2448d280f3cc9ad0e7225893a54eecb04d2bb1dd4d0bf9ed1a8ad0a32158f2a6d33d47febcd498cd5e3d02f4a75374bea58e3cdab19ac3329b56bc2e09ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x2000011800000000000000000000000000, 0x200000000000000020022822a02e22a22a202000000000000000000) :=
  ⟨k 4 6 4 4 9 0x252d7a0d3ae94f48198a6ce1f04ef34dd8f09d309a27b4e6a4c5426a738218e16d7a2cd16a73820f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x11800080000000000000000000000, 0x200000000000000000022222202e222220200000000000000000000) :=
  ⟨k 4 7 4 4 13 0x69b01c24ce56b9592d16c0accb5243ce552bbed7262575b2a97ccbf354e568d920e683cc88c6b49b6494725de3cf9ba9901f71292dd36319a23a1da40e343ef00496b6b8684ed469b2b5a4c66e537db5bf5bd49cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x11800004000000000000000000000, 0x200000000000000000022222202e2222a0200000000000000000000) :=
  ⟨k 4 7 5 4 11 0x24d26e947268d722524fb9c38d2d6934011c8b91ae405eac4aeb426936d2f789c6f057be8b2ad1205c4f5bccf4a532ae96b3e40f3034e684c79d2dd0ad1eeb554c36890cbb242fe942faa4cd06b35c87bd91d51799a04caccabc4a3e560b997e74588e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x10000011800000000000000000000000000, 0x200000000000000000022222202e2222a4200000000000000000000) :=
  ⟨k 4 7 4 4 14 0xf370091193d0e3cca3bb5c7e551e964fe16352c00b449d7768ec97be96299d0abd2e02adf988e0bf5920505e66f797126a138b120f3f5aa913e56ed7e6a4a18d106de62511e5756a34866b47b1c082d86336c7b4cb22dbc1f9a32784d11d920e0b3496d15bd5c170c1e335cb7e669aeed47c2688e0b39a35a0c79873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x11800000000000000000000000000, 0x200000000000000000023222202e2222a4200000000000000000000) :=
  ⟨k 4 7 4 5 13 0x66a9eeb72b2efab2b6bf53df85dce6dd7824b82e5596c36e5499936529ad7a356f7e5965b51ae68f026725a1315bf354b971f9c9e3cdb3d7971b355f8996abe12ff641dba22b3dea56f26f5bb6505a4c91e092d09a0dbaee0f31aed29423a8d4a538116b45b707d50a4a4ac582a9f80871c2e7a953d688e25aa9772174a0abab82de6da8d3a909ea50b911306b1e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x2011804000000000000000000000000, 0x200000000000000000000000002e020000000000000000000000000) :=
  (s 129 (s 81 c0.h (s 91 c1.h (s 79 c2.h c3.h))) (s 99 (s 85 (s 76 c4.h c5.h) c6.h) (s 123 c7.h (s 81 (s 124 c8.h (s 119 c9.h c10.h)) (s 87 (s 74 c11.h c12.h) (s 69 (s 141 c13.h (s 159 c14.h c15.h)) (s 141 c16.h c17.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x6011800000000000000000000000000, 0x200000000000000000000000002e024000000000000000000000000) :=
  (s 99 (s 85 c18.h (s 140 c19.h (s 100 c20.h c21.h))) (s 100 (s 129 c22.h (s 74 c23.h c24.h)) (s 96 (s 125 c25.h (s 90 c26.h c27.h)) (s 97 c28.h c29.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x2011800004000000000000000000000, 0x200000000000000000000000402e024000000000000000000000000) :=
  (s 146 (s 124 c30.h (s 89 c31.h (s 94 (s 85 c32.h c33.h) (s 92 c34.h c35.h)))) (s 90 c36.h (s 142 c37.h (s 126 c38.h (s 94 (s 150 c39.h c40.h) c41.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x2011800040000000000000000000000, 0x200000000000000000000000402e024004000000000000000000000) :=
  (s 74 (s 146 (s 94 c42.h c43.h) (s 138 (s 128 c44.h c45.h) c46.h)) (s 92 (s 146 c47.h (s 138 (s 70 c48.h c49.h) c50.h)) (s 80 c51.h (s 146 (s 94 c52.h c53.h) (s 128 (s 89 c54.h (s 154 c55.h c56.h)) (s 62 c57.h (s 50 c58.h c59.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x2011800000000000000000000000000, 0x200000000000000000000000402e024044000000000000000000000) :=
  (s 94 (s 74 (s 146 (s 100 c60.h (s 60 c61.h c62.h)) (s 138 (s 100 c63.h c64.h) c65.h)) (s 146 (s 92 c66.h (s 56 c67.h (s 62 c68.h c69.h))) (s 92 (s 138 c70.h c71.h) (s 128 (s 87 c72.h (s 123 c73.h (s 137 c74.h c75.h))) (s 140 (s 138 c76.h (s 154 c77.h (s 150 c78.h c79.h))) c80.h))))) (s 118 (s 92 (s 138 c81.h (s 140 c82.h (s 75 c83.h (s 125 c84.h c85.h)))) (s 74 (s 97 c86.h c87.h) (s 99 c88.h c89.h))) (s 142 c90.h (s 126 (s 74 (s 96 c91.h (s 92 c92.h c93.h)) (s 92 (s 70 c94.h (s 66 c95.h c96.h)) (s 146 c97.h (s 128 c98.h c99.h)))) (s 92 c100.h (s 96 c101.h c102.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x20011800000200000000000000000000, 0x200000000000000000000000202e020000000000000000000000000) :=
  (s 134 (s 96 (s 79 c103.h (s 97 c104.h (s 73 c105.h c106.h))) (s 100 (s 74 c107.h c108.h) (s 98 (s 79 c109.h (s 127 c110.h c111.h)) (s 93 c112.h (s 97 c113.h (s 92 (s 88 c114.h (s 79 c115.h c116.h)) c117.h)))))) (s 124 (s 86 c118.h c119.h) (s 126 (s 139 c120.h (s 129 c121.h (s 114 c122.h c123.h))) (s 114 (s 146 c124.h (s 131 c125.h (s 96 c126.h (s 141 (s 145 c127.h c128.h) (s 151 c129.h c130.h))))) (s 118 (s 119 c131.h (s 139 c132.h c133.h)) (s 122 (s 139 c134.h c135.h) (s 130 (s 129 c136.h (s 93 c137.h (s 74 c138.h c139.h))) (s 146 (s 86 c140.h c141.h) (s 98 (s 154 c142.h (s 150 c143.h c144.h)) c145.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x200011800000200000000000000000000, 0x200000000000000000000002202e020000000000000000000000000) :=
  (s 126 (s 130 c146.h (s 100 c147.h c148.h)) (s 134 (s 115 c149.h (s 100 c150.h c151.h)) (s 86 (s 142 c152.h c153.h) (s 142 (s 98 c154.h (s 90 c155.h c156.h)) (s 122 (s 141 c157.h (s 145 c158.h c159.h)) (s 130 (s 149 c160.h c161.h) (s 138 c162.h (s 114 (s 140 c163.h c164.h) c165.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x200000011800000200000000000000000000, 0x200000000000000000000022202e020000000000000000000000000) :=
  (s 115 (s 134 c166.h (s 119 c167.h c168.h)) (s 119 (s 145 c169.h (s 85 c170.h (s 90 c171.h c172.h))) (s 127 (s 74 (s 145 c173.h (s 120 c174.h c175.h)) (s 84 (s 86 c176.h c177.h) (s 114 (s 145 c178.h c179.h) (s 99 c180.h (s 64 c181.h (s 79 c182.h c183.h)))))) (s 123 (s 145 c184.h (s 103 c185.h (s 97 c186.h (s 85 c187.h c188.h)))) (s 131 (s 145 c189.h (s 103 c190.h (s 97 c191.h (s 91 c192.h (s 67 c193.h c194.h))))) (s 103 c195.h c196.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x11800000200000000000000000000, 0x200000000000000000020022202e020000000000000000000000000) :=
  (s 137 (s 126 (s 85 c197.h (s 95 c198.h (s 103 c199.h (s 127 c200.h (s 91 c201.h c202.h))))) (s 134 (s 146 c203.h (s 151 c204.h c205.h)) (s 118 (s 131 c206.h c207.h) (s 86 (s 127 c208.h c209.h) (s 78 c210.h (s 70 (s 114 c211.h c212.h) (s 142 c213.h (s 150 c214.h (s 62 (s 158 c215.h c216.h) c217.h))))))))) (s 145 (s 119 c218.h (s 127 c219.h (s 131 (s 97 c220.h c221.h) (s 115 c222.h c223.h)))) (s 149 (s 127 c224.h (s 119 c225.h (s 131 (s 105 c226.h c227.h) c228.h))) (s 93 c229.h (s 97 (s 131 c230.h c231.h) (s 131 (s 153 c232.h c233.h) (s 139 c234.h (s 127 (s 140 c235.h c236.h) c237.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x200000011800020000000000000000000000, 0x200000000000000000000000202e020000200000000000000000000) :=
  (s 86 (s 120 c238.h (s 85 c239.h (s 95 c240.h (s 90 c241.h c242.h)))) (s 74 (s 126 (s 120 c243.h (s 130 c244.h c245.h)) (s 96 c246.h (s 76 (s 118 c247.h c248.h) c249.h))) (s 76 (s 122 c250.h (s 95 c251.h (s 134 c252.h (s 128 c253.h c254.h)))) (s 96 c255.h (s 91 (s 78 c256.h c257.h) (s 126 (s 56 c258.h c259.h) (s 131 (s 56 c260.h c261.h) c262.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x200000011802000000000000000000000000, 0x200000000000000000000000202e020020200000000000000000000) :=
  (s 74 (s 84 c263.h (s 96 c264.h (s 71 c265.h (s 76 c266.h (s 61 c267.h c268.h))))) (s 84 (s 68 c269.h (s 122 c270.h (s 80 c271.h c272.h))) (s 80 (s 118 c273.h (s 99 c274.h c275.h)) (s 79 (s 96 c276.h c277.h) (s 78 (s 94 c278.h (s 64 c279.h (s 69 c280.h c281.h))) (s 76 c282.h (s 77 c283.h c284.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x200000011800002000000000000000000000, 0x200000000000000000000000202e022020200000000000000000000) :=
  (s 86 (s 69 (s 137 c285.h c286.h) (s 119 c287.h (s 79 c288.h (s 74 c289.h (s 94 c290.h c291.h))))) (s 74 (s 126 c292.h (s 78 c293.h (s 118 c294.h (s 134 c295.h (s 94 c296.h (s 70 c297.h (s 158 c298.h c299.h))))))) (s 98 (s 76 c300.h (s 66 c301.h c302.h)) (s 90 (s 92 c303.h c304.h) (s 94 (s 146 c305.h (s 138 c306.h (s 82 c307.h c308.h))) (s 82 c309.h (s 78 c310.h (s 70 c311.h (s 66 (s 92 c312.h (s 134 c313.h c314.h)) c315.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x200000011800000000000000000000000000, 0x200000000000000000000000202e022022200000000000000000000) :=
  (s 93 (s 82 (s 65 (s 119 c316.h (s 139 c317.h c318.h)) (s 137 c319.h (s 105 c320.h (s 129 c321.h (s 145 c322.h c323.h))))) (s 86 (s 145 c324.h (s 67 c325.h (s 137 c326.h (s 95 c327.h c328.h)))) (s 80 (s 126 c329.h (s 118 c330.h (s 122 c331.h (s 114 c332.h c333.h)))) (s 92 c334.h (s 84 (s 68 c335.h c336.h) (s 87 c337.h c338.h)))))) (s 105 (s 79 (s 86 c339.h (s 96 c340.h (s 82 c341.h (s 68 c342.h (s 74 c343.h (s 61 c344.h c345.h)))))) (s 91 (s 84 c346.h (s 94 c347.h (s 134 c348.h (s 129 c349.h c350.h)))) (s 87 c351.h (s 77 c352.h c353.h)))) (s 77 (s 129 (s 91 c354.h (s 90 c355.h c356.h)) (s 125 (s 103 c357.h (s 145 c358.h (s 96 c359.h c360.h))) (s 134 c361.h (s 99 c362.h c363.h)))) (s 125 (s 65 c364.h (s 87 c365.h (s 79 (s 129 c366.h (s 57 c367.h c368.h)) c369.h))) (s 91 c370.h c371.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x200011800080000000000000000000000, 0x200000000000000000020000202e020000200000000000000000000) :=
  (s 130 (s 134 c372.h (s 92 c373.h (s 78 c374.h (s 126 c375.h (s 155 c376.h c377.h))))) (s 88 c378.h (s 137 (s 134 c379.h (s 126 c380.h c381.h)) (s 144 (s 122 c382.h c383.h) (s 60 (s 158 c384.h c385.h) (s 158 c386.h (s 165 c387.h c388.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x200011800000000000000000000000000, 0x200000000000000000020000202e020080200000000000000000000) :=
  (s 126 (s 130 (s 92 c389.h c390.h) (s 137 (s 97 c391.h c392.h) (s 158 c393.h (s 74 (s 179 c394.h (s 172 c395.h c396.h)) (s 67 (s 165 c397.h c398.h) c399.h))))) (s 86 (s 134 (s 131 c400.h c401.h) (s 142 c402.h (s 122 c403.h (s 98 c404.h c405.h)))) (s 131 (s 134 c406.h (s 142 c407.h (s 138 c408.h (s 122 c409.h c410.h)))) (s 136 (s 90 (s 158 c411.h c412.h) (s 98 (s 79 c413.h c414.h) (s 94 c415.h c416.h))) (s 134 (s 171 c417.h c418.h) (s 142 c419.h (s 122 (s 139 c420.h (s 78 c421.h c422.h)) (s 130 (s 158 c423.h c424.h) (s 138 c425.h c426.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x800011a00000000000000000000000000, 0x200000000000000000020020202e020000200000000000000000000) :=
  (s 134 (s 91 c427.h (s 86 c428.h (s 89 c429.h (s 84 c430.h c431.h)))) (s 86 (s 127 c432.h (s 139 c433.h c434.h)) (s 94 (s 146 c435.h c436.h) (s 126 (s 91 c437.h (s 89 c438.h c439.h)) (s 114 (s 91 c440.h c441.h) (s 122 c442.h (s 142 c443.h (s 138 c444.h c445.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x11a00000000000000000000000000, 0x2000000000000000000200a0202e020000200000000000000000000) :=
  (s 91 (s 137 (s 124 c446.h (s 134 c447.h c448.h)) (s 127 (s 134 c449.h (s 128 c450.h (s 140 c451.h c452.h))) (s 135 (s 124 c453.h c454.h) c455.h))) (s 86 (s 127 (s 139 c456.h (s 134 (s 153 c457.h c458.h) (s 144 c459.h c460.h))) (s 139 (s 120 c461.h c462.h) (s 133 (s 134 c463.h (s 144 c464.h (s 114 c465.h (s 89 c466.h c467.h)))) (s 125 c468.h (s 137 c469.h (s 135 c470.h c471.h)))))) (s 126 (s 139 (s 82 c472.h c473.h) (s 127 c474.h (s 137 (s 95 c475.h (s 89 c476.h (s 85 (s 74 c477.h c478.h) c479.h))) (s 133 (s 134 c480.h (s 149 c481.h (s 124 c482.h c483.h))) (s 125 c484.h (s 135 (s 95 c485.h c486.h) c487.h)))))) (s 96 (s 122 c488.h (s 134 c489.h (s 127 c490.h (s 125 c491.h c492.h)))) (s 136 (s 134 c493.h (s 92 c494.h (s 94 c495.h c496.h))) (s 76 (s 146 c497.h c498.h) (s 82 c499.h c500.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x11800200000000000000000000000, 0x200000000000000000020020202e220000200000000000000000000) :=
  (s 126 (s 137 (s 89 c501.h (s 80 c502.h (s 82 c503.h (s 86 (s 120 c504.h (s 91 c505.h (s 85 c506.h c507.h))) c508.h)))) (s 130 c509.h (s 95 (s 89 c510.h (s 125 c511.h c512.h)) (s 67 (s 125 c513.h c514.h) (s 151 (s 53 c515.h c516.h) c517.h))))) (s 86 (s 137 (s 120 (s 89 c518.h c519.h) (s 127 c520.h (s 124 (s 134 c521.h c522.h) (s 125 c523.h c524.h)))) (s 89 c525.h (s 145 (s 127 c526.h (s 120 c527.h (s 124 c528.h c529.h))) (s 133 (s 95 c530.h (s 67 c531.h c532.h)) (s 125 (s 151 (s 153 c533.h c534.h) (s 139 c535.h c536.h)) (s 153 c537.h c538.h)))))) (s 91 (s 137 c539.h (s 145 c540.h (s 153 c541.h c542.h))) (s 96 (s 122 c543.h (s 127 c544.h (s 130 c545.h (s 125 c546.h c547.h)))) (s 136 (s 130 c548.h (s 82 c549.h (s 90 c550.h c551.h))) (s 76 (s 146 (s 122 c552.h (s 118 c553.h c554.h)) (s 134 c555.h (s 118 c556.h (s 98 c557.h c558.h)))) c559.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x20011802000000000000000000000000, 0x200000000000000000020020202e220200200000000000000000000) :=
  (s 123 (s 94 c560.h c561.h) (s 135 (s 96 c562.h (s 124 c563.h (s 131 c564.h (s 136 c565.h c566.h)))) (s 147 (s 63 c567.h (s 75 c568.h c569.h)) (s 159 c570.h c571.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x20011800000000000000000000000000, 0x200000000000000000020020202e222200200000000000000000000) :=
  (s 69 (s 96 (s 137 c572.h (s 73 c573.h (s 153 c574.h c575.h))) (s 131 (s 92 c576.h (s 94 c577.h (s 90 c578.h c579.h))) (s 126 (s 103 c580.h (s 95 c581.h (s 92 c582.h c583.h))) (s 86 (s 137 c584.h (s 139 c585.h (s 151 (s 153 c586.h c587.h) (s 133 c588.h c589.h)))) (s 76 c590.h (s 136 (s 71 c591.h (s 61 c592.h c593.h)) c594.h)))))) (s 85 (s 126 (s 75 c595.h (s 87 c596.h c597.h)) (s 86 (s 57 c598.h (s 75 c599.h c600.h)) (s 136 c601.h c602.h))) (s 65 (s 87 (s 126 c603.h (s 71 c604.h (s 136 c605.h c606.h))) (s 79 c607.h c608.h)) (s 73 (s 96 (s 75 c609.h (s 87 c610.h (s 57 c611.h c612.h))) (s 87 (s 126 c613.h (s 86 c614.h c615.h)) (s 75 c616.h (s 123 c617.h (s 153 c618.h c619.h))))) (s 145 c620.h (s 153 c621.h (s 57 c622.h c623.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x11802000000000000000000000000, 0x200000000000000000020022202e220200200000000000000000000) :=
  (s 123 (s 131 c624.h (s 126 c625.h (s 96 c626.h (s 136 (s 61 c627.h c628.h) c629.h)))) (s 131 (s 99 c630.h (s 135 (s 149 c631.h c632.h) (s 147 c633.h (s 153 c634.h c635.h)))) (s 133 (s 126 c636.h c637.h) (s 137 (s 126 (s 99 c638.h (s 69 c639.h c640.h)) c641.h) (s 135 (s 149 (s 126 c642.h c643.h) (s 145 c644.h (s 157 (s 126 c645.h c646.h) c647.h))) c648.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x11800020000000000000000000000, 0x200000000000000000020022202e222200200000000000000000000) :=
  (s 133 (s 86 (s 123 c649.h (s 147 c650.h c651.h)) (s 96 (s 78 c652.h (s 90 c653.h c654.h)) (s 76 (s 99 c655.h c656.h) (s 136 c657.h (s 126 c658.h c659.h))))) (s 137 (s 99 c660.h (s 123 c661.h (s 75 c662.h (s 63 c663.h (s 69 c664.h c665.h))))) (s 145 (s 123 (s 86 c666.h c667.h) (s 131 (s 99 c668.h c669.h) c670.h)) (s 123 c671.h (s 131 c672.h c673.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x11800000000000000000000000000, 0x200000000000000000020022202e222220200000000000000000000) :=
  (s 137 (s 85 (s 99 (s 136 c674.h (s 126 (s 82 c675.h c676.h) c677.h)) (s 69 (s 91 (s 159 c678.h c679.h) (s 126 (s 95 c680.h c681.h) (s 138 c682.h (s 136 c683.h c684.h)))) (s 123 (s 146 c685.h c686.h) (s 75 (s 126 c687.h c688.h) (s 135 (s 45 c689.h (s 57 c690.h c691.h)) c692.h))))) c693.h) (s 133 (s 85 (s 86 (s 69 c694.h (s 123 c695.h (s 147 c696.h c697.h))) (s 126 (s 92 c698.h (s 95 c699.h c700.h)) (s 136 c701.h (s 76 c702.h c703.h)))) (s 73 (s 95 (s 69 c704.h (s 99 c705.h (s 87 c706.h c707.h))) (s 99 (s 80 c708.h c709.h) (s 87 c710.h c711.h))) (s 99 c712.h (s 153 (s 95 c713.h (s 96 c714.h c715.h)) (s 123 c716.h (s 135 c717.h (s 87 c718.h c719.h))))))) (s 91 c720.h (s 86 c721.h (s 136 c722.h c723.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 121 (s 98 u0 (s 122 u1 (s 86 u2 (s 90 u3 u4)))) (s 81 (s 125 u5 (s 129 u6 (s 141 u7 u8))) (s 141 (s 89 u9 (s 97 u10 (s 85 u11 u12))) (s 129 (s 91 u13 u14) (s 105 (s 131 u15 u16) (s 93 u17 (s 125 (s 97 u18 u19) (s 97 u20 (s 89 u21 u22)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
