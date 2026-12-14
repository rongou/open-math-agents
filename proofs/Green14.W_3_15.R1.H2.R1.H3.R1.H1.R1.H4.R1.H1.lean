import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x11020000000000000000000000000
private def initB : Nat := 0x200000000000000000000000000e000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
        i.val = 108 ∨ i.val = 112 ∨ i.val = 101 := by decide +kernel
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
      rw [hc_ofNat 101 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 217 := by decide +kernel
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


private def palCh0 : Nat := 0x4daf30b0b72b272f382ca7a2acaea487a12e3566a667333a86479da93b3642968832aa4476a3399c4041618c856b3f698f839b7e8b5b6263a0718e843d3e95a59a5f647948815d557582603c7d898a49809e946a7259935c98377a539f4c92434e5499907c8d4b51784656574552974a584f5091
private def palNc0 : Nat := 0x2c354dabaf333aac67b0a2a14727a9a72eae66a639879ca47136aa4432423b6b88a53f3d48619d763c69a0627960408583419b8fa384758e946a893e5b985f6395497d8a378096598164925d8b9a55867e728252534c5c99784e939e7c437a9f8d5751548c45584f464b56904a975091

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
private def c0 : Box (0x80040a0011020000080000000000000000000, 0x200000000000000000000000000e000000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x2a9375538f93775bd43e7a4b9ff971b781f72ae99f944df86933a74348e34b9f8a74980db9c29d264ce56d8fd0bf91f3a4b4d11b63bc9cccf1a8dbb70552d29e8d36c949c36f0f970fe35a26853a2e1275d15c9e2989a6a3e9aa28846da6d29ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x80040a0011020200000000000000000000000, 0x200000000000000000000000000e000000080000000000000000000) :=
  ⟨k 4 5 3 4 9 0x163d052845d427572bc23e1a340eb5a3377e924c77e583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x80040a0011020008000000000000000000000, 0x200000000000000000000000000e000200080000000000000000000) :=
  ⟨k 4 6 2 4 14 0x46dca74dce763d5ee0329e8168b727e5b74b902ddd8e65dafa421f94e03ad00bf1a14c96b539ef6dbe32ec9b2827a9a8dc982050def70e4730cdc9aab904b3e7835cea3724bf31a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x80040a0011020000000000000000000000000, 0x200000000000000000000000000e000208080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2f3e7acdd1e335f001f48f64bd2ffc338bf76ed7b2796ecd541647b34a3aa219a3346cb6f3a5fb47158960aeface792648ec852476ef6494f39a6db5a8412d96c57336cfecc3752f86c371bd15e8d54e6dcff16e93ae75986e7cd1f960ccf371dd6e94ebb9339487ea739ae080d2410fdd980c77b0cc4e27cc76edce68ef529d73b1d824c769566cb0551e8d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x8000c0a0011020000000000000000000000000, 0x200000000000000000800000000e000000000000000000000000000) :=
  ⟨k 4 5 2 3 8 0xfcd1da6853cc817db68929c534df4da7c0859b2d024a657a4d26ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0xc0a0011020000000000000000000000000, 0x200000000000000008800000000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xaae71127ece97f206767dda62d2e6969392ed7be5ee975db2fdd00a46935e9e2f4abebd72e725d8d57cbeedb2da683406dd6f36dd31a7442cc06a34523ec8335232a9ec19da6833b263cf33bdef6d97c0b4a5ed1a337cca9ccacb65936692a3779d2e5cc7923edb638b9ca17e9306795d5f7483796d72797db345b2f81ef435eae6c6670b3702b2683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x10040a0011020000000000000000000000000, 0x200000000000000000800800000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd1a89367cbe78a8ac37c123d1d0827eaa4fe71cd4f867d1c522e0ecb1c9f777ed93c6cb95df38c4b471b7cf062d375a33f33b2d65b83718e54be19e6f263f1e3331622c775a397c3ebd78a38e46d0161b76acf8512c67e43a1c528ce6957681f7aca9605e9d66f0ce693301b832b6511d69c0d36e1c0ea34d54605913f01b26493610d36c0e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x400040a0011020200000000000000000000000, 0x200000000000000000900800000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x394bbe9df6ccda3e0f2e0415e271b89a3425e33bce6df2e35bed4a6f4c7284e26a528e937062cd66d8ff6ba6da2e9b759f93e1a94d651d19b5c680580f95186cd560beed03a516b044b218e66b8d2509903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x400040a0011020000000000000000000000000, 0x200000000000000000900800000e000200000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcb29938d344a9315862cd8196686a31cc9ca8678d2f2a4e16f3032cf962514a3ca7ea14abccd06a9c69a92b9fa74f6ab4d268162ba4349a5964605e8fd30aa781ad3b9a07a9f8661b8555e1d73b7d8e49967f5838d48de6c9f4253067a7a6e9ff394f4bb60c3703d20e44b51c2b596dc1fad70de98233d965ae53c82666aa7468f2302ed7876ce153c807462ab4d578783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x40a0011020000000000000000000000000, 0x200000000000000004900800000e000000000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x69b279b26f74a9e8807db7b6a8c0f8c01e78f085ae14607967cb250b73f1e65ccb6f2f2d8ee5803a2ff2ecd2c0becdaf54704a223d4749be819ea8d7c986ee9db386bb68516035585a0b2cc99f05536ef4e16e9f4904b202c0690e8879953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x5080011030000000000000000000000000, 0x200000000000000000000002000e000000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0xe9aa7881e58e6e69d91bcce1481c7d48531ce161bd0e67acd46db61bd045028efaccc7b2c53f3332eeba71f6ee6421d23b914baa4375586f7534e268af16334f9c0d4995756f4aeec555be2aebc4ad365b6594954c922287ccc491e07a5268d6cf98a4793cb2c94f4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x50800110a0000100000000000000000000, 0x200000000000000000000002000e010000000000000000000000000) :=
  ⟨k 4 3 2 3 4 0x216f33069976b74a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x5080011020000300000000000000000000, 0x200000000000000000000002000e090000000000000000000000000) :=
  ⟨k 4 5 2 3 11 0x1e928fcb1bb8a7ebd212732d7ca8b90e91bfa689fe543b5fe6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x5080011020200100000000000000000000, 0x200000000000000000000002000e090000200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5340e4bd55cbd6845dae331cb972ad33e41c01ed395b75c78110d31fa9e1c019b0870b543d593⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x5080011020000100000000000000000000, 0x200000000000000000000002000e090200200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x352336c1f399230241c8ba67db0c0d45086b736da0a245a66ccae640e599a81d69a5a656a15be47a92a0e7792ae19cd027f58adb096dbff10e5a68a60db325de2072aea9836df737dd48c68371ae657c530668a4c85a03787541addfb75e3f99a624e63b7c79914e076a298e71441b8cde6eb79222e86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x5080011020800000000000000000000000, 0x200000000000000000000002000e010000100000000000000000000) :=
  ⟨k 4 7 3 5 11 0x218afb9860d78cb1715a2fc434c49c8fd6ade737871df16f10931aea5c2db678922d7b4847393e14bfface06c326834dbbe2d96fa372bccd08e6a5823c324b7358e70f95bfcc9638a6a3c49bb1cc5b6259c9db990d2a91137a9e494d4beb75b624ea514cb56f91e5d5364ecd30d6b1ce59d66d71574c3250c7779d4d8ba59d8d47b921a49267635e40eb36cb3af34663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x5080011220000000000000000000000000, 0x200000000000000000000002000e010800100000000000000000000) :=
  ⟨k 4 6 2 5 11 0xc4c2dfdba98e637da2fc424c69bd24daa0cd223e2667b911f07b7598e72ced7a3dd620f758837b26d2cec6639180dba82f8b770e6a34ce95f14e80a807b64ce06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x5080011020002000000000000000000000, 0x200000000000000000000002000e210800100000000000000000000) :=
  ⟨k 4 7 2 4 12 0xa5b6db239270e453b5a1dec6813d66314f530dcd360d7260a5349bd68d21c7332c1389d8db7403a5a94ccb49b955402f8372b8a19c052d49b661bc065b0de01566b405d6a3496e57a351e3634f6f53000815537264b696f0c53ba31aed6cf2b6986d899bd9ef7b4c9f53c7cb9a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x5080011020000000000000000000000000, 0x200000000000000000000002000e210802100000000000000000000) :=
  ⟨k 4 7 3 5 11 0x6ba676e32798651b629c6d0247399acde66ed66391fedb9d04938731be937f3c380bc3bcc0ca6d0f123f46a3c68badaa706d9c267c2a375b27e53d60ef06983a4e092399a4dc028bc8d70cc6f9a8d27b2506a7c2de6077e1b0dd499968a63de3cd21b0c75b95f5fb27871ba9b1cb1c8d79d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x44080411020000000000000000000000000, 0x200000000000000000000102000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x68d75bc4ca3ab436053e1b89f38fa00a6eddae15de6c9714dd69d78063b1fa7842dfe679e24d377fdcd52900c31d4da3ce943bda536c7b16994f4a6ed75a60ccf26ce0623c4e8f2ebee7121c7fd69d7820d633d934acf3476581b71298a446cd38d75f01a1440a5a51c6836e6e9c1998ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x1004080411020000000000000000000000000, 0x200000000000000000004102000e000000000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x6a7469b7d1b85badc94f1c8cd35c762c8298142d939adf05927a2de6eb73165e2dd61845a1a8c07e9fee248ae0b65e24a68f6c431c7e131798ccbece26eb59e29eb14764eb6b5f69b7fd8c19eb20c22bd73628d69f64b379beacf7d91ca8c1345d0c0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x4280411020000000000000000000000000, 0x200000000000000000104102000e000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4cd1e534cb4aa26351bada2726e6cd1209a3db923adbe4c2fc560346191ad3dc9b78af17b663bb8da929e2686bad2af893a2e1473bbf446038569a8ea69ed239244b80c57415744e86aab71cbef02b1e70a9380bc36ef359853dcd9e111798ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x8004080411220000000000000000000000000, 0x200000000000000000104122000e000000000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x22c1ce9e911a28266b99e2bb2f13b234db07a2f33bb62bb881a53454dba7910330a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x8004080411021000000000000000000000000, 0x200000000000000000104122000e200000000000000000000000000) :=
  ⟨k 4 5 2 3 11 0x84cad0aa2facc8dded0af441e3d3bdbacba5171e4b306f1b54f44032aeeb72ceb2898f2cb6a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x8004080411020000000000000000000000000, 0x200000000000000000104122000e201000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x6e4cf02d36b04e8eb72ae8822ef6c911546dabb9b89fb4c53b4ed93b1d6d8551b15f4753e023452622bd70a723067e93e29f644658dcdb37dc4e8de8b01dedc6d1b78e1c53f99e8dba29e719c68a65c568f498ecb85366f256ff2f6dd745b8dbe618e075328ed9f0b15c24466582d97204c8db15a302c1048774b5c9ef38744a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x4080411020000000000000000000000000, 0x200000000000000000904122000e000000000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x7a4d951829f7cade21938db45ea300e16f8d019e4d80b40062375ab4c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x2000008c080011020000000000000000000000000, 0x200000000000000000000102040e000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xac80361673baf2afb65dadd74d1b2ff13c9a0ccc775dcef9b78ab75d355f3c0bc1fc654b91853f503e20b74f1c1853a8df28100e205b1bcd46e4fde9c494e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x8c080011020000000000000000000000000, 0x200000000000002000000102040e000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x60f776ed3f3ee7e391ee392a0a73ced6bb9336bd5f6b71b2a6d770bf138ded7b9df9653dc5a71bb2daf79d06fe4d69b33f1b5bafffe5e56e512dbaf2595e4e89f8df23324fa8d8cde249f6b81603fc9b389f5f8db5c35c40b599bb42b6bf92e77e582d9201bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x84080011220000000000000000000000000, 0x200000000000000000000902040e000000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2537ff8251e93629bde8d123820634d26d924dcaff36500ab32e32735eb9b38f827646305322666945452bd94df2e19d0dcbf72c938fd96564c0e60ca198d06fc0c797d1e7ad7ac08d96ba06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x84080011030000000000000000000000000, 0x200000000000000000000902040e200000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xb416eb385f2fb340b29af4c0695ee26ef2a6a5359a91c71342ba520795d675be8d34daa98322bde3789b53713a94f59a91c7998195795d83ded3e66d7ad48e33c98f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x84080011020800000000000000000000000, 0x200000000000000000000902040e210000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x2d05b294e8b84e8debd674ff79b394a2a940a3f03668f0397e12fc98240eca94de9e572b42f91b4780fcbe640fa47a7c59e6a3f2b4005e259583c35555bfdded2e60f977a858045b19a2fbbcd95774b89694cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x84480011020000000000000000000000000, 0x200000000000000000000902040e210800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x3c6fde00d933416db385e98268b365c7609f403abeef3f5a8fa53cad46bedfbcb973bd00a75f79ba6cfb5b91be0a2c06ca94cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x84080011020000000000000000000000000, 0x200000000000000000000942040e210800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2f255035ebfd719d2e33b5e099aaad1c4b5abffd672ffac06c13a2e3353746bd5c6f494779fac8ba3dda9bacce37459802cdb73dc3c14ccb769d7859e7f3499e3355b8feb28f01e6ddaef471f32fac1de0b386d5465cfa7a60595e64e6933023662305badc069566b526e33fa49af4f2b05b4557d01b444cc16ef3cac17ae559d3ccfd6b701b4445f1ce56f2b05ebb248b2ac4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x100000000000004280011020000800000000000000000000, 0x200000000000000000008102040e000000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2b264a491eb23154f5276cbcd2d4ae63125b36b6aca6c7733c1baa447d0a314d112b98f88140f4920fc33e89c9a93b2c96ee44b4251b25a2bba9997b9ea18c77b00c28e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x10000000000000c080011020000800000000000000000000, 0x200000000000000000008122040e000000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x16e2f17a46bf1053adbc567f2e49744d1ed6fc8ff52520ab9e61b5280b707751db1da8db4cf3b26f5e5dabdeca34c2b8e78bd96bdda58b32ce24963925b45dc6a2643402cff6c375573d918ddb92d90e7b2e18ad176e62b45e4919aeda2c1baa7ed2c879738d37a650628f06cb595210e42f3ecfa70721970ea3a1a67019603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x100000000000004080011030000800000000000000000000, 0x200000000000000000008922040e000000000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x2fca204d7065a3f9236f95ce08a3df03e36f86809e6d386769c18ef52bef2bbd6746638055a2c7148f4e785a0a36c998f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x100000000000004080011020002800000000000000000000, 0x200000000000000000008922040e010000000000000000000000000) :=
  ⟨k 4 3 2 4 3 0x2320cf0ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x100000000000004480011020000800000000000000000000, 0x200000000000000000008922040e010002000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x7aed0f949c3fd1d28437a9c1200a81d2945a0dd3f782d8599c25c7590678ceb34780cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x100000000000004080011020000800000000000000000000, 0x200000000000000000008962040e010002000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x39abb74e4ce5697e9e157c58f2c8520128963badb4b5076b519ebfafd695137b1ee0e18357943bd187e86a33ce962a87e5fee2438cf5a3a8ed8ff4b0e8cfa6256b5450d794592d82603e1aa7b6566b3d4e01cde3a8df6d168335a03590b44f4deb15c3d254b4a18e2d95154ee219b2d7ae03068cb1a29fadb8638055833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x40000000004080011030000800000000000000000000, 0x200000010000000000008102040e000000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x3552e50ae0d1312617f1527f9b40f11f0876519c9734e3016a4a9968be0033e23399bf5c4a06a4e36f574a577b2ea57527057d678bd1e2dbed8b4af4f3bae36a9e29cbef2a9d668663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x40000000004080011020002800000000000000000000, 0x200000010000000000008102040e010000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2d271f8af6c4a5cd8a29e0b486af7ea45394bb371a9304860dcad26a5f7233d522511988740bc5219c038d997eacb549b2c5345b031a51d8da2f6354b72fc463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x40000000004080011020800800000000000000000000, 0x200000010000000000008102040e010002000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1598affdcb2e30ea43dfcdac952db971bb56521daf2810c6baddc2f4a624c12dc52c1b0de060da18d387abd08a6a3b1ad9018d19519d4fd6b9ec6d8d460946373808a0b67bf959f4a8063bba4f13aa663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x40000000004480011020000800000000000000000000, 0x200000010000000000008102040e010802000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x6a4abd681ee858ecf402ddae42467340be0e66d534b87fb51bc052f828bd492dfe66b6efca826536440e8933a5c0daa6bcc96c8b1b75b5ef519f696f76b9001ef32b7cd101f860b6019e2894f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x40000000004080011020000800000000000000000000, 0x200000010000000000008142040e010802000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x59b649e169976aa4cc18d23f687cd64b026c2dea66b7048fe7f5828d69fa691e4cef2cdc6719f860b14a18a6eb51aaed7bbf8a0992d23aafb72a7668c4be96abce8b25a34e2d2d5548abaf8688385aa421f2a9ca77d3f1bf4a5d79c2d1afa891de78b8ebca013498e4c198ea9f0daa5f652e6b022ba8f1c1aa331bf2c6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x4280011020000800000000000000000000, 0x200000010004000000008102040e000000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xe5d63d7551ee82a9dedbaf8f74163d1a42c8036ac4a4d30fccdaae5fb71aedfac2c67d962b6403b736551a5016d9035277b5eb82a87388b2baef17126021a364c0679e28c90cf3c5a4ec954eb6d475c981c98946ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0xc080011020000800000000000000000000, 0x200000010004000000008122040e000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xbcede1c050210eeb93c165005b66655b4268d2c871b43c646814da69e749c0caed3a35c2bb24cb2ba8da975bdb2655708698ffb30b42b956cf38dbae7a4c5459c052751daef2b477ba5c985bbb7dca678f4e16853560c736cec6d6fe8b01a5bda2ed3836cdb301d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x8004080011020000800000000000000000000, 0x200000010004000000008922040e000000000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x434e6837fafd35de06c3099e3307ec5e6c35aa5d77d264b54b462986e040a3bf8659f61843b35b81dc6e7ccc76ecf153d49a3b5aecc3d177b74fa202603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x4080011020000800000000000000000000, 0x200000010004000000808922040e000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x82d6629f44cadea1072f19bc5a960cf289d8ed550e0f178b646a3386656aa6ce01330529e9be40462960a9391b00999a83699494863bdad1bd35539b23a249a6b445251a9016d160329b0db28b11fada2f8b54ea4d192da2ecb02cd593658c77b42cf32f5cb95f102d7bdf345d4b2b0660b5cf2046caf5d2997b570009b2d73736cf2f41c5022b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x40000040004080011020000010000000000000000000, 0x200000000000000000008102040e000000800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x58db57e28fd37b4b954fd399426392e6a3c499615b2f6da8ce4d26956033dc4d37c9334a3578378b0eee0d7071b59b55cd419a8c69e25443703b938976a5334c3777c4cc59198bc38797225179f3009a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x40000000004480011020000010000000000000000000, 0x200000000000000004008102040e000000800000000000000000000) :=
  ⟨k 4 6 3 4 14 0x18bf4546b2dd79e98af051667877b71758bcf13a258bc32e817eed7a2b7445eed41cd30190d8787a359bbedfacab3e7eb83787f79b0a8998b3166f07b233907549a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x40000000004080011020000010000000000000000000, 0x200000000000000004008142040e000000800000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2a928816f9c75184d8278bc43da5bfaa902bdf7658835e7334cf27c7019ccb868aa371d53e53afa4a208599ae94e25041868d9d8d8ce97f25274925ae331a8aa715c28d7b62f74a097d284c350acaf3a8e8f7e8bcb33186d65a1a8c19a67e88ba24e92aa55d5399f15cd21fc2af3b9b77955e9996a4c87be9d3af3a03352998ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x40004080011020000010000000000000000000, 0x200000000004000000008102040e000000800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1e9bc9d7c4eb9c6d1c0e176f5c841855aa8150c996341be8e19b2d93fa60ea35db45b2d1107529e8c5825c2da68b424131cd5786fea07a180d03e801c87ea45f9a633e1b0309a35fa4998b039c6d16c5ffe5a2726ca9976744f4d36a9725a34d92e4e6814c36a97c1a34c0b1ab1ad34b7e41949f1613529813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0xc080011020000010000000000000000000, 0x200000000004000004008102040e000000800000000000000000000) :=
  ⟨k 4 6 4 4 13 0xa8101d116e6706eb5902b21a621901498e469853adaaabcb20aff46c8675b409de4398120eb317c886f590261c0af8b64f8bc4cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x4080011020000010000000000000000000, 0x200000000004000004008902040e000000800000000000000000000) :=
  ⟨k 4 7 3 4 13 0x5674eaa27d170459b04d25115a640b9f0489687311c30df32259176007309b80836a68a8992d0a68325a638b99a036ef6e1dbe26b9d125013a32aecba9a75d1ae60374657a345a24ccd9a673b8942c2eb0ab4005c8bb34901cc06993e6090e1334a02d826d5de4d519458f75ce75e88098710f0b335f2bcc8fb1dd0d02f0d1753409a36e02af38502f03e887751b054a655833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x4080011030000000000000000000000000, 0x200000000000000000008102040e000000810000000000000000000) :=
  ⟨k 4 5 3 4 9 0x217d824c0a799a04e5c36cd007ebbcf99b57144dfeea7c063⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x4080011020004000000000000000000000, 0x200000000000000000008102040e010000810000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6e6ce59cae5234c799c50a361dd26c0cc6d50a3f836c6c904f33cac19c39b4399d319a0dfd360b9f5745348338668b50e7cc5904059693312e86981e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x4080011020000004000000000000000000, 0x200000000000000000008102040e010004810000000000000000000) :=
  ⟨k 4 6 3 5 11 0x266ccdea7ccdbff6f00238f46bdf8a4cc19fdf8f1e4c06edcef257a4e8b2732de674fd28a0c13d8a977b8d9a795c7e50986e57b79e0ed15d9d53ace9f0413⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x4080011020000000000000000000000000, 0x200000000000000000008102040e010004814000000000000000000) :=
  ⟨k 4 7 4 5 16 0xa5be981897e9a35daa8fbab4c0fc9c614d999b47fd1d08360ef4b445328eda6d60f14c2b74f910e14f1b959041beddb8031a70be4b35eb7198d73e2ff7848931a631b81b296ae36d531af435ef71bb391c2d0be169c673b5694c17394742b85acbfcc69b26a6ff71238dabc1da64f69c1db3c546c530228d8afecdcc8c0847b7c946e16da762bd70e37a4e339b074bfa6c0cda31ad9a4e4674ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x1000080411020008004000000000000000000, 0x200000000000000000000400000e000000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x5db6bfb201f1919feecde4e698437ebeb67bb60d6dd64f6c6234b149cd3086c97d6cf76c1add373a767da6e33fb640ee6b9d79c454adedf24ec56325b39934e6a34c3fb7b2dde130c3f2471a6d52ec7a25d97648abf25d959b9a6ef36f34e8836a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x80411020008004000000000000000000, 0x200000000000000000100400000e000000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x465a8cb852adb2c6a344719b5a2348a59ba8533e75b626d8d62e26f4d62c436b36d835ba677cb19e56be9000cf56b94e83e333cf1f259930272b48f7a59f57a47f57b38f3c68830a9b288eaf67d8bc469319ef130419f16efb557a83de5af5a582e6d9e273ad00e99b1f52738cb9e72d59ed30c4dec74ce6b69aa34d6b8e99ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x80411020004004000000000000000000, 0x200000000000000000000400000e000008000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x248319bc27f3e7f33766e3628dc85adc66732b9bb3c67906f0b11d319ef336acb824ad92fbc8afa6c5187e86d73719e4f875e8fd2499aff3ccefb7a59bd9fc20fd254c999a74cfb5ba385ec99edc726c44ca5a4bd5e2bd167b19dc3cceeb45ae462438321688db3d8cfcb6f3381ad384c2639ad2f3a019b8db2ce9bb6f261b71bad0db24419d6234280eb7dd743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x80411020800004000000000000000000, 0x200000000000000000000400000e00000c000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x22cb633a5cc9159e6c4d78c852b9c8d66805e25604f11115c99d4d3e15e4ceca0d1225c43d6437abbbf5058ef8b71b673e153d1e286deae7493fb009b2ed6f3cb4743abe8b359b0042d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x80411020002004000000000000000000, 0x200000000000000000000400000e00080c000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x20d4cf8ae687fa0dbd5c36f140fd56b41b0cc3689724badc6ef3460914eddf5c727bb4736a6b8e4f8a29a8d6e7231db24e24ac16e57010a4d351a15c59e40a13a157db857c31c9d9f6fb69792665a4d4e53043e359ea269936e712931604dd49772e4f8b49c6659c64c9db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x80411020010004000000000000000000, 0x200000000000000000000400000e00080e000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x18de285a5b8b205e66d178a7b5fafa8cec86e73d8ccce9b577910d33408efa299c699a77d2e77f61d366763d9a4b8ab573cf09a05ddf186f3f38cddd9b8ef28b7c7d5de486e71c9f14cd05bd5dabeadac94c6ff338d8a05ee809e939b2d02eb5f5b8e669d3a1bbf696c57a1f7ad699fbecfd44df39ecd9af1481c1188461b4c93989a4184ac7e5fb373a94069b3d8ceea30881ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x80411020000004000000000000000000, 0x200000000000000000000400000e00081e000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x7583da5ef5e7436a330de6f03d4e705babcf2c46eceebbcb6c9e2d22e880a63c7ac5ba69a999977979a6198f34e996a358f3210dd33a53a9480deba1ce4e94357823cba1ad79cdb075b0deae07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x1000080411020004000000000000000000000, 0x200000000000000000000400000e000000004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2d6c5eb40bff389ca70912c1893747c2cfa2429b77d170a27f9ebcc963fe6936fba45d5c3377dbbf68b9ed0a637dd6e65e08ca7565829d88a6a364b9cde7feace15a0d85b6362e0651d04f9f03af3adad16cf2783371a2a0981c2d97c2bf8e29d970870e9a920d71aa474d8b3da49dae49cc3567c6834636c5d9775879f1c532aedb6e1bacc2b719edb2c7b54fd6e45d88e743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x80411020004000000000000000000000, 0x200000000000000000100400000e000000004000000000000000000) :=
  ⟨k 4 7 4 5 13 0xb2ee2d13d96b72a7b35ef738f391b44022a58f192c28588b45a229d27ca1ac40b64b2a74b6cb05117c6343057f9d8cab6cbcd2cf53fe54d92ec7e377dce4afb8ef8c469e7f975e883cc2a86d8e6bc4d9c18735668c6ba744d1fd65b696fb09b8e64645630da5f84725e8d3ae069b4abacdf3cd0570adb359dae27b8d0e62340eb5d0d95eb9109e4af7c8e0664e947ba0d92dd5e82a862ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x280411020000100000000000000000000, 0x200000000000000000000400000e000004004000000000000000000) :=
  ⟨k 4 6 2 5 9 0x235126dc0717136007709b422699695e2dc4f1e14e476c45b69918708b326397bf883bef26b8e5198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x80411020000180000000000000000000, 0x200000000000000000000420000e000004004000000000000000000) :=
  ⟨k 4 7 4 4 11 0x61766bdc659a6b45b5c936a346b6c58a799e676b927de98f35a54d5fa42bf17359cd12ee2b6a4d7ad8bccb7399fd6a35138b54f7ae1d16641995399c97f96cf571ad89297f2f596d3db25f1614fd3fdd180b66a336492ef6ad3c616e33fdd196db1ad96db4f1e3bdf1c964dbb1c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x80411020000100000000000000000000, 0x200000000000000000000420000e000004084000000000000000000) :=
  ⟨k 4 7 3 5 13 0xa36ebe097ad498fccf91eb2fa2f71db222ec3572599064533cf17035c5b1af24d1fc9e1b17246372fa2f60affcce5299b1832299909233ada57d6d925615f2ceb6bd7a3c0b456da3ec683387a32b857af2085b3c64b2c25216c22d957630da411ba6689c90f3b1a3ffa4f37ae0f2ce9525c26296cc419670a5c6ff9d0d1bfdee49a4dbc2d6364bb3e3770b490539a6a34180287f9d1f16efb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x280411020100000000000000000000000, 0x200000000000000000000400000e000004104000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2c89ebcf6f4408ed702cdc6c9ff956744326d5c2d79973ac06e877ee17e525f80f0deddbb8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x20080411020100000000000000000000000, 0x200000000000000000000420000e000004104000000000000000000) :=
  ⟨k 4 3 3 3 4 0x428165f47⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x40080411020100000000000000000000000, 0x200000000000000000002420000e000004104000000000000000000) :=
  ⟨k 4 5 2 4 9 0xb6824acac5fcc09da66bba785d8e39f320cd868939d46c0d8809cd4d3a4fed22dcd24b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x480411020100000000000000000000000, 0x200000000000000000006420000e000004104000000000000000000) :=
  ⟨k 4 6 2 5 10 0x24dfbe4a06e4d22a25373e603b04a64d32a36e3a8c3ee74fae4bc643748e9fbe48e999381c32780dbcc3e4deb2ba2762b38df4907049b18b39a25d8b46654ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x80411020100000000000000000000000, 0x200000000000000000006460000e000004104000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4347f968b3b2f318ace55aedb3b1f435c715e351b2de3b8e5cf670ad336762c09a8d00e7063ad8eec41404d66b1f03faecbb4decef4c7b641f04b47ed3cac2b9ae1b3cd78d4a493e5b0f2d5e71ceaf1bbfd9ceb32e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x100080411020000400000000000000000000, 0x200000000000000000000400000e000104104000000000000000000) :=
  ⟨k 4 6 2 5 10 0x89a8c418abdf128ce4106f32b362979c84663e386dcfe7e356bbbf5079ca8e996de48d7ec9f0e32addc52c5741910178ae49aed867b00b9ad9741be8ce420e9bc73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x100080411020000000000000000000000000, 0x200000000000000000000400000e000104504000000000000000000) :=
  ⟨k 4 7 2 5 11 0x5b5069e1a2f84662805ddf492382a44eff9ab2db9eed6e5cdb4c2b0d03c09d0e2ce371b668eb45d00138e6e384bfe1cfc887f0b71364f26d8d749b5b6e33e0f271f41d2c9615ee40bc738a723450e482aed1e021e685b502d70e70c2d0a29fad0130e45671b8682d7b20eeca800bc08ae49f64a986f0ff2073e015b2599404dd6871cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x100000080411020000000004000000000000000, 0x200000000000000000010400000e000104104000000000000000000) :=
  ⟨k 4 6 3 4 10 0x530ad3713358f325af8ae34a659358db4781b0341f57395a7238c8a58f41fa8562c0e659d39cd0bd06f5104d3bed2717230665356acb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x100000080411020000000000000000000000000, 0x200000000000000000010400000e000104104004000000000000000) :=
  ⟨k 4 7 2 5 11 0x1d924d2467ecc8ad2b8cf60e048bc19238a78b716892371c4d14a0cb6ad2288378ccd5afd44361a83fe6c5a0da58aca6a52923cf3c5671b32e3233d8be29fa7a88bfa7e66efdba8c9d7338a5965346bf15e4a5327917e68f5e543e7ba4385665a0d59a1cc5305d3805f8456c5c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x1000084411020000000000000000000000000, 0x200000000000000010010400000e000104104000000000000000000) :=
  ⟨k 4 6 3 5 11 0xe56b877e08373861f466662aebbe5f09f88a63b5194cf33c14b62c976fccb1e64b4fa986ab78af820dea63e66e4fe2baa29c0d29d24e907ebe16f14571b5968bea860391c2d65b47f9791833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x84411020000000000000000000000000, 0x200000000000000010110400000e000104104000000000000000000) :=
  ⟨k 4 7 3 5 13 0x54766facc553701fae1fed341ecb5c7e9bd4752b8092fc771d92014dd5855fa68b81705b235df02da66c5c93c600d6a5702abed67afb24e744fd52bb1546e6b25d0054716795e678371e6f1ccbf5b45d8b1e7e9d5b15c4d3610baed3b75f4b9f009ab7a60f38b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x80411020000000000000000000000000, 0x200000000000000010010400400e000104104000000000000000000) :=
  ⟨k 4 4 2 5 8 0x41a2368bcdeef9070c8ba815bb88ad8f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x800c4011020000000000000000000000000, 0x200000000000000000000400040e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x6b6cff537498f7cac416a3af4d79a678bcaaa751d2e3d74632e0dd3a763c0a066a55c4e2d66ab200f3b2dd34703ab7bda0a031e7a5d33a577480e4b077995833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x880c0011020000000000000000000000000, 0x200000000000000000000400440e000000000000000000000000000) :=
  ⟨k 4 2 2 3 2 0x5a7cf⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x800c0011020004000000000000000000000, 0x200000000000000000000c00440e000000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x8a65d14cb9168a2c01bc0c98334532e0916729565ae563936744ef3a6c63e488b119ed83b1f14b2c15a6d1cc0b3dc8770651e03298cc9ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x800c0011020100000000000000000000000, 0x200000000000000000000c00440e000004000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x393da7b78991e0b7c4951325fbcaa99b567b4580cd86dde024a0b77dbc79d78cc950cc9ad3a8eb0d3e78c9e64e26d3761b51b3e727968be064c8b01eedb2e8968cd722c94c351316e4a348064f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x40000800c0011020000000000000000000000000, 0x200000000000000000000c00440e000104000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4661a1828f3dbc36af327c843bf0326c7ad381ae7c383349b07b2c94630776879916f04cc8b78250e4b649f7e392d6ea2d19a4df3ce8e368fe08ccf6c9f8032871932f75cd361a7421a1cf824d2dfd16c7ca4f834c6bb8ef26ef7c4c78d52e373e70481da5ce648a1c1a78311834dd38dc35ad4e0c9acd6e403e727c5e89d86ad7327c34406e1e3262c06663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x800c0011020000000000000000000000000, 0x200000000000000400000c00440e000104000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x2d36358f1a327991a02166437eff0b4161f33dbc784e84a74a2791a64c768b306663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x10c0011020000000000000000000000000, 0x200000000000000000008400040e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xd6ab792c1a37c5732fc98e94c9f92ae8988d0699763ed83360e34c79908ce682d1a3270431917e9aa7df8368b9edaa4b3221acf68dff906e7b62bfacc6a3b2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x2c0011020000800000000000000000000, 0x200000000000000000008500040e000000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x35a153dff289df69fce6edb36bba2754df9f5e0d9ee55828ed0e485ee0b2178e3aa729aaf8ab7c21b311c66ab85f899fabf1059c5614ed44ee9e26aed3c43aec941e6c9aad77fb5e984cc9ee5ebfd1dfd36d275de6d56d277bb3c27ab42bd6ee9bc585603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0xd0011020000800000000000000000000, 0x200000000000000000008520040e000000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2c7a071da2782017a8ed162cf320723f8b0636c97f7f6da8c14c5bd53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0xc0011028000800000000000000000000, 0x200000000000000000008521040e000000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x3b6ef05771b45ceaebac34eb23c064a27cae06b9e438d11a50cb133b288d8b0a62ccf30de6e4fa2193c5a04c36c7e073200d0ae07fe7f5c03e709fbf2b89c6e5e2cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0xc0011020000800000000000000000000, 0x200000000000000000008521040e008000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5640b4e2ddd5f9b54558df496646e4d158b4a553ada633245c244e14f06856a2d3034c8298296407290a6e4e06d573cbf36ad660de1c93852a3e7f594d558e7b4590a42a8ce6f0dc620e685fc56581783f4d179ef55fefe9b44aae053de09e90acb749703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x100000000c0011020000000200000000000000000, 0x200000000000000000008500040e000000800000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1e97a057aafc583706f8dd416a9fd704ec6993102d2ef4bfcfd3cce8bd34524c29f8d061770afc9938308b31fcdfe76419e0a211c0d3cd30b992c965116a3166936cfff782d57003c0271703400b30ac6690d02faf8aefa478f029e32cbad0a659a6603de1f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x100000000c0011020000000004000000000000000, 0x200000000000000000008500040e000000800200000000000000000) :=
  ⟨k 4 7 2 4 15 0x306b64fbf8e141ba50c7fb7420d0aea3f99e540c6d06857b8dda6898258f16c15c5ba642b9a6d9823a42b819652863a9b71936dc69a6600775c642f3c851f384872898b07dbb1e0b609a34a76c81b4cacd5332da8b7b35cc62d1ae837319f38208c09a0d949108ed91970604e0cd28eb616d9662d46359e7c6f37b2df658b1c857e2ee3a47b5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x100000000c0011020000000000000000000000000, 0x200000000000000000008500040e000000800204000000000000000) :=
  ⟨k 4 7 3 5 11 0xe54a3ad16e4b04c8b6cd2fd7ce4108bf4805a56609f2a0d9183059853319e60e0c36e2599900c123c815174da5ba6981316729a3eca09fa75bb648b967ded9a26047cc47836972bea09dd7489d68dff414e987ccd685769a45f3609497942cd468a67fbc1aa6cd965d7e680079c58b2eb0505ccc9362d2804c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x8000000000c0011020000000200000000000000000, 0x200000000000001000008500040e000000800000000000000000000) :=
  ⟨k 4 7 2 4 14 0xb55fc3f29416a9fd72b6b6cad2e7179554c16dd78c2bc1bf53cca68de75fce79922592fa4bd28d5d95d78c1fabddeb4e10e1d75a013326c346fa1a04e3325997acc9ff5e6706562ced7cb837b3ec4d1ac4b05a2c320d07374f4d9660b4c981301da568000b811f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x8000000000c0011020000000000000000000000000, 0x200000000000001000008500040e000000800200000000000000000) :=
  ⟨k 4 7 3 5 12 0x336abe849a17c2b16d599d0d5032c9b78268f063fad927780765529428b4c6b41b6922ccbb0dfac0565460d91cf015a1930a775ea71975de2c8fb5a6665e5264faf53c7c8df19f246ad732614c169973e00c1aa0f3650a85a6f44c59ed2cbb38260c692995813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0xc0011020000000000000000000000000, 0x200000000000081000008500040e000000800000000000000000000) :=
  ⟨k 4 7 4 4 12 0x217af779f2569d72b42f9e5530612c17a2a4f1f3caa67403419a8167f96bc86833d4c174bdaf063f349a936b7765a7954feb1cfd1102d8267c1e609a8ef14b2a3a14ec7ab40202e1c22d40b3e5fa0aed6c68133e603b2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x100080011060002004000000000000000000, 0x200000000000000000000404040e000000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x36986438e7c617c8fbd4c09aadd6ab0072336cb80726c525f11536555bbeb9254922dc9f12d67b4abab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x100080011060000004000000000000000000, 0x200000000000000000000404040e000002000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x1b9eaf3902f72bcc132514e72fccd307120495efcb66ecdd26e5c0bd6de2aa64c5aedba447de49c45b607e5a3066695bf1746f53cb04ad68dafab65adc13e1467fe5cd06da1833f488d81c244b3a6a34dabdcc31a89caf73943cd6d78a0b6a8b5926878bd5ba66b71b24b8a0d3e61a6bacd92625acd2a60d9ae07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x100080011060000180000000000000000000, 0x200000000000000000000404040e000000004000000000000000000) :=
  ⟨k 4 7 2 5 14 0x49d1a3a64f63d79b70abb45dc7d34a819fa3a8ed7bfdfabeb792bbe78b7ea43f637714325ec9e54e29ddf64fa20d6e16af18f9213381f26b77e9155115c7192245aa1b70249654edba0df85978a28a19cd36f35cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x100080011060000080000000000000000000, 0x200000000000000000000404040e000000104000000000000000000) :=
  ⟨k 4 6 3 5 10 0x6e516898ffe645d72e5b5c67356f39b35b9cc367356f73b735276963db874c5ac788d527458b754835acbf0d6a868339278971a7c3af1454f46c57761316b3db25c1bde4e9d0c3ba09a4bb1734a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x100080011060000000200000000000000000, 0x200000000000000000000404040e000000084000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa4dcd926e34e945acd0e6c7991a69bf57e639d793376f3a745232483339b090273443669d6f772bce4eaff5f0d02f744a57b3a72377e813fbe9e74e1d2dd5b6410ff0d38dc5009dd4d5162375a87ebf7689fc3afdaf73b99673509d0830660f5e73747799aee846535dffea833a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x100080011068000000000000000000000000, 0x200000000000000000000404040e000000084200000000000000000) :=
  ⟨k 4 7 3 5 14 0x59aa49263e7c2648c5e0d8bf13a665953454573833464b7cb9afd68bffe947d5306987cd347338ce779a71bcbc4b832c76d178eea48a37325324935ad948b479c97abcf842817acc4917e4f18ed1365925c618ec9779bc1b27fe48b6acd6b59b24f2122a78b5ce253461be5cd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x100080011060000000000000000000000000, 0x200000000000000000000404040e008000084200000000000000000) :=
  ⟨k 4 7 3 4 10 0x44d8e4cda2d66873c46fe618abe658fd1d5f0c1823626c6dea7e7fa747c3ab3499351b4d13f3263b9a2289482a62b27824a935fcc76e664b9a7b588d31da722d88e96ff041572dbb4abfdca69a74a7ee3526b5c662b867334a88cd734eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x80180011060000000000000000000000000, 0x200000000000000000010404040e000000000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x2327b78f5664a4795fd59cda6fe7ade956d5aaf863dabd3e922e99c580df6f1553⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x1a0011060000000000000000000000000, 0x200000000000000000018404040e000000000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x441ba874eb387e74222de0a0c9d2eb1e6b112a8f2b221ac73c75183⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x1180011060000000000000000000000000, 0x200000000000000000018406040e000000000000000000000000000) :=
  ⟨k 4 5 2 3 10 0x4672f13b2776d17cbc88475b72ff9a41b2f2202ee9158300992d96cbfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x180011060000000000000000000000000, 0x200000000000000000018506040e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3bf7c0b08f837c10d16684caecfa27f289c0980cc853542ae0ed205ddf071410d5107718356624d5700cd23e5f2c066d4eb72fadbc580e538288d50a27ce79c59234c983321b804ee006ace06dd3a19ed25b54dd25786d84b1724caf66f1604d86b1e2adcf8f8cb128caf58358ed03dce0ce3f46d970699fded5e0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x80011060004100000000000000000000, 0x200000000000000000010414040e000000000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x77e9928b91267c3bffaa4b77e8f0eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x80011060006000000000000000000000, 0x200000000000000000010414040e000000100000000000000000000) :=
  ⟨k 4 5 2 4 8 0x499c66c0eb7b944469baeaeb7910b365adc92f064c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x80011060004000000000000000000000, 0x200000000000000000010414040e000002100000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1926136cb3fcf8c99f974bbef2bada671a653ad75a453ce4b2a70348f7e6094766b16491291f95bcd2bcc88a03c0d6691ec0ac525d59c708f13e906cad0654ff287318368a47e7d5f8db5966b36798a76859d5329a7b53825d2f9671f9204d91eed1aea591f0a7deea8e71f924864a9764d668725afb68eacd663ce72a58b46bbbf549f8df82ccaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x80011060000100000000000000000000, 0x200000000000000000010414040e000004000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1f9c2f4a2ccae73518ea4f8559b0d9246f79a1cde09565d7290004e06b1e65e0739f39f3a26436afaaccf6d51d709ab24b966d5b660ff9cafac8bd3990615e84caddf64a21fa2eeb40b8ac531764cacd6c531e459934cd1fd59f0a988d1da54bcd8a55b99777eab72a1b33e6d394ab706ff9164f0065b4a94c367947340bb0dc6dc3c1916436e8cf2cf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x80011060000004000000000000000000, 0x200000000000000000010414040e000004100000000000000000000) :=
  ⟨k 4 7 2 5 12 0xfb67325f14e67325f12d633466ea4c9da8b392e53c5c57c93a71f00d43934fbf8e19d71b7aba1e693b824e9f1fab658cb9c4a99dab9cd78733749a33a6dc09aeff3e69e060cc46f1ee8522ce323400c992d438d75715916e378f74c34e3e3422c79393be86ab393c6bf4cf7327e659c70a9d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x80011060000000000000000000000000, 0x200000000000000000010414040e000004104000000000000000000) :=
  ⟨k 4 7 4 5 13 0x376a1f2992dc323af94cbbbe84e8dcc00cf8bcc830a9bab50258b6536fa9dbce8c9b5f54819cdfbce9543a0e7692af8366be1da48680d94c359623bf00b8b3075bff76e403e6b5c28de27dacd31fa387995afab14b883bad89bf5a720230c9c4dc2ff49c167d515a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x280011024004000000000000000000000, 0x200000000000000000000404040e040000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x329d1168defc52d966ba5a9465dab10ce02d62a8e26c6458d0a9ca6cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x90011024004000000000000000000000, 0x200000000000000000000424040e040000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2735434f5e7492ea4acc532ddc68734ef5fe71e617acd34ef9ea51cc537fbebcf15ca7af52f388f1696682cea9c978ba0593409413454d488b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x80011024004000000000000000000000, 0x200000000000000000000425040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xcc88deae3c54e78eecca6f5e26c33c846c5655a2c6d2ae13d7a978eb9c5136f5fb4758963b5f8745b42b1a4942729d9f4cb8f15e4a425a0cd29b7ab2ccd7892a6eaeafcca87cfe62362fda867a311bc72a23e6866bb7ea72d7ae55c79adc6957d2139d24b12c66bb719bc391b3cca7c344b41be6c40df137b8d92e5692641f5659b157d9bf2bdaeb3179d0a9acd12739da3af4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x40080084011020004000000000000000000000, 0x200000000000000000000404040e044000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x18e834d1e069ecbc44be6e8e16b9a8de1b8d46eb02b890e98b2195be4cd539f87a7d602e7536efa000a870300d0f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x80084011020004000000000000000000000, 0x200000000000000004000404040e044000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1da9dd1779e4d0e7928de335aadca3be32a3cdad5620cc55377e9942efa876b50fc3b19d385857a77b55bf172ad47e154f33cbc32aed47be2dd66cda6ca37e30674a51d2addd7effbe925ddef7c6836c957c7b21ed3676f1aae15ec06da389f787a10639e03db3c9e4ab775bc6de2d1ed1443db6f529902e7203c61b6877dd720d64ee87e1eb371ea4ab53e3525574c29d4dd6e3cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0xa4011020004000000000000000000000, 0x200000000000000000008404040e044000000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x306f8b6e8f785cae06c978359aec8a76daaeb456649b1b86224e8c67b5bdaa7c324eadfc1cf8339aa36fb639b7c47d202aacddbf0addd5335ab555d99c0e5227827c99a609a2d73ad6d904b9d6805a0d21d8f78fe0067ce868361a40120d9d1811f3b2ef9059a1cf2736cbdb628d89d2f25da6eb6b8fc60fa456df65caa6035b3a4c29e3cac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x200084011020004000000000000000000000, 0x200000000000000000008406040e044000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x126ad28926ad2889b775d91e637507091ef64ed4785c41a33bc51aea7958938545ba2038ca6d96534e9f91e50e5346b06743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x84011020004000200000000000000000, 0x200000000000000000028406040e044000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x10a1df75d96e075a38c149b84c06ddf65ded3047d0a7d106e349b010eb4ed69d3050e0cec6d91c94d5a60c01b6ff6565b7d8f3865356980e28833e76a27833b227873e9925ceb4060931678fde15ec4a72be5cbc580cc4fb0df04006fe93a7258e6cbf94b343bad5fed66ed43375bfdfe895de77e8abb65bca81b6db38ce3419e4ce8209d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x84011020004800000000000000000000, 0x200000000000000000028406040e044000000200000000000000000) :=
  ⟨k 4 6 2 5 10 0x8fa15f06de7f069f029c1106ca40c033d2873e639b3f89716783949e7abe545608b1c755c6bc1b03c6ce2ca5a94418ef5e9e0acc9651d32eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x84011020004000000000000000000000, 0x200000000000000000028406040e044000800200000000000000000) :=
  ⟨k 4 7 3 5 12 0xb727be9d0b43e683ca8db05c16f0ccfc936e5c76fc22903aa62c151ee79aa76126f574a20c598b67f0a757d1dd7e973d961fd355cf90359aec1add50f75c28df83607835368f3bacc96959bbd6be274f53a7a271bbf419a0d5989381b75e92ad970e55ebc02be97d76bf5ef8470665754d3695e7cd14c604cc0e06b8c87a074e71f95699f329ab5f1265dd68329bf5f482cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x1080011020004000000000000000000000, 0x200000000000000000000404440e044000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x5ad323d7b3e2c92d3ea0640d9bdd6d9d0743c5fa75b64fb6cf3aa4b31fe6141bd5259ed06b01b91d41c2b4eeb02⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x1000080011020004000200000000000000000, 0x200000000000000000000504440e044000000000000000000000000) :=
  ⟨k 4 7 4 5 10 0xa538f837aa02df0eb75ba15c732cf5984dcbf83dcc8b3e7a9b5fa73bb91e2cceb28ead01825ce6ba83309ad4b37e77348711ff90cfb1617d67a34c3ee73229b658b9fdf09b2830c3f216b966093e173e95b72bf980d30fb9d6bccd326b0a763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x1000080011020004000000000000000000000, 0x200000000000000000000504440e044000000200000000000000000) :=
  ⟨k 4 6 5 5 14 0xf5a6796f93d327eb641d634f3636df0c3156e3fad34cece89f6e8dc799066b5da82c0d1b070a6efde3d1193b1cd7e9aa5e74cb91f49bbf4ce3f2cdd2834c98b0299d6a59cd3bd16e8839de3445893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x100080011020004000000000000000000000, 0x200000000000000000100504440e044000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x47f8634fd7827af11432492687f580df2e25d7bbfd66c9e6beed103dfca3d381c96034148a4a998142c1cf2f4e5a25de45319743caf92f5e4faa7eba0ab9ac972fa2f3209d3d14d653449d688fa61341b070e49f35d0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x80011020004000000000000000000000, 0x200000000000000000110504440e044000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1cbbe81834722dc9845fa4455716e6489a0dc29e392c19bd0829f2a3cb6d1e0425a6d9e68c29e0d966c34e309117958d699324b028efd2391f56ffacef9ccd78f56ad2eb22cf2c3639bcdb9a14ed366bd52ce4b1ce9e56f5e0ca1bbfe140fde60f66f2d97f6bc8d22f9d722fabc1b3dc5814e6bcadf9d9f7af1be894dc1690748b51322df6d135991748f92f4c0cab59a45f56e2204d49f54f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x4000008001102c000000000000000000000000, 0x200000000000000000000404040e040004000000000000000000000) :=
  ⟨k 4 7 2 5 11 0xc971adc4a64a2204d3b48d28f4a5a786e329b834a7e418e3694560933dad7d24aff522fc28b6e49b8d62e2b8c9c7eeb08ca982db4856fb539f56349a07326ca2059cd789104483d5ab84ba906da85984d63c95b83dff2d79e844e37d7ddabcc1e2d1b8d6bc4d51f81b48fa04b4bedacb7ef0064c36b1696d5d647697ed2df82ccb7a4181371b22f93764be2d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x40080080011024000000000000000000000000, 0x200000000000000000000404040e048004000000000000000000000) :=
  ⟨k 4 7 3 4 10 0xbcccdc9a45b4d12d07d3868d17399cff38668fb2d44dea959acbf32488b1d1609d63ed4a78b75ec7c3467c984a8d124e745d5017be474f1fd1e40a8f9e6b347324cf275d2b3cb9e4bd16ca94f8b4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x40000080011024000000000000000000000000, 0x200000000000000000008404040e048004000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x139f38257855ddbc5e55ee4cbd62b10036948b41d5f0dd494874a57f14ab334b93702348b45a435e6ea83a2ed6bb3384bd4c48b24df7512739da71ff311a85c9baace2f867a325e2208be04b45bc04fb48b689ebc67898974bd53c2ded16d5c97ab5c821da3d8b654a7f5fadf3ce7861b7c846cf3a2d06b372b99e4ae364bac8120faba1b4b58feaca9b5c6d8bed6d16a5b2d1e24f4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x4000000090011024000000000000000000000000, 0x200000000000000004000404040e040004000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x476b810c7ae7bbf4705e02de49ea73c56eaeb4e9acd9e39e07c394adecb195eff4bee272da7b66804e2dc7b4c92430188deae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x4000000080011024000080000000000000000000, 0x200000000000000004000405040e040004000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x8d0da1452c5274c469a7d1965ea4eb24956ed02f3431915d863e2c154a6aeb2dbe3ccf030f9c624c837180d5659f4bc7a26aec4df69b238ff65f99539a7b95bd5849566d67475ba98a69d30db3dc2a8f5adadab45a7b67945ad59624e164bb90e6b169d39bb4e9f24e934f15c7c35ac577d4b7849373f4d4e794d3a2fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x4000000280011024000000000000000000000000, 0x200000000000000004000405040e040004080000000000000000000) :=
  ⟨k 4 6 3 5 10 0x176cd1afb11973a915046754791744f691054d48398a6e6b17b4534c846751b6eba8db5fd12e88cd1698d038d6b59a6b4a9dcdb3852775ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x4000000080011024000000000000000000000000, 0x200000000000000004000425040e040004080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7643bd2bb78adf6c4d416786d5645654f864bd47545a278457a9d22f867a3858be97afe184d2e1274f04ec906eafc5bd48e6c13842c5654feb31e2f1e8829f967f56e49badeb37e939c331e2966c157c7f5bc7f1d2b5ecb63a2d19cd7193da03c5c55ae6ac67366fc279cb6f0e2dab4539ae42fc4983697e5e6816bb3e8d724cb7c274624ceb25baed8da8a9813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x480011024000040000000000000000000, 0x200000000000000404000404040e040004000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x4cce44994ce846e256bfac36e51eb954d66785aa5d7bec8a75e2966bd743e9ea974f29b296deacc80b66ac7a47c2acea06b37ef162cd22ca42495b75d0f59aa63db7a649b39f0c85581339b75c9224b27895bc49f5d73148774a451ad20eb25bf2c40f06c9fd9b2f637e252b3035aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x80011024000040000000000000000000, 0x200000000000000404000444040e040004000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x51ba4b7a2b787359bbf4d6d881e942fccaba66e96b8bc73045bd4893671502fa5af3449d3aa623447898dbc39a0577c83850da74e07d5bbf473030db075aceb92d46e2d5394d5702f752b7ebc0d6b123bf40eac851954dc2970b15d0f07eac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x480011024000000400000000000000000, 0x200000000000000404000404040e040004040000000000000000000) :=
  ⟨k 4 6 3 5 12 0x226e0d3ac6fcd0c769da26adc86c90989405a7cd06734dbf138bc5a2017ba75a25bbaf9cd43f160a049a62b07eaf4ac982d459acce999e3310ff503ba4cab7416009dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x40080011024000000400000000000000000, 0x200000000000000404000444040e040004040000000000000000000) :=
  ⟨k 4 7 2 5 14 0x134154b91b7dedb38d861f2c52dfe774f925c3bec22d01d50c604c154f8db75d1698d6bbacb2eb29aa6437ce4fe52edef360a048616ed5beb2f6ab71e5d30199072b7f096e8bfccd98d79924f534a70eca9e7356bb6dc8d5bece7cb26831cd1f8bc39a6436c8d8bc7ae8a63074709877ecf00754ba6036cfaa5b6e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x80011024000000400000000000000000, 0x200000000000000404004444040e040004040000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3cd8b6d8b74c16adfd567f5ab7d9d0764e14d35a853b0eb5590f5f8366b5a5241db6e2684d42fe079ce6c764c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x80011024000000004000000000000000, 0x200000000000000404000404040e040004040400000000000000000) :=
  ⟨k 4 6 3 5 10 0x11355b8ed02490987c4182af7aaeeb5abe2f069d14daae7483b530bdceb8b21a4340e4c239f1078bc5b5774dd47817d2512b475f1699fa839270975c4dc9a83e2026d5d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x400000000080011024000000000000000000000000, 0x200000000000000404000404040e040004040404000000000000000) :=
  ⟨k 4 7 3 4 10 0x540ba0e3c15ab7cbbfc6a4f6aeae16f9f75236ce55d6af06ddf673e716632c8d6b590d5eed48f8de2e72fb769b578db35a7ce3c2ae371902e35a582d96a5a8d21a35c5d8f6abfded599216bd068b45e50793e946b864907d5cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x80011024000000000000000000000000, 0x200000000000040404000404040e040004040404000000000000000) :=
  ⟨k 4 6 3 4 12 0x850ea34ebd94d757d43f571b62f3a557418366b457cc5759b19534559b03da7567525e6498c9e1e24e804f1364adca98edb29af8ba5bb7d951f073043486926f53b7c525362dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0xa4011020000040000000000000000000, 0x200000000000000000000404040e044004000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x54d4a7084c8e66a52450f15ae0c93a6bc454670b64252873586d6293d2d8e18c7608b5674ca77a6553b3ef8cd4f9a0d126b27e074dc4d7038436e7759be503918a756a9bbcd86f9c52f8783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x80084011020000040000000000000000000, 0x200000000000000000000406040e044004000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x26f04a454aaa7ca25d4a849f8012132712f336870952ea9a4da1633a66b274a3ce7386e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x84011020000840000000000000000000, 0x200000000000000000008406040e044004000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x30d3e4778a05e18877ebc118f20ed5751b758538bc09a66ef81f5f1429a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x84011020000050000000000000000000, 0x200000000000000000008406040e044004800000000000000000000) :=
  ⟨k 4 6 2 5 10 0x106c1777d6bde3e70498319ad7a12075979ab5e290e2c0e775ccdade873bbc56470c1d6642f20754eb3809bf273c873f1e0d01bc721f3c1d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x84011020000040000000000000000000, 0x200000000000000000008406040e044004810000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3aacd0af9554e4e940db820073c50a64d8a7b90e694567834024d0ef1cf143b9a77eb877c1ad344e0fae239c70c9c0874e15299cd0387791435c9340ee0421b839507008f7690a0130404051b5a6eb273a774dc6e29d649dd4c53faeb3739a56d35d4e9b891c2a5356743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x84011021000000004000000000000000, 0x200000000000000000000404040e044004040000000000000000000) :=
  ⟨k 4 6 2 5 11 0x10dba4c850f3a169f1651d0fc35b1b95685ae737ab418ed15c3dd3063ab5d57f049d1c5d93b5c1a8377c6be4b5c09e0d2a02512d66a05d05af9e2dd52c19a6deaf4719ba66d06f430248f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x84011020010000004000000000000000, 0x200000000000000000000404040e045004040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ee9d738fa95cd38da90a6eb7768f6ee3aeb4ab775b41f8d38c435594b358331da75f178b6a36966ac8bd4ba80ca95b9a9d71eeff06979d57a8ecde02ab950330a60b77b82c445b576aeb7cba73a9da4e3f7cbec345e7734afe0c3a50ce8f32de0ea5a0ee994d29fa0750601365b45c830d70a41d3a50da6f117fc69c884819c6f724dd03850bfe29d0a0d6e4c1dae9dd90352f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x84011020001000004000000000000000, 0x200000000000000000000404040e045014040000000000000000000) :=
  ⟨k 4 7 3 4 11 0x75050af65fa7aa3b8a4eb050ae3cf3d9645c2a938d0dac54dfe9a0d02709f743e4770bcd71719f183322dc60f1e43487a0c0a408340cf06b9ce9b365f8ec9acd0eff786d5a0274dfd27dc5203bae836ac868f76e364348704426641985f32e780b5c66d7e2a05d3984ec98d6d97a691dce0cd2686da187324d8ac304a2fd30484861cd4b21a1c76769c2f24f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x84011020000000004000000000000000, 0x200000000000000000000404040e045015040000000000000000000) :=
  ⟨k 4 6 3 4 14 0x42e0db2e1a489f696c94f769958526be9beb44b8cc1341d0cb6b5f499220e0769026ef98bb489eef836cde3941ccd9af65c0d4ba2ed214bbe968d79941a7201d18f81abb4af5ad81a9765873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x80084011020000000400000000000000000, 0x200000000000000000000404040e044004040004000000000000000) :=
  ⟨k 4 7 4 5 13 0x1cbca49b38da9b3c868302b8f307acf968fa5c38334ab9b9ce50a7c3e2cd6d9eabdcf4c378f06d6f40fade9b3aa584e683e2b6da4dfa03b512d1e6809d75ab4e73c1da60745e2e1f7c9e3a5a8c55ad033b4813e4fd7ce25608306b724afeac174982e73e19167951ae368b62f0fa4dd92596b352f46ce6c74791e347f04ac368d4935be0f8809bb639b5d3904f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0xa4011020000000400000000000000000, 0x200000000000000000008404040e044004040004000000000000000) :=
  ⟨k 4 6 3 5 11 0xa5a5420f34542e2ccacf3e74503e354f979647e3cac6bc6eba9520c74b6dbe9cf4db7f2aa9e0c124b0df8fa3c9f24f9ad50edba45958724d0e8b45c3b0d4ae0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x84011020000800400000000000000000, 0x200000000000000000008406040e044004040004000000000000000) :=
  ⟨k 4 7 2 5 14 0x624cf7dd0afc7d1031a1a0f92410e60147b62e560bc5c518b0278bc7b546429e7208c353954dd5001014e5536a161f2d778ad447df6c526d98faf190a7048cd97aa779bc19cd1cf1e7c01c53272f038b2a98d64a4b45f24848ec9c6e1ecb1263f74e5ee89e254bb5de364aceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x84011020000010400000000000000000, 0x200000000000000000008406040e044004840004000000000000000) :=
  ⟨k 4 6 3 5 13 0x3d2eb4d9f6609fa6ca19ccd81a04b8da24833e7a6384db0ebccef8981c0da62293692053c4b7b34e1af339fa6cbe9c3345c035be87cfb2b364e83ba12fb355e09daed1416cb75adc91ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x84011020000000400000000000000000, 0x200000000000000000008406040e044004850004000000000000000) :=
  ⟨k 4 7 3 5 12 0x13fde0874872fe2926c7ccdf66660695a2419db761409c30c48dc68d703748f9c44346bfbcb371b22c829f0c06832b6d5381a03c1aefd066f48480c8693d1b4352f2bd929d33e4b304d9fe13c7c9e16a5f44c58133e7d3ddbca63e506590869d786657fcee6c9f07d30a70444ff7ca2502f5b6ebfef85bccb1f23fbecd24fc512ba27eb6e6ff791dad25f28e6ec4ad071b78e358376dbf4dcc70456743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x40000084011020000c00000000000000000000, 0x200000000000000000000404040e044004040404000000000000000) :=
  ⟨k 4 5 2 4 7 0xbb57bee4491bc73924204c4a33a04dba4d951e9305c09df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x400000a4011020000400000000000000000000, 0x200000000000000000000404040e044004840404000000000000000) :=
  ⟨k 4 6 2 4 10 0x1837c42f9068f3579836b9acda2e868c9acd5188b6fb1e20d139df12d5238783455e437921d176c936f3a136dd2849a703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x40000084011020000400000000000000000000, 0x200000000000000000000406040e044004840404000000000000000) :=
  ⟨k 4 7 3 4 13 0x60d05b0377ce361804ed68b3e9ab5d9274fb34902cf3b5c103874448afd06873c27d915daed6e702805ab39a6536199c3a14decc33ce629d3ba7d94af221be7314e9e13be743b574e81660c8fb1c6a41a0d1bd05f3f1a1434c3741bb59ce39cd352f17c6ecd822f36ad173924b2d46e73b6b37f09c82674e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x40000084011020000000000000000000000000, 0x200000000000000000000404040e044004440404000000000000000) :=
  ⟨k 4 6 3 4 7 0x219af1368f348cc8696d027338e48f1b5e67492ee84e3cd352ef6c7771b2914f1391ccc9b6f354f9a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x4000000084011020000000000000000000000000, 0x200000000000000004000404040e044004040404000000000000000) :=
  ⟨k 4 7 2 5 12 0x538b832afdf176c9316ebe656bd9716a58d266ad71be198b75f8a863b5a809df335dcab35ae5b7c153574bc7a2b2e04cd3a71e8bab9a6c5e8d1af0f1c18a5da699d90f75b97df455af140cfa56629e3e4e94758a5abc4d977cd17025591c69a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x400000000084011020000000000040000000000000, 0x200000000000000404000404040e044004040404000000000000000) :=
  ⟨k 4 6 3 4 11 0x2d20b739dd76ef3a0a7a93ab3f16a406535af63f09c67520329b7475f5ba8535674349a1c39ad5a403fcd574235157c479f1a9751d83c9fd5f64cf83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x84011020000000000040000000000000, 0x200000000000040404000404040e044004040404000000000000000) :=
  ⟨k 4 7 3 5 13 0x4cd922579cc57eccee8f65e1d597749d563e24bc76edf6598ecfaadf4869fe7d6e573a05344e73c53af65d929fed3562c9af06f1205ae7429b455441a8c59a49b41b5799b2e865b4affca2cdfe55bba4e0ec25bed07d5b176b6941da6ca6bc182928a6e6691eda6ac9babcce816cbb5ac7988ad14ce0cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x84011020000000000000000000000000, 0x200000000000000404000404040e044004040404040000000000000) :=
  ⟨k 4 6 3 4 8 0x693cdde34b5ecdbbecb4af4ad016adfa977d15832cb4a31a65dfe9373343b4a960ab5e72eb05b8378a86b404d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x140080011420000000000000000000000000, 0x200000000000000000000404440e044004000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x2fbae745beee08bbeeb9f1beee08ba487799a95c81184e87034a9e3c00b89d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x40180011420000000000000000000000000, 0x200000000000000000010404440e044004000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x85a3837866b71b25da60eb5f926fd979aee3879366bccd324d1c60cd4b59b55d8b21b1deeba7c0e5f323c920df471c6f71da87712623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x40080011420000000000000000000000000, 0x200000000000000000010414440e044004000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x14f55be5e4df8e6a449b0db6d9296d32f47e0c8bb295a04d01a0e499706959cd02f745449a5a0cf80d6336fbc970ae7be60c46459a96d0261c5265aa3166aef81bca6a9a563b4d8735950771d9ee649ad69a0d02e2dea99d093a1a3ddbe771fe571b29162411853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x40080011020000400004000000000000000, 0x200000000000000000000404440e444004000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3161a67ccd6941b0d9aee8fb4d7a87431ca5df20e59b64f86402e7366bda6958cd13e969d03981206a48f49702cea9c4d30230a69913cd1f6c901214ee9987daa57c3db04d6bb560cf68b2080480b5d06936fba90d6ef88b22e89c0bbbe0e5c7d9707036ab8771af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x4000040080011020000500000000000000000000, 0x200000000000000000000404440e444004000004000000000000000) :=
  ⟨k 4 6 3 5 12 0x65f66f0265f6022c8a3813ba9a645d8e37196e66450ef990d20e8be36046c930edda76421aa5cd392d13154df9337f1ef9a918c76dafc67047f49e419bb4eafb479d14b7ccdeb4a54cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x4000040080011020000400000000000000000000, 0x200000000000000000000404440e444004100004000000000000000) :=
  ⟨k 4 7 4 5 14 0x1499a765cebc41c93ed6e38a4bf2991cf4bf1b5b56bdc6cd2fb569d851b7ce4bccf041a2d0f1b35ad76ac1f8d7381c6b458af16cb92775d24f9a56be3756b927e69d27021dc743b4c8d7ef4c5a735a57d9a0add6a26cd2d533c4ee7866ab5f13b6391d95f3450235f64fccc7d999b17d94733db9cec917c6af990dba0d65724d6698d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x40180011020000400000000000000000000, 0x200000000000000400000404440e444004000004000000000000000) :=
  ⟨k 4 5 4 5 10 0x2d6e3a05dc18d58eee3a278a02f00684bb20eee240ba255e4bc04db965932db8785b478d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x40090011020000400000000000000000000, 0x200000000000000400000414440e444004000004000000000000000) :=
  ⟨k 4 1 2 3 1 0x65⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x140080011020000400000000000000000000, 0x200000000000000400000415440e444004000004000000000000000) :=
  ⟨k 4 6 4 5 10 0x17b7f223b6c8d077fb8d6e013cacd65bc91c6996becb89edb472699ab9e4843682d126db71cd07f9e3a2ed31322a55939a7eb7f94dcc964ba3cdc52984f56dd3a1a2c775adc663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x40080011020000400000000000000000000, 0x200000000000000400010415440e444004000004000000000000000) :=
  ⟨k 4 7 4 4 12 0x1dfb2ce577c7b5df4b3c9b6dba1a0d6ab6fcd6f34d6db734cf6b644fc1b5cc8efa873595bbf54f7e19fa6937e58336a9c578d4a624c3f8299acdba64918ff8b6d98d26d578adaf24dc789c1bb5d4a49e5614e26c9e149665fa910fd37be19dc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x40080011020000000000000000000000000, 0x200000000000000000000404440e444004400000000000000000000) :=
  ⟨k 4 7 4 4 12 0xa3404d22409dd774e17c4f34dd6a2639475ab1a0d86d90b6c931047e0f948fb6da59acd3edc5e9d0ea59e2db6c49a5e0ea668cbcb0e6d333a63b52f11bc711c0e527c8276445925cf7c43e252aebbee9d092aca6604ec663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x4000000480011020000004000000000000000000, 0x200000000000000000004404440e044004000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x699761a0321b29ee691e9fd724fb7b207faa6f35c913321b1344ff582e7c6613ea61bf4b3f83cb67bc5c2345eace6c882735f8cb69ed827d6042a70f5f27b0d13a2f573580d13d8e32ff59575340310b14a4f33466b1093fdb434aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x100480011020000004000000000000000000, 0x200000000000000400004404440e044004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1a9b3cd7eba4a1e982086c570f5e54e19a68779849259ba5faa471469b5ec8d8b8604ba734d93f7eb7a5ba56f34cd679ab7eb4c813bab27337e937f5737c5baa1dd371a34dcd78483a7799beeb99ce4e8bc81d938dc5eae2bc4f05accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x100000000480011020000004000000000000000000, 0x200000000000000400014404440e044004000000000000000000000) :=
  ⟨k 4 7 4 5 14 0xb4a965e53f7dd3648afd1f739b74c499cd59bf47dee9b8d26b3001acf3ebaa59341d6f7af43fd4e6a3e03b27516f537ab3e38f53d403d47e53d527a19a78734eeb9cdea39bd424e7334ec9d3305b4cbafacc92549c89f04d392e16b25988339b4cce6fd0cd019d739ab4c9315d95d3b9a49e19ed0276564ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x480011020000004000000000000000000, 0x200000000000010400014404440e044004000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x4d21a65a64d3b4ce16d3712775f03b64f536435a6e80ab56d8a624c66fde64bc8933543f5665cb3e5dbfa87be8326a01278b15ec9db6d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x1000480011020000000004000000000000000, 0x200000000000000000004404440e044004004000000000000000000) :=
  ⟨k 4 5 3 4 10 0x12993e816b4d63ed75d3bec7cefba03aa6ed12dfc05a0b47b6736b76734c9b176db35b04ea324b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x680011020000000004000000000000000, 0x200000000000000000104404440e044004004000000000000000000) :=
  ⟨k 4 5 3 3 8 0xc9ac78d28fadb45e9929a6e4588f2691c5bd4d25328273cfadd264ca92b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x480011020000000004000000000000000, 0x200000000000000000104424440e044004004000000000000000000) :=
  ⟨k 4 7 5 5 14 0x7ca4d1191f9b6a33e4411fe7aa53301992f38b68f13e0d36e95b168a324a2665e568a514d048fa2f4b2ac9497466489bae237ce45fae5743a5a6787f48f1d019e7aa50fd5d99ed659e7e5458cd4bf4b4703352aef8f176f9594d1ef9062ca6c832f07f5c320f6913296ee5225b167b5787b4e999729cce5f5481a64d26993eb01ba4e8a8f988c36877c067d276813f50372317a5813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x580011020000040000000000000000000, 0x200000000000000000004404440e044004004004000000000000000) :=
  ⟨k 4 6 2 4 9 0x41bc128d56beb29a49e1c7724a97d7834cf8fcf899a55873a5aa5dfdd2b7a9237019f387359cd6222d4b05d4ba0881e2fc0b5813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x480011020000050000000000000000000, 0x200000000000000000004414440e044004004004000000000000000) :=
  ⟨k 4 3 2 2 4 0xf36283bf0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x480011020000140000000000000000000, 0x200000000000000000004414440e044004014004000000000000000) :=
  ⟨k 4 6 3 4 10 0x4523f1a1ddf5cb9579a0ef8d0eb6cd509a775c0d8ee0b6c8e845e0ff32dec08d93b82fd9acd33e013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x480011020000040000000000000000000, 0x200000000000000000004414440e044004114004000000000000000) :=
  ⟨k 4 7 3 5 12 0x35305ec926c0c3bce66bea0fc349ab36286f153c59283f57498a5ad94e94389a49026536871cca6f0acf55666b5a8192668b6ad193ce0774a5d7736cf0ef4392763fc9376e9d12a69f29b91709864082e53b39b2996709171c2512f279a45b07335a77b7e98b80c9dada2f04dc64348fb142e70cb3d6d8e4b0c9cf0f874e878b6128359abc81e0ead2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x1000480011020000000400000000000000000, 0x200000000000000000004404440e044004044004000000000000000) :=
  ⟨k 4 6 2 4 9 0x6a6ebe260e94e49598e6b360f82dbb626b05aade6ac99465e87cbcb433566795ad3a703ead2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x480011020001000400000000000000000, 0x200000000000000000104404440e044004044004000000000000000) :=
  ⟨k 4 6 2 4 12 0x35265dd27b7ef9adaef3bf575434aeb6ab745bf7cd65745e26fd51e34b26a40800598dba61162369b1b686b56ddf3954d7a5a29499d2fab52⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x480011020000000400000000000000000, 0x200000000000000000104404440e044005044004000000000000000) :=
  ⟨k 4 7 3 5 12 0x39a0dc4e8b68257044a22b0da211f942399ac5e495a5112e9bcfd1f1411d8a19289e8f39bc3454acc89481cd7b348b42dd9b45d599cdba74349a649ac76f9ec6cb4b7e2fab759316e5e5b70935c8b01ba9511e7cc4604c669c7e4ef3529d9dd34a4bbd8addd335d17142329ed67dbb0d2625207434aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x480011020000400000000000000000000, 0x200000000000000000004404440e044004044404000000000000000) :=
  ⟨k 4 7 3 4 13 0x11bbd14a02782a6db6d4812c74a05f069734ecbc4dc59bf17abbe7cd20ef72dffb4c9b695d8f6c869fac16937e0629bbeab301b8309813d2f2bcca5637bcb939179dcca55e75c9e33467f94651f41adf39a5d6e351ba2b0d24facd7e68cc9b77b493e279a703b9a9374b4a452bfe37808df16df311b4735f2e6988ee804ea6d1fa525efb8a669e0c8b868f4abbd13acb7f897d1bdd009cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x480011020000000000000000000000000, 0x200000000000000000004404440e044004444404000000000000000) :=
  ⟨k 4 5 3 4 7 0x89ba7a9f8b97d912b9cd1f7372f4af06e97cde7efaa6577cc472c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x40000080011020000000000000000000000000, 0x200000000000000000004444440e044004000000000000000000000) :=
  ⟨k 4 7 6 5 11 0x1ca4b806b14991d64370fe3d2efba9f98d117ab7ce2cb9b6df26c35d9bd0944e593922c6b11d0d38f924b6ad70e7345c820eb8a3e49b178b658358a92432c7bb7c2dbc70e233654cdf3a2795f21a1c06116c476365baf8366b77ecd60eaff307410aeffeaca6e71167874c6f73a062012834735d8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x4000000080011020000000000000000000000000, 0x200000000000000004004444440e044004000000000000000000000) :=
  ⟨k 4 7 5 5 14 0xd4cdfca75f50335329260531ac9233fb3fb3016a71dfa74e867796de38d667b5b37ad74ad0789d9246e0403f5024199f2739902f71d9afa919820ccccdfd5d13f1e964364a569d7808369b758976ebd506ace8e79ba4cf1d399a74cfadcab62f1c18e332a6749d6e6770e34cb81a39cd2e6b59b024fd596d0216d41c74e7a58c0d6bd1ac7bcd4a71d1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x80011020000000000000000000000000, 0x200000000000000404004444440e044004000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1d648606f0ae8d8df8c342b9909b617f16957a5de7418271a7e30d1bd4fd2edb60a15f4ae9a8dd29bd48a9c7059aa16791e032df2eb2759a756d8e3724b3eede3e96b5bb4e947b388c97a41f34c718459fab32e4bc1a15fd3f7dadd7ea37adc2f67d06fd5d33f1e97ea05cc153149d05741a51278e2735ea4ac14d7a92b9a64911a1cccbb1d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x200c11030000000000000000000000000, 0x200000000000000000000008000e000000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x4bd2fd7ca1ae34498974a099c89f77b1e6632c88d6cced127a42189767d206351e6d13f72c38bd9e31c574904af07b993fdbc5ca81b44f23af0798af8e0b0e69983ca9458244b8e749aa80ef68904f96644c137b759c114dc21241180a683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x220c11020000000000000000000000000, 0x200000000000000000000008000e010000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1234866d0a11cab7484da26140180d13c829d5344d344f04ab51a541699f18f371a95e14ae1a2fd4ce08964146fce1a2d1b537f20322d4683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x2000200c11020000000000000000000000000, 0x20000000000000000000000a000e010000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1c37d7abbcde2a18960a97813f6f5951a309a5198a9689fbc33ee7ae4c5e84ac16a35f7da25ea58584d748f1884bd080c28d861b63907f10f0cbd7d9e344f6261c674695c895ea18f449c2d46e0f1e28c471b486886c97277727dadcf169a25a8c96419452a688db91b54651bfda5bb409e0486265dba2dd06c2a2e0970c020eedd6913ed0a60428ddbee2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x200c11020000000000000000000000000, 0x20000000000000000020000a000e010000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x29554e6f8e0bfdb2dd5bb4d20ea13bda430a7c5cae134d82c73c58f311a9dcab4c99336953c1541614f9a55f4fcd16b1dcf0132fdc6f7b43cdf6af0c1777ae23647c5fe5f6e1617fb9d258986fb3c21734192b8920adb3ce7724af18aedcd0236c9974209e82a6e8d826d54e16dd9a8f73a0c37104bfb9d0817861a49a4cc6ace2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x200020c11020000000000000000000000000, 0x200000000000000000000028000e000000000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xd9c1ebf792de70e97d147e0f786d9824adc6f4db2dd9753377b71c051e8f6131df96175983eaa4735d64f6af33da45678c6f4916cc66e9b622c7771d8dc6751d4107a66c72301b2d13cd987a2d13f4783d6e40c87894c80c06ef3b66ad21ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x8000020c11020000000000000000000000000, 0x200000000000000000020028000e000000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x68d74fe6898f33cd5679cca53c4f93338428045ce171b2603d50157dd190e0b01a445b406973d1e4dd34cec7acdc419c06b1764fd25b60bb2e8f3182d2b21db07391db7dd5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x200000020c11020000000000000000000000000, 0x200000000000000000820028000e000000000000000000000000000) :=
  ⟨k 4 7 2 4 12 0xd1aaa6cd042cadcadebcad21d5f6152fc61730670919f99f2340456cb1e3840f9702f689f03cb466b7c9c3f4edfbcf235b0354eb0874583e922dee0319e2b852426dc35a85c4bb3ec0c830e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x20c11020000000000000000000000000, 0x200000000000000020820028000e000000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x386b32b731c2802ce3c8503c289ee421dd769807216342016b354e29c2c15551b85b0c0bb3ebf7b1ef9109b670f51b5bb7af3596d3669b60b1db63f01f0c733402768f087a32da6dc782b05d8a2d062b67259ad468a5fb8ae1f6361816e97eeb9aac426d49a67bd79aec7494ad15e7d26f7af03e196d1cf90862b57a0f2e84f462af344f57a04275bdf2225e9cd72348617b1d63a2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x2044000c11020000000000000000000000000, 0x20000000000000000000002a000e000000000000000000000000000) :=
  ⟨k 4 3 3 3 5 0x1f9b2224a82879a0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0xa004000c11020000000000000000000000000, 0x20000000000000000000402a000e000000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1b9f3ddb86d61a9e12aac3f02344cd74a09e934ca36a96dc1124e4f877b417cb7da0ce2b75a737c6668e78976707277b6c373212315b51d11cc6e7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x2004000c11020000000000000000000000000, 0x20000000000000000080402a000e000000000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x224324097a45a8b90fde8e4d865bd13dc2970c56b77d1e4d7a027d994cd3a0dfca29fa5c49f0809a20cccc2b671e373d1c2e1f1c14eed0e9ec66393a4d81e37361cabd04feda55db3f810339a727c342da6d1d2680d8af0809e2472a7726c3f5b264dca693e1e8419e7151a8345058c0db2dbee299a76398bb7c1db704f9a8a7a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x4000c11030000000000000000000000000, 0x20000000000000000020002a000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0xeda8a7cc06cd65b7498678fddd0e84f96cde889155481b84d21f330dae33241d34c842edc2cc743579b0c127ded691e0c9ad09c3f4bd0d937d1685e2d804829120ae76fbdc9a7c3bb37cdb35907a70bd7b145f8c4682b3363a9cc8b6f0d1688c7b47e93f103f4d6d76ec147e586d66fa48acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x104000c11020000000000000000000000000, 0x20000000000000000020002a000e010000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xc8e8579671feaa1069b45454f9cd153abea1741bad1e607f1bc26c7655b33ddb7c7398baeb9c06b648671b69a44be60906e1c8a62301a808197437b9379516dda6d92dfb4d96fcccf9c2dafe881843424ad3eeeb5021302d46a90be4914c67939a05c531ae96f5c714e2e4685bed1cfcdbadc9e46bd392ce6c57325075d369e6c7623b26cacdc8b5c89c87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x4000c11020000000000000000000000000, 0x20000000000000000021002a000e010000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x51d4af9b7c9868ba4caf4226736bd3f1a6de2c06f9d53c742e88468f38b95ac395a55912948623b1ec77f215f34cdd089b68fb1eb0cab80710b11b8b6af551e685b677b971f6f13228c90da6d9e222085c24b96bd8ad99957194272ce3347cdf894ce33b1cccf16d5e09a2f519b2e59726b84ab42de9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x800c11030000000000000000000000000, 0x20000000000000000000042a000e000000000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x1eb0a32b83dcc8b76d905aae19ccdc946910a9b1ee69b71e4ad77accb71e60b2dccb51957490496519d2483732399b3d52a1e66b6cef5c4f32f860976e0fd13db9e1e0348839ba787e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x800c11020800000000000000000000000, 0x20000000000000000000042a000e010000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x10f6f83c04a568c4490fce887aaa295f96aa03619650f4bc15183b48256878f3a1a28b0d0fd9a241055d734da2773a9397463ba300e8412f87aaca95d975b8f0468cc0689783a57a3d542f0aa59e7dbf972b44bc53cf59a6391813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x2000800c11020000000000000000000000000, 0x20000000000000000000042a000e010800000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x2280d54917236886781259853ad75b67fd1db079c8d91ac335a23aac82174b74797ab1147fa88b7cbd0e36cdf76e09e4186b922e3c11957b9c3c282b5c6036d957ed047e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x800c11020000000000000000000000000, 0x20000000000000000020042a000e010800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x163632f4d8f0d7006bb3f1e295c5ed855a64a9c43c2270c822408569066e54e540ba17e2e56132cc416d7a6a99bd984596db66b34448c8216034852d42e12cccab3ce285c387942fd4dd3e59d3b1e947d5bbd7b608fc763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x10000c11020000000000000000000000000, 0x2000000000000000000004aa000e000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x75a142bd15eba022adaf44044c3d1a54e0891580c06915549738d9596d2bdebd8c86f1216cfe40072b2ba321958e4858c152f5da97e560cd021325c54db1de5b83351953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x2000c11020800000000000000000000000, 0x2000000000000000000014aa000e000000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x22a1f1902dd6fd2004df3c008d198ad1eef304995e1766bc263e2d2bb1e91773c57ab0784e5fac4a46715a3a1bedf425e0912f149184dabd4b8aa5bcc31813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x1002000c11020000000000000000000000000, 0x2000000000000000000014aa000e000800000000000000000000000) :=
  ⟨k 4 6 2 5 16 0xe62fb20550a9c2fd972b6525f2baac3255b2f65c2fb1fac018535cf802727273324be0fe38f3786c79ed32e2bec99ccb0b8dba232e33a48e8a6b13879914763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x102000c11020000000000000000000000000, 0x2000000000000000001014aa000e000800000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x59a0ac5a5289a59bc790d42c33d5ca378f5786f1659f3f0de2e2bc5b9dcc8e9dd6e468d930dece170b45e57e37cbcd643470813c7ae6a945718130532d6688f1db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x2000c11020000000000000000000000000, 0x2000000000000000001114aa000e000800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ed5ceb3225552e17220afb70a654e2c33840cd33498171e93409e31aeb1e05c32234c7c4d53e745e2e466ce2bb3ed118f57a1faa04a671659bafc9ecf1e5c71911f8c06ca05fc12992530d5294230c8e5860b4472ae2eb72ae02f04c93f61959ef4659cca57aad8e191190e3255ea3464299289ea3e8deabb679588dfa2f336f9eaf2a18ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x100000c11020000000000000000000000000, 0x2000000000000000000016aa000e000000000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x16cbb3774d9722277e4d9750cccab15a9c01accda7f5fae37364accd63d9633f27b49ad1f1b35f250f666560c21d6d32e47e374779f67b8058dd184c57bce4b057aeaa45928148ed8ccea689c87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0xc11020000000000000000000000000, 0x2000000000000000000116aa000e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x32689f6348bae4aba272aec2afa966034af96e4427a0538c758f2a4788c2cc765d0dc2fc735835d62c16cb313e57c963fd65b88e544f91a15b82641b351aaab7b223d9b8831c577b48bc26efed9b26f32055ba557599b26b0660b78b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x1811060080000000000000000000000, 0x200000000000000000000008040e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x56f656dd3075be28508b42e1b1eb0da268c43cd4b9b73aac96aac06ef2372aa45c328685e64a7f42ab82fd6a1ff90187fbcd8eabaa63b47287ab1bbfb31dbab475637380a3baf52c373008f862178432f5636f33503b6e8f924d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x811060880000000000000000000000, 0x200000000000000000000008140e000000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x6a134e349186f923f9869251fcb39acb50ff282f48d60ff66135183ba06dcd546fa5d2c569a44885cd16f68705e0e13e7e9a49a16dc7c809382d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x100000811060080000000000000000000000, 0x200000000000000000000008140e000800000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x85a5b649a1fe509813b55303f2519a63bd7196a8fc9b9f6d6c8d365b47bae4680d2e66b372a6c59d334d0548526b0da87ba68755ab35e97aa4547dccd705bad33d8bd5890b2a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x8000811060080000000000000000000000, 0x200000000000000000010008140e000800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x555251294868f7f2f2ac85ed7caa32f12719d2e49a6e33a587baaed72ff0a5be4d9e03269b29d87fb8c54ce6daea5a5cc04173b5f369b6676a8bc5e55a85329ee5e34d2cf287cd7ada7c075bd66705de74a7ef986e619f269bd529de1eeab5e6d98234dc9c1fcb8dd24cb856ec56e9411a68705c6f13b07912b7769b2da87930a7fcbfcdcc0c169bcad71b81abce149b4dde760fd2cadd6ec976c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x811060080000000000000000000000, 0x200000000000000000010808140e000800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2bac01a470c95319a1619d3d3999795a1346b829ad548fb4dc43b72f91a879308991f40bf1735a592db8e9a6eebff34f407cef225dcbb710f9a5552c6bb55c1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x2000000811060008000000000000000000000, 0x200000000000000000000008040e000080000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x1f2e7b00c1a5ad31a839ae7607374a094096aac710e4e86e35cb8902b17b0c36e9d143aacd44e33d7ca7391a6c29dd013d558b61b8d72f54c168dfc5a4e39afd6cfa4395389f05cd2ad33c7d5fe4127586436d5364e03e644c3245c58251612cf06af382d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x2000000811060800000000000000000000000, 0x200000000000000000000008040e000088000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xa657cb3499fab897e2554ff29c897433498fc8706d61cacf327a55f8a2f0c7625cedd24cd51d984dea61f960366ba5d3e76f574311a2d3af436f721e5cbd29336f3a741c783e1a3405c15b8f9e2dc6ca8cf6f9dba457f97a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x2000000811060000008000000000000000000, 0x200000000000000000000008040e000888000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x25ec779a38ddac48a5ea6a3562599a696cd7a1e5ecd31b37a9995012c36c1ea5d500b79bcc33d0dc8973b70fe58f3dca9316a31cd0debed6cd6dde96c93a5b41466bd431897ab592addb975c7885ced7c917d543f2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x2000000811060000000080000000000000000, 0x200000000000000000000008040e000888008000000000000000000) :=
  ⟨k 4 7 3 5 12 0x858e62d22fc5b47514d88c48b345244e0b252efb4aadb869f29cb166ba3bb8adbefb922473d6623d4b7776234331e168b5b3a4f3f5776797ebecd16e57560ee32d1faced3e1173b70ff2eae86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x2000000811060000000000000000000000000, 0x200000000000000000000008040e000888008080000000000000000) :=
  ⟨k 4 7 3 4 10 0x1a4af1b0f927c1bd43674d23c559a95e364edebcab51a93cb24ef573e6df275268dc6c77721ad2a3e5548fcb0b1da4bf1c97ef6fdda22d5d305893f2c36c1f4371be7b8118334d0849d709251afda7f46d7404785813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x80020811060000000000000000000000000, 0x200000000000000000200008040e000080000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x68d05d6e14fd39b48b5024cad86a371a191e4948b25aafc754d2d325dcb7a2783033adbb5ca3b5422948a2ef6f9f54c36a138705b0dd1a83552e6570a55d142f0ea963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x200020811060000000000000000000000000, 0x200000000000000000208008040e000080000000000000000000000) :=
  ⟨k 4 3 3 4 4 0x7b70fd3cd70fd0a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x2020811060000000000000000000000000, 0x200000000000000000228008040e000080000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x52e0aff47e825a3c325dcd9a3866192ee0cfa6997abe95ec7de7a920e136314e1052ab14a9f0316c395b3edd77183bb2fb19900b12f1508d6b1f8a8cf2b75a6df4ac55705c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x20811060000000000000000000000000, 0x200000000000000000228208040e000080000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x74d63e4f7a6dceec1332be76d863a1783dd221553a09976f9c9da29daaf6392c946b2e7e7a6581e614ab81a55878bf5d9a342b1aa6c1935486760f3628ca9ced325d79b60f41896439543f46e5157aa47d10db9ad99a45c9157236b6c9103675595399b5524c91aea9a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x811060800002000000000000000000, 0x20000000000000000020000a040e000080000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x8fa2911c0aae9963a9c1449436879542366609f107e330daede26d1e435b9893da89b47a8e05df4bff84d1dc76a901b8a04bb244ea14b61a13b5eb65b9e9eb7a34a334d011c298e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x2000811060800000000000000000000000, 0x20000000000000000020000a040e000080002000000000000000000) :=
  ⟨k 4 7 2 5 14 0x32b9711a25ba8170af75d58a7dede3f4aab0c9539a55d511e0d17cf89c6d31fc01221ba49e18fce9a3f84bb0be95e53d668977ccb9acd4239a7938c25c417ed4f051a22057d59ab1e938f47b596dd3e150f9a82e46bad3e755a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x811060800000000000000000000000, 0x20000000000000000020020a040e000080002000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcd53e56d5ff942e0f2bc26eab33aa723706b33f1ed2cdb5b57e8d146fb4859f3a543f48aa219995381ca95fe1969372af0233531e88e0625b29aa96ab27be5c6bb6494b7266b7325f8a897633497ba34670395b4743eefba3dacd4d4468d7731dc312e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x88000811060000000000000000000000000, 0x20000000000000000020000a040e000880000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x255283a8d1ed23e5cca8b4f9540c476b97f89181c7036122381ac5ecd05b4df26b90cff2659455a8f030e96e7b5c6531de933c8f74e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x8002811060000000000000000000000000, 0x20000000000000000020800a040e000880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x14f1d9327c03424e16a9f0f1e429fca24e59c592f0918cb32a6233cf1cc7192a09e36c062f829375b97fe4a99cd2262b447f92aff9fcd13226c351c0dc01b4c32970e4128a786f3580851c82a6f3582644644eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0xa000811060000000000000000000000000, 0x20000000000000000020800a240e000880000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2944f1b58f8195a3038bc08917e291c2232f51c2e425cbca98285750a5f0fa68851ac5a394658314f0c56df778995a8d86bb4e963d44e8c2c9acd30de56e126936f83be53665325902983f0d79c24dbe91870ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x8000811060000000000000000000000000, 0x20000000000000000020820a240e000880000000000000000000000) :=
  ⟨k 4 7 4 4 11 0xc99ee7445c1c63a48694b12366ab0bec372ac1c85a650fd25e6b7e85a4c1da2dda121a57837c10d6ef2cb4eb5e186f946fd271d9efcb1db63fd238b9e95675fa6ee4af61d12174b68b1c19cd96ff60fdd9a2a36478009a2c5135478187e5b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x1811060000000000000000000000000, 0x20000000000000000020080a040e000880000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x6327aa54e44cbbe8d43e244c87f954c9e345ce0f8b6af2bc328457c0d99d2c1e5547208705d2c8daafe99bc8dd5abcb98f3839a7885c95dbf178997146433e67350e87ab148f688e06a93da68d227aa1eacc2c29983ca1c880aa5c16d37c8f397ed76305e1a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x180000811060000000000000000000000000, 0x20000000000000000020080a140e000880000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x276de60f45f086877913f46234ab35f2eafb4c8389026d77b7b250fd107c961929fd0f2e78aac5b0ce6a138ee3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x100000811060000000000000000000000000, 0x20000000000000000020880a140e000880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3d6ca95792cd2398d6ef3e0f335bbe4b2e6192a5011b404b39a54e4dc12c921ec321b4ddaf5a3376b2e1f3f5b05c8d353a6c0a9c1d9992da7486b176ba143c86b176bb077aa41af35ae858b21ed688ed850bd5b5ded66934a0cb9c6d81b79ad2a6c59d3d1a27a3ee6ed216e355c2dbc96015361992134ccd766feb4aff0cdca9cadf3c1679310433d36e2475cd2c3badacd34b0d0684fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x40000000811060000008000000000000000000, 0x20000000000000000021080a140e000880000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3320f8af22a813d39faa320655fa68659bc0e0bbeee9e9dcc9d0d4ee642af0524f91a51818b2192d172274c9774a8c6babed1f99ce797b8dc1735867cb88d02e69c14f4851f81f2a39a62c96e912d0a7e350f82f497db0cf10d16d82f89a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x40000000811060000000000000000000000000, 0x20000000000000000021080a140e000880008000000000000000000) :=
  ⟨k 4 7 3 4 12 0xf6b8d12b4499ed23f8dadd68676fd2c8bb71f45c1f1684eb6c9f7dd75b2596f5e9c7d13427badb278f6eb761353b96ff3919facc909426ecff2a962c8654e12bcc869abd4909aa5c8438498a79ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x811060000000000000000000000000, 0x20000000000000000421080a140e000880000000000000000000000) :=
  ⟨k 4 7 4 4 10 0x294a914cb1fbe34274a15d4937c2f9e176fb5c05f04262983857cccb3baf8babed6db5d8af13c6fa212bfc4d56dadc4392c16cb38b0ca9f8b79325dd04b99a4bf466d40fc889953b4eede87a9217559ac269d2eb1b951f7abea8e071354fecda52f2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x8c000811020000000000000000000000000, 0x200000000000000000000008040e040000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x45521ae34e205a96554d9d46e66973878257139565e1eae9206f4cc799e3a8d2f3c4542ed19bc4dc7f925ca5b93552dfdcf50f61ddf68b81cad0e62970e5c3803b8ed831e5833a564b3344d5c6f35c083a7a4e9221c528de53429b278b3a685a64993cca6c6d31ffab93e180ef6faded0ae29c91882557179723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x84000811030000000000000000000000000, 0x200000000000000000000808040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3d2a90e577b7de065bdb6cfdc0143c5e9cda4e2ec4ba4b3361a175bdc3ebbf9ee3a87b0de9f2e1f5dc06f9784e1e21b9b0cab01ba4f49576b72bb5b6b6b77e3d9a27871ebe0f3a36784f2ac0723616e7908b5506685a1387035e9b98e38e46a16a9b3b1bdd28c1cb9c91de8a4e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x84000811020800000000000000000000000, 0x200000000000000000000808040e050000000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x154668dec0faf2f3b5c1265a259fb22e91f42b66685d0db2bc4540eed0887b0e12dc5cf17a3e519b6b8568f35e30c5685fb92dde8cabaca8d8a7ca94e344c1cd688f43966b77b8d42ef71aae64bb66b1cab51d17add53db8741ae891a22e5b8c56d102548c76a36ce0631c843189f747c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x2084000811020000000000000000000000000, 0x200000000000000000000808040e050800000000000000000000000) :=
  ⟨k 4 7 2 4 13 0xa9abc5513c99d4da1826413713873c2f531d47b5b245fc6e34f4c4f3120471933b4d91b90f6ff31b9de3c4c4b71f0e3689527cbda64f52ae908f29f8d0a73f17a34ca12f7d1a55a343274f45bfd335bb7a6e5a65c946c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x184000811020000000000000000000000000, 0x200000000000000000200808040e050800000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xc923e4429ed26f3c2a62b95f9355c0ef971a117db62bdd2470b15ed7ee385b2720236cd5f6d7ebc22f430cb8858a9139e936428e8b5cf971a11e55b2546a9d1cb26e53686d35c86ff045512c3875c40ef5fbb8f8749f5a87a8dc9872370a8b876baad6d1133d1bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x40084000811020000000000000000000000000, 0x200000000000000000210808040e050800000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x3270facf0f060f426b77f210622ed5bbc33d1b644f34b77f268d469573d9e5a8f04f6cd168d4623d5ea4dae5c2b9ebcd36e73f1afcfa11e6b55255e8c8516c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x84000811020000000000000000000000000, 0x200000000000000004210808040e050800000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1734af5e471c56b0f73c5a3c7cb3e627d31f89f23463e5c051865a6da7e4b35a4236853150a1172006e6ea9b83b92c142bc912f4d989797e3cc9734b827461b48f04a8d545ff5bfabe973b9de4ec2ef6dedf1b971795f2f8b7322fcb2afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x80004020811020000000000000000000000000, 0x200000000000000000008008040e040000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2608a9f1c34742f130317f898177bbac36e507364e9a1bd1ef7412f0bd1a278bff38580dd9aa62f548975ccab25e90fef7a5bb0bd2626e7f5bf01a42af2fb5b9e9da754e9567dfa65ed153a56f3badf325a340685b0f86e2ff7399a2f2ac18be09eaa9edb24dc1de57c4c8326e625e8f5473aa481ef28b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0xa004020811020000000000000000000000000, 0x200000000000000008008008040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x3a6c5705ccfd6f62bc2749ed1c9e26cb7beaa1b84783369b2f8eef68bb485b64e5be6d53c9723748318f0b0c61c5d52dc22c19e5f4d76ec2185f8b9158d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x2004020811020000000000000000000000000, 0x200000000000000008808008040e040000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x60f526d9ef8881d62825a9c36a053e0da6bb726ecaa7a1c8c97aa7d52e66b77bc2f86bb7bbe2bc4977bbedd22b8960cc6fa5de1bc12ffa6184b4da47f30c279b782653d1ae70f17b9396a6da8c75897c349a079b3d2046c8e72b50f45f489ef6aefe8a53f12c0b7270955dae1207a9c4b6e6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x6020811020000000000000000000000000, 0x200000000000000008208008040e040000000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xd34d9a712cbc178bb33d3a1fbe5775db18170b67ff242973361ad1e7610b51b6382887b3156cfeab7dd8a723c981683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x2000004020811020000000000000000000000000, 0x200000000000000008208208040e040000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x116f6e7f6f3e9a1e0ef49e5d2d2ee6c81d53fca9ce8c749a0cc50630fcba5b042ef0342dd377fadf973a6d27e845a2d8218d52ede460cf2e138567ddae87b938195639db1f9d729ea1699c2f72c37a6fc⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x4020811020000000000000000000000000, 0x200000000000000208208208040e040000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2cfaaa6cd523ded526f9792fc72a6cdb38866cf6458df0749685e345ef304af7aeeb3787e7baaa32d7679d86f354d77dcd77761d793a4f7e79cd6dd78ce2bc4b65d3959b3c1e9d7b9e933cb8aaa7834f3578d72349904b6f8f342cb9d6638e992cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x80005000811020000000000000000000000000, 0x20000000000000000000800a040e040000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x19b7cf4ba411ae6c72b4a6993cae1508f8aaf5f28ab067752a87ca9f3acd6f70f7a7e3f4b1d0fb17b72b2aff687709aa33daf4cd97592da2ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x2000005000811020000000000000000000000000, 0x20000000000000000800800a040e040000000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x4b55377a971b8738065ee548f3606b936e196f364f33e06a935e645d254f52f7363967ca79a24b2ccb15b834897cd468385a2413d4d8a65a57d53f3bc2bc89a64f8e4c6bcba023d09a39bf2ee481a8c19e64c7472cea34199adb15411c522c5f098bec78a57d5332e47834ebc9d45df4af0666ae5ecb19a275495f6583073a55546e39187030da05c66e9761c5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x5000811020000000000000000000000000, 0x20000000000000020800800a040e040000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x25a62cfd5f01b54e55c97d91044ed406d533e5af8f15cb8f72259f62ebb2e9124acfd592b1dedaa6b9aae0ced77a91ee44b3ff363cac661cd46997aa3e74b991469b2ebb5f1f7351a6cbbd46f8c66fe7899578ce2b15b9b502362472a57fcdf1833c1ea363c9e8f2947037b244f53d9f1c9665ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x200004000811020080040000000000000000000, 0x20000000000000000000810a040e040000000000000000000000000) :=
  ⟨k 4 6 2 5 8 0xa98eea096d975479be4023a6186d002a448e6ab53454071cecb748dfceffda05b0e87890fdaf4b2dd373986bcb2093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x200004000811020080000000000000000000000, 0x20000000000000000000810a040e040000040000000000000000000) :=
  ⟨k 4 7 2 5 11 0xdc93775b837218385bac06e09218a89311a0c5a22a8a5d0da389229e9aa48edbaf5c803317ae0c2024c468e0c698a89fb22b40f94c352e055149a27594acce13bc7a6e7584312f96b370489a0db3e0d5cb90f5b980c19d51d5bbc4deafb9c1be312714e36d0e46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x200004000811020800002000000000000000000, 0x20000000000000000000810a040e040080000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x46d2bdc348f15e64b97a488ec4013666437d99adaa364f9d7321b5c12dd6d17e57982897a4a9751b85cb2ad11afeb6aa809146c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x200004000811020000002000000000000000000, 0x20000000000000000000810a040e040880000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x85a97baa8e948b8ad8cb8d26af0098603072bf9aa732b19aedfecb2d074963b371a355595c1ed7ece50260304aa4ba9a35fb99171b487bb78885869588f65656eb644dcf07a07ca6a3d1a6d43caa172ad1d175421a13696391451992cd02fe0c675c22365c9c598104666c902fe34516d76305782086b8e871b40941325cc16c56d8270333678240badb33aa723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x202004000811020000000002000000000000000, 0x20000000000000000000810a040e040080002000000000000000000) :=
  ⟨k 4 6 3 4 11 0x29689e737d9e13ad33d093e17edc2c1813148330f8bd03c8be92572b4a81367f02d46c39502590f96b71fe3ff1239ac7f659330db241bd575902e9a35d79a96993571c8c73643e197c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x202004000811020000000080000000000000000, 0x20000000000000000000810a040e040080002002000000000000000) :=
  ⟨k 4 7 2 4 12 0x4b654e94f10bb44b98f0b19e83339ae7b288527eb4ebb712b8831f0d1fc91df364f8b4acd78f6e4519449bad3af0b5b9c10c72344d1d1224ccb39a43db83382a55367a87c2cfb47e039b85e14329e0ec73b0b23326e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x202004000811020000000000000000000000000, 0x20000000000000000000810a040e040080002082000000000000000) :=
  ⟨k 4 7 2 5 12 0x1e9ca7b7c2e5b99f61f0fdb85e93afeca5bfb419e53d1f2e8c2ccec773e70ca1c6587bcc86f83390df067c1a805b2e27c0a2860dea6b25b9c6da1c9de6cf0ce94e3295c6dde28fd9d6486d0f0b8db63fd60a4484b8bf0176e64bdca7a36552e3f95b9b0f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x20000c000811020000000000000000000000000, 0x20000000000000000020810a040e040080002000000000000000000) :=
  ⟨k 4 5 2 4 7 0x1cd0dc4bbf36dbfda55c5d249706ee3e0ecd4bb9d01bb33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x200004000811030000000000000000000000000, 0x20000000000000000020890a040e040080002000000000000000000) :=
  ⟨k 4 7 2 4 12 0xe54e20cac6531d7347ea7d2630aa19edac956c35e196f395c223caedfcb7d9a0c1540806684f3380269cd72d40335e2a8863f831c0e9284e1cafb14f85fb49b264798664b81fedc5eb97618129cd3235878590c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x200004000811020800000000000000000000000, 0x20000000000000000020890a040e050080002000000000000000000) :=
  ⟨k 4 7 2 5 12 0xa9a2a55a10a7a7483b3722211b27dca7ba109e3ef72e42be1509daed19c2cdcfb9ad860104afbe436d7684f6bcc91c54896bb6642cc207cd6685f47e8e084cb9e074e9142928a5d2d83f970278e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x200004000811020000008000000000000000000, 0x20000000000000000020890a040e050880002000000000000000000) :=
  ⟨k 4 6 3 4 10 0xe53be56a536ac7036c59f501842e736c65333daefb603413bc0543a1721b5f2a333acd4d6f98ad2642caa31a7b5d8ed7689a234d8f2a4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x200004000811020000000000000000000000000, 0x20000000000000000020890a040e05088000a000000000000000000) :=
  ⟨k 4 7 3 5 12 0x55e967d8cdb6d389e57b7982c0cd982c949c09edce69949d2b46b34ce1368197bdd0985829914f64f25bb5daeed7a9b6585cf66c9d2a4b1bda2579c0e95cf0a93a2c56a1704daef6ff51bfcb7f2f0779a25973519d75946f73518e701b838e997321b042e54dbe6b34ea8919d0c728480d364b2bc456917c86e56c46e06993206c24cd99ed763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x400c000811020000000000000000000000000, 0x20000000000000002000810a040e040000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0xc736a9fa5fc4372a92c781b48888d3c4a8c1bfad8639036c5fe434cc61b7c9e689126b908f28f131dce8c70ce4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x6004000811020004000000000000000000000, 0x20000000000000002000890a040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x22df4f6d663b302c121c06e2099d2fade5a0de1981743b57afc413cc70c8450ada8fdbec498ff1205b73d1df7728eaf3a09cace9c9b0f72c7bbf8f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x6004000811020000000000000000000000000, 0x20000000000000002000890a040e040004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x23a362b0f235dbeb0460cce6fed3e393f49f319bd3b1e8373e10fd2423b89212edc1b8e48623c034f7223d6b91cd12de9e2606ed7c2c86a4dd70f39b87eb768ee7b701988c968813f87fb4bb8d108e4466b90ee1b08ac66f9ecb31c0db3fbd2df24dcac1d827ca29b99a74e9ac266d71e62479a42ee4389f17a369bc7bcd1151d3ad26f8cc723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x4006000811020000000000000000000000000, 0x20000000000000002020890a040e040000000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x7936fc7f65cf82717a8c6dfc7b9f497379b87a5389cb1488526eb7b6837d145a8f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x4204000811020000000000000000000000000, 0x200000000000000020208b0a040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x2c7b99c668aed2ade1d79559b2da40ccf93c6668df636e7563f8249644a9a1371b9576cb669ba4c0f12675125912cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x4004000811020000000000000000000000000, 0x200000000000000020228b0a040e040000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xc48cd95a4cda6671c9322946758ab92aa0ecb15cac86bd7239de4cb2ee37de1dee4cccf9fa78977fdeef34b9e9779a5c8be7980d9ef2594743329e5b9b2f6d9ec89a20af4e5aa730833af3699e141d966b486c560b678cdb272dcd9e5c006763d06f95b33f4f66d7596dd5568b75b945cf49f65c87914bb38ae7990cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x200000000000c000811020000010000000000000000000, 0x20000000000000002040810a040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xcdf4f9f1445c56c372a92cb9e24ebe2b97e4abf2d99c276bc5f81d8334f8550cf16ea6c9c13c561d4774aeff791fd83301ae566c309748ef6b9ecdfd88306073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x2000000008004000811020000010000000000000000000, 0x20000000000000002040890a040e040000000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x12b44164c02e174902751db1c55fa1a65a8ceb55966925599d962a44d2f7b5e6d8ed9983304b1feb98f72ff5ba2f766c98e716f3dcf1133cb478a12dcf4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x2000000000004000811020000010000000000000000000, 0x200000000000000020c0890a040e040000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x21a073200d007cc499ea187440495363294f7c9c8c3d00372c06d9fcd8278700e7c2660582c9efc7da67a8226fb5d6913b2cd4b768026e5c8c3a8eb1ecf45723454c987301dd62b6f302a9ce37ea14cefb1e9065c91c8a89852cb36764e999ea4eb917cceb1e29cbc1eb914764034190d33a3146cd7377dd2eb2c7b1d80f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x8002004000811020000010000000000000000000, 0x20000000020000002040810a040e040000000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x3a890c82f7491dcb09a718698aa938a0ad1ae2b549bed12ea09b29048c9b9c243ba37ff25c258ac13c1de53bbe902bfd2c301a04ca7aedd0825c11c9bae50aed08be2cd5cb91fc463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x2004000811020000010000000000000000000, 0x20000000020000082040810a040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x9bb1784df2c398376b12602b4135912665cc6e77dd721a6a799e0ef29b27980cf4d0c430d490dc9f12314cc76dcbd15ebba6ebc1d80da18dd7c1c9b296fcaf3aa1aa41a656dcdf32af4f36a02af807399c5c66c9a48bc36f0cf3c52381a1cea9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x4000811020000010000000000000000000, 0x20000000020000002060810a040e040000000000000000000000000) :=
  ⟨k 4 6 4 4 12 0x2f2cc04b1e2bd3ccf2f223ae5e14e2e06d920d099e716cb365d74966e4246bf3c9e8fb72b0670966e6ce46ed05bf89213cd23d3b2cab69a45ef6d8e2bd99d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x4000811020000000000000000000000000, 0x20000000000000002040810a040e040000010000000000000000000) :=
  ⟨k 4 7 4 4 15 0x57d2ccf72e42394d22fdad8191ecbb175dedf580737c971d726dc71b9333f3c56a2599873aa689556e7e3481770210d6e79491e0f573c5c2faa8317ce86bf36e62598f415c6349553ee7878422f9de76b72783dbc97761c5ef3c1b8e51b863b55c21afcb31eb976e597eb83f84b93e284a9d4864dcc398aa9f0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x1000811020006200000000000000000000, 0x200000000000000000000408040e040000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0xb9aa96e29f0cf5f04b1b8d11ce6afa15d61a13cac56af91a44cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x1000811020006000000000000000000000, 0x200000000000000000000408040e040000200000000000000000000) :=
  ⟨k 4 7 2 5 15 0x548be6f6d6e71472fd315db955c2d2270b6dffe7e93b319a693087064576e5734db0c76754c16468960c215de068e47927df08b7d445de2f8cc4fa9a0ce42e6e6a9391b5590dd99568b44f30a47cab7b044eeb5c8dfd3bd72e866a648bb93276a9d2ef4eebd46f0aab0c884b0058f18af9a0e73fc84cd3b1f96ee4bd315a3378be332055ae6eb12c32eb489d6d9557a4cc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x1000811020804000000000000000000000, 0x200000000000000000000408040e040002000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xa535b03759d13224cb6469b8ccc668f039a1259d86cce7bbf8cd4c79e33606ccf46d80e6734d95de147990de68f7c1b3cfc213aae54415e24c1dd668972a3de26f8fcbd101cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x1000811030004000000000000000000000, 0x200000000000000000000408040e040802000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x5d748711f241fbadc4b6e90e4bfc8c7cd3b34c8b13dd6ecd93c4bbe20c52fdcd6f892c79b413d36a6d2bfa6dae767bbdaf4ffbf26cbdd22b9a6cc79347b90eabfcecd22a9a252cd0769d93ee827a021913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x1000811020004100000000000000000000, 0x200000000000000000000408040e050802000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x569adaaff2d976facaac94dbb965b58fda2db25ce778555596d72de9fed1e14d73d49e331ed032cd70f24eb0eb990c4bf59e4b736f6006bcd1e7e2ab91ecdf522d8df64fda24e98ee85f313e416d42797a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x1020811020004000000000000000000000, 0x200000000000000000000408040e050802100000000000000000000) :=
  ⟨k 4 7 3 4 11 0x156602745a7487259ab1ca84f65ba3cae130952be709b5dc48491760c699b09df5509897a1b2adec365871c21b97cb5c83db46ee4d6eb36b1489fa1872cec573f1cb4c00d422a51a69f52de68412c848a8d1ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x1000811020004000000000000000000000, 0x20000000000000000000040a040e050802100000000000000000000) :=
  ⟨k 4 7 3 5 12 0x67288b65bd548c3263e4a130f325df529e74db5cf0faaf1d044ec72b63be2d56f7cc94c6d942690b6bf36c90c4f65ba314df080cdd19134c89e4346b1f5cc128279d5795a6d13f0f223942cb73657359b6bf49a05cb1cf32ec6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x4000020811020006000000000000000000000, 0x200000000000000000000508040e040000000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x306f26d7f672bdd9d65fb81e0b54d87f341b5d8ceb3bf109a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x4000020811020004000000000000000000000, 0x200000000000000000000508040e040002000000000000000000000) :=
  ⟨k 4 7 3 4 16 0x22d66e4b86bd71723c34ec90698d3f0c629bade4638df68b95a4c067abac3190d46d32f235ed4d9e576ac742f610b6ca8d1a6058966b44f4db9b84f1da85e6bcbae7a3902ae561e6db7559b3639cd66cd06a341921726cedbb671e754cf6e0dd5b18d3361572b486375c0709b785b3c0307410df9d50eb49b27e96f761a943037cd65b40655e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x20851020004000000000000000000000, 0x200000000000000000400508040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x923997ada07f1ded2bc948ff1cd75404b6dd6c142c1db8d6e34dd566709a198c93bb9a189645fa79227a025bd32dac901b0d18249fbefa13ccdaebafdd3281d519fc9e03b9d0d9843b18ed4bedbfc99669966fc9f0033521d8c549bdeda244eb3cbadd8edc4c034c8f3324d68a852dec5f0b6ab7d18e5084b42683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x20811420004000000000000000000000, 0x200000000000000000400508044e040000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xc1ad932657e9aaf3435eadd61116daa497a58e483a470175824099f8e579bcb6db720cee12ef342543d1accc8b14ed2990a376dd36f69b15967259a9ab0dc88413c19797a409ad1d532b7e72236c0bbecd0974b7525cdd9f4d2ef35092ef3425d0c7693772ffe65b4c7a9ae49792f464a03436b308b06c998cd4b6896f5c7ba0cf41092c1686896f5c84d361eaff1d2639a15763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x20811020004000000000000000000000, 0x200000000000000000400508044e440000000000000000000000000) :=
  ⟨k 4 6 3 3 10 0x45de25c7dfbe9429d66d9a6167e625ecdb6fbf7418acd5534f01a8353e087546e3f392ecfb51adb39067fea010fb912c850d98fdc688b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x88000811020004000000000000000000000, 0x20000000000000000000050a040e040000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2b7a591af16ab78e00cd2c7adf80f2df6cf3aca70698f6594ef3a25cd361e1da17912d7fbe575bb654a76019866d7fbecd1acc5e938218f16c0d112464c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x80000811020004000000000000000000000, 0x200000000000000000000d0a040e040000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7ba27ded41f968d53ee35794124c5a6479b0c5685e63d0be898d3f1094a37bf34998f46908fc1260cd334463b4f1a85d3de9e2df3a1117366191a0188df2991e490569b4f844dd245c99d968c1346d6fc009c968b0bc9eef7426a93e685b24fba0df255ea882676304cae8c181913c4f590cb1744c36cd103306db11192f4d1bbfed7a31afa6bd740fcf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x4008000811020004000000000000000000000, 0x20000000000000000000850a040e040000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1da9dd08fb6cb81277ca69b7489b536bb34a093100cd7204c7e0ea03349866383109bae93f904f2f66991089c81b2d6e2e5871598dd428882b72b783d039de748a8665523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x4002000811020004000000000000000000000, 0x200000000000000000008d0a040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x1a70fc564df7639a1e03d57ca168d8fa2cad87ab6ba595edea4236cb1d0fb2cd6a1e0cf172a2bb9aec34e8e2f85902345a9412f088c19e2d97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x4010000811020004000000000000000000000, 0x200000000000000000008f0a040e040000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x7a60695fa22bb08ba054ef0620cd27783359ba83256893522ae124dd98779b00b1e003e68b67857807ae449931d976cfca41a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x4000000811020004000000000000000000000, 0x200000000000000000009f0a040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xa3466ae669e38a12e9654458f4609f3edf4019e34a35f0da2e63d02bcfab708ecb31262b4a44c68460cd923cfe42a085dae842680aa1e9cdad8785d2f25cfa188ec6cb4780acdc89e3b2e788b4bb872125dc383cc1647a48ba5f3cab667236c7137615b4890b2ad0433ac15ebf1cefa5a9419b75dbb825c9d0fd3c3d085d8f4ef95af5c47640c0e02787e3019f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x8000811020004004000000000000000000, 0x20000000000000000040850a040e040000000000000000000000000) :=
  ⟨k 4 5 3 4 8 0xb575a37bf24b34ab75296e87f4cb7b1b963b6f6d1ff9c110f602b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x8000811020014000000000000000000000, 0x20000000000000000040850a040e040000004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x28d84a91d7af26899c63a714e10f5925fe704b1856937abbaff2690b65bd1159893fcc379a21663d2afa978b7c73c2de932d76f767038a45b179d3166824ccbb5963a85eecef6d12ebfce0ec8d63a1913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x8000811020004000000000000000000000, 0x20000000000000000040850a040e040010004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x12d1a56d72ca6bab9363ead767963355ba9665e12a282b71b414a4b14d04ef89ee6d31e08ccd32998666a57fda61c1007891dae463b976b6b87680d4990f6f6f974444cd234c39e5314d0666aeadaed96d6fd99873bda7350b2ee6a2408f8f6aee6cd5aa425e83b3351163667e5a642f648f0f9e90707225c72c345b43f2c077fd8af7788b8d04bf8d52d09c5033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x10000811020004000000000000000000000, 0x200000000000000000408d0a040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x6281e3c8571d9666ef23ec875e52701809f77523b27c6de2403bad382a0ce6fa365baa4ef061162ae92200eebd21a6eb40fa0182441cbba74374c9fbb63bf3259a6d43a66d76a4fd58e078a72d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x40002000811020004000000000000000000000, 0x200000000000000000409d0a040e040000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xc515c6efb346240cccdb768bfd68fc6d74aa5ab315b2a4325a25f698fc04bf5a0986424c3ec3daf466b76f0bc680cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x2000811020004000000000000000000000, 0x200000000000000004409d0a040e040000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x18ba4a58a77e921669d664bfdec980c0e40590336bbeee01a126878e5d77225bc629dd7f59d4f82b3d249b0b87ed687d8c2b7ca92b7d596fac0ad20188bee881541b7a176372eefb77bb7a220ea2dfe734bada2da2b3dea834bb5ab742bad8ed7542ecf7a395e00794f44bed2178b4db9f3c60cdd69df6dd69b2cc19dcdb2e168d25ba9007ac41913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x100811020004000000000000000000000, 0x200000000000000000409f0a040e040000000000000000000000000) :=
  ⟨k 4 6 3 5 13 0xa62fabe8130e8b96b023f7722e2b72b5491c8a8f639509a8d0ccb9e00f720b9e441a2b385a85f8e284b4613b789ec6c9324a01c568e96894a16890bdbe94e68d3fc913a1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x200811020004000000000000000000000, 0x200000000000000000409f1a040e040000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6a8d739a070adb314e00faa1de2ab6a2d0ac86d34c7e21aebaa44834f554980ceb41aa4bb90c52064e5eef6bb1887a91161cc13bc81a365b9d12d0a3abe78b746977fdb0ce5989643b2fd49b18e75ca68745c48f43a84d4ac4bf003e5a876495f2353e2b226ca1cd06100ad2c967377d4d1618e8c69ba82580d342f6bd5fac50e7c90e40ce6c318072eba3bf22e2580e8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x811020004000000000000000000000, 0x200000000000000000409f3a040e040000000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x2dd7f805e87ea85fab48bf1da91db2d92e60b42f219d6134ef066b2583b5c3658617aa448758d3854260c996e14e372de6c90c356d96ec43c61a2890edd1b8d4980ec90663d612b4ca59b2d7ae4368472bc943f5559adec9fce570b5c88e86e943c0a8fc910c3dac69d8fb20186d0522660f650112b3c54b2ac96ab7f1913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x4811020002040000000000000000000, 0x200000000000000000000408040e040004000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x294950e35d8248ea99a74af2fdc3619b0bae1509be48bc2830da54879154ee996f61fae8761d57950e5d76bb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x8004811020000040000000000000000000, 0x200000000000000000000408040e040006000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x3950e7945b5fdd10723b9a63f6b9e47434c857221d62af39389344d870876592a4dd391e29139ac5229be08f4dbb966a95b0c39c6d4abafc99af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x4811020000040000000000000000000, 0x200000000000000000000c08040e040006000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1668d7c3f042d93e042c7babc59b83b8e3900f955942d872a2a89227534b96369a03a9b02a6c9e5cb180c26090382c351a7474ee9dd74b93586ab8c067ce874b87870f98a133bc13cc3a60fdf244ccd1cdc807ca61a972a6a5563d3f558e7ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x400000811020000040000000000000000000, 0x200000000000000000000408440e040004000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x7944d9bedec8935201e274ab88d424d763aa16db39d7e551a7445a06196dd013463f2311c50d304493445d2a70df37cfa6a4a883225db24ca00c3101cf0b140f85967c9039b2d76f9ba62b642b959538ac46d179647785a54b3dc5f329a9594ea9a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x811420000040000000000000000000, 0x200000000000000000040408440e040004000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x306e0d42756a9126a912ea483ca729ccd6b329d4d6ebc1eb930feac8b9c8537e72b87870a6cac80e1f3aa2174b4a9840f24647d5c2f0d0538c39b72617c03935d8cb691ebdf461f4bd51796de186d6391e1cc065350f459ad15efa3abb1d534b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x100000851020000040000000000000000000, 0x200000000000000000040408440e440004000000000000000000000) :=
  ⟨k 4 7 2 4 11 0xd4e1763f6439ca9d30b85c4c976dd7ae44ccdd29de9803d1a8742733709eb973870ac887d5d97798e9be7b4c4fc539271fcefc9684443b90ca9e4db6cf5c8113e6f3b836e986d8029b91b5bf3214efabdda538a9f0e123bfb9d6422a81ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x851020000040000000000000000000, 0x200000000000000000050408440e440004000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x294f3c14935a1012bc3eee5fe8a6b9713f45339239b344580ea89942595501367873a523cc68c2df29952fa4f4cd6d902a73de15e45c570b2788cf6a97b3c3b9adb22a1e456432a6e348fbefb8e3e25d6a93beec932a62ae00e7ccf3393e513b2fc9b2fcb3aa62362fc252ee37af9a4ad09a0f86c5f85404985efba736cbaa1539ac9a35d53ec981f4b54dd7a39cd9ac29bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x40000000811020000040000000000000000000, 0x200000000000000000040408444e440004000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x15954a97b9c24a116faf423f7048a76ba161086fb747a5ba448af9a418a84c06a0227e70c5fd5a3257e072c88654ed6b1dfbd53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x811020000040000000000000000000, 0x200000000000000004040408444e440004000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x3566faa60dea439d7d9b25f6adb85d4bd5b24da104e75734fce16b33913f45f6c16cd5b6de9f11067744e536cb21953fc8f0f83901a0483b1ef8faf21a434bf785eb975a71f98ae2a96eb48b6a98245f77d2bd39824ebb081e821d5f8d7da41f14db40e6396115d9654c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x408000811024000000000000000000000000, 0x200000000000000000000408040e040004040000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1121c839375c29e292a715f0a553c3b8a5c69538aef9cabb30ba9e9517e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x400000811024000000000000000000000000, 0x200000000000000000000c08040e040004040000000000000000000) :=
  ⟨k 4 7 3 5 14 0xfb64901ed219cd7e1644b71a734db88df1a96838585053c3b9ac0b9ac3c2c8765ee43ba9fd93521dc06f6294aa1a3df10dcb32cda9168b70f21a274605b0cd78ee301be4d8094af840d35b45cad70d680be623483a4db95be6258732188c9ba0b428168f6c9b6534da157cd4f4a7daa7bcdcbca990c46ab054ab8d2968c22d368f7c33734a9c934a34be48623d18e46be901d4fbaee690dd1b8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x400000811420000100000000000000000000, 0x200000000000000000000408040e044004040000000000000000000) :=
  ⟨k 4 7 3 5 12 0x75bbe336001f32deed4d60d8a669048937667350825e69874354fe196d3adaae7536c7a7ccea860cee6936dbe8093f6a5f0b76f46107d76df3a5c8d98f4bffecb3d83342689c2baf478b43be31b6a161463624c13779f28723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x400000811420000000000000000000000000, 0x200000000000000000000408040e044004140000000000000000000) :=
  ⟨k 4 7 3 5 12 0x42e350815a3e00910c6b878179cd481e87cd2338a4289361c542d2df06942e6a299a47bb1cdb9fed427edbbc2f3aef2191ee9d0e9d9933cbaa624ff685e77ddeb34ebc9b954e872381ac790f35870f163bc522b61a1364814ea83685f556b62bdc85fc3aa68b781f33cf1f46960cd4bc1a7c2045f5c7baa93ae2a47a0b2879aec74ae06df723e892783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x400004811020010000000000000000000000, 0x200000000000000000000408040e444004040000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8b6eb20f3d571ee9f7aa033076f30deb6eb421d63b62bc1b635275d0cd4528379b75b45a63d21de78130e5a9b701e3a00cf97f9cb79fc8dfcbac3680aa675893dce8c16b0bb78930685fedb1fe2d100b12212b31db0c79b8352e96abcd7a9aaf6001d50f76c56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x400004811020000000000000000000000000, 0x200000000000000000000408040e444014040000000000000000000) :=
  ⟨k 4 7 3 4 13 0x24fbe0d3e04d52cb6c071833c4ddea9bbcf8a5b82184dc4c5771036cf006c3a2190d12f8971917f4ca6dc7dd884bce8f28bc619f15cd36e66abd73d26f98dae30fe84d0b0cbb7e0c2800c199276b80dc08e7dbfca2b47835dbcc29bec04e8e2a29e0d43f66fd04a87cb35b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x400000811020000000000000000000000000, 0x200000000000000000000408440e444004040000000000000000000) :=
  ⟨k 4 7 4 4 12 0x1e909a4584dabd4b701922ecdde9c0ae37d020a490fba72ab1278335a7cbad484dc2e284b0ca3745ae604f1c4550b6ce54c198668981f023ef7441daa427a3118e72aa825e162982536f968c470a8d0e16009356f340ce292b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x4811020002000400000000000000000, 0x200000000000000000040408040e040004040000000000000000000) :=
  ⟨k 4 5 2 4 9 0x25ee0d2bcd904600325b0486e742e60f114ba2c8d59a4de3b0aaf756bb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x80004811020000000400000000000000000, 0x200000000000000000040408040e040006040000000000000000000) :=
  ⟨k 4 6 3 4 11 0x7a6c62a2a500db387067c5a8d0de92d3a78cbaf92d1a629bb5a1c7d0acf59b6505958adea1f8aa9db6da6bd73602d1a45d2c0749e3d29f3b2c8b15d1e91aeafa9ce506754f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x4811020000010400000000000000000, 0x200000000000000000048408040e040006040000000000000000000) :=
  ⟨k 4 6 2 5 8 0x792afaaaf0db6aae83c1b95dac1f36a1334f17a4d140c490bf19a5c9878591a90f233659c138603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x10000000004811020000000400000000000000000, 0x200000000000000000048408040e040006050000000000000000000) :=
  ⟨k 4 6 3 5 11 0x358fd147db74c7a35bf612d63bb206696281434ac9686d96090dfd30e807a1f0f66d6d18d9943af3b6ed90f975549e753daee6893d486fce96d837bb34e9db624dc528723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x4811020000000400000000000000000, 0x200000000000001000048408040e040006050000000000000000000) :=
  ⟨k 4 7 3 5 12 0x466a804c3a6d1e51749c4edf30538dc8e974fba3e5d74d3ba4c96e0efcf66e9caa64a97c2646a40482437f87b3a70c07437cb1f1607ec75b79dfa62f1607434bf158fc581d164348e83068173183028690d126c385c943ae033c1e6419a3c1a9dc86a7109d6d01fb0e6a770480e87c305a7ddb284e95080cdd6893734322b200d36d8dd40ba571f65ea9c8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x8004811020000000004000000000000000, 0x200000000000000000040408040e040004040400000000000000000) :=
  ⟨k 4 6 2 4 10 0x3325b4eab80dc098305a019887a5b4296d03a633408bcc29ba9555723f4c80e7c94ae678cc1c061c19e374768ed3a6bc0a6ea6ce2e46198c8330e764e926b678c35db070e61d280cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x5811020000000004000000000000000, 0x200000000000000000040c08040e040004040400000000000000000) :=
  ⟨k 4 6 3 4 9 0xeb70f1aeda6a2f23854b2be45fc18668bdc693c383b26a914e0ee9e3800f7443f8baf95d6c9c79d2853c78fba7ca87f2a9795a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x4811020000000004000000000000000, 0x200000000000000000040c08140e040004040400000000000000000) :=
  ⟨k 4 7 3 4 13 0x1594672f1e37cf3b51e634e51bf48a68d3ba653509c564ed4952b864797df003372bdf7ecf629d5e713d1f2e110d09f250935e5639f135b993e8c14b0314dd3864f82c99f321a8c2e21fe2140bf1f74d86a961f2b4260cde681c572f4269b4f935827dee888550995f8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x40000004811020000000000000000000000000, 0x200000000000000000040408040e040004040404000000000000000) :=
  ⟨k 4 7 4 4 11 0x72406ede4aa452e2b062658fb192d53ed58faac96a17e3d3d9334638662b21a85e357064306cfe6963e2fb04db14b03a31f7cf460c426b9005c26edd325b75d4bbda9c567543b79be254f1a60cea9fa744cd63d8e35d66dfe5c455e60b0c1954e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x4000000004811020000000000000000000000000, 0x200000000000000004040408040e040004040404000000000000000) :=
  ⟨k 4 7 3 5 12 0xc4957efbae36af1e61f65830fbb662aeb31be6d6ea2b62c1468735281c62d527dee92b061a78ff0c79853eef8ac96a1c5267521f33ac9552633ef65df33c81c66a512a906fba8ac1875c5928d1f106f9baf1f641935cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x4811020000000000040000000000000, 0x200000000000000404040408040e040004040404000000000000000) :=
  ⟨k 4 7 3 5 12 0x34a2cd651912b34c55314c570b419ab354e2b1fc7aa6c906759aadbc954b8af06dd21f492b5e7ca6771aa4ceb85b4368d6cd615ecbc4a24c6036aba118bb192ae73360ac7a9557c5e9dbe8295a6c32e3548c093d3c490d12678a0335664b616f175475d299ce364dda674a7d00af65e0dd20610b1d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x4811020000000000000000000000000, 0x200000000000000404040408040e040004040404040000000000000) :=
  ⟨k 4 6 4 4 10 0x2e78f1a92e8971aadf6f8ac8ba35238a70a4245505649fcdfa42dbf6682692f55d05e6c5d64c30a7e968f6d5bfa6c7836cb31be78faa14fd2c5f5452ec4bcf26857b2ce94b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x4000000000811024002000000000000000000000, 0x200000000000000000040408440e040004040000000000000000000) :=
  ⟨k 4 6 2 4 11 0x436af7183df38175efccd6907559d93b14f0da2a6cf92ace498a755bd97918d96b1eafb093670ab3927d928ef1ce9b1734f14d8e3669e5654c173c2e5d582cd736e54eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x4000000000811024000000000000000000000000, 0x200000000000000000040408440e040006040000000000000000000) :=
  ⟨k 4 7 3 5 14 0xec84d6eeca24819decb4cedc34b0f0fe077b95967cc57e8f8d35838ac8720992a735dbc773cd67c018d6c35e6dafc020e15cb1c82cd713dbbf8f0f05c8b3749034e70d96f83afae828bb6e82b73d1bf3eae1c2e841b438c7257180d52071581bf772eaeeb4ccd72412c44381a3ab89b1c4514fed18b20e897be296cb45bb34cc765953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x40008000811024000000000000000000000000, 0x200000000000000400040408440e040004040000000000000000000) :=
  ⟨k 4 4 2 4 6 0x7da85c7bb17c052c5ac5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x40000000811024000200000000000000000000, 0x200000000000000400040c08440e040004040000000000000000000) :=
  ⟨k 4 6 3 5 9 0x5b694878a03458adfb83f42ae1f98af8f4b858e25ca984da5a4a4db703dd867b4e7385f35aea43698f6cb6f1eac71c938cbf0a93cd948bf5bde3dcb41f5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x41000000811024000000000000000000000000, 0x200000000000000400040c08440e040004240000000000000000000) :=
  ⟨k 4 5 2 4 8 0x12b6dbf2c7efaaac45aef44f3586e5865f9a13b2ec904d26ca5e8d924b288c5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x40000000811024000000000000000000000000, 0x200000000000000400140c08440e040004240000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1edf1a7c4d72e53626c5704c6654fc6cf033c5a179cbf3448be2425924d32a7d98ab1e81df91cdae0f8c27a596d7efd5fad524a16d7e71353b95f15d51533a7a625ce52f9cb174d81d161cc26529f86d9a388e623709ccd926c345a9b586042a457d963e04e438236502fe22ba8edce11b85c7709ae0a7623649b0c4b7542f1986eb9d6732394b0cf69e134b6c9363604d26d71b922a73c5e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x811024000000400000000000000000, 0x200000000000000404040408440e040004040000000000000000000) :=
  ⟨k 4 7 3 4 13 0xc4f17a6e1b6cbc2d1f09cd3f3c4e27598ed012cd9b24b6da173e59341da81ceb8f498adf3d7c5ebb68fc3b2634f33c073b7a17a3f81d6fb528c7c04bcb6f0d153bcd3d3338a4b93483aa67b58fa212f961c244695d6d0dafb44ba194f5f374e6be180ed792aded586132a25d9ed0397ec76d738af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x811024000000004000000000000000, 0x200000000000000404040408440e040004040400000000000000000) :=
  ⟨k 4 7 3 5 12 0xc1b65f9553db385d112a1cc553eaf5a6cecff392370fbe1e75d560a7941e6d3af8b54ab72aea92afa5d4f901d5373879d755badbcc9348363b50e62a9acda24a3af8bba6eb6a7555be415928363e0553c1a979d7c5d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x400000000000811024000000000000000000000000, 0x200000000000000404040408440e040004040404000000000000000) :=
  ⟨k 4 7 3 4 13 0xa52b4f100735b57a971f1b78f56fa5c6d5ee07bae2b8cdaaf77a61956e83aa71b6afd3d7283eadf8b991afceafb2f06d5f8361371bfe71739a0234a3af163324d8a32fc63e2827a028d82e0d63e2c6daae2bdae80664bab5e6fb74a4fb2c3344b9bfcec90e424b9d655d155e6605686e37ab11cd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x811024000000000000000000000000, 0x200000000000040404040408440e040004040404000000000000000) :=
  ⟨k 4 6 4 4 9 0x1f234ea14bcc83c5beeaf729a232a7a475558aa4d0ee610553252561c2446034cd51f203abc46ab38ae18a3af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x40000000811420000000000000000000000000, 0x200000000000000000040408440e044004040000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4e4a6df770536fbd5e47d18345b3470a5c9338c6b7c1ec2aadc7bae2898526b54b2df1a6df7c2ec7d5dcd0483742e14bb93670a5c2e1fd58acd684ed4b6a13aa623d5baef8d0a4d385a6bd361a544371a5ddf9cdf4763ead2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x4000000000811420000000000000000000000000, 0x200000000000000004040408440e044004040000000000000000000) :=
  ⟨k 4 7 3 4 13 0x7cc914f51a35eb64f8359b918dc6b8d53e2b62c86ddefcb3ea646b954c93c1ea52b51b87b1e29198960c5e977cdf2b3406f900c7dbc8fbf4a1a568aa583836e0281e2b71aedb9bc962f4256a4c77da340cc33273ac498279227d0d489bb83c3d46c8fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x811420000000004000000000000000, 0x200000000000000404040408440e044004040000000000000000000) :=
  ⟨k 4 6 3 4 10 0x7913e2d960f7139d6e4fb66b9cd4da3589d52c5c8ba655d93d50efb275590769bf1306c9c578b88ee98ed14a0f8964eb6a56ea51f11835089c3a52ba7e971853e2d73842b841c01d534b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x811420000000400000000000000000, 0x200000000000000404040408440e044004040004000000000000000) :=
  ⟨k 4 7 4 5 11 0xc5a85b7a9450315eb90897e99e9ecb76fb6ed72876331edb7429d8dbd72879f06a87c589c199ae1d4a334711c299c458e92c7ae40ea5e97c3c5b6cfc5da5b6e9e96c34068abd3ab1dac7a1d8ec9d2e4d429adace683726d6dd8e743e2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x811420000000000000000000000000, 0x200000000000000404040408440e044004040404000000000000000) :=
  ⟨k 4 6 2 5 11 0x1c6988ca573959b4333fe4cf8dfa675e95e2a2dd6ccec5d8e56862629caa339cb023f118b45c226faf752f4b0cd26af7e667e592635de3d2b0eec9752d2ee9cd7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x851020000000400000000000000000, 0x200000000000000000040408440e444004040000000000000000000) :=
  ⟨k 4 7 3 4 12 0x6a7d3a9bed8a6c9ab34db75c4f06dd7cad4dd733d1e69f9badb26520c29d100689e0ce3824869b1060ce3c0d96e71fa1b40c7a34a68a55d4618685e198d8bd4e9f864ddda25fcbee9d583311d67845763251047d009e19176d6ff24964c9bbbb639eed2bdc8d4666a09f3ed75ce28460cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x851020000000004000000000000000, 0x200000000000000000040408440e444004040400000000000000000) :=
  ⟨k 4 7 3 5 11 0x10344f63ce746e368f4a1e74986790ef54d8b9cd5306735369f2ab81be0788305abca9d978a47e538d8e69fd5c0d43e96ed81e0aa695d242b81cfb812ebb8d23e5679aab6c1915d2ea995f1619e20cd12bb9b7ba654c46cb7175de21a4340fcea44a9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x4000000000851020000000000000000000000000, 0x200000000000000000040408440e444004040404000000000000000) :=
  ⟨k 4 7 3 5 10 0xe9a8dde6b73b3eed9cd9e49d97aa73519a5739b1a963a57d341377fece33726298bec8877de7395c9362fd287b12b6cfd5dd2a6cbb159e54ea946f125763c9b739f5ac363d2a96d9f0fb2e13649515e0be663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x40000000851020000000000000000000000000, 0x200000000000000400040408440e444004040404000000000000000) :=
  ⟨k 4 7 2 5 11 0x4dbd525d2bce5484782afa5df490895f670255f347027233a5b789ec909c2d36c7d5d509b70a8d6e6a4a36cb9ca8dd25e647849a90ddaf4b06623b9beb72b2338438234ae69df77c6c93116744a247b1a137e3adbe4d17bbed12deb8e40ba8c5e75b447398ac7bb7c61bf087a5d518b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x851020000000000000000000000000, 0x200000000000000404040408440e444004040404000000000000000) :=
  ⟨k 4 6 3 4 10 0x2b1e0b65e6480af9c19db741bd17f49ad21d5654c23be94dbb5c8b60a9755f1623f1bf98ae09a67a59cdb6fab741a56e349b31fa79c611b67d5e631da15f4f4aef9d97⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x811020002000000000000000000000, 0x200000000000000000040408444e444004040000000000000000000) :=
  ⟨k 4 7 2 5 13 0x56d26ee5749befa7917a2d61707a7a2df726d24ed4c6f9aa72cb9b5b6e934e93a7f2f1f0a49e56f9aa72c30dd2cd72bc05d868daeab81a0b35f2aa99d05579a5b71c6e8d82966b55847ba5586c9a6092220e9be619229a7959534a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x8000811020000000000000000000000000, 0x200000000000000000040408444e444006040000000000000000000) :=
  ⟨k 4 6 3 5 12 0x314025c26dd77da947198f14ee0a8109d56eb4cf336c92311d24c41cbb803e64d4222ea012713509c69ce2699d02134db35a575b4d5c6690e272eb75b6dfe4c7a66b50763d2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x811020000000000000000000000000, 0x200000000000000000040c08444e444006040000000000000000000) :=
  ⟨k 4 7 4 5 12 0xed0a0cdd2d2ab305d38334084798c86e96f94aed6e91649a4dfa4af49c60309b646512cc3d7d4d1e0b4f914f848c26952eb88db264314dd695977cb8c076b04c3e9573cf1312e86e734f24ecb3a1a41b386caac879588d96efd5a5a1dcda3e974bbdc3854e4b7cbe5cf945dd0b69a3c2acc89cef2cac34bc6f965f284e54c87c9b23a74b01b29d2eb49e0690d96688342763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x8c00001102200000c000000000000000000, 0x200000000000000000000008080e000000000000000000000000000) :=
  ⟨k 4 4 2 3 6 0x11bb5cc685e45d2ee0cec7573c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0xc00001102200008c000000000000000000, 0x200000000000000000008008080e000000000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x449f7ea29ec504d4af6b8cdb7f8e0c3a6ec⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0xc00001102200000c000000000000000000, 0x200000000000000000008008080e000000080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1adb1c8bb7e70b9927af219cd42e66e93b231bd4679a56f4a603466865e9c964066e93a8e8d0521767bca63dd96e619c0566d2dee0e09e5f769d8b58913f927783bb2e7d592f46f0a69bd5f2d29f925c9b333e76405aed2ee6c79a4379a036ab08921f8df5287b8072c0bfda97a91cbf2000ba8dfed3e0572867e39f32c19694bade6fb30fc37becddbcd3257ca61bd24f3d6e1fd8e3b238d43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0xc000011022008004000000000000000000, 0x200000000000000000000008080e000000008000000000000000000) :=
  ⟨k 4 6 2 4 10 0xacbde036c9e3d6953bbe9b79a6ac998e66f2a36592d3a17ddf419d46fd23cfab35c38d0f6f16e70f6cdac97713f4df7de6b8e268cef2cc20345cc01f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0xc000011022000804008000000000000000, 0x200000000000000000000008080e000008008000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1769704fe4dc1bd676f6acb37de8bb974a5978d1772f69266e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0xc000011022000804000000000000000000, 0x200000000000000000000008080e000008008008000000000000000) :=
  ⟨k 4 7 3 5 13 0x464d225d1e2714ea6997e99c94f67205950460c8a665e9f4ce672d47cf6b8a78329ccd138306f64cc1cae53d1ecb96aec6d7fb5bbe0dbc4980f4275d01f3439f19a55f16ec771a39783d4f645f665b932ddea7967265d939cf77661726899f16315ccb79ce48357cd8cd8fef718efe999e3d7d90f7bbcb99f32dacc2ae35d7334ea7f8e4cb7ee3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0xc000011022000004000000000000000000, 0x200000000000000000000008080e000008808000000000000000000) :=
  ⟨k 4 6 3 4 13 0xfda8ff73a51fd87dcd9b59abb344c6957a572c19d38af60259e66dc07299f7a1833bc9a88e2b39a2dceecb5dfcb938ef6bbf9f43071370fb7d778ae09ea5db9925f1503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0xc000011062000000000000000000000000, 0x200000000000000000000008080e000000004000000000000000000) :=
  ⟨k 4 7 2 5 12 0x59becc39a6e839acd0ee7cd16ee65e4a5875ad768d1f7b5b2ff57c3b4e930f857a2f568dcd3a4921c53b306c309b793a12ea584d1cc575bceb8a60dcd7689353796c93722dd8ecc6977d216ecd963d22fde4b766c0fdda6ce6930ab1192d1219703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0xc000011022010000000000000000000000, 0x200000000000000000000008080e040000004000000000000000000) :=
  ⟨k 4 6 3 4 11 0xc4fb21685e63f1ad96954f8a6a71707fe06adfc006e30ac2681fc9ced5acdf619783bc977a5bc44629b5802e4642f6a067cbc33e7090e743aa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0xc000011022800000000000000000000000, 0x200000000000000000000008080e040010004000000000000000000) :=
  ⟨k 4 7 4 4 15 0xdab7c52ed5be799f36690159e6297aeaef2e58cd7a717401796d7af66991ab718a696dd1496f3a38d76c0f0fa428714cb325967d9e0c93c069e265606ca4ced2635c7b369b4721eb0e067cd2b19b2adceac6bb2c1e1a13cee3b878f9bd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0xc400011022000000000000000000000000, 0x200000000000000000000008080e040810004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x4257365a914fc4eed28d45d039702819649265de23edb7504fbfd895d4d23fedb2619fbc99c240ee45bf12c39e78305b87f218719b875a31f8acb3819648f873da95d0c938780b3687c33e77b6c9943589a8da53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x100c000011022000000000000000000000000, 0x200000000000000000000048080e040810004000000000000000000) :=
  ⟨k 4 6 3 5 12 0x2485f2a13607ec4add42f5cad61ce0a5c2d0bf06eb619b94dfa4adbee78431e4ac2d96760f9926fb97369a77cb006b952f659972a09f32e765cb02d7a90be79b356ff2c39f3ae50fa6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x8000c000011022000000000000000000000000, 0x200000000000000000100048080e040810004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3f6b1e2f0cb1f07a90e79b4b2e459eae7904a26ccd26539cd66eb14ed653fe029476e4ddae68cc16b9f3cc1ade8b4ef720e739e1d9f66ad76a401650b75e2c0b69bd7bcd0abac59b0c36be7af72de6dd79cca6d0ef991f466cd6898265bda9bb5e3b857564b63bf2a52526585775ad7a9caec9c1c05bc96f0cf9b2d3bc969de7cc39fd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0xc000011022000000000000000000000000, 0x200000000000000008100048080e040810004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2260bea457ae5178ad71bb3e52ddd2d8ee15f4ed5bbf67062373144a7536a6ed332f29ad6ea2b6eb0e7190bd2681f7441be59ef94f9518678cd0adcb52b78711be072be7598bf5225c460c837b4c66d56c305b05e79432ce93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x8c000031020000000000000000000000000, 0x200000000000000000000008080e002000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x3b22706f99c1e1f41b8e486a384c36a8370260f15192668c02bf11e5862eeb992ef4c8b3f902ac2b05b2148d7933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x8c000011220000000000000000000000000, 0x200000000000000000000008082e002000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x49a8a658d212b4a7c1ed8cc7c36cbe07a5086c9acd46d56f3e45bd2e96ec19f5e394a56419c431a2b32b9237afd2271aecb270646786631af16c387bb8da5f2b9cc0df2b6884cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x8c000211020000000000000000000000000, 0x200000000000000000000008082e202000000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x2a99e454de3a82a75378f01ab95a79b3de4ed2cc7a6d3c7a9a8cb11a9580154722e77e582c8b1ab7b00e4306b69b67da8db5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x8c000011020000000000000000000000000, 0x2000000000000000000000080a2e202000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x1901be1e806ed71acc78bdadf81e92e10b31e873c71930a06b91dab37f017b93578b42f1a21c26755100ced8cb646799266f04a3d160efcf24857aadee6b4cfe5d2d83fa6cbfe7c061d2d4a655fa726a8c2bd892aee7992a1b33a9ae5f13a74f87a4fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x20000c000011020080000000000000000000000, 0x200000000000000000008008080e002000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x43fb68ea465dcd51db0d2cdc3203e521f11f3dc92681962aa3826936d3895e3510eeb72f5304064664f167eb0de569f34c8094c9775c8c1c40aebb66f5d476efe23689e214d92b4d554904c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x400c000011020080000000000000000000000, 0x200000000000000020008008080e002000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x15bf931d80d01a5cf7983bcb26f0431bdc20b4cc6ad046c3705a45af3680998b3453ef0401aedf0f5e7c56d9326603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0xd000011020080000000000000000000000, 0x200000000000000020408008080e002000000000000000000000000) :=
  ⟨k 4 5 3 5 10 0xfcc10f951dfcdbed4e4dc19de46a476ab47cc9e3c2662cd068f06f21aaaac531a291076c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0xc000011020080010000000000000000000, 0x200000000000000020408108080e002000000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x1d429d519ba93219a4d39a43b03c6b80e459948d709b5019f3f5f4db75035aae0e87a619c0266498ee67a8876ba83e13349af362981960415dd6f926f19badcbb5daa8804e87de168172d63997758567358e0cf2104cd5608793e6359cd6bf5345c86e5dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x10000000000000c000011020080800000000000000000000, 0x200000000000000020408108080e002000010000000000000000000) :=
  ⟨k 4 6 2 5 9 0x12b60b933e6fcd21f5de599ad386a6c8e4ffc9cd2e644d3244c5e957b02b21dd66b51df28db43c1daf1373a9a4c32c59de59947f6327d2a39164a46e6bcdc9de47153bc8999603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x4000000000c000011020080800000000000000000000, 0x200000010000000020408108080e002000010000000000000000000) :=
  ⟨k 4 7 3 3 12 0xd5d9fb42ba31f1ed2341b47c189346165c8568d7b65f3ec893523737c8378ab4c8b6d32d728df2b56d953db2c6a48a6bb49be345c8932dead7d203716488a623b1b202688d798ad44b7f9c218ad6aeefb49375a75bdb7c1780cb22cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0xc000011020080800000000000000000000, 0x200000010004000020408108080e002000010000000000000000000) :=
  ⟨k 4 7 3 4 12 0x8370e6344627dc3e2dcc2b3489749b230bc26b2d11b9714ef24441a00f98d35cb7149e27d251f13d47f609339a0ddb9de56bc53b4e951d6a3849bf2dd76ced345ce6ba9a6ecb68342f49a8ca07590ce6d8d26644d06c0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0xc000011020080000000000000000000000, 0x200000000000000020408108080e002000810000000000000000000) :=
  ⟨k 4 6 3 5 10 0x63e96ac38ae1fd824dcb2cf37c38d3e59114f76a376e2938da0c754bd06936e88645d1572d99a25d6198b351c2d04ef21c8fda45d9995f4d58b0cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x200c000011020000800400000000000000000, 0x200000000000000000008008080e002080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x69d19b64f8f75b2fc7c5313ed0bcde7e9c831b14e59a8cc85507d1068331a63bd1a266df79f2d49cadc68bd92b77e378b1482d8e73dd690df10660ed6d17da2330db3c5a50ef37e90ae35d9383289a1615ead47f36daf7fbde6266eb42b4192dbcf85e83459a12214cce89de716daed0b2b6acaba335cbf535a2f353d5c66816bc61e2a0abae4dd99575cbe3bce86737e6d467abcdd342daf8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x200c000011020000840000000000000000000, 0x200000000000000000008008080e002080000400000000000000000) :=
  ⟨k 4 4 2 4 5 0x293156589c49d7a443553bf1215913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x200c000011020000804000000000000000000, 0x200000000000000000008008080e002080040400000000000000000) :=
  ⟨k 4 6 3 4 10 0x550db15bc3ac46b51370a0cc9f443ac29233c9f75a5a499a0d0ac6998f506c33465e54b5526f0453dc9c55e74f379fc9c71b3c857e58d789553aecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x200c000011020000800000000000000000000, 0x200000000000000000008008080e002080044400000000000000000) :=
  ⟨k 4 7 2 5 11 0xddb27116a95d4fc08b61be0a1230db8b519d0906bd5e4f45838a6159649980b27c26296436ff7a6d3655bc118d384f2d38da97a7cf6e71486e69148d1c9f960eb3e97274351da8ad8613353e2a5237f96a4d15eb48f8697abac0b86df2c1db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x200c000011020002000000000000000000000, 0x200000000000000000008008080e002080800000000000000000000) :=
  ⟨k 4 6 3 5 12 0x4cdd76085134cfaa8ceafa05f5344a4335da62cf16f50a19b0e7986569be5f36b9874b519e967f5230c85caa9c6f2a7ca67523955704f94968d6e4195a6eb758134cbd05033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x200c000011020008000000000000000000000, 0x200000000000000000008008080e002082800000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1ca2185267bba9f30586e040442dc68a4d43dc6e4a23693731a966a75dd86a95dcd9a433338a733c59798dc1a16e391e263f3ef6cf5498b41aeb9a06a7dd0b71a0d76e9441a4340a311a65badb3726f9a3d5150b3a504dd4f9ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x200c000011020000008000000000000000000, 0x200000000000000000008008080e00208a800000000000000000000) :=
  ⟨k 4 7 2 3 17 0x6dde0371572e04c1995e477e579d6d7f6a54eaa879709cae57adf6d69345bbd24d73c684bfa9a6fd994ef30cecfe9340bba665e686e4d9399cc8e6d4bb1aa78d36b19be5b7351b649b9f0f27ddcba1709aad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x200c000011020000000000000000000000000, 0x200000000000000000008008080e00208a808000000000000000000) :=
  ⟨k 4 7 3 5 11 0x18d31a75ecff688da2c99dd3af1733fa9df23c0f9b5d5454ea3e569f978a9eaf521a59b0de4e8785745c13e1b27a3d10cd39ab493d0f6b3593d118d93d11c6cc901719355f9604d94698a80ac46933e9aa7e654655dc19d72c9f7267b3abe9f02f265dfc850dc9a38ab4c468bfcd42b1a3e7e5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0xc2000110a0000000000000000000000000, 0x200000000000000000208008080e002080000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xd354fd51eed3754ab5043abe95497aad5c0e7239bbfe3f6cf687b930db67f1620bbe8b792da93239c5dd70876bb61e31dcbbd5f64b550a1e2021aa8f7b0a34c371b76b42c1497b0decf48d28a0b3259114b8af555596ed7272e78ad5ea977226394604d32b2cb895e434dbef64a321aada52ba82ad82c9f151d7392d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x2c0000110a0000000000000000000000000, 0x200000000000000000208028080e002080000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xc9531b52deb8c460e9294ccb696b15aa761a506d93ff2d449667b5ed2431af4a09b64521b629e36465d732aed8fe36d7311cecd54c22e346402a8e29a52b265ad6191eeaa958792fcb5511e7d176bd93d578baaa16949643cc8eeb3f8117361caa1eccfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x20000c0000110a0000000000000000000000000, 0x20000000000000000020a028080e002080000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x22d5e4993e5697391b4de1ad36b9c96d376bb3306767d9592d96c5e5cc876a3dc15efc1e99cef6660ccc6dafc7bc2cce46d459b5fbad96433e76b27964eacf92219a616c975dff367a1b9d391c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0xc0000110a0000000000000000000000000, 0x20000000000000002020a028080e002080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe6d5e0b207bd9f64b2ef67d367d5e28aeee22ad030f9b33c9b4766e0b616664ce08d34d97bd8eed93125973abc5ebd164e0ca1b3311acdc46d5133faec7674cd672a3b3d0cadeac19b52ac549e3567a72cdd060ccfeb5783b2cfdf2b4f9a254133b1df96d3519475a24e654b3a18eb5dda74aabc5a3b3751a4bf93e2df160c7cb445cf4a4b95663e7875dc87d5e93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x8000c000011020002000000000000000000000, 0x200000000000000000208008080e082080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x72fde291bdc859f672ffda158342e56bba2e93b5aee89bcd811bb0d0beae7284b9abe977ba797d552e7d59650b618a4ef027abd59b42b05aa5dcb9cd9e0432e596bdfa1cff9146945aeebc4cf6bc4b785774b4c36f12dfc05279e25ac2beca8e1a5cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x8000c000011020000080000000000000000000, 0x200000000000000000208008080e082082000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1b598ebb56bf2e12db2ed48767cd33a4fa6e2e2ecbff935d56b25d63bbda15ec87cedba44a655da6eba11d7b3bac469b06fa63ad349156b9c46b2cf17e933a53325aea8d3d7b928d69f0d4163adb985234d51e265f024c32c8e5f86ade14f8b80571b5680865a5cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x8000c000011030000000000000000000000000, 0x200000000000000000208008080e082082080000000000000000000) :=
  ⟨k 4 6 3 5 9 0x2369f30ea01b9654f4577b0d973275aa8573dd16a52536b947d5964cf24a7a2bad6b94ad14f04c87a5390f3e41169c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x8000c000011020000000400000000000000000, 0x200000000000000000208008080e092082080000000000000000000) :=
  ⟨k 4 7 4 4 10 0x2e6550b95eaf86cad02c14ab7045ad06c170202a9c4605af6b5cea4f974bccb5967abcc812e859329ef045ad7263ab25dca569753ca2daf8990f78e87e656b452929456bb455bd1eaf89a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x8000c000011020000000000000000000000000, 0x200000000000000000208008080e092082080400000000000000000) :=
  ⟨k 4 7 4 5 11 0x66a324ad7072ab788e50bf4a799f0199cd63c1066f13baef924b51d17e50febe09c32cfa73bad50865d30cce42ba2703578b7a0d827b5a4dcefc2896866e77a07356b26c49baef9964b37427b49ab44daeaf9aad93daf89a2a0d027db78a0980747be6750b5c9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x8000000c000011020002000000000000000000000, 0x200000000000000008208008080e082080000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x164e636d37aa2c866556dd321e42b22759638f3456ad72c7025d3f69541f72ea61bb3ee57e19b5b0d0b45b6bf42e2652230cd3d5deae6b9694d6bbad96917473e2381bc25fb0af79d4a50c392f5294603cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x8000000c000011020000002000000000000000000, 0x200000000000000008208008080e082082000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x116a5083ebcebe782ddb2836a95bd7db3a48cdb4d9701f933aaed2c282179920ff71b927b6e98fab81e72d287a33ced532ece81a754e22b986f600861f560ced79586d95561cf3c50fea8db8ffae6c356867cf27b79dc9d63b1643424653dadc61464ce730812f72670b6f3f43b52230d29ad67925ac34a013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x8000000c000011020000000000000000000000000, 0x200000000000000008208008080e082082002000000000000000000) :=
  ⟨k 4 7 4 4 13 0xb5ea9f69aaef2d96678b1d9f33aeea39f22e6b74cb36bff6ef92667c5aed38b6dd484bb24b7219d56d9319adafd873cc06c9f6bf53d73645bfce111abf379bc4b7f444dcaad76b5dd64bdf6ef78f734f1def1eed583bf4b9d29999f76ccf342c73a03788a35a33cadbcc9675ee969b923e9b9c0fef572bccdca760cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x200000c000011020000080000000000000000000, 0x200000000000008008208008080e082080000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x3142f7a8cade84e32c9569953e12b5950998a4a973bd2b7bb3c5e5ceb7e0eee779769dbd33e5d95842cf9a8d14febfdb8677aea3542deaa6ccc7b15f00f7b07ce4787d3e42497ea5c47a156c019a9313b7df24b0b2683eace6db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x200000c000011020002000000000000000000000, 0x200000000000008008208008080e082080080000000000000000000) :=
  ⟨k 4 5 3 4 8 0xb5ee0f458b590da5ea70918b10b7cf1e34b7be4a9ad365b2bb5ec887d8e02fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x200000c000011020000000000000000000000000, 0x200000000000008008208008080e082082080000000000000000000) :=
  ⟨k 4 7 4 5 12 0x353ee6c39a47df275fe93e743bdcc3ce7ad1c690328d7cc8c6a7554a34a9cc68307f36ef01ff5238275b54a808d5a713468743487a9152c1f3027d34b2f405e848c5371f0bc52dc72c4ba53b2e965062c39ad5a932ca1c58e7e257a86a3c71515bbc1967a8fbf11ac9d4133352bffed91a5309bd4e06b31db16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0xc000011020000000000000000000000000, 0x200000000000008208208008080e082080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2b2c27bc12e9ef8481fd58cdd4ad20885fa85692972b3de083376b7bca9aabb755b2fb0e08b45af53098e9429c3a97261402fab92eb6c125215eadd644cc6f2e9217f953a9059e28a635a6d9eac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x88040011020000004000000000000000000, 0x200000000000000000000408080e000000000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x1f9b9b6db4be88d9f4dd7c7bd4764ba27d5e2d564e60967bb4edbfd0b898ed918301e2c2b41a015bda78e84f57a6dfd377b49a0c427e5ddf779a67af554e6b481b676843479537698a6da95bce4472349a841ee95537c7f4d4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x400a040011020000004000000000000000000, 0x200000000000000000008408080e000000000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x2ed44c77be7ccb3edee46731137cf89d24a9caebfa5688358f8ac430ddae89813c5d6893d2671868176bf56cf6b4ed7ad504feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x4008040011020000004000000000000000000, 0x200000000000000000008608080e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x432790d72a55af2702ee5e5a0db1e9575727b940cb986d3db9bd02e4f81aabad81c35668a0781791a735c8ed4581f5f25b56f3faa9bf935e03cc0b19b03a1a3ddcbfcfd6d4c66964b74f702d06b96ab56f9ee7cfae13098a5663376f1204d3bdaa198ed03cc372302603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x8040011022000004000000000000000000, 0x200000000000000000408408080e000000000000000000000000000) :=
  ⟨k 4 7 2 5 17 0x8c8525539bad80cc0af4444c7324e131cb1e07b3de7aadfaa45a8bf2f118e95c7344b1e06133ca531e07b3bacc9c383831f0bc2e40cfab3cadf80f68e79685d6e495c733cfb38272beb400b32f0279d2ae407a9e2c2b6ca215e5835926ebf67d2ee5585b0af441ef2ab403bacf9d6daeee5d293dd6f47e689ebbdd2d783e6ed45704fd56f82577a0bb6d7e03867cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x8040011020000084000000000000000000, 0x200000000000000000408408080e002000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x7a756977bbf14e6b59515782775a2174bc4234c98ed42ff5cf3a542e9cba5d60ae79bafae2c93258568a87f8c5be71bc97b75973b9ee215c4796b942d999f311be9a20f3c5e83deeb3dbe02ba6618e4e487b7c6f3624cf0f16b4d2af5264d87a492fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x80400110a0000004000000000000000000, 0x200000000000000000408408080e002000080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4642bd3079e4fcb596ee14f212a368170f6b9506790936ca9c6f82f893a93dd6b5aa8b02a0b8215cd2a71acf9faa9e45d6acdd6e25dc2bd124b3db891e6fcbafab34eb9d26ab31efe0e8cb5295dab28d0f349be3a261543⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x8040011020002004000000000000000000, 0x200000000000000000408408080e082000080000000000000000000) :=
  ⟨k 4 6 2 5 12 0x352a18e335826d6641305a05c5bdadce0568da786b951c13567b5b27c6fd0b7f50ad5982d72bfeb320ba706b1aeb8d47c98aee5e46b5a329e4c9744ca983310649ed972eebab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x8040011020000006000000000000000000, 0x200000000000000000408408080e082002080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1cd56e54c9b474ac76811f719a15c8f938302f6a79107dc06594260ce16857a65bee2c5b3cd73490ae2199badba7df9340985750033e68342bf2e730afa96bc9bd529bbdda40b8f0868f16bc0a1598d165a909c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0xa040011020000004000000000000000000, 0x200000000000000000408408080e082002082000000000000000000) :=
  ⟨k 4 5 4 4 10 0x21a692a2b702f9cd55cf9b528d2accb2859518b61e6dc0adf12a7c30daac2a2d019ae7ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x8040011020000004000000000000000000, 0x200000000000000000408608080e082002082000000000000000000) :=
  ⟨k 4 7 2 5 13 0x22a3755639af559ff863365bf1d6b71ae52fcdaa3555aed7863fd0a0f009b176ab7b6409c8d94686bc375a2c1bee96b445b81319a74d5274a1aad0299215d40dfcbf59f39e70d93c99e5d0d671a3187db42b9f73593e016604f6b44cf18f1a221527fdae751ad60b4fb833a8eade49b7d9902b81372603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x8000011060000004000000000000000000, 0x20000000000000000000040c080e000000000000000000000000000) :=
  ⟨k 4 7 2 4 16 0x34ecb7450a637d81ee90d16e54d3bfa6d3ab7dde1fd4e664c6bb54219a4c5ad48eb2db5dfcf649d62e08ad862365ba9d4837dd45e6b5a9cd34d42f2d6bc4cd1910b87d5c96496af7792dc49973e0534e7794e0b06be2d4690de392d86e05cd6ad8bc0b90d02012dc449654f157991f7e69cd46bf26b0756334869734e41d548ee4c3694f5873cadef5715f262bcb4502e033aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x4008000011020004004000000000000000000, 0x20000000000000000000040c080e040000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xb9b3ec13483dbb073509045cc562cbed8afd59356e334afb2ea6813f784b969b4d9e106c92ae10389bbceae9b4821e030db915e7f74bad2bb9520de1cd7d58ad2d9d46917469bf3eaca84cf18af5dc66d0fb2ecc991b712e5b268604c395818ed5a41f869cfb2fdc79e9beddb64556efcc9a4341822b14fdee9db6faceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x400008004011020004004000000000000000000, 0x20000000000000000040040c080e040000000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xc584c57565b4d2a575ef3d5c4bb0cbab95b35a940f93595a615d9241dc5fa91b3ead6b19ef5e9ce1e2857d2224a9399e55bb8d1af1563ead863b7b351b05b34c56fb1abda838273c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x8004011020004004000000000000000000, 0x20000000000000004040040c080e040000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x13395fa8fdd6b5fb0d23b17ea758dbf4cdf7dbf54502622592e619598f6f5317d960c17fbcebba63ddb5eb138f5365d93f5b65fbe11efba0316ec24030adf9f2f98d18916a97ad34d7dbe4dafc59e59dbb2ddcd4be79735887b6756db5672b807be1b48ecc9af262b2db8d063b7af9cfadafc2bd131b67943b37425f6ecb69b7d3a421dd3b262db2fa24cae9cd763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x8000051020004004000000000000000000, 0x20000000000000000040040c480e040000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3c9507bb4441ab734f54107b9e506797e6e31dbb37668f6e39cb4e3e6985375b48031598f3949ed16273c5e94ef2757c9e48f342797eb47b2b18b39b0401a0ed3b65b9374acd930c5173dbe724cf2f1b7e9417dbb1faea56b527e68b8dfb6c35c13ee64b26b378ec18bf58a9c8f381953966d97e43ab58bf2e4f545684b1dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x8000011020004004000000000000000000, 0x20000000000000000040040c484e040000000000000000000000000) :=
  ⟨k 4 6 3 3 8 0x78d89a14f6f65be58de31d4ef75f563e9b2dedb75f5b71b4b71ae5254e1b2e9726bebcd58fc139d8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x8004011020000044000000000000000000, 0x20000000000000000000040c080e040004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5ad6ae53a92c734fb57a4e17da9e5b0d81a0ea6c0ebf39638497a69f4631e66a30e32f36a6b5aadc1d25abce6068ce193744965d55b25df6cf3bc72f74cebe2f5f1ce46791dee0bbd09f40af046a72b22ebbc3eae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x8000011020000044000000000000000000, 0x20000000000000000000040c480e040004000000000000000000000) :=
  ⟨k 4 7 4 4 13 0xd3ad5e7315f94af5f393ae06bb50e9dfaacf1b6cf744b56f95a670ece9cce89381abc323eae4b1a773486e0ef09b4164e4997decb10ece797e7db73b5d638c3495de0e7d19e56324c51537e47259f26128cead0e54b26e5e4d25b43455adc8d69f0584cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x8004011020000004400000000000000000, 0x20000000000000000000040c080e040004040000000000000000000) :=
  ⟨k 4 6 3 5 10 0xa4e31e4e869b68a471b8b0506f8fe86869dfaf004e9558d5e6dd2f678768d6d3b54ab2bcdf17a9b1d9305a471a55a4742a66d539bcd634492b329be0d076db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x8400011020000004400000000000000000, 0x20000000000000000000040c480e040004040000000000000000000) :=
  ⟨k 4 6 3 4 9 0x232a5d86d131bd26b9132ebc4a56d745a6eaca26779ad3e0b099dd325a206fba7e12d1bdcb8bbca551107356db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x8000011020000004400000000000000000, 0x20000000000000000000044c480e040004040000000000000000000) :=
  ⟨k 4 7 3 5 14 0x727a936caede4b8f9f1c6b251ae94648d643629078afced68b92db1df6ef3a936eb615d145c18571aedbad9ebe89ce429a0ec98c7768719f967ba6e58edb2efb529d9ba614eb363f1afc89b75f12058174e7c9bac924cd96ad45197160d734a4c26f9f400b9ed43e69863350f9a81c52d16dce69df92493e64cedbaa5c6b62f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x8000011020000004004000000000000000, 0x20000000000000000000040c080e040004040400000000000000000) :=
  ⟨k 4 7 3 5 13 0x8944af310234698ae5d578aa4f5aa569ad5798862f8b25a379d0a4e320df8eb49bd57c4d5baa91caaf25a3dd10bc4ef893362f8b15abe6ae81b2fae969b3662240ee5e9351bcb35fbf79d4757903421d6e4d58a5a804c3b12647bad4e4d8bd3bce4615dd311a35c928a7762f8b15abc333cfaee91520d6d581011a55b23eb25e9866af834c8f6e3ea95bf2b56bc02615d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x400000008000011020000004000040000000000000, 0x20000000000000000000040c080e040004040404000000000000000) :=
  ⟨k 4 7 3 5 15 0x1d911f99ee0b6cfe8ac487fad2755a91ab0c9533dae7ab77e55fc795032bdec9069cc96a71caebc4e07ca8c3646d785126c5ea4c6b1da97a2c5687c57e2931a75751d0a715a65ef6bd4bfe808c358fe2cd3a14d59ccd86b3fce1ce767bb4edd24fb5eab3d262ac7c136ae92c22fc4833069934db4f16d46a63579b73371765857ab68ec97a0174155a77bce817fabda43060562a5de0f27a0eaca963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x8000011020000004000040000000000000, 0x20000000000004000000040c080e040004040404000000000000000) :=
  ⟨k 4 7 3 5 12 0x66c27744817804cea3a93dd64fbed55a9375c4e03beab1a7396a59ea517dedeace31f4963ad22ba4b1dd9034afb2b4c1da76c729d3a670c2ba9bc7abd48c371aad4875f646917a0dc1ccdc3f2a97c30adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x8000011020000004000000000000000000, 0x20000000000000000000040c080e040004040404040000000000000) :=
  ⟨k 4 7 3 5 12 0xb6b325d9d56d9eab68ba715ba0c94a9b9767d20a5c5508c5a77e4dd133e2ce6d46e26ae0b6af219376ad154b8d7a94ef6791fa64ec56b5916c8cfaf86836cfa5ba4bac66f8fae2b4a51ad43dd56ed555607376b4a7604c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x8200011060080000000000000000000000, 0x200000000000000000000408080e000000004000000000000000000) :=
  ⟨k 4 6 2 5 12 0xad31abde28299a48bee64f7a8ad46634f2bcce87cd56c9e4455b6bf4231b25c4969b2a0a655d9af178ad3ad4664eb6f1e379334b89a496a1d7639a75b1e8de64dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x8200011060000000000000000000000000, 0x200000000000000000000408080e000080004000000000000000000) :=
  ⟨k 4 7 3 5 19 0x1fb4f6a9f15cd01755a7b78f1276026bde4c55a39a26d9bc92ef32e32a0a664ec72b11f3118e68f6a696ea84a517b1293d50fef0d30dc336b34c97eafce6989470339afc9283f284dbc87e705423b1a4d4a476192881c662b2e7f96a948d7d5a4439cd85ee6b40bb49973590d3e6900d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x8002011068000000000000000000000000, 0x200000000000000000000428080e000000004000000000000000000) :=
  ⟨k 4 6 3 5 10 0x75aa4c706aa970e32c5993f02994d8a09ae354b0a6cbb7ab77552edba54c462cc26a9316dd0467cce6b13a8776e62b27c024e928ac50cf14815724c56e7b1ccf9934970bc5640ab11bf2ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x8000011068000000000000000000000000, 0x200000000000000000000428280e000000004000000000000000000) :=
  ⟨k 4 7 3 5 10 0x568a8092de6b972380aac26ca40e9b429d1046e36ab7af9692c3d9c303168beb9986b7b930da292ecb69367e703d2ed50ffab5fe2dfa160d06d9e64331accfb698ffb8b79d2d5e839925ef22057c5b55b9301991f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x108000011060000000000000000000000000, 0x200000000000000000000428080e008000004000000000000000000) :=
  ⟨k 4 4 2 4 6 0x464f221de1944eb2667c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x88000011060000000000000000000000000, 0x200000000000000000010428080e008000004000000000000000000) :=
  ⟨k 4 5 4 4 8 0x12a4c2583e0461e2e92fcd399ad7aeabf4f172d57a5bedd27ca33648571afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x8000011060000080000000000000000000, 0x200000000000000000018428080e008000004000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf2742932122664f5269993c47f94034a3624e7193a7ae57bce84998d267df89763df6dd3aed3f2588ef327e009af79d0d6cc33f147f92536e9cd49cf334a9193118d35bc58931eeda8571a644518afde23754e2933e60b636cf31dabc2a7e49f5b5099455df8834e6fb54e9dfc265f93c92df6cf7faceba586e8729a877db83126eaa3104ceabada19f1991378da2ab5fdf3cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x8000011060000000000000000000000000, 0x200000000000000000018428080e008000084000000000000000000) :=
  ⟨k 4 7 4 5 11 0x45f013508000b464925a2f855a059f31c917e245ab266fb426a871334471405fab1e4bc6488c04725a73450cad64c3e0aa127b9300bd2d36a2ed7d2cc6a9df9aabf24b41d5d0d85a1df82967358b64893148775a323a8ad03f81934e6c34887cc93d5a93a5ea3e69729d2b4e9974e6091054699f315a5ac3c4f572a2d7c24fddbc4a61b22b9429e9657d5a8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x8000051020804000000000000000000000, 0x200000000000000000000408080e040000004000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1f335bc1ae59a02372c113e28760f9dedaee95e0998732dafc64f801b8e550693039de473bd5c96fc7103446bf8d3c29923c89b35d2973ead1d3fa86b83e33e7e5b2d5bca8b8422b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x28000051020004000000000000000000000, 0x200000000000000000000408080e040800004000000000000000000) :=
  ⟨k 4 7 4 5 10 0x5bddbe1837c5732b9be5dac178bdc6f3849addad69d7b8d8ae8b46998f7f8e4d16a52d3adcdc6994532198d0a427e99061ae2b0dbb7f9687437e4ccabe6e35aea6b2c7325703cc5265a559f6cba05dad1be09b2deada68e7fc8b7a95d715b672869dbce53ee6d9c1f96c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x1008000051020004000000000400000000000, 0x200000000000000000002408080e040800004000000000000000000) :=
  ⟨k 4 6 3 4 14 0x1daa52428ec914afb68b6bbeed1bd7bda8d67d1a22d0de6b27641d7e5bed8b49a05b0f2bbced52b792c3214b263c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x1008000051020004000000000000000000000, 0x200000000000000000002408080e040800004000000400000000000) :=
  ⟨k 4 7 2 5 15 0x3d6ab77241c3875f669a7eb8fc81a9dc39f0d4bd498b29eed6c32dea77dbdf8e31585b55d8e4b16d757bc8ae08fb58f5c8bff2e2f3efcb7d94df1864699e4f98f3cb35452ad69f6d0beb69f301a4dea39a5475e2ba6997da7e3130e5618ad6b07efedb7de0e8a0e69cca69262bd69f24cf852f9cc577db29bbcf1a8d4ee3434c79e5f2593643e70401e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x8000051020004000000000000000000000, 0x200000000000000000102408080e040800004000000000000000000) :=
  ⟨k 4 7 4 5 12 0x49e9b759868beb46bedfcb4af6c362ea6b93a52632d76ee4119cd61873254ef8bd365d6c709a7186b88e064a018f595ad681c827240f45b0ce05d16edf9158976cf6df2616fd93b5be41be94e23f300e30da592a073d4ad64ae4e1d5966ebd915bc7326d8eebfc9baf26c3c3e930f27c1bdf974d96d93719261bd9c76e5381deb0f4815e97cdeadf6dd715df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x8010011020006000000000000000000000, 0x200000000000000000000408084e040000004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x24c0de5ad56ea559acc3380b5dd7296e62e554750a4b45be5b105649527d596446e2c8fa18ee1914e09a4d42327abf9a69f11b79bb994e199a7606c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x8010011020004000000000000000000000, 0x200000000000000000000408084e040002004000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2cd6151f15a54e542f7acaf80309559f4e325a7345844e398ab37ba3242de60b396fc9ae4570a7e97ae5329226a4c79dad2139f3c19ef0b369f8613039de64e40182b493703f19e6403236dd68af0b46b5a7f56198b7324b322675ba9a587796640f86f039036f9d4d0ae54b2ecb6068f3cbead080cc7bb4a14dd681fc5ad73a73b9a1b61bb0dc5d61594d92ca3268334ade21a683393c598d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x28200011020004000000000000000000000, 0x200000000000000000000409084e040000004000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1248bfe52f1e31d6b79fab1db2cb7c2e62b56bf50bff2f5b0e19c578a4c357ae4f24dd7c53bc685dcc8acdd69de859131e073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x8200011020014000000000000000000000, 0x200000000000000000002409084e040000004000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2cbb15c6845d95b8a464b371314d286503758387286158cd22fdd79a0577ad6685ef50dc54e817a2deac990324d0e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x8200011020004000000000000000000000, 0x200000000000000000002409084e040010004000000000000000000) :=
  ⟨k 4 7 2 5 13 0x99038570bd92790ae4bc5a7c9e1138db42ebc90f1d4687c9e1137e5f38da439cbf2ed6c73485f250de82d6690bfaa1bc56c93485f6279259b20664f536f394ae784b3481159d76d0185f7b7087c19b143bc29913149a58e1c867eb7976703950e50c69e53c9a9df6a68ca77cf286178ac97936498fbc0bec0d3be683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x1008000011020004080000000000000000000, 0x200000000000000000000429084e040000004000000000000000000) :=
  ⟨k 4 7 2 4 11 0x1933cabc88b34f9fe44692d9792b18d364d9f96bf3aad39d64af2dea5e8b4abca64a75e469dd3395d6996dda929e615a2deff28cbc4528df11555c2728a4fab1da14b04419a7c0ad1636bb7add6fac9904ee2b94063f3aaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x8000011020004080000000000000000000, 0x200000000000000000100429084e040000004000000000000000000) :=
  ⟨k 4 7 4 5 11 0x334bf133567935de6786c7cf1395badc96fb4a694ecd3166b761921badbcbd09311578d3eb7da37f2a6675fab68e17cf39ac66ce6784c2ad8cd2625633499a4191a75641b31b0b7ab365d6e4b066d966051d13193679e277ea4cd53d66bd40ae6b2cead64853332af0409915d5c9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x8000011020805000000000000000000000, 0x200000000000000000000429084e040000084000000000000000000) :=
  ⟨k 4 5 2 4 8 0x17919a337c7a7910a69d755b2ef038f594767bf65c251d393421ab70f81cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x1008000011020005000000000000000000000, 0x200000000000000000000429084e040800084000000000000000000) :=
  ⟨k 4 6 2 5 9 0x2253bf555e53da3f04ee1b43843abceb6ca770459f5d3bcb73e70422653656f96cab5f17ae4e19f26b7f51b2b14ca9d07324ed30f2c01d329822cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x8000011020005000000000000000000000, 0x200000000000000000100429084e040800084000000000000000000) :=
  ⟨k 4 7 4 5 12 0x15a15bc29aea49b8a55f2ab408730ac0b15ba4f920dce789c97436af9203e688be9064efd2f27e2f9c0d1e1644b7c464906ef9036cbe7920c537cb2b897e599132debacf2c76eb3cb2eabf55bc556ba70398562a590e7bc1a6059e4f3f4e56ca8106d16b1ecb89bdfa449019dd61857258b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x8000011020004000000000000000000000, 0x200000000000000000000429084e040001084000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1a5381c51a444ef4a15cf2f994d9186df20be7b86d44f97d583329b7ff863f056903e68919a3c2262b657858c69a7359b3c28e9f74e04d524f3f17fb34ad74e0d7f10cfa6e9789bfcfe895dcdadebb084f34af134e30ad46a2d16e44c9bb8980f3c0ad16d84ee1b43843aacc875bcd22e77c13454ee77f8abef69d138893a6668348615f5683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x8400011024000080000000000000000000, 0x200000000000000000000408080e040004004000000000000000000) :=
  ⟨k 4 6 3 4 8 0x6a9d30dbda44e4ab2c4658578b55965dd6d130f3243786c5c6dea56e3dac335a64e2ceb9e60b59bf895a5c42c168d3539e1f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x8000011024000080000000000000000000, 0x200000000000000000000448080e040004004000000000000000000) :=
  ⟨k 4 7 4 4 12 0xa7ad4b54ce3e62d3325a737515a89e2c2bf5b26977590d1a09a05c688764a9cee9a87cf121784db7c75cf3258db259505ff9bbcb6f96d4c49d31ae99493eaf53e0f9a6d5dba5fc0573ccd6c705fdb6c7246672a743a0bfd6c69b70b925a9e2568abeac9267a53573e69b52fa264a5f4415cf3ca683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x1008000011024002000000000000000000000, 0x200000000000000000000408080e040004084000000000000000000) :=
  ⟨k 4 5 3 5 8 0xb27535dabd2d0bc696b81a040bc6a09cf07267d91b2c7e0e3651aeebab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x1008000011024000000000000000000000000, 0x200000000000000000000408080e040006084000000000000000000) :=
  ⟨k 4 7 3 5 12 0x65f249ae4c7a3813cf32d2fbcb9d2983d00934c77359a456b94d2331a6a62b6d4680452c16a1f7ea71f96b590d33d1b8cd55ac79cad77ccb6b5179b8f876ddbbef6de6eb31da4da3810e6973b2eb81a024d7e5a4d0bc9803423162b4c3f4711a754772aadd6c7ea778d41335a4893baeeb64c869960b1c89d91f3a4897bae29b27693bed25bf1eeb0c2b32db23422775873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x8400011024000000000000000000000000, 0x200000000000000000100408080e040004084000000000000000000) :=
  ⟨k 4 7 3 4 12 0x8a3043e38e56a13cfae417c9a1dcf9857a5934881dd685bfe476b9cd6d93fae524335a44f132902603826290eeb565ee9936c94cc93c0899f31aea3b4c44d0d76b2d0c168d704ef2c79e735d658f4af515b79ba6a5a14d07334ca8d297159edb5c40b2351582d01cd2d7eaeca5b15cd744d0da9bf2eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x28010011024000000000000000000000000, 0x200000000000000000100448080e040004084000000000000000000) :=
  ⟨k 4 6 2 4 9 0x35b2789ca6c5316b9bae24c52b792f5a8841dc86c575ac46d921ab4d44e7048ac899e756c938f12db678f0a5d6cc7bb49dcf3e5ade94be63b78f0a5e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x28000011024000000000000000000000000, 0x200000000000000000100449080e040004084000000000000000000) :=
  ⟨k 4 7 3 5 14 0x32a507bf24cb5bc72c7ebd3915b258f32ce7aaf0eba6e2dbe6bc71ad6ebc7a516f623225328ca5eb47ce08cceefa057dd789dcb9f9623594899d6900d46af73a84b1c2f84817f47cc39facd22ba3196c4d226566524dc4122b027fb45518b58a8f088c7ac9648ee3222d7158a58f1429266741ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x80008000011024000000000000400000000000, 0x200000000000000000102448080e040004084000000000000000000) :=
  ⟨k 4 7 2 5 11 0x24d32a20ee53409a4da3c97d6cb3a0e7432cdde6787776643469d66a723588d96e972639f3465f0e73342901edeb91a04f9f642fd2bac39a27552aeb9a6a6c3c9a4a1dc0593448990d463127732fb379fce27700e36149e3f29fc25e9f002336a6b592657856dd2e09ded65bdcda9d58ef61ba302f5bef685f7fdead8775de76cf54598277404e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x80008000011024000000001000000000000000, 0x200000000000000000102448080e040004084000000400000000000) :=
  ⟨k 4 7 3 5 11 0xfcd9eb69d6ca1451b240595857a41c060ba722ff5ee6713bca851a9ad69933f4f0e6e590de3c656b4ee84496a61c9e4d6d973991285e15c7974cf23ce2b2775c651b264ab7b24398938cb8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x80008000011024000000000000000000000000, 0x200000000000000000102448080e040004084001000400000000000) :=
  ⟨k 4 7 3 4 15 0x6a05cf8297069ca013bae4d6fc28c7a4de2e6b5dad4c07e66800d6945af566f1ae183b7b0c9ba41fce05eab7ab4e0adea4e0d6690bdf6f56c7bac328de06c9efc43e09dd0138adf2e78d76609ae468f9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x8000011024000000000000000000000000, 0x200000000000000008102448080e040004084000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3f6f9ecad966151a9f92d69362bada9dc39f242f0ae3c89a649de4b75d2ba5b6aad4809a8d01193a1e7796af5b669924081c32e4bbac1b2625c62449a7c0e635fe4795bd6233dc5d7b184daae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x8004011020010040000000000000000000, 0x200000000000000000000408080e044004004000000000000000000) :=
  ⟨k 4 6 3 5 12 0x6dde1f272097fd8a099f3070972e71b14eba70b7eec1bd9574b7fc09be7194b45bc350ebcc49c0c76a1da6d650fe59d302689de10dde00e267475c86b8e861c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x8004011020000040001000000000000000, 0x200000000000000000000408080e044014004000000000000000000) :=
  ⟨k 4 6 3 5 9 0x71b2b759e483540cc7b0272cb5d84db466b5924e84db76b1dc69d703e1c4d259a4318ee5e292ffaa0695a4d71ac78538bd6f02624⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x8404011020000040000000000000000000, 0x200000000000000000000408080e044014004001000000000000000) :=
  ⟨k 4 7 3 5 12 0x1890ee94290ef1534d13d4821d066c97b0e90441cd50c949377cd073e08cd13a9d2617d8a5df5a925fd329a24f398341bbb7298a5a9a4d56dde7cfa72a1dc49d6739c0e552fa3caad70893d4b1c39c5013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x28004011020000040000000000000000000, 0x200000000000000000000448080e044014004001000000000000000) :=
  ⟨k 4 6 2 5 10 0x2b77ea597529c72d6b6509a1364841b61e0da9ea66be089ae7e06a62fdf3e86c73e257ab40f00b5e54e8f9e1ea6dde93c73bc22775873a1ae4c75a84b1c49813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x1008004011020000040000000400000000000, 0x200000000000000000002448080e044014004001000000000000000) :=
  ⟨k 4 5 2 5 10 0x13353ba8d92c9456a9eb41cd2a19d4748bb976b49b394d23341a1dda94345faf9c5be8013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x1008004011020000040000000000000000000, 0x200000000000000000002448080e044014004001000400000000000) :=
  ⟨k 4 7 2 5 14 0x42d8ae4c522d8bd82775a2d694e184d0e692b5cf52d11e6b86836a3b5bd56ec38a4e7341cc36a51940b59a7cda9ea66a8389e14d5bedf603a9af361beee51b3f074e9569b178266ab7c27e55bf9fd58df4e853baa6b4af53098e72b7d89dee987ab4280565fe4d6ed6987349a53516a570e7d3822d7d515caade39d25d27a322b34e9d0b72561c3e353a50ef5bf55b6fb01e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x8004011020000040000000000000000000, 0x200000000000000000102448080e044014004001000000000000000) :=
  ⟨k 4 6 3 5 12 0x206a242fb870270d699606c5eae5e836c6c7a0d25fb105324c2d425dce58b02e4b3502ed424f0e6919aad93ee9c8066a03c2d70e64366956dbfd08adce829dd751a79719d113353502795df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x8400011020000040000000000000000000, 0x200000000000000000000408480e044004004000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2f3bc70e46372a39de72b6f0a6b9624f527b55b87772cc68139665b64f94d1c26c0ceb949f099b938d22fab0c6b921eacbce1ee9a9cd47331a203b86d61c6dce60475f2e04d093a26b9ba80b9566b942c149bf598d1da75993a1c2f7b9131a9cb34ad3305eb682dba67cdf85b40f05e4bc9a4340f25c28813faf952a6b9e62b2782df0acc16bf1f6df68ef25e0c768ac9619dfae064cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x1008000051020000040000000000000000000, 0x200000000000000000000448480e044004004000000000000000000) :=
  ⟨k 4 5 3 4 7 0x4e4f8241535a9dc9bf5497633db61abcd7e6c9d59f12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x8000051020000040000000000000000000, 0x200000000000000000100448480e044004004000000000000000000) :=
  ⟨k 4 7 3 5 11 0x71afc0aebb56f6afa58775ab85792840927e9695def7eb1bfc956f09c61e6535f9b64b9ef2e99e539d489b2e933eab6d96d4efd58db92ec6fb74f7dbb4f2f22be4399f3458aebd069334e0e5a9d8d193f4f2a5b76dfe0b71bf2cf9374ec6bcd46952eb83745685792695f9b2fa5936c46d9c891cef990dc6c5fc9abef57baecfa4b5b577c95148098d7483e39fbe1a66386d62cd3ad422796958b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x8000011020000040000000000000000000, 0x200000000000000000000448484e044004004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x46905eea342923352a59d078b2dc6b4e6f3779ea2a789bc87302493b390db388f4a4b11a5348f24ece232b3c96dbad92409a26068c75b65a0b9f2553980fa79aab43823921ac4d8eec76a695c9608ed0a78911a50132487705a15d28d4d13bcc09758b3b8e9d1781366bb1e8349be149649695fe447237add6efc4813139e7f6b53c25de044ae472d16f2086cd0cd1190d16f24c29ca6458c69913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x8040011020010400000000000000000000, 0x200000000000000000000408080e044004044000000000000000000) :=
  ⟨k 4 7 3 4 13 0xe4817b8c3d84bd246b42bca4ff7718179cdc635d5fad7bff3e4cd3bafa698673e0c6849a2adfd58586be41d5e0d09311853c9a05f00464a5567921bfdc2bd55d32dae7fee9571b650af839cff74a92c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x8440011020000400000000000000000000, 0x200000000000000000000408080e044014044000000000000000000) :=
  ⟨k 4 6 3 4 8 0x16a93509ea46f4212ec76e53976b5c703586dd28f35b4ea6897cbe4a89a57990e097104355977a6ba9b83a9b535368cea9bf4f3b653b4a40eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x8040011020000400000000000000000000, 0x200000000000000000000448080e044014044000000000000000000) :=
  ⟨k 4 7 3 4 11 0x36a5fa52a97870f904bad97c92f0e4d63b42b8f066c977dd72eacaac099e6c7e6c4beef05a94e06136481dc6b04396407ce6aa849659d21aff939a035660b8d2809be400214c7ba0d82a4b72d925dc921cd13bceebccda7dc624f6c332b073a20a6358b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x4008400011020000400000000000000000000, 0x20000000000000000000040c080e044004044000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1f99ac9b4442e1c29a135c990e28182f3c9acb6a0c86d6d00b4cf983a9a3da66cd3a9b536e9d9049c0c2badae419a43c386d9aea696dadda2487034a133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x8500011020000400000000000000000000, 0x20000000000000000040040c080e044004044000000000000000000) :=
  ⟨k 4 6 2 5 11 0xcd9249a7c56e843b709043e073e0e5e646b29e8916af6cf159a140f16fd65e249ee3b4682a098137db53449db7e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x8400011020000400000000000000000000, 0x20000000000000000040041c080e044004044000000000000000000) :=
  ⟨k 4 7 3 5 15 0x10345bd9f4f993719bbccbe96d138d36cd3a9b0395de406561a61b42c56eb6f9250c66dd4d63b62bfe6c366913e286a5a4d66a922687d95ac562a79b2dd79ce06dd0db8df7449f3c09d2d0e09d6d9660b68f0e6afdf64fc6e33cf1827958a506987d483990d350e783a662a05eebb841ef049856334599360b9f326cb31aed7b2e5dd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x8004011020010400000000000000000000, 0x20000000000000000000044c080e044004044000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1aec70a6ef2eb566f83dad6f9c4f99e5e6b75eb3958933a7b3528868f6f2f8c8f7ff690e0975ee6e5624d79f286fce849f8a1ae863a006e50df9a9d324de562b71f02fab83b26e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x1008004011020000400000000000000000000, 0x20000000000000000000044c080e044014044000000000000000000) :=
  ⟨k 4 7 3 4 12 0xc48a5598652f5e75935b5bb2e0e4dbc5273cc8a47b10f6699adf389a3d979d6efabc4f88277b47bf7c4ef040279590d5ae291af4902745e029b45e255789de0804f2b127b34c35b7e2be6da66e352af986f70ff7dfc4ff7baea576db5e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x28004011020000400000000000000000000, 0x20000000000000000010044c080e044014044000000000000000000) :=
  ⟨k 4 6 2 4 11 0x254d749cad1eab39f5296f2543bd5093bae8923a0d0ef83c4ad74e013caedbab9caf32957cd78e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x80008004011020000400001000000000000000, 0x20000000000000000010244c080e044014044000000000000000000) :=
  ⟨k 4 5 2 4 8 0x5cc90a51374d13c11364edb734eb6b8d1235348a950375a9df5609813cae06893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x80008004011020000400000000000000000000, 0x20000000000000000010244c080e044014044001000000000000000) :=
  ⟨k 4 7 3 5 12 0x13355bd8ece77354aee9fad851be0fb31b7236dceb939a1b8deefcc9cf3236e0f236e358106c7b6435cbd0852b9530fa4d26ca5f6db6ff579ce69e5669601dc49e6dbadcb1404ec9c689dcd8ec8a6f1f5519c4dd765dedb1d9345619de48534dbf81ac9314c009e57b902ee5c74a71892969468096dfe1ca873a1df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x8004011020000400000000000000000000, 0x20000000000000000810244c080e044014044000000000000000000) :=
  ⟨k 4 4 3 4 6 0xed64a5e89b2734edbae3ac893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x8000051020000400000000000000000000, 0x20000000000000000000044c480e044004044000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2e691f2f713348e4db81ae00ba8dbefc3c124e922ccbdc08e16a52f965e548e2cebf2b4ad1279b6db849b75f2af8f90ee94bcc87937492fc02cd12832a093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x8000011020000400000000000000000000, 0x20000000000000000000044c484e044004044000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1f335e4f0ce511e44d7f9b3813bac034735e6d9d398d20f146689796e97d8baedbacb24f26e974b7684413424c2bd6d39b75ec824e52bc90e34af115165d7027935096535db744ba26c9a0eab29a27baa4c96199ae97c7107634e6194bf964af965e193f2b23cd4f3d2e16d8f60b9334b1af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x8000051020100080000000000000000000, 0x200000000000000000000408080e044004444000000000000000000) :=
  ⟨k 4 5 3 4 10 0x1ee90ebfd244e93608be592214f6afcadd7e56f48cfd2239a71906fe920bcc56a0f52d5893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x8000051020100000000000000000000000, 0x200000000000000000000408080e0440044c4000000000000000000) :=
  ⟨k 4 7 2 5 13 0x3d227e4f0e92c7ce09f1786e4ef21b4a3673b489761e1c26b97d4b0ce99c4e08f166ba3789a87c4da1c53f661cfd3e916ed425d871345b8ad9a31eebf66d4ee6ce58e4dd13c91e6c9e8c860b76a61bd7a9638320844e29ea60845de926d518deae49d6d7aebe088cd8e13dbef25fd6a33ce68a2399a0ce69c56d97bc897c41a45e2fe4a0d227ece29dcd22733dda24fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x8000051020000100000000000000000000, 0x200000000000000000000408080e044104444000000000000000000) :=
  ⟨k 4 7 3 5 15 0x32f78644987715bcded4db81269f1c86c576ba41cd26dd3284b8775e64305a7dd5b9ed0eeadc4994dcae5340864c16907d08d69133e744ce6c103b897d2dab31a636b914d96fd169b2d11bf4d789cc0bc5e2cf12e3c1ec9e44fcdd6e233320b5e72f485c1cc7ae45af35ef2d697384cd06a13e469f83e61cca69f71ae0401be6c44d15a35da7c011eb3e72b46bf8eafcb31ba50b332115833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x8000051020001000000000000000000000, 0x200000000000000000000408080e044104544000000000000000000) :=
  ⟨k 4 6 2 4 11 0x206b86c877126e374af994d807dc32f9c0db2d3eef592740bf184d704c2dbb5fabce7391e6e35cf158332c9b7f03c1a357a9ad48a0662cd56877ce0b229ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x8000051020000000000000000000000000, 0x200000000000000000000408080e044105544000000000000000000) :=
  ⟨k 4 7 4 5 13 0x2b6e69124a89d2559cac970e73156ade24eab89a45e26e576324c9709b7b46fe3b539d59cef9af08e2c0ad4bc5063b760d5c9ba6c1e2039a0cf86e3b5b97831a9c690d92e61b9a6e1b20c6a22f034886dc081422e912ab126b580d0bf53c92e7a92acaff0c0249379b25c2f52cb37dc56e908179138a7398e051c715a5309a8b558d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x8000011420001000000000000000000000, 0x200000000000000000000408084e044004444000000000000000000) :=
  ⟨k 4 7 4 5 15 0x2d3742b539bd5cd7aead06d5e1471390ae2b6abbe7897bc88e0ab7272b0af036ab166196ae49b2bcd22f57a55f385af7c9f944df21b6db0ae6981b94e59d550166cb9496f54d588d15afb4d9339ad7bad6a89bf5eb7641d2e6831611371a4df5da3db41a29d2751dce7d45c0a1e439cd3b48b399e578a5b6eb66e5e83fa6e339af585635d3affce1a41a29c0d8e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x8000011420010000000000000000000000, 0x200000000000000000000408084e044005444000000000000000000) :=
  ⟨k 4 7 3 4 11 0x235785584ef097bcc681680f9a2ddbe69149c857aa760936e06d9efaa7cc2b41a25e68874e703e4f92d0ad38fc57dcf330ae86c1d2b2da810687781e4da4a0c8fbf5f9624cb6810474309b078a7bce6c1d482b448bd8eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x8000011420000100000000000000000000, 0x200000000000000000000408084e044015444000000000000000000) :=
  ⟨k 4 7 3 5 12 0x634c6e52f385bc1ab9294ecd463de7cc336057869cc098ad12381ce9779281c0d222330207272f5cd74963cae728639d12ee2066902f15badd27bc39dd67343b8978c8377192f62bf305b9f2921dd695bb5e3c1260341bb8f2a59dcd29ed7771d6d1260dcd5ef16614c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x8000011420000010000000000000000000, 0x200000000000000000000408084e044015544000000000000000000) :=
  ⟨k 4 7 2 5 10 0x136a6cd721a8049d563374bfc92f5abd5a545f99449a0c2b86d307460128b09b55e36486f9a0af4819ad76b740cd4cd77035f02715da66bb881b992a9a7035c64db8e1060bf769e6a68df3c26dc7269e97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x8000011420000000000000000000000000, 0x200000000000000000000408084e044015554000000000000000000) :=
  ⟨k 4 6 3 5 13 0x65a3c2d638726bc570351bd6d31af4d7bce419a8d0afa4059ba644bdbd595bd2339a68b69bacd6854d6a353b8520dc7c938dc9606ce92d575fa6920ca1fd6736e832444e68312703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x8400011020000000400000000000000000, 0x200000000000000000000408084e444004444000000000000000000) :=
  ⟨k 4 7 4 4 15 0x49be7c501739b4322e99cace6d1739b45c49b0d19b64ff9c930673618592640edba243ee64a1dcd0661ce68cfce6d0e1e4a25e703faf26a6db6d8eda651349b75e8ef5850133db0790d4b5a8ddf943baea6dd131ea6b4ad269d1cd2676d8e6c0d06514540d5afd3c39a1aed69d744ed5368de0ccd46f91cb311e263680d8a2d76dd9ac57ef9af1c560cb2336073495e9694⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x8004011020010000400000000000000000, 0x200000000000000000000448084e444004444000000000000000000) :=
  ⟨k 4 7 3 5 11 0x9f56f82672946b4e4e9c668a6692fcab4536e572198d6934d85c99bb5eaf1c07e435d99a4dbc3e86fc6b4735af86a965ef535e0fd27376fc1f26696b49a134c3417a2ce6c775bc66cd624ae5c6fcba4c5604d1224a9ab40445bec0749ec9e69cbade61ec3764376f45b74033a743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x8004011020000000400000000000000000, 0x200000000000000000000448084e444014444000000000000000000) :=
  ⟨k 4 7 3 5 10 0xa9b4783783cdeab6ebd481019ede55abc57e915b75fa620e06bb77690d041e6b4af36a26cbdae564372f0a7132192696d7bc4b6dd335241834dc2934347340fa671e4367bf56564bd0014f898a696d33132378a68306783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x8000011020000000400000000000000000, 0x200000000000000000000448484e444004444000000000000000000) :=
  ⟨k 4 6 4 5 12 0xb6dd7e3d2f5a07787c19aade82d01355a027bad3eb1aea9a06689b2faf7c03ee911aee689d28098b3949f38f39bcc8a01796e233dbc7a5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x8040011020010000040000000000000000, 0x200000000000000000000408084e444004444400000000000000000) :=
  ⟨k 4 6 2 3 12 0x3944ff3370e69b7672d572cb30a7b9b8d193bca375775a1e0c36dde1b7ab99a41b92c2b16ef120e45f0bce3695e346bb9a15cb6dd2ab04e94d26fc214eaa69c967365b8d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x8040011020100000040000000000000000, 0x200000000000000000000408084e444014444400000000000000000) :=
  ⟨k 4 6 2 4 10 0x3768b76a6af296a6afecca6cd2191582d99bbc02c16f57f1d04739d5c36d0c19ea5abc19af90139a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x8040011020000000040000000000000000, 0x200000000000000000000408084e444114444400000000000000000) :=
  ⟨k 4 7 3 5 14 0x14d0245766c77092ce06df369b2ce07ed3753f194db3faa87536afd2c0fda6fcfd26d8ca17719d915ec02e6682dc0dccdb4df8fa996debe79430674b7cf35cb6c936af0e136683b94d8ad56925a96515927e9646996e2365b852d36546cc398b35dabdd26b5228976ab62a9729d2e5719bf4c97744effe236a8ab6ac733ca5b43abc3813b27346b65569ffccd7570306623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x8000011020010000040000000000000000, 0x20000000000000000000040c084e444004444400000000000000000) :=
  ⟨k 4 7 2 4 11 0x524192a66d2ccd86635f2d1edb7f9f33666e53862d604c7bbb926de0f123d8f360230b626d96f66908e3703bda47fce0509bf7ca19133c9e48b513751ed831a5e5a9b7a4d00261b67980de5d38696c37df3a60c026ab609e33addb3cc89893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x8000011020000000040000000000000000, 0x20000000000000000000040c084e444014444400000000000000000) :=
  ⟨k 4 7 4 4 14 0x10b5e0c8bd76c4d024577ced2736d4d9907fcb02f09529e6b7fa47bffc26e8f7ff92cc7ba14e1ce7a4528ac89ccd28e9131271358f17cd0a68f9206ebc81d9769b4ad329ec93f8d7a0d20dfc06764cd5b90df7324c3bda606ebb557cd013d49deb59aad67341a0cc899ab5e69db2c3690745b754d7832c9a0db56be0e04d06c13c6748b4bf392cb22624f06436e88bc4d8ae131dda8e88be0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x8000011020001000000000000000000000, 0x200000000000000000000408084e444004444440000000000000000) :=
  ⟨k 4 7 3 4 14 0x14a1de7285e1b2218ad3eed4c3801069b7f0358cd9ac55a6a31699f00983329a0c03eea3374dd4899ad03f2b020b322ee5e2b5a6f8cad4ba620d56ade1c19a8c81c0d61ea7398d769bd541c09b56b35cb8d1e788bfe35c953c6f25d9731fece5c98d6d7037a875c181cc7277f80186dabe8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x8000011020000000000000000000000000, 0x200000000000000000000408084e444005444440000000000000000) :=
  ⟨k 4 7 3 4 11 0x169fbeea0e8ca9a0dc84df74dccd6810668b179e7b735daa5a5329aa7d27d98a5dbd2b73f4b71286dfc4331ac92334e81bf9743b4ed784fde80eb39be33572f3ce06d378937a7032dde81d2069b60bdc759b9f34e2f3cb02723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x800051020800080000000000000000000, 0x200000000000000000000808080e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x16646e0eeafcfe9a438e8b3566e0d82568c2672b499c34a7e74f26da1453f21c4dfacaf3b4daed452bd2d0ba19e44e148cd70a2dac4d0b02643656b52165b44f43cbf1b292f498633ca309379e0acbbca3782c1d260fea6db05ccd2b9cce7c65b7cbc16a35db878498d38c6cba77792b127a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x800051020804002000000000000000000, 0x200000000000000000000808080e000000080000000000000000000) :=
  ⟨k 4 7 2 5 11 0x5b459534d3a9588da8d05bd7d1eed4137bf169e2760f96e2cd3b6d19e8dedb6cb37a1650d0bd566ee4c504e33723882c6805c2d7af39ca59efeabbecdca30d9bbad10feae330195634d36af91aacfa8b2cce68d407e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x800051020800102000000000000000000, 0x200000000000000000000808080e000004080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x176e53897b9275b8e7e6093462340a72b4fc3b32da5cd3b4dfbe6bc6d374e85d736dabc2ac6721e8904fc49c66b8e3a5c64d3a1eed7bf968d76b5df88e3f3584d1cd6ec899981305efea14eb9770c4cab3538f89709ac4e6603516cd330098660b9a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x800051020800002000000000000000000, 0x200000000000000000000808080e000004180000000000000000000) :=
  ⟨k 4 6 3 5 14 0x1b68576db05a5f6b246e09701ac5c8bc534aeb5da81c0bce559e34616489ba473556fc6ac582ec18d73f9e7269d6266782ecb91aac2bfe29a6cd3a445645319ef33c5221c7c49a57a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x800051020880000000000000000000000, 0x200000000000000000000808080e000000082000000000000000000) :=
  ⟨k 4 7 3 4 12 0xbca151e2bb716826992af31a4c82df9a561bbf2d9ab9a25430261a8d76d77a501d8debbbb37204d3a77931a858ed004dff1d0e8698d022bc24d878321e98e0db15df315db825ad30db79d25ae2ba0d72eb4dcc49895cd96ad286e5709a63bc6e2ab4d06bde038a6134c7e4dfc096ecdb6bd79bc098623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x8000510a0800000000000000000000000, 0x200000000000000000000808080e000080082000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1e6a304f8396e375bce95dcab31b4765038d08d478cd6d250f82cc6e96ab8ecbc6f90a73b0d627044454a56205093467a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x800051020800000080000000000000000, 0x200000000000000000000808080e080080082000000000000000000) :=
  ⟨k 4 7 3 5 12 0x45a674beb2b5eae370daedcb7b14d7904c431dde7b6a177916743119278f4743ec75771628cc6bd04eb5e544e2cd57cbd1e46a2e4cc6deed69c342d1f1cd669d5625e676e52b02ee2cf6653d95e135a2de05463b28e9778aec2862331e986e3031ed0d4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x800051020800000000000000000000000, 0x200000000000000000000808080e080080082080000000000000000) :=
  ⟨k 4 7 3 5 12 0x216c1f8276d738ebb60a86234543e0fb2d86a0e583c694742e9347f1a204dcf2aa79cee48721654239da6a232cc1f8371cace5cfc76105d96e4c06f9ea5382231cf813a3321a75ed7b430409eb4797d0270ae6bce5166b3684edd1820ed674e1a2d7331dceddcd732cc1e69ae783dcf1c9287ad28623726e31c91c88cde0fd3f89da07f934e63bb2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x800411028800000000000000000000000, 0x200000000000000000000808084e000000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x854dbedd2b34b92d992686b2df6695f97434e8b3529a97f3426bcd12e44ff9cad9a12f143a7e78f74dbc720f3aea5c268750c6edee403cd1d331c8d13edcaa68810f4afa4a57e784d4bd29a34262a9b4bf653df2c6e43d9a1703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x10800011028800000000000000000000000, 0x2000000000000000000008080c4e000000000000000000000000000) :=
  ⟨k 4 3 3 3 4 0x11380ce34⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x2000800011028800000000000000000000000, 0x2000000000000000000018080c4e000000000000000000000000000) :=
  ⟨k 4 6 3 4 16 0xc951022edfe4697200db7fd460ae3cea2d735db75b8575664bd33f955654fad36a6d0a75444d3699c36dd75bd5934e3d9a3dd302359a95f974cf49eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x800011028800000000000000000000000, 0x2000000000000000002018080c4e000000000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x534342f7188d34b9dc8f5d29170ae6bcdb0bb582d9ad09cf434ef52d95cbc8d09badb7d3baa5f20e994f50b97e2cb334daccbede9fc685ecdd0bdae146a16e1d282b4670309a13446b48c2d5c118f720ab5c659bcb76efb348a084bc0f155bd2cd75444cc48f56092b0add44e35c6b444bf4d8399eab42e0b6bba22ce6b7afcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x200800011020800080000000000000000000, 0x200000000000000000000808084e008000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x156e0749be3c3a789d663541e813690ed76d9785bece496a53fdc92e466b3b0234a6a7d4eb7a53d66e85b64efb0d504ea15b53a1965abb314c536cfb36c31ced4ac33d90aeacca934a326ebd3555052f04996deae76fd157a3554cbd6eb95ca82b6a95ad4b9ef732ffd0fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x800211020800080000000000000000000, 0x200000000000000000020808084e008000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1d54e6a946cc536da5dd9827abcef751e76ccd65b8155e77a8cd52918d5fd6d90c91cef51a25ab41924af63731ee377e699b3b573531da3198f309b63db1eed36e18d66a8d999ace5abd5f74605c2dd522f9ab1344bf33afaba9c2b0cf6b171e7165cc92ca2214c621b85b1a49f2bd2ce14cf6cc0d936f07a63b6ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x800011020800280000000000000000000, 0x2000000000000000000208080a4e008000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4ad43cb2cdd02332c92f5eb4aec6b5743de9f7d250675c6796b70d3146a7190bce94ad8ccd0bb566fe4e32cdde9c170b4c712f20f2a7494109055e7141dfd8d24dc160b700c7f492bd9bd5fe9e48ccc6c1e54cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x800011020800080000000000000000000, 0x2000000000000000000208080a4e008000200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2969d2b24bff2e0fa5b4344ee352b426ccb5b63f15ccceaf2c0b55b5962054d681b6813d10fd14a5e69482d0be1ac5fa97bc1e810f9cb337a6db599d454dd5ab965abf91de54667d407d8d3bd76a54d313e1a77d5e64fbed297cd6f5e916d18ea920c2b04a8e7274d48a52d36db4e84ea594d3bed98254705a1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x804011020801000000000000000000000, 0x200000000000000000000808084e008000080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2ed1cd960b67a1ea593652e5d0b951efd58163484cc7a51da398edad322a85b931a24b9d4966bb1cea4e4d0603d1b45f8b3ba3cd0f9ca920c6976a569d76b0e801613426e8f872d3a769a1f8da99ae8dbd1407aae7e3d46b2f551995e45dbcd5a9f8e6b14b7286d0cd2a54b438a6835b8c281af8c49873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x800011020805000000000000000000000, 0x200000000000000000000808484e008000080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4da8b35b5ca98727aa54e5d3263bebc99079af1e0fabef1feb03e8d9adeb71eaf5e4c83cebc296cb4dbf822eeb5986b4c72d089c179359bf6504ad2ef2b6c7605d5675a3e765b437acf6e37abc6b0e74af7f56f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x840011020801000000000000000000000, 0x200000000000000000000808484e008004080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x216f376ae0b2355bc7a9b4361c4a9a578769d3532e77cf57451d97ab87392efe36afabaa75dced4e1a2d03fc684d96a1ee7e38b26bdac8bb472db1dde6a5416e791c30cc14d78ca806eb4b690ffcfd48a765d2d2f2de5a858150e29873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x800011020801000000000000000000000, 0x20000000000000000000080c484e008004080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x16b57a1bd58d02dea1a149d765e372391ae17efdeea475ce616ede3cda9d6f53f326655ddee84eab2e0b31d29a65bbed83dab6aeeb5bba9300e64cd56b86eed360f6ae67d5db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x810011020804000000000000000000000, 0x200000000000000000000808084e008001080000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc93615791a77b37faf3ed3a778b3a38172b646d73049d36480f874342a800d0231f9ee346c965bd46eea529aefe5d561539be26ddaf8bce4b9809ce9e72a454767e598d940e24cacdd968ae2e603cb91a1ce87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x810011020800000000000000000000000, 0x200000000000000000000808084e008005080000000000000000000) :=
  ⟨k 4 7 2 5 15 0x14810a7cb47c295074d75b55bd74a15d2bd34da2f579d7058524619fbdb877bafdfe345aee57b9bf5004a4bbdf6aee75e37ad17cf35dab1199e166faee277bcb2f5e6f5678dc6491cbde8ca591a77e5286dccd5ef35f1fd6231a7a479e6e74359a373a56af345452eae3aad71a331db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x800011020800000010000000000000000, 0x200000000000000000000809084e008001080000000000000000000) :=
  ⟨k 4 7 2 5 14 0x9da674745b385acb731aee9ccf65c1e0b07d9e83eafb3637eba1b9520cfde2714e9ecb31c1675c2d8d11fb0a88a9767669564c71a286775bd5e23450213a97ccd1b9a878d6d3badd7d876598e869708bd0dea7d6278a705e8d9dba74da27b938685cd6c4db20a95d287367946ba7ac054af51b1e156ab7c67408f0ebb4da5a5de8644d068a5dd0f850e78e6b0ae974b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x80800011020800004000000000000000000, 0x200000000000000000000809084e008001080010000000000000000) :=
  ⟨k 4 7 2 5 13 0x252a74746a8d5443131c9770ad0b9da953b5ebea0ad1d0d1271434e94cc46e2e1621e04278e5c9a8d87097262ebbd5dc588d304b7bd6988d7a13d4af7a8443e0f6c89e87b134da84f597365a94f79ad6274cda680faf868f97e05dec6a8def455015f8e76b17ead50bd87e2cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x1000800011020800004000000000000000000, 0x200000000000000000008809084e008001080010000000000000000) :=
  ⟨k 4 6 2 5 14 0x34b079771da85fc8eb261d355b09ea7f0ebfaecba84f20477f67f4511b8bffef2ccd3b63b21dd4dbddc1efb6abeac5400564c51d2867af82daacb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x20000800011020800004000000000000000000, 0x200000000000000000108809084e008001080010000000000000000) :=
  ⟨k 4 7 3 4 12 0x46d8d936707bed6adabd2b5e6be20bdee8b6d25ccd599f970a87ab1098a6d9f03af07ad50bc1595484ed7a841e35365dbe86a8f2d6baad91c301bd6ab49bdcd66fe7931d9aada9a85aaf300ba196eea42509de6a3e57fa9a843ad2956a6d6a10ecd7799320b2a68c0313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x800011030800004000000000000000000, 0x200000000000000002108809084e008001080010000000000000000) :=
  ⟨k 4 5 3 3 11 0x248846b995fcb50fd9a87bd38b077ba10abd1f2d61b52f7b8fa55899538502e73a711e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x800011020800004000000000000000000, 0x200000000000000002108809084e018001080010000000000000000) :=
  ⟨k 4 7 3 5 12 0x79a57ad1dbde629b2db250c87b274a70f40278e0d0ec6b53f28ce8d8229a44ba9c731deaef76a50ce99734da8b4ebe8de6497265ba46de4c76042582edd4b1c966c7f8ce73e385a0169d6778cdcab4759beecdcb95cfcb19e81c4f95a03cba1a8c1aca1000961fd9609c4f4daccb5f9df237274b9b76f352e6d3599bf099b2d13c87ada9b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x1000800011020800000000000000000000000, 0x200000000000000000000809084e008001084010000000000000000) :=
  ⟨k 4 6 2 4 9 0x89904c22eab4b203ea70aa7a505e4c3a609238a76b1515a4cc2887ae5d873b54b0e65b42feaf2c36f1c485929cbde260bc06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x4800011020800000000000000000000000, 0x200000000000000000100809084e008001084010000000000000000) :=
  ⟨k 4 7 4 5 14 0x2d225e7ef2238fdbe84bcb2c46dae364ff7fbd6b15be5c8de6a970b61691eea6ad7642dd534052d932ddd4e969308988c53ab6cdb2ca037ade6f30eb651249d2815912724cec3732cdaff566b89a47ba9c35c9a1fc35eb01b4dc6f8d93298bfeb2879d057e5a0d61234ef2a3330e62b8c0e7921faa33f31c0312c882b40f05ebf1ea877266a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x800011020800000000000000000000000, 0x200000000000000000100c09084e008001084010000000000000000) :=
  ⟨k 4 6 3 4 12 0x62b7e8d15b1dc17cf1724d67fcda68d76e62329a9563479a2f8d47a2d287da79887da78b4ac78c4d96bb8929defead668a5b9e94a48980df3a8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x200000c40011020000080000000000000000000, 0x200000000000000000000808080e000800000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x752da658d06b0308cb13d78998c8f8cd1273c7c11961916233db346b5871323cb6d1299a575963f3698c6fc5b8fffaeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x200000c00011020000480000000000000000000, 0x20000000000000000000080c080e000800000000000000000000000) :=
  ⟨k 4 7 2 4 13 0xd6ea1153c7604cc668b49c2d29acf868aef661071285372bc2e0ffeb466e36722352126fc6db673a424f4e13706db4a7ae312192877909a8361a5749f17ff324df3cc92950ae3610abcf10a31dff708e5d4dbd814d5e624e123788c0993742f26ea570b5f924df69d2c9809319aa4ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x200000c00011020000080001000000000000000, 0x20000000000000000000080c080e000800400000000000000000000) :=
  ⟨k 4 7 2 5 14 0x336de6fb6fcb26490de398e69c4d1ae8bf7e5169c81b5866329b14e0b29bc03219e6695b5243132cb124e0b85e8c9a67724ac49eed9269d2b90d35126f93270982fa92b71be4b6f822c8691efcd04e588b5631489087e5c862d41665866c415b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x200000c00011020000080000000004000000000, 0x20000000000000000000080c080e000800400001000000000000000) :=
  ⟨k 4 7 3 5 16 0x296b2c4d44e9e123304b9c69cf3d695325e9c17c344a379e4e42a0bd19adc6ecc853a5fecc804c92e7149d325b94cd2c4e2e866a4c9387346945371a74bcb10476cdf36b5c643de3e1483a665b6d44c7c795a8dd4920e965a355a7461a23a19260f33b1129de44f6cf10e68d28a659d23ae65e06d95496c8a0cdd1a2a490b41ca1de51894f883215a56358987009aed3af6465cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x200000c00011020000080000000000000000000, 0x20000000000000000000080c080e000800400001000004000000000) :=
  ⟨k 4 5 3 5 9 0x2c8b61ed15c7ba63a1bb3629db321bc75ada19a69e3e825d97371ced0231371a60a69c6ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x8000c00011020000080000000000000000000, 0x200000000000000020000808080e000800000000000000000000000) :=
  ⟨k 4 7 2 4 15 0x1d3c7b9166b0bca5f7991f97cbc4e9599e799039ab346ca587782d7ac96dd2c6af7b2d9a74feb410461b757ab1f82d82f1ceda8dde553e587159f1049d578e274cb3a35ca17c2d48a5b0dc6fe75c8178db5505a1361b2352b91a94c39f5b13ace3795aecf0f65eee0419ff96b58ed0dab507a9199aa487d5b2487450c833d26fa3869293ebc9ef66584c627d6b505b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x20200c00011020000080000000000000000000, 0x200000000000000020800808080e000800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2debd30f00dee7b7e18dce9a2408196241787d8264aa4f47535dbc173da5b719f0f0b85abdeafbd462c9bd2dc3db5ecfcbb1eab7a9b81f7aa266b7599938607699b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x200c00011020000080000000000000000000, 0x200000000000000022800808080e000800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x55b237455eccfd698dc19d117ab5f337e0ceb971bb50c9aad74b57c211315b8fdcdf9d7ee7937c8d3d3aad99ce78fe583feccf33666b74f8cbbe8522e06cc77eb3796d3aec4d8ba6794cd6ce7036bc7a59b8762e169d60a67135ca5fc041a58b0b2e64a8c5319a05e83b0b824d4b08c839b29d29391ae7b13566c34f6e96a369bb1373ef2c4a6e6c9af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0xc00211020000080000000000000000000, 0x200000000000000020820808080e000800000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x30daa26ecb35bd3186d56ccda6a3117412b179512785b512b3272226ab053ada6bd743cf321e8d45459668af33ae32828fc069b2b6dc2e335423a5b4116af312695e6dd6ed350705baa032feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0xc00011028000080000000000000000000, 0x2000000000000000208208080a0e000800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1f3454f6bd7a58ce469290de99ada2e2722e7b6ab7be12f5e99579d7c4eb5f9b3315a2188764ff86e8c668659b97ed1deee148e64b1da1329ea176da47c5ee7b5d031a5b5899d38ced75216d7bd0773f2feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0xc00011020000080000000000000000000, 0x2000000000000000208208080a0e008800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x34c843f17df358b05d805ac4f15eb948f3ce32753c8266757deee420bfd6f4d36b315b9edcda77eb30cbf299fd6ebc5b10f6f566b73fb40c6d5735d96a7f598d36f63d3a6f9d3e31d997199e2cf3627935cf10a6a95877fd6c34ebe843f57ea87823bf4a79bd3e18cd055c886e32bcd8ac774962d18aa1de8f6d53decccc6cf37a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x1000820011020000080000000000000000000, 0x200000000000000000000848080e000800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x126d7e03493a65c79e33b59ae26cad909351b8ddb6ebf7f24e7d9219d7e14755b2f1d689597199b0cb2dbe3d1b5b559af12b72eb7be509a1fae8cf384365974d351b21dd64bdfa3b00fe1f255bf26136dfc663cd9448cb8321a162a55d24eb2bf8c2b01b8df79f37790b6421e058cc79e4f6c701e698a21684c92fb56b07656f53839c8b50cf53c5d4990e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x200820011020000080000000000000000000, 0x200000000000000000100848080e000800000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2e6eb1bef006d801ae5dd173dcab0bba8f5a276dd5653305ecbdee289f1745b4491a26791a8cc8bbaf103f063cc06d32aff1b14c10af5f0556f5d2d1ef8e0d923dc2914c2b9ad92140bc96d9166ab713cbba8eabd60d78c51e937eae0ed56e65ce0b2a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x8000820011020000080000000000000000000, 0x200000000000000000120848080e000800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7243fb8b999900ad084057bc1640d3a278e0dd23dc85d6595612d64b736668445b848443ba72e169159e25ee2e4d16ad68bf42a11eab4c7a2437354b916949b3359aeded363c4d09daf6ef7a22a17d96efa34a10e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0xa20011020000080000000000000000000, 0x200000000000000000920848080e000800000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1a699e2a619596df2203d575985f2bc4d3ee8c89898f374c87af4696dc4148b1e6f5b922a07b8d361bc5e43de95a90c9aaedffc1efa343fac5a26a3e63218aa129315e20aa16de458d37e6e904b531c6ea95bcb981685c340f0da8590c79c17aad36080791e3cc9691e3c0a4d763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x200000820011020000080000000000000000000, 0x200000000000000000920868080e000800000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x16b81ead5b204344b5cbc08cc72e7e04ac72aa35e03af968ed9b6fe1f818634eab1cb0d72f03246b326c985ba1d0162b75e12f4dcbb1ca9d607e623d45b3de9d1646f4bbe8133742172c7cb656d9ef4f2079b2e9d80d3010e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x820211020000080000000000000000000, 0x200000000000000020920868080e000800000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x54687b773c2ab33e891ea34d169de64a302f07ab6699aa759b171eeeb7b034e6b954bdd3748a5335963f54611ca9b96399bf1facddf6db6c3debe802eabe52e01e3ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x820011020000080000000000000000000, 0x2000000000000000209208680a0e000800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x61acded4c996d73ce81717b7bf74d9eb1d89785f916f5ef4a6a78394b6e07aca997d051dfd32469d664ef7a84f0b25a675e61f8032e595139f0ed6e1e08ef3dbe58ddeba1a26af2db810b88f5b9058f7c4ed56f5cad2054f4605ced3bde953e54c95abdc4b0f9daa32a709a489616f5b0c722344bf108757c26c66366bd1e6d28ef1301d6b37eb991cbe1bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x800031030000080000000000000000000, 0x20000000000000000000084a080e000800000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x33c48795d105dd3ed43cd55ea762267cb57a9ccb4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x8000110300000c0000000000000000000, 0x20000000000000000000084a082e000800000000000000000000000) :=
  ⟨k 4 4 2 4 7 0x36d7ad485712ee5b12e5499252863⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x4800011030000080000000000000000000, 0x20000000000000000000084a082e000800040000000000000000000) :=
  ⟨k 4 6 2 4 12 0x6aa2f8db287eab3386ecba21a0fae5b4b3c7f1378910b24a8bac4bdcaa54f126e17998d38fc6529e073964e3ea3d1ca95fd1987ad31795b8b558a546b475d6445d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x801011030000080000000000000000000, 0x200000000000000000000c4a082e000800040000000000000000000) :=
  ⟨k 4 6 2 5 10 0x748f74279c2f01a25e93f5e0aaf88aba4107a9fae246953e8d4992d12e0b6af62787b6d24956aad4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x800011030000080000000000000000000, 0x200000000000000000000c4a182e000800040000000000000000000) :=
  ⟨k 4 7 2 5 14 0xd4d8fd3351b85bbe17eb62619d3913d65358b93309ae7c51d32c0ad72146340a44da15750a847acd9cae1e678a3d14d360ad96615a9079a3345ad9423b7bcf5146c463fa18db8dfdfe693006c51eba26a962e6372d1aae9f0681b6b648b70bcc96efe0f5ef2c4d1be579a025b71ab2e5dadc1a022c9370b5c9b6e1e6340a4467e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x100800411020000080000000000000000000, 0x20000000000000000000084a080e010800000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1abc921ce7cae164ccb6aab150daa5e257434cb266b982f29a42de99ed2a21135cfdda2731b658b266ca5b55823454a023176dd7eea342c8b84cacd6ea472a022662b6a88213d1de5785b4e9c270a684723a5b797502f0b466bb669344f87b2b9705e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x100800011060000080000000000000000000, 0x20000000000000000000084a0c0e010800000000000000000000000) :=
  ⟨k 4 6 2 4 13 0xfb60fd4c1556a5985df52fcf377d4d52cdee869e164084d1a2a45a16779a555f994d6261e3b370fb5daacf3c3162355a74dc133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x104800011020000080000000000000000000, 0x20000000000000000000084a0c0e050800000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1ad7a68c543d0980df3d0f6664215f8e59ed85c6ed47e67b5d2f442da8b4ccc148f903cf72f5d15eb9d370c07935933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x100800051020000080000000000000000000, 0x200000000000000000000c4a0c0e050800000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x5b4874326b91e4445c232c12097a7c941a2746a31ca5ec43ffe4916c9b35d032ca6e8d3270432051ff8d351dad226c35513d782b6469b0d57b98bbdcd351e1b845f25769332188f92aa43f5f025d0d7ae80c6bb49bdd68d78e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x100800011020000080000000000000000000, 0x200000000000000000000c4a0c4e050800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x55fae24e73528eddeb5bed42d9875aaf267865bd740a9bae4cf08e83b278a8a739e629d63fd1e5e4e9abd032dd5c6c365639175a865bb1950f1e50eeb24956458d354e29dfa4a4e6bba8172508839a51d562b35f529cf4a540bcf099a4c5cacd7c50238c69f1779d4c5180af378a08c69f2549913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x801411020000080000000000000000000, 0x20000000000000000001084a080e010800000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3ce3acc1417ebf05ccf6c572ad69877090869b75299427e029bd6abccd6e45d4bc67aa323cc6fcc734c33e1e1c05aa332ee9f18f3154241f853b57be831a15cc695907758ac91f17b922ff1097c3c4e3fd1ac40897be8e6257c92e7df35c26c1689d289c8f540ba2dd1f582d45ba12bd9bb92e623c2cd27491b647f01f87813866345dbb003c925dc84160ab3747f5a8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x4000801011020004080000000000000000000, 0x20000000000000000001084a0c0e010800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x8c5726e4903ee716fce85bd84d46cab49acdfd68f3f1bb3e4d2bd3ee16fe136370fe85f8daf96bb0e9d0f6684dfaf6ca8c43b8486d42c9943ea733d698d874b40f92feb696987cab6d66304f33e1bed31e8de0b479973c4eb3321a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x4000801011020000080000000000000000000, 0x20000000000000000001084a0c0e010804000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x14b4392be30b52e6976ea587acdf3f6a4649c254b0d49e2db2f273cb936f2e60c2b1268a542df770f22c69da70a14d9982da8dac4bdf99031c178e88ae8a518debf5b8a9c22cf6a2db5db66d719f868cd1473f7e1e3cd985cdc6a9039ee79207fd117f9365bc3f818df9db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x4801011020000080000000000000000000, 0x20000000000000000041084a0c0e010800000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1abf7f82ee0b505aec544e8e28d4cd3e45cd621684ef363a79851902fbee9a9e134c33a758a432789db2ca4f1ba6cb71685a66dbd8ddbd868da9b3305a0b56b52f9356f31f3096eb10b7e719527290d127ea24c174d4b34af0136bbba5df3c5afd6149776c4c8eed1251b2ce0fd449b53f596f69d02df6af049a1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x40801011020000080000000000000000000, 0x200000000000000000410c4a0c0e010800000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x1935009723c16b371e3d76b746aff712f234a0ae55f689fa1c62a0788643cd35261354ba2fd613d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x805011020000080000000000000000000, 0x200000000000000000414c4a0c0e010800000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x76a13507bea8f7f1e267a2b8ca6a8c868e768e1cbad088683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x841011020000080000000000000000000, 0x200000000000000000414c4a4c0e010800000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x11d1a14d5204e2f678ab61a3c6cd0d6908c982a12b08b0ba670a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x801011020000080000000000000000000, 0x200000000000000000414c4e4c0e010800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6aa9c28a41efab70bd72b891c7c492cd4eaa5c420a6836c92f4868775afcd4eaa630bbd5f88a4d0e4b5f9af045b3d66c348bb85f1ac41f7e62dd51f0338ed1dbe31efc91da3cd4ed91da3598d076b6ebd1d687285f053eae1fc0c6fcc6982890ed1e60b5ab82dde045ac540f42df9aad5a4205a5dda835ea67871f1e683f0a4c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x800411020000080000000000000000000, 0x20000000000000000001084a180e010800000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xb9bdcdc2da8c24ea3228dc82e3295a8bad123cb1c4bf2debb12f12cabcad821d09a95871a9b0f96ee7a9ea7cb09d9f8cb6a1e842524dd2d467c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x800011020000080000000000000000000, 0x20000000000000000001084a1c0e010800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x49460f0af9ab5a2447db0af2264a4792e6381136b96199a61b95f070c32c342effa4b89b7af23c635c666f4e39ed99bc6bbadc6956257a48b6452ab21b2b586d348fb670e6bb4edd661bc4c301172b4b9356cf56b37f63d3dad76d8d25ffb216fedc3d94ecc01385a1dca9d3e3767ca3348b1cbd3618935a9da3de966bbadeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0xa010110a0000000000000000000000000, 0x200000000000000000000808080e000800080000000000000000000) :=
  ⟨k 4 6 2 5 10 0x34e99f59878707bc2d6dbcc8a4b333df680c3f418e0b9da940e1fa0c6f5ced05bb3507274a5487168cb6e00f132c4cf418f30afb6977d9a74faf0f0e0d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0xa200110a0000000000000000000000000, 0x200000000000000000000808180e000800080000000000000000000) :=
  ⟨k 4 6 2 4 15 0x18a2db4f9774233901ef6a541a7ea08531e3d6c340e15aaf32c6aa8355a0725ea166a4382f0b15221eed903a00af12ee843ddeb1553c17616b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0xa000110a0000000000000000000000000, 0x20000000000000000000080a180e000800080000000000000000000) :=
  ⟨k 4 7 4 5 12 0x2853128e0a95e42882d1aaad6b368eec6e1961e944aa3659da3432c2f26ff04f0e6e588d76ee70f31ee540702b7a1ee3b4005762ef5e315a8b96f46594d50470a6ad64c88744cf6ddfd2680fb85ce0bb2c9209130b7daa344e8bc448b0e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x2008200110a0000000000000000000000000, 0x200000000000000000000828080e000800080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x30d6bc698d5e936ca98d5cd60b35cc9c35e8331e8cef2e157a9c6b65be40b85b13b4f1e0b82bb7ddbc34a59609c5f2f828e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x8200110a0000000000000000000000000, 0x200000000000000000020828080e000800080000000000000000000) :=
  ⟨k 4 7 2 4 14 0xb4901a4104c459a82080787bcd12c3ef762dd6beaac7bc4f01d152d20b55bd7ca878f30c9929ba8425ee9ad76d3735b1a512c1701b4cc1546159ad4a53d5683b1eeb0799b50b2a230e86b95b93da0039a6a0478f7b64d883b1da6dbaecb4cea447f65ea635dc77684edf6636c836a8f0685c17c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x8110110a0000000000000000000000000, 0x20000000000000000000082a080e000800080000000000000000000) :=
  ⟨k 4 5 3 5 7 0x2bd906770ab7461966f5b46bc17d7c3adb578520839e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x48010110a0000000000000000000000000, 0x20000000000000000000082b080e000800080000000000000000000) :=
  ⟨k 4 7 2 4 11 0x26d121961e134cb0fbde897ea1d7014342fd4eb865d98670fd1957496db87fdbd9b86406d504d5365865affafc6298dbcdce85dd76d96496bfeb71aed622d5d0cb35f252b1306dfe691183aacc7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x8010110a0000000000000000000000000, 0x200000000000000000000c2b080e000800080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2158b8648fb6c13668d5dcdc0f5a2b1331c24cf2295ab32c698a2d7b13451a6c344f4b436bc286865fedf3ea3a65a7a0934abc7859afb16a460a314976df3b48538ccb86630590e91219f66f31336bb71b574bccb26bccbc1fd78b5cf8856b3469ead1c2f1a19683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x8000110b0000000000000000000000000, 0x20000000000000000000082a180e000800080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x31ef1d320f0cd9d6d13c938e65b9e609ba54d5e39b385e03cf0bd5abca6d77464d7d1b34543ca8798576b47bc8dabcdb99396e35e9a79adebd205d0dcc3eb3a7e13582af2b3a3fae16892af04d5e449ac3d46f5e978c55aa132dc7995f4687cadb24b73671653656f0e17abf1d19982ada6e06aee0a55f178fc681d0945c7857daf68b8f10b0ad957b8911ecba37ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x8000110a0000100000000000000000000, 0x20000000000000000000082a180e010800080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x45a578d76503ee40ed585873c603406c500fa3e25db670187826ccdb3595de9f170c06f14528685c2e1ee7d9cd86a3b72bb5ff59ad9ade994d8a7e305a6729aedc4ba07e1b9655b1301b878b336a3346037021e35f866b936928cd9383e1a1ec3559e36ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x1008000110a0000000000000000000000000, 0x20000000000000000000082a180e010800180000000000000000000) :=
  ⟨k 4 6 2 5 10 0x65655192af115afb499fa3f54639e7b50f0135f93d39da559d31dbe753a24171bc314705faf1c5711e43e6b71b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0xc000110a0000000000000000000000000, 0x20000000000000000001082a180e010800180000000000000000000) :=
  ⟨k 4 7 3 5 14 0x5a99c2966d568a745e3edd668dcb3c7366e9aa0cb13d2f1a062c17146b9b02bd1b5dc33e31ae468a87a0c3f578ffb7ce55f59eda3d13626b36978f35bd695b0d9bc15cba5a4435e95ab938f06e949bcc0ad7be2d33a568dc3d0f2a0adf6b133a665b4dfa43ca9d69d75e19e87a24ab6275936e0b5a687247810b1ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x8000110a0000000000000000000000000, 0x20000000000000000001086a180e010800180000000000000000000) :=
  ⟨k 4 5 3 5 8 0x186e93de1423df556615c88e5b6d7a8efeb78ea75ae0bfa5dba761bc3d5cbd89a8683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x800011022008004000000000000000000, 0x200000000000000000000808080e080800080000000000000000000) :=
  ⟨k 4 7 2 4 12 0x749303307b1364f28aed0854f7b1087af7b11b6986323a65b6d6d6cf64159e6d20dcf99b0d86f93ef9a7bd88e301bad6ef4c26e5b539d8c33ca75f996cc29368161ee91af94ef2f35bd6c44cea74afb1db7782fc7576b6b6b807d77983c6901916508c9f5e23376ba6674dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x800011022008040000000000000000000, 0x200000000000000000000808080e080800084000000000000000000) :=
  ⟨k 4 6 2 4 9 0x1b626c93a4b0cf6da7999d334ea0d938aa4d8814f5397a0a9af76f375205370ea0b46789d7b1ab35ab1198dd2f16a0ad00df5af0a92783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x800011026008000000000000000000000, 0x200000000000000000000808080e0808000c4000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2da352b378968df66cd4150e54462d0e86c305519c16e32c91763e8926ebf579f08de6b3489f95ddafb563ffa677aa4728cc2b1df5705b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x800011022008000000000000000000000, 0x200000000000000000000808080e0848000c4000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3992ec75ac3b8d52e93bb7931cf937cc4b89ae4dd70f9aa1f276fc1ce4b68f7c4f4e63beb37521d566b63bcb34662335b6de463f7a06af0eeb70f6de3b8523304c879a07c38562b5ab82dc6091381725d48805db35da27c61b8ef686e382d89ee5c1d26d2a03a9ed5de4e9d566b5f6cfac0b07799aef305d248f6ae60d6191ac09cc47c9029a82b18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x800011020088000200000000000000000, 0x200000000000000000000808080e082800080000000000000000000) :=
  ⟨k 4 6 3 3 10 0x6dba5794e0118d8efca35d2959a2487e339c980d864b46f6263714c1013332672dad40041a60325b6c622733ac1682db1f9d3c5727a01be5c6d9edf264c868d259a92d60b42dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x800411020088000000000000000000000, 0x200000000000000000000808080e082800080200000000000000000) :=
  ⟨k 4 5 2 5 6 0xb4ba7ebf2d13897aad5b96eb50f3a39fab0ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x800011020088010000000000000000000, 0x2000000000000000000008080c0e082800080200000000000000000) :=
  ⟨k 4 5 2 4 8 0x169138276f867ca65eedf644d11b96190a1bd16b96a35cc6d13d4705badb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x800011020088040000000000000000000, 0x2000000000000000000008080c0e082800090200000000000000000) :=
  ⟨k 4 5 2 3 8 0x1cb5cf13e497972ee7b0c2873cac0998ff6d35cdeb0539916d76aed11aed61953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x800011020088000000000000000000000, 0x2000000000000000000008080c0e0828000d0200000000000000000) :=
  ⟨k 4 7 3 4 13 0x373791aa1b6b7cf6bc71dadef9ac463913a51372daf5df2d2279a62b5e84e9427be5abe66e5d0d9af7c92eb9460962746488dd873b518bb579b73527eb44f46edc92605ce0e5b277cd12cda88c8be5b2734f129eb5627e502493863d6c586d3a086e3e6ce018e0911b962349b854165b4576f00231af946aafdbceb51fed070e4bb7a3361db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x2000800051020008000080000000000000000, 0x200000000000000000000808080e082880080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2a66b6f152a62b44ea4421298d11a92c63311a6cd198a532c5c284fbd4cc7b3598de26448e72a8ce0ba8e937d336bb31cf540ce6358743446959ed7a48d2bdd8239f6dafde883654d68ab67ad6c975049b52ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x2080800011020008000080000000000000000, 0x200000000000000000000808084e082880080000000000000000000) :=
  ⟨k 4 6 2 5 7 0x14f68fa2736ded6d33f18ede4a0ca8f4cc6a0c4edb299e36db6ff40547a663b7cb1cd36ffa66f7c12d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x2004800011020008000080000000000000000, 0x200000000000000000008808084e082880080000000000000000000) :=
  ⟨k 4 6 3 4 10 0xc6efac5c69b6854b3a52e6dcd195719915146ab87d976ac036b0c67397a2d0cf4aa3c2fd5bb98d9618e70a3b212df130562f23423a14c795595106a0dc3edf685f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x2000800011020008000080000000000000000, 0x200000000000000000008c08084e082880080000000000000000000) :=
  ⟨k 4 7 2 4 11 0x355f255a650a39967c60a95b6db1ac4c2dda7899463ad5549558b1daaa47f42ca82b542903f72aa724dcf374d5f6d9a1e5405b63d68cd1b672549ba456ab519d635aaacd519348b1365415f65ab7da25dea6b36ab6785dea1132499683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x80800011220008000080000000000000000, 0x200000000000000000200808080e082880080000000000000000000) :=
  ⟨k 4 6 2 5 13 0x255cb2dabd48c6a9338d35c98452869df35cb54d322e72677271ea91f8a56d34cee555e93d68f25199e5cb7044c9367d1efd702f3d791f4d769811996899112ca0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x80820011020008000080000000000000000, 0x200000000000000000200808080e282880080000000000000000000) :=
  ⟨k 4 5 2 4 10 0x19266ad3ae9c7a687b1af4c6e874efa00b7ae4bd7023daf5c09cbb5a8dc99a6d7ae99f8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x80800011020008000080000000000000000, 0x20000000000000000020080a080e282880080000000000000000000) :=
  ⟨k 4 7 3 5 15 0x56b88cd583c99d2bd78a1f84c4f54a9e3a98290be34211355c3f43d78513b8c66b9a6216e358faaf4c8f01ae7748d761eb3aa61a542269cd73a58e6990b658890b6278fdd562705db2c773dd1d8c26e2b45faf5cd85cdf3f4fc7735cf2e34dc66c35c998d73e997bb61b6186e9513b7fede84d0b6af5754cb15e93736f5cedbf5d0bc7859ad25a69b25be089a33d582ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x2800011020008000080000000000000000, 0x200000000000000000208808080e082880080000000000000000000) :=
  ⟨k 4 7 2 5 13 0x106c84e12ad76aaafb69932837a72f7f4ab4c2f16bdfc90a7a72ed235daa0d54b8fc82d0bb1ea975c816a3415ab10a0eb0b567b5b2b148327cb576a23553acb305a964a636d805ea8d79b4cecb70b6ab532e42ab418ad9cd37df419b056ab72c33b7c8e2faafce0beadd40f51aa96aed22372cc7b7bfd5dbcc985c281705b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x802011020008000080000000000000000, 0x200000000000000000208a08080e082880080000000000000000000) :=
  ⟨k 4 7 2 5 11 0x19766cd5aec846f57eaf4d52e6db483eb799087637e1edb391341a3415a8ce36e5724f996952a778cd23d635cdb0cbad7566325738a54e75aaf17eae86832495f2a43b3e288d46695d5a66320aecc76f5ec0c98172aa7419d64972227858a6456dae55644a5a3de46f17c2d57a0467d58e4c829b7d858bba9eab3ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x800011020008000080000000000000000, 0x200000000000000000208a08280e082880080000000000000000000) :=
  ⟨k 4 7 4 5 13 0x3741ad1c89c69e2a33c2c06937d234971ebb9fa4d5be583e6ffef4ecb42cf6e1fa1d6e3743c9779bb8baa74133eaf55d9bb4c7ff4c9bf539f6b7150b14b9e35d19f5dd84cd16f5785ce6af220d64942ea82d69e2c14f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x2000800011060008000002000000000000000, 0x200000000000000000000808080e082880080080000000000000000) :=
  ⟨k 4 5 2 4 8 0x3268be1f393a41be4684b4eb1ac9736a9771a901315a345282f166b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x3000800011020008000002000000000000000, 0x200000000000000000000808080e0c2880080080000000000000000) :=
  ⟨k 4 6 2 4 13 0x3942f6514c8c4d9505f631fb058d344b96e372bb8dc1ba97ee725fb8691cabb3dce6a3665caf2b8ec85365f4fb394d46abfcf55e3538ec94992d648f02b51418b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x2000800011020008000002000000000000000, 0x200000000000000000100808080e0c2880080080000000000000000) :=
  ⟨k 4 7 3 5 12 0x1536bfd5b5fb8c920462fd7b6d8e7afd4d234e0aa90b1fe956693adf2835d965ee75864c590fe9fadf621ec9d6e75b247f41e55a640bcd1660bfda543a1ade99658943788e712fc16435e64ae2d45baa9dafb6813426c346f72627b342f46d30eb44d308954f590f7b6ddfc8417db70804cab6ade695edb4eb14b9cc9b804c46bb28659738d76acaeb4eb9123990682f0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x80800011020008000002000000000000000, 0x200000000000000000200808080e082880080080000000000000000) :=
  ⟨k 4 7 3 5 13 0x4aca436da9de08bcef32331eba46bd527341db13680d4db5cd369d3c6784f932ec370b1521faed1aef8232ca938231ab90ad2fe9b6b1ef54cef77db6c30da2684d0b6af153baedc6e95634cb43bd3260e509f562910dc560d77cc10871be5af7a5dae782ccb49aa35c39725d7247bd4d046c59290faee9c1848351ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x80000800011020008000002000000000000000, 0x200000000000000000208808080e082880080080000000000000000) :=
  ⟨k 4 7 4 4 12 0x16f5cfbef6c45831721739bdd3ed76fc5ca1f9b989931ab5ce10f0525b9839e65e6d62f05e959779fa7af2b63fb1ee0eb9f65889cceb55823b31e2f9b86bd502eca0f069b4a98fb2c2d89db7019f8aa5dcdfa316cb6fbb8dcb1dee043c5385c164dd6cdfec9710e267d5ae5cf73692e392e218b91ae7e175e658ad43fab9784a3f51def2a16e39105ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x800011020008000002000000000000000, 0x200000000000000008208808080e082880080080000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a70f3da35a8dc21a7a7cb2364af79039425a13de3ffb2a76226edf7dcf64c57ccb2bcf6b41a2d2a43f5f6cf1fbb469be6e5ce593636db652b50bebd99b58bf509eed7b7dac995898feeef63b736e12abe243cc8a93a5bffebdadabe5cdac482c68448e7229eac7f8fee729dcc8ebf58ed52eab6415802f6b41a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x802011020018000000000000000000000, 0x200000000000000000000808080e082880080082000000000000000) :=
  ⟨k 4 6 2 5 10 0x468d7326da7580d409366bb1f53642bb9a479106b9910d13db3620518ef1fa27fdc90d969d0b3f58cdfa4198ec68d64bb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x802011060008000000000000000000000, 0x200000000000000000000808080e082890080082000000000000000) :=
  ⟨k 4 6 3 4 9 0xa53223d540e30c82d6238c1469b699c45518eed43283dad4b3add76fd1a8dcc98b25a5b48b6238fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x802011020008004000000000000000000, 0x200000000000000000000808080e0c2890080082000000000000000) :=
  ⟨k 4 7 3 5 14 0x55bee91f1cc54696364937ceba8deaa188d79a346b85237ce6847b2dea74a1df6d5675a8d4b648a6f991e8ccf6811d7eb9ac51aeb0048b3acb68d775ba0ec634f76bd71a7e0175325bb7e5f7edb4b73563ec9a0dcba5ac7817725a1afd1d7c5ecd3c80edbb45c890e14eac2b71b64080b1e05e69c6aaa5b1332⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x1000802011020008000000000000000000000, 0x200000000000000000000808080e0c2890084082000000000000000) :=
  ⟨k 4 6 3 4 12 0x89a63db5da9268c52e3365c4d3262fd6a9d296b039ec9969df57927d55cb0a52cb2e73c98e52ccb2cb9ce9eb24d8bbe6c921b89d2a01faf5615af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x802011020008000000000000000000000, 0x200000000000000000100808080e0c2890084082000000000000000) :=
  ⟨k 4 7 2 5 12 0x6e4c7e04cb54e20724bb44c7649f4a2967b4eac177620071f2991d2e708977b565faf5e1901ae57233b26d63c0c5c4d02e348b49b4d77174cc988db6eb81cd446a339acc7b1349b6d785864e8a8359165920c90a46e049ac6953799ac68c76a91a548d3dade9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x2000800051020008000000080000000000000, 0x200000000000000000000808280e082880080082000000000000000) :=
  ⟨k 4 6 2 5 10 0x6298fd76daee580b668174028ce3668cf160b31a04dc7ab63946eb30de91fd0804d8b35f621e834b95cec4f58d34a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x3000800011020008000000080000000000000, 0x200000000000000000000808284e082880080082000000000000000) :=
  ⟨k 4 6 3 4 11 0x13983ec867461670f2df26fd64b699b8ed237ba5c09748f7189b0ad8bb53af6cd48c7a25d3be396bb9620d26f8f39548c773b428c7a1c6f358b5192d652e116b7713615913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x22000800011020008000000080000000000000, 0x200000000000000000100808284e082880080082000000000000000) :=
  ⟨k 4 6 3 4 9 0x4edc9b07f1365a8c45b53ededb51b7a74c3db6ff0219e16c7fadd9699916c37048fb6dfea6ed5bd654⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x2004800011020008000000080000000000000, 0x200000000000000002100808284e082880080082000000000000000) :=
  ⟨k 4 6 3 4 10 0x44ebbab5170c6cb3318adf2f43b1ec10ef338d1b9ee429e919da580d10f96ea5d271dcaf3c70f0de84b342f72bdceb24d0c1b354e6761bd6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x2000800011020008000000080000000000000, 0x200000000000000002100c08284e082880080082000000000000000) :=
  ⟨k 4 7 3 4 14 0x36d63cb2c452f5726b8f728df7351f1a67445ba589d2e351d2d33c91ce0b2459a45a3724cc5828d33c9de6773a8deb69baddabcbad5b30cf9c898d6c36969466263b6dff4dc88e7627af49173be4e834ed8ea5452635b8d3ac2eb13d289ab5dd984d2690e89813a569be5c08f5dad2a529af8f26f598ef1b7f8129bbdeb4e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x1002800011020008000000080000000000000, 0x200000000000000000200808280e082880080082000000000000000) :=
  ⟨k 4 4 2 4 8 0x4b5af5da9563d0a21fd902e0b1e7563b548eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x2800011060008000000080000000000000, 0x200000000000000000300808280e082880080082000000000000000) :=
  ⟨k 4 4 2 3 7 0x5b707312d609ab2dac5ec7abd58a4eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x2c00011020008000000080000000000000, 0x200000000000000000300808280e0c2880080082000000000000000) :=
  ⟨k 4 6 3 5 13 0x86dbfd8be921ec350fedb4ddeb9ad12c5ceb8b2daa3689f8cc8db519231f64f5d5f46f02217558edaa7bc2889e2d7be9bf1190c6d5644fafb26dfcf0ae474b2fa42e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x2800011020008000000080000000000000, 0x200000000000000000300848280e0c2880080082000000000000000) :=
  ⟨k 4 7 3 5 11 0x16b2c89a39959886cae5c6a5d5a0d9e290d0eb61bdb6af9db65be6c60b87ad342cd6b17e2d86e1fdf6a9eb4e787590c3fac790d2513edf3f27d5e69c6ca4af5b10c6c17c5399c896dcea475f139daa2cf444fa5fa6bd271b110f463b4cedc10f7a8d6273b529efeac6814c962411d723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x800011020008000000080000000000000, 0x200000000000000000200a08280e082880080082000000000000000) :=
  ⟨k 4 7 4 4 14 0x21ed2b33e9cad21bf5dcf50ef5d5a578457698ce863bc2d97c76d6bec0134a25b225718865b668ceb9a369a6b46767b4eb971afb1647b480cec46dbfc4feb4ebb57609776bbb9e990835f6199da58bbd0cfed234f56bb1538fb5f64ccef768590f71ea5da3599d4bb3d4cb46bbe6899a645b24f24cfa9c9c7b9fa7327324d8f4addb237ac06f82270af7a8fb69377a31fce707705ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x80800011020008000000000000000000000, 0x200000000000000000000808280e082880080082080000000000000) :=
  ⟨k 4 7 4 5 11 0x9368f43608631499237b4aadb3000e86dc11b2d862360dbf57ae68c86b4df1b920ea43006e3a492af78618f146ff57ac97b7c867a1c68985fbde8b5a2614b466b4d7699e8688ec3531f6901a6371a37c73966383431bcd1a3161bd22c5432ee7a1bdf3bd00d89c8ce9c6d22eb1e74c9691731ba109a335ce9dc682cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x800011020008000000000000000000000, 0x200000000000000000008808280e082880080082080000000000000) :=
  ⟨k 4 6 4 5 13 0xa35a519f648c51ad95af21a5b2d5a11c0bd804baf6956675db14b9da0403e879bfcf669584a2d96b5cf4608d960fc231d2d83f08e9b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x80000800011220084000000000000000000000, 0x200000000000000000000808080e080808080000000000000000000) :=
  ⟨k 4 6 2 4 10 0xcbb7c1b9dbd4b0e75ca676fd3c3a670b0ac76a2d727d7955241933baedd6e592b01afaccae4df155b857b376aeacbb5434419d6eb6b76ab9c1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x800011220084000000000000000000000, 0x200000000000000008000808080e080808080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x15bca058cd9af468d20b4e1ed9bf920372dd42966e122d7239643b14bb78667b55bead01ea66be48f3e1a29f0be396444ef9de5dbb8d76502db04d52e34cb19ac32ac0bbce13ca68307d5eb26326eb6cbde740286eb0597e919a76eb2bea586236ef79b43767cb4309fcd31e977227799e4d6058b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x4800011220080040000000000000000000, 0x200000000000000000000808080e08080c080000000000000000000) :=
  ⟨k 4 5 2 4 9 0x116de40becb91ed226ea4722eb9f1402ee9dad22e07964e8876bb5aef285ae4cb9326b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x800011220080040000000000000000000, 0x200000000000000000000c08080e08080c080000000000000000000) :=
  ⟨k 4 7 2 4 15 0x25e9d690d7d4bb70391e2b4724de7e9895e5e9909aec79344be93f3b5a034729cc4b226a353ba0dcbd5a8425d68f6d379ac788b5768b322721eb7c897bce9e954b6fb0709bb345a4dc86f9326d58a80d13c8113d4917203c166491eeba404731503fd3129677d8e926a7008acc583441e2b568b4084bf8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x800011220080400000000000000000000, 0x200000000000000000000808080e08080c0c0000000000000000000) :=
  ⟨k 4 7 2 5 15 0x1b926629df8b04de5389588d04af76045897adbf5e6988dcb09b57b8d4be79b447266d5f4d63d002ea94ad18343a411b83cf14ad5856b994c1286b71cb09ed6b956f8cd59afe68f302c8ba9370b7ae3ca4c801b5193a1a6cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x800011220080100000000000000000000, 0x200000000000000000000808080e08080c4c0000000000000000000) :=
  ⟨k 4 7 3 4 12 0xd5c07435b9be4516b05a4df4a6bbcacd43ee86b1268b46f12f6b34f5452c1dbb909990f5693766ff29ae8b6ffa1476e63bf212645b243697fdd8649abac98435e62a4c1c93749b8d10c899116f62b9532ba2d31da3049896e59eddc91e1b459c8126b47b47225b26c845b960916eb514deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x800011220080000000000000000000000, 0x200000000000000000000808080e08080c5c0000000000000000000) :=
  ⟨k 4 6 3 5 10 0x6498d2bf82ecdcf126b96e6c709a34f3e47136fbc97bcc162af9826adcbdcf2d1fd435a24fd716350930af07cba5298aebb5cb85a69127830ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x800051020080008000000000000000000, 0x200000000000000000000808080e280808080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x47d2a7a32d21f25db897c9dbf29f4dd6bb715a8e3346663692a7dd7059e41377c1625c419765daf48e5587f91a6bb80d1fdb3374bb73227335a5b48bd3ecde47af3baec763d21e8adb5b6ffdaf09ee5ef3266a870bc86f4cf24465c4fb1ee2e13c8775bcd6e2b3b6ab76e3b7d490c49f6d2a65580d16907a61f79b1f90d6daf4f4cab0b666891ef780dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x8000000800011020080008000000000000000000, 0x200000000000000000000808084e280808080000000000000000000) :=
  ⟨k 4 7 3 4 10 0xa489701b87b135da35d25546b626a539ed69916f758ded736d4e6ece1692d5e7499db80b990da67cccd38794edf433dbb585a8eb7ae962619b67c49cceba1ba951c670f02313d2b18cd45a84cc83f0b19aa5c488cd57074351be032ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x800011020080008200000000000000000, 0x200000000000000800000808084e280808080000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1bd2bd0b4a8a7d243de9742fbadee6ec0693012ef75fade6fa41b50f3bd46437cbede672b50f51e13dad13434cb5231227fb8f1476911cead4acf887f60aa947cef4a8242c77a77dd7b5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x800011020080048000000000000000000, 0x200000000000000800000808084e280808080200000000000000000) :=
  ⟨k 4 6 2 5 11 0x72d7204d2a3b7753267b66be4a0f0b45bd9419ed9af06db489cdcb3a5a7009821b43760daedd588ea5fb75ca6435dabdcc9dd60962f0b4a9b6db7daa428e886ea64e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x800011020080008000000000000000000, 0x200000000000000800000808084e2808080c0200000000000000000) :=
  ⟨k 4 7 3 5 12 0x2246691782526635a8ead9aa477bb5a8ec6811898a629ead4549d9907576e4319d8ddbf0f31a8ce6b25a43d03ed6bb5e84464dd58843bac968d107ab49659b719247b56969cb4a931aec6b11bbaa6e8d387dd546cb9d9416bcc119a34bad1691cc95dc6985b26d88ce5357a9096d8c401375aa1b6d9705953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x800011030080040000000000000000000, 0x200000000000000000000808080e280808088000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2528c9a117cdaf5ddeeb706496a3ad626f505a2d83e69abe1a4dc3fa63dc6e5bbcfe82e15c6f045bb005583e37679b49bb1c104313c76af3badcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x800011030080000000000000000000000, 0x200000000000000000000808080e2808080c8000000000000000000) :=
  ⟨k 4 7 4 5 12 0x70dda048cd16e240782493ec15dd308794e922ba9847ae77592df644dae4f0464cc524b54f510cd146777f2d36ecb7c6a7ea6b827b508dcb8a74ac5c4ebb54f11758cda4e168c14882a5d6bad528cf1c1613456b904f6dab4d588cc7ba9c623315be3d4c16a5b96ecee6bb765be59d14fb90bdea29dcd23b539783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x800011028080100000000000000000000, 0x200000000000000000000808080e290808088000000000000000000) :=
  ⟨k 4 6 3 5 11 0xeaf9767e5aa6cd5f0033a1a63b5f3359a629bd66b4eb91eb34f6ed3d72003b0bce324425f546b2daf5b56e5f26532006635abd49b79480ca9cd19749156ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x800011020080100008000000000000000, 0x200000000000000000000808080e298808088000000000000000000) :=
  ⟨k 4 7 3 5 13 0x25a0897bca70a9c263bd2951a849f3189aac16b23bf3092d5997b348be950d504cce869e16c964dd74360b466090631e897ae7d3f5f0d5e0c4681e526cdd5923580f8cfc6359a4e86926e43bc90b2ebd105e6c926f659ead789ea486259b34c91ebdc26e9e9c09a5452badd3e312c07092de9d001562b44be1eadd89e36adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x800011020080100000000000000000000, 0x200000000000000000000808080e298808088008000000000000000) :=
  ⟨k 4 7 3 5 11 0x3cd13cd6e5713c68e58ad82e4e31cb8a7c34cb5cedeb96bdc9f960f956f9e027c643d12f612f60995cab21f6d2a3275cfa69b7cae2b95e26ed6bce4365e85bc13a4b681e2ce458cd25f97b8ae5301b93a4f2d36e7443025ad722fdcaf60039ef3798b48ce29ced04d8e599625b2d32e74eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x800011020080000020000000000000000, 0x200000000000000000000808080e290808188000000000000000000) :=
  ⟨k 4 6 2 5 10 0x29322d9edd735ddbbf928d968df66b4adff4332f8462fb6a1e37f0251ff6947f06e46999314d26094a55dbec5384dd99d67b572a7f90131fea15be02197a18c76aff389793d0e5b6296ecdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0xc00011020080000000000000000000000, 0x200000000000000000000808080e290808188020000000000000000) :=
  ⟨k 4 7 4 5 12 0x86c1016817a0b9eee6c2673ccae474cfed027435cb16217dd0cc98244bb10cf19aa5bb3c40fe5af3b1ee10570ec56fbca12aa54b44b1ea543f62adeef05a2dc3c550b72c99d8d53f07bddcc8c5a2da3e0fc76374f23f7173477629604f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x800011020080040000000000000000000, 0x200000000000000000000848080e290808188020000000000000000) :=
  ⟨k 4 6 3 5 10 0x1d347538d7e5a342651c8f5278b77f80acd6df1900ec4dcf37baedde1590e0bc5b8103ed45accc06ea96ec8f10ee6854500705c738da8c14e16f3588b505af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x800011020080000000000000000000000, 0x200000000000000000000848080e2908081c8020000000000000000) :=
  ⟨k 4 7 3 5 12 0x25b25e9243d325b36e721d68d3f6f49bcbadca664a1c77b6f634182d49b775aec6a96f345bbdfb91a783dcf92df4b079575bbe16c4f72a5dad7af6af5c010f2b8ef69406ece87635bbdabb752f93e003b7e5327a9cafab5d990e865bb9497e03ec7addcab7778ed4eed3459fed06af82c18e469a1651d1a377c1ec325d7432c8efc4b29f6b07b7374d1db983f1ed6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x800011028001002008000000000000000, 0x200000000000000000000808080e080888080000000000000000000) :=
  ⟨k 4 4 2 5 6 0x18d6a49becae19eab52⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x800011028010002008000000000000000, 0x200000000000000000000808080e080889080000000000000000000) :=
  ⟨k 4 6 2 4 11 0x88d746593b4c6e0eb05abed274ccd86866df7d704037ac269c69aef34e897bad5e14127fcc10caf74c9d4b3ee60505bad7aeee04cdd26e1e77d5663a0c4c69d42b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x800011028000002008000000000000000, 0x200000000000000000000808080e080899080000000000000000000) :=
  ⟨k 4 7 3 5 9 0xb48b0e81357999edb5af3a31dabd00684d6e6130216649dbae25d78419ab1ce8b60ca131a18c46f9eef57b11469ae1ed5ae579aa5af7bc2b09a3ec3bc0b666ea0a67fb189d061b734cf147afd70989dbedb68ad7af0980d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x800011028000002000000000000000000, 0x200000000000000000000808080e080888080008000000000000000) :=
  ⟨k 4 7 3 5 15 0x3cdf0897adce200eb353bb12c74b735e8968d6ccc150fcdaf580dab0ab541e31b42b8ad967fcc49ca23b11b04c0ec357271b4135ad354b1e9b70aaf6bd3689cd980d21e88ed9b80ec7b837ad3680d03c1361a2911ffd34f63b0cd87a6cccebc4a9d8f5d609e1106335f2032cb6d0a11db33f1f7375a85ec7e37fe48b7c208c6fb2773b17b1a28414a171661b52f30d8782e0c16b7246ccceb02f6f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x800011028010000000080000000000000, 0x200000000000000000000808080e080888082000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2b5b96962edb6af7acc6855afc89fcdfae6bf5b4c76e67adb14526e36d218168d09b6d25eb33bb90a66b3497333bb90fac46e11ef621131529da2837301ba99c4413⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x800011028000400000080000000000000, 0x200000000000000000000808080e080898082000000000000000000) :=
  ⟨k 4 7 3 5 11 0x72cd4652b027344b1f268977017e8d099ae1e94847af92b788cd70b0b9374d98ff21a77f9a9deeb44b13b1aa56fa1a093cb457663569e13b1a37cf2d749cb6210c06834066d70aded720d727db56a780335a89c1a305c2d09f73449ae1659b59e6966b87b9685b6de2d010dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x800011028000000000080000000000000, 0x200000000000000000000808080e080898482000000000000000000) :=
  ⟨k 4 7 3 5 11 0x59a2c25d5c13f24e863c3d1c1aa65706e4d36fcdc200c43adad5a604834b284ac42663407a3c196d0043d5e7d7722732ccde634069cc1ad6e331e92fdced4b47ca29cdc94bad639b5f897be5a436b96b93a0d31ad14e7ab40e844ee35ceb626174360f338d0ef4e60d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x802011028000000000000000000000000, 0x200000000000000000000808080e080888082000080000000000000) :=
  ⟨k 4 7 3 4 10 0x593b24ceedcefc2c52c9039d60d29860e12efecae5dd693625df736da07e590e71fd82b5d865321fcd05ce5991a530997ed6b95d5a38117ed932770070fee160466ecc476b56b885bf5569861b47f31f29b2b972fda0d02d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x2800011028000000000000000000000000, 0x200000000000000000000808280e080888082000080000000000000) :=
  ⟨k 4 6 3 4 10 0x566d357baab354b1361caad18fe5aeec14bcaea91fd90fd487ec7c3e13b345ba386fb331df2d762d7149d7ec25b1d8761b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x800011028000000000000000000000000, 0x200000000000000000000a08280e080888082000080000000000000) :=
  ⟨k 4 7 5 5 12 0xb4c825ab5e16395fe9416fd043352ffad7360172b608492fde5056adf41d4968cec9380c8c6495e62993d1f15acbf68360beab33f630ca664d7387e052e571b6da1f356b91bb301cabab8c15add707225569e16a56be1ec7c8ca649a0e73591bb321b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x8000000800011022000008000000000000000000, 0x200000000000000000000808080e088888080000000000000000000) :=
  ⟨k 4 7 3 4 14 0x16addd9263479e17a12815ef2ac1f29a5a690db990f4cf87e6705b0d2a2a5b3e1a6432eb29c8220d76b775bd26ca699ed74e6d616596e27307cc3af53c93af9244ba119b3dcf320f1a5b0929372be1675c670bfe587b13b1ced2ca9119adf8b07e17839394322379e18ccacb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x800800011022000008000000000000000000, 0x200000000000000800000808080e088888080000000000000000000) :=
  ⟨k 4 6 3 4 15 0x56cf642bd42f9695649e61477b987ad31705227ac07cb8565b278ac775fcdbbc8fa85cd60f66c31326416082e1d690b1ad26d9ec906f943dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x800011022000008000000000000000000, 0x200000000000000800080808080e088888080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x35746a83ecc1ee775b650ba4d42f87ba70635828343f45640f4936e5def7775ceda49b326e0daf459977d129c1dd7dcf6bbcede5443ca9d72bf650b4493341eacd7eb679d7252f64e0ef7bb5973e5750bea369911ad775a258b9d657c50bce90b69ab575c1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x80001102002000a000000000000000000, 0x200000000000000000000808080e08a888080000000000000000000) :=
  ⟨k 4 7 3 4 15 0x4b33b29cca7b8b63d2615ef4b7df640bd6ea6d7ac9984f72cc008416eff1e98ceab127ab5eb933abb9ad49b44b62729026600d0195331b841add992da5aa31c93079c7734e93108ebf9b2b40b82d36b960b54e5cffe625d2b046f26d12c9834f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x800011420020008080000000000000000, 0x200000000000000000000808080e08a888082000000000000000000) :=
  ⟨k 4 6 2 3 10 0x1edb1a8b966a2726f7444f48d6eb1a926fafbce958d46437c81e87e136fc9e8afc0f32684c72aa718ef69a4790b199376273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x2800011020020008080000000000000000, 0x200000000000000000000808080e48a888082000000000000000000) :=
  ⟨k 4 6 2 5 12 0x55ae55fdd3983d30d341352f5a759751ad0217b5aeddbd7ba2442d3e5a5590eb264d144f5128c4cc6d2d62704630a5252224f6c16e5e93aa8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x802011020020008080000000000000000, 0x200000000000000000000a08080e48a888082000000000000000000) :=
  ⟨k 4 6 3 4 10 0x2d6de7446eb8dc80d18d112567998ede6efc31b1359a6de3b9d28c28144eb3546e59ed73c292b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x800011020020008080000000000000000, 0x200000000000000000000a08280e48a888082000000000000000000) :=
  ⟨k 4 7 3 4 14 0x69d41a1bb227d3bba0d6220dc2cfb4a7ff4126235cb0bf57d1263bb34eb646b2260ecb984e76a53d7d03bf4cfd3b7dbb39dae922f75d8f558356b078aed0b32639c1ea31ccdbbe52b72d12a475a636ad72444bc7815a2d020ad51ac46f5705926448b7ac8f3ecd802db227d66c4c179be9372d9ea63b9b7ec81f0588d1e6a321e6f45fff45a6df2341c60befb864e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x800011020020008000000000000000000, 0x200000000000000000000808080e08a888082080000000000000000) :=
  ⟨k 4 7 4 5 12 0xe74889b79adb1f92fca80f34af34e64bd0dd778f7825a4ed461647bcad6da6702ceb5dba766f05b920dad09aa897e6edb4ebc9a6762e8cd39d967b6f235d6bd27bbdae171ae74b4c0749c221fab46bad302161d213dafb24bf23de6922c21cad16017b5f64f2bcc8203269cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x800011020005008000000000000000000, 0x200000000000000000000808080e08a8a8080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2eba647619dce5b5c5915ed3b8a7453a39b7eefb400d345b7ddc639e60518b2dc98ad828ee143dd33fd02f05eb2db743ba0b71f244bc101e595a65b7a9d968b5d788849a00e4d96ce6f9f0dfa6e31a6834183dc63472f6ba1a15a715b551ded68d304b815a0c32877502c59ca63bd5f0a15cd6cb74e2c72fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x800011020001008000000000000000000, 0x200000000000000000000808080e08a8ac080000000000000000000) :=
  ⟨k 4 6 3 4 11 0xad4e397b9bb784d9a393151da519cf41b5a10af6b972e9c32d8b254ef04338ad9be09ab71dcd73b122d32fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x80001102010000a000000000000000000, 0x200000000000000000000808080e08a8a9080000000000000000000) :=
  ⟨k 4 6 4 5 10 0x3e6edea340bf5e5aa341d1cd30ded3a07d0e0bd1a5b683d78a25cc98b06c02b4d0813629a709ac588ee7b5cadcae0da6cf70cdd9f25081b509ea22f3f0bacf29a33abc9ac5f596302dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x800051020100008000000000000000000, 0x200000000000000000000808080e08a8a9082000000000000000000) :=
  ⟨k 4 7 3 4 14 0x14913d244fec7268a6dca64769a8c2fdbe44b86486ecfd8a37af6a326cb50bfaa73ba8cd9da859b1371a8e57767b5986e1a89910d3943a4a3ea5fb21ed6a5d998d49b7cbacc9a10062591f68ecc2ee2ff41a3bd3397eb198d0182d59934c97fd0994f4bff94238ef4c98ef4f6e0e21b9394cdf8ab4d003dacc6ad7e5a55a132bdf0dcaf0c5ee6a51b32d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x4800011020100008000000000000000000, 0x200000000000000000000808084e08a8a9082000000000000000000) :=
  ⟨k 4 4 2 5 6 0x1ea6aa32226d3a627c6d72e2394ee3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0xa00011020100008000000000000000000, 0x200000000000000000000c08084e08a8a9082000000000000000000) :=
  ⟨k 4 6 2 5 9 0x29265c02ab110f8681f393265bda08c24ee17766caf7910c980d9244d22189637d03ad3283f88ea346b91388c9a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x800011020100008000000000000000000, 0x200000000000000000000c28084e08a8a9082000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4daea41f7e63218036553b12733215a2b5c99ed65621a0c6c12c4348e69cc549412a3dac0743e5abc72e1b4c32936b63c2695fc76e92718bc9b4440f465f4d51896f92bf992871824d372358f71aacaf593147eb44191ab169cc94e998ef235df2b3748af6a462c97468ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x800011021000008000000000000000000, 0x200000000000000000000808080e08a9a9080000000000000000000) :=
  ⟨k 4 7 3 4 13 0x539642965adcc4b8cd8a7e5d0d3489346fa351a3de78cb61992d31a15d84665972d8b79b8bd3546c731e76bb4079e74351b5ddcb5184d31a379025ed719935a4d7bd4213dbd96f10527362d7689749af58cd03d85189609d22c3345fe65d268effe9b5986d19a1b2f7a8dc663353059f24e51d18c5f656b32c153c4bb83498c1618e7dbf72f781ec84be5a5b619d0f2d476b4bfe5b7cb6b5ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x800051020004008000000000000000000, 0x200000000000000000000808080e08b9a9080000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd3adc33829dc69066989b429843fae0bdc9ff913b855cdeac020d069b7166a5daf46fe057c351be815f34196d25c69dae187fd69c61eded657996b9331e81638c57eb98b5ab5d3b987d0760e934153dbb5accd95cd8b45b944c88e4efc9e4d30875cf41d3ab91b299ac086fb37dd7bb68763d48b166bd6679a60b018978a2584dbc13a1d9b2c7068594389196058b3cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x800011020004008200000000000000000, 0x200000000000000000000808084e08b9a9080000000000000000000) :=
  ⟨k 4 7 2 5 11 0x3d682b8c5257b2da0192337d8b5cc36218b65a61f25be7c930fa9317d371ed6eb6dc66b16347061c9d2dc6fd5a9b3f2deac4ba3c01c73e9bf4127391cc69725b75f9f5733fa1c6d96a70ea520352c4bf9a0902d06d803f085fbf9a252b40b2fd94fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x80001102000400c000000000000000000, 0x200000000000000000000808084e08b9a9080200000000000000000) :=
  ⟨k 4 7 3 5 12 0x19497e57b16e9975264c073b6eacf6221b93f5adb4c33b3322134da84f40225ca6c98676b5c310d6ca9b6cb82f0bac4340390baf6b3481cc8d26403c8dba21953e48162592cadb38d11e34e968f732627558b64002bdc8920d71bd77913ef2e3b282e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x800011020004008000000000000000000, 0x200000000000000000000808084e08b9a9084200000000000000000) :=
  ⟨k 4 7 2 5 9 0x3368ee3bcd9c34c8ea05f533dbd7c8d4201953e49644b750bd4b6235a8725218d39e5d7435db97e1fc43d65b2faeb4f6b648cff9691f99b9315149571cad3dacd3e5c1619408b4b77ccb1a0790ffa875eae82a7500635c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x800011020000008000000000000000000, 0x200000000000000000000808080e08b9ad080000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1d972238ffd96d9e01d9baddf290db778b10af77dc9acb69134807b596d03cbfeb9dafcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x800011220000802000000000000000000, 0x200000000000000000000808080e088888088000000000000000000) :=
  ⟨k 4 5 3 4 10 0x668d24eb951f24b9f7d2d83defeac5d89339af09b5bcd26f07cf14eaa2bf21c5cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x800011220000800000000000000000000, 0x200000000000000000000808080e08888808a000000000000000000) :=
  ⟨k 4 7 4 5 12 0xb2c7cedb27df4c3bc1699deb91cedba7bc28ce5973e0d462a2df098598d53e1631b7e82ccbfe05dab910c6698f7f8dc91b270b19aa3abece4cf5ceefe4c82e76b97b5cd62b34ddfd489b2d2dac53b4498d086697600f0b75b078a913918962a87e20bc882a81cf0cfd771a83c192d5e6331ebab8e8664a305c051da3dd28cd4698b91a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x800011030000800000000000000000000, 0x200000000000000000000808080e288888088000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1eb07e1357caeab449bb98d6ae5b54783151ff97e32c66e1291a8ddc1618e465e532dbcb40f6ae2cd0753e4a227ce5a9e53b6e8aff29b5d73bac96cdebb4ce64d4db6a3734c67325512c87ebea07c17eaa5dcbc05fbdcced9bf17af623533182a91c71b44947b5e8e72e5c7f0243bbc9df92004bd03b44e6705519a53b8052775bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x801011020000800000000000000000000, 0x200000000000000000000808080e298888088000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2a753b7c9da803f204d3e58e5a9ea40f6ae69ba01f53fad16c9cabb2754a900625ea6d7a07ddfb5f290da99a4b9400ff2db9b0d53c9691ee39da34dde483983c6867b6ff125d71cdf6b8f684bc6eff5bbcabe1b77d2dd1ed7bb6451c4b01f928f112ee2d4d5cf75a93621576a3ec973d0d464b6ef4065f9273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0xc00011020000800000000000000000000, 0x200000000000000000000808180e298888088000000000000000000) :=
  ⟨k 4 5 4 4 9 0x4f91650fb35e9aad23a17a3a5a87eefb7bb09982d2afa8b6f94289e47f2c2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x820011020000800000000000000000000, 0x200000000000000000000848180e298888088000000000000000000) :=
  ⟨k 4 7 3 5 16 0xb5b37b88503da9f90ff63bb8938ff63bcb7a671723cd616278334a5d1681e47b5d8d6272ede67b66a40fb1d9720b34e9ee9eb61b95ccb2de81e544dc69b5369b43401fe5b7345a479a72fa9d4cd7a931f80c4bf204bb771b2d12d38ad77baf6b5182af1c3142ddf76f51ea72bbb0ab0b12c8e797abbcd295f4735aed1a6803fcb72c6fb49ca6473dbf370f76655a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x800011020000900000000000000000000, 0x20000000000000000000084a180e298888088000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5bd32eab76b26ec455ac402d5245d3854429aec7a4dd1680d467409b91382f93a449d71f912f9616e5aa5a89cbad7322154bcded4bdfae699895326fdce148bb93500bdaf9394bbc878e16d2777666ccc7bc923e4291d9dde3350be1b77c115603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x800011020000800000000000000000000, 0x20000000000000000000084a180e298888188000000000000000000) :=
  ⟨k 4 6 3 4 12 0x12da03931cdf1b48ba826f059ed9bc9b8aa739daa372c56a8729e00d52f2139829376a775fedd5a17bd109eb46eb5498bb732e3ce3b8abb14ba3325adb4c99082f4b92d432eeb45a2b7595603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x800011020000200000000000000000000, 0x200000000000000000000808080e088888888000000000000000000) :=
  ⟨k 4 7 4 4 12 0x36dfe5443d1231fa0d41a49b41a95997976bd7b5302f103eaad3e1bd372f66a87d6e966c4f4c4f6a11cb6f5e09ebde9658bf44f5a605e5315ef5565cf09aa30bc272903c06815aad3faf1c08ceee3bd03fbbdcec1dd5b330def561007e5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x800011020000000008000000000000000, 0x200000000000000000000808080e088888a88000000000000000000) :=
  ⟨k 4 7 5 5 13 0x9b4ce83539a933edf85d06dd77301c8dd40f09a675ae84c177375d27c60312d36d9e6712b59ae0ad7ba31c8f07b3f579ae0ce2c5182d33c8d5528c375ea583c2eef3942ea95ee3c4dbf7e161ee36f57dcd52074e6132bd8660938e3bb891de0930ca7c1d5d0d726a65ae4c6a17706351fa99e0a46b4fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x800011020000000000000000000000000, 0x200000000000000000000808080e088888a88008000000000000000) :=
  ⟨k 4 7 5 5 13 0x1cc9eeff5f5c1d0f923f8eb84d41a3fb3af418b0db65ae7c37701a2ffa189665f96ad713c864a297270c65bd465a837a9896674a74b8cd2d33af8331a42c351d27287b5e174b4cb9aa7742197eae391591a812f29cad2087fad1cef2686dc51b6d91aadc19930538ab70740af684dafd9aaa51dfd58a4386f4deb4c67b6ffb1df7b4d4e7de0b407e4cb6a04bf09ad7dafcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x280020011020800000000000000000000000, 0x200000000000000000000888080e000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x2afb0cdaf3ca75ed2afa6cd78a0dfc3f29fcf12f96a249f8e107e1334e8837b2fd85c72a7105380f6aa711e5897434c98d6a38dead41f9f6b2785a2312d6998dc9fa9f334cbcf8dfe47e78955f4f2b4fcfc5d9a754f23cf2aeb9da89f0353bda57fa20dfd729457bcfcdc5fbae14f77271b0af3cab8dba5ca7b7fb81e783bb46b2e6790057b7a6a7a3cc8afe8e53969a117394f40f5c519812da9c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x8080020011020800000000000000000000000, 0x200000000000000000020888080e000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x18db28fd2b204d1e1bda2f078f2cb62ecb6cf0adf3056cda88cec6b899a63b31b0b509a5b93c1c2655685cdb2254c6e7136bbd9663ecf9e2535f829567cfaeec347031e051e640968004f45b3d29a9aacd3cb72c06f9ed4848eff3945d4b4649a2db3b3497e5bd1ddf8dd223382d69c0e26b91368531ce857ae70ad745294a68d4d872b6bf31ecd752d262ca2c52c79268c00d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x80020011220800000000000000000000000, 0x200000000000000000820888080e000000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x268d22429a2617045b2dd79f4528e368a2712c0b464317dda2427c0e5fe68b95e138e6468d50dea58d3dda8451e56098027518c1e88d384d030958173b68f00c6123894deb5cb2a50f146a483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x8000080020011020808000000000000000000000, 0x200000000000000000820888080e200000000000000000000000000) :=
  ⟨k 4 4 3 3 4 0xf681f432d9f63699b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x8000080020011020800200000000000000000000, 0x200000000000000000820888080e200008000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xab716e5e41dee397b4c7999d6f6354b2b724679920ddc73d550be5705e2d174ae1728509958d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x8000080020011020800000000000000000000000, 0x200000000000000000820888080e200008200000000000000000000) :=
  ⟨k 4 7 5 5 13 0xa7a2dd1e6531181e5e8083b8772da986d9db1dd29a9e1c8771354a26a90a48f61fdd26f4c87797898f769c60aa710b425be60f554afcbde4edce597c344a07a364a11a72aa7e64012c12eed354615e56ab6483a196f6efe63f13e46cedf2c59e5f71bdae01ca492a78025b97cb0dc97f8bd31fe370025a2459a0e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x200000080020011020800000000000000000000000, 0x200000000000000800820888080e200000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xdf7cf554afe7c277991f5697371aef7a4eb9e295c6bcf166b91bc4b04bed72e2447bd257721ef291fdc9daa9c4b166b99a29c440558047bfcae479bde8941e93f2d76f3299032f41cae5b5361fe6998a2961d6ef327182b2f4035f4da3cb82b6586f447e57f23d0370a50494f476b9559a6745c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x80020011020800000000000000000000000, 0x200000000000020800820888080e200000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x6a6a07dacd6bb98ecc6e51aa5f04a391e5b8d848d20ab8a344cd791896635c98debb8af60918035ce7765ae4466d4f8639db2b1ad434aa15e56ab45add07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x80010031020800000000000000000000000, 0x20000000000000000000088a080e000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xc9b27a5abd48bbe0c26adfa0d397f8118d3a513e2881a788a769830adc7ca81d36901058d3eb814c31cadcbf403ab4d32199e565402cd41a3d1783c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x80004031020800000000000000000000000, 0x20000000000000000000088b080e000000000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x13b60e8cfee4db4f3b7496b73da5cf074ac93a09bb1c8a092cb52e76ced0a60247d9dae49fb4d56a5c44dd4aecdd6c93f4a2426ca5b8cd6806a8a7838563cd2cf9dad50331ca77305c2489d13a6f342d3105ad62b4c68d298e72bc18818bdcbf486fb97c1e2ce86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x80000031020800000000000000000000000, 0x20000000000000000000088b480e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x226ad6853e574157846f3b62bf178a188c1b4b8d12d56b73f943808ca211c383b6679eeeacb0026843d618d771a8cf2ec10f8c83e4fc6d5b8c1a5aaed9c34490ff103073f0b10f84f8e86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x80000011020800000000000000000000000, 0x20000000000000000000088a082e000000000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x8c89c6b9844a51434d29f88e183da69938cd56ac31bd6193241c0b8660b938ac1d18239daa362703559e213a766f8c305cee34d1bd679cbd087695615ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x80020011060008000000000000000000000, 0x200000000000000000000888080e000800000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x1a75522313c1469c70c7212d8da63c62334c99ec733c71bd7725c2e97bbb1f87ed6a94274592d5fadd768265727785eb704c1655aa58fd1fdd52c7e0dafa6b53f1e96036d5e9023371a1b48b7cda926926294c98c8b6db84d19ead2522f39eb37c9969ce968181cd14163463501b2bbaa76ff1b16a4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x8002001102000c200000000000000000000, 0x200000000000000000000888080e040800000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1c6d9fb40a57b1ce87e4270731a207284d684be9b5c62d068f782c1fa10afeb4e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x8002001102000c004000000000000000000, 0x200000000000000000000888080e040800200000000000000000000) :=
  ⟨k 4 7 2 4 13 0xb513d881daed4e9a642fe5bdfbd6a4dc49a34e55dd2aaf6c85629b2cbd0f6d598254812a585b91a6984f8615ef1509dc760fb4decdabdef5671cc120793012c48395a55d8d46b2dba6d922d8bb2d0ad86853d64973ee3416e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x8002001102000c000000000000000000000, 0x200000000000000000000888080e040800204000000000000000000) :=
  ⟨k 4 7 2 5 13 0x2cddbdc9006ab943686e5fb5b1c95c9b8d8675c65bdd9793287e196fd321ecd73a906dc2e946bddbbb56989ce3cfc50f01aa9ee4e4ad254e9c0f298ed5a50951bc74fd5c9fd341e8daddcb7b9a422fd5066a2bf29d81cd2e78d5abd7c67a43a66b1dc06b9e65ca80d32d2b4e78b1dc7bee68ff1c6d3641785f64431ec1b2c7bd772e0acfbadde9992afc616037c0d75cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x1000080020011020008004000000000000000000, 0x200000000000000000000888080e040804000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x3d6ce191a65d5b8cd28cac6e5a8da24d2ebc2c522f3ebb44779f0e399b83f9a645aed0065b56e929ee108a39e294e3bcaed63d2b1994f46b3f0cbb1b138db57d1106b5f0b1e23a9ae322deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x80020011020008004000000000000000000, 0x200000000000000100000888080e040804000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x795da71b52b6ebf3a52a82cf6bd723576e37f3ef7daae6695a7a000d413ac8571c951165903caac75903e0b91b23739990254a0b4af26bb4035781a4de6c4db1ab2ab0cb1eb9c41c950f30cb52b37adcb4da19655bcaf56f469e9810564a64c4d06d9b7d5df096f2ca132adb2038b9101e49aa922afc8f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x80020011024008000000000000000000000, 0x200000000000000000000888080e040804004000000000000000000) :=
  ⟨k 4 7 3 4 14 0x48d4395237c561b1c3670fe44bf1ca9a8d31622f99168b73142ac3164a994209ebcc2da800129ce69a269606e43dbcad7287bcae6398f74a12d76a52f344aad366d5da89ed4f1e871fe6928ce931cdbbc2ab6eb6d92229f90f6399c6ef9542386f8d7eed7e0960af3dce8dc705f67491be13576573fc695fa5b93a4a73f1e3493e71a068897035ebbf38518bb407854cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x80120011020008400000000000000000000, 0x200000000000000000000888080e044804004000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1945267ed7d615e0f8dab79beae3579a225917a1eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x80024011020008400000000000000000000, 0x200000000000000000000898080e044804004000000000000000000) :=
  ⟨k 4 6 2 4 13 0x2ede54efc9f275bdedab5a777a7446c8746032b150ca511bacdce78cc5265dcd03c79a0c33e5debb5b03936fb33ee6d9f5eb1e655dad1eb37b997b6b81e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x80020011020008400000000000000000000, 0x200000000000000000000898480e044804004000000000000000000) :=
  ⟨k 4 7 4 5 15 0x193504a338047bd7d9b9d848ee53b16df1eba6d970b02aae53322ea9ab87eb98d46e41b29c47b96f343b0edbe06d52d26e3288ac1db95d6f7cf25bd69351bf2bd79992c0d5bf3e4987eb971f72418d116b90a79904bd273aae498d772f2aa1b4dc4f72d32d5fab55cd26fed772e499a68611a51bd37f541aed2adab8e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x80020011020008040000000000000000000, 0x200000000000000000000888080e044804404000000000000000000) :=
  ⟨k 4 7 2 5 13 0x71b0755b67fb5b1ce488c0e917cab6972591721eb26ef64876f4d6e936a6d968981df24b82d528ca6f64a901e34b2654d7cd330f262d37c91e8982dc9ab206d5a27f2034bfcba4860795532b7a03b1bcdb38f379b647b59be321b7dd8d29060b5721ff65e9c16e36f825f9b3e911779d1a00a6e5acd46f80538206eed41bd2334e6caa4095292d190a0372db686d63b802fc40c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x80020011020008000400000000000000000, 0x200000000000000000000888080e044804444000000000000000000) :=
  ⟨k 4 7 3 5 13 0x44f32390af5eb785a10c1a3489d2ac5a89d6a09a8dc6dd1683607894e8e11f0d8c67a2495d334ce96d5c2a5765a23b3c29376b98f029c0db9ad58900dd19b20b72e95790cd712f93012bc06a0e0e47a02b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x80020011020008000000000000000000000, 0x200000000000000000000888080e044804444400000000000000000) :=
  ⟨k 4 7 3 5 12 0x65eaf2a5aed6e06649a53e4f248e844670047493afb595e4b8883a574c44c1d122596406d8da87b62912be68a524ba20d5ed425a57b9f1a23b1a214d89c2b53d62b8779a719e84f11d9416296e1654f6e596e360e95ba416ac4734dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x2800200110a0000000000000000000000000, 0x200000000000000000000888080e000808000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x94182f3b7a9c0d6be0a898e760f34d2bb489f3905d938dd8ab9b25eb09d16891f331dd9233959b562bda3b718f69a65af365ad431e16cb636e17997a74dce82f39d26072389aa46741e7dad10e206a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x800200110a0200000000000000000000000, 0x200000000000000000020888080e000808000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x2109a3deeb84dbe165681e6915813a52564942079317a935b95a06101c6d5ded1ee4b034bf91072954c0da7e4cac2b94b2be46b0b8b08bb175ead91a2bb0be160059958d39563e024d6ac9580b3acd771631f0246f5ca448598eee3cbf1b7fbd705c0d93a03af4b66bb0ef7ba4b541f96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x802200110a0000000000000000000000000, 0x200000000000000000020888080e000a08000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x11f70f047895f6d33d65e6e2e1ef3319f44edb256d34cf93e9963c586d46c1c6fb44a645b56a949b51da664599e1c16d9b344d2b7ac10a371969d331ba4827ab5838a4b8827f91e17381d9057a5692efa54c16584bcd6165a74c419785b0d81231a70b6ebfd5ea3b5dc7987742f6231d2b95c21a649803b6c30c4196a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x800200110a0000000000000000000000000, 0x2000000000000000000208a8080e000a08000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x6241fcbf8df447613826ad826568156aad22c7699076c97542ce5395966a9070a5eca94b45dd29a81553aed16f4cc92d45cf2b5555a66837a6c3d1b94d7b120a144eb3c9b6af4f2b2e6a36a3a894a794d5a2589d33b20551a34da6d955663d33eb7c6537fb02e0b51933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x80020211020200080000000000000000000, 0x200000000000000000000888080e080808000000000000000000000) :=
  ⟨k 4 5 2 4 11 0x1151a95c8de5562d6731e62a56a4e5c8d09b9cd29ab89ae24b9c6b48931a68d9e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x8080020011020200080000000000000000000, 0x2000000000000000000008880a0e080808000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x72d6f6c682958992b0c27ad06b57b9cee15aed24ca4cc6ad2d158d434eb2ddf0ab384c042d382e06f9e3992b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x80020011020200080000000000000000000, 0x2000000000000000008008880a0e080808000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xd2dec2af08f41d4ed6bd7ba2bda33a5b4069ea7c3d5d7589d892ca4dab411231da23b9729c8418dec26daa1d06e16df2445af3fce0f50642effa64bbc2e295af235383b6eb14ad302fb2fb46baf3c2c96b0f11aed6d246b95e866db48a181424d6968c5c4d3da9c22fb2add68e3a55a12ddec95f984f2b44bd724c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x80020011220000080000000000000000000, 0x200000000000000000000888080e080a08000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x149d0206b9ad2ef6525c26bd2f36e317697a951a70463dda57f4218f588368cef26e8dabddb6bdd2cb8bcd368dfc3f18ccb71a6792f5af7a318645bf25ff863608c7a3f59da635ad8929da69262a9eb051aec4b18d40d051a732e3705c8db6d9e0bd6ffbd962316d5beef25ccaf641d11e88f6eb77faf3dccaf7e5cadc2213d198d33e12643482cc7096da658f106a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x80020211020000080000000000000000000, 0x200000000000000000000888080e280a08000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xb48d19f977385c4d4a78b6d2e72a35d6649d661998f1119175990c5c6814c36ab29bb962d6bdf924d2baca56d15690d9476dc7ec8cb6afb32254cb092b626a923e4b29ca9834ec759dc98fc8f3171a616955582810e61b917620bf5b035eac4c7ba75dc0d12c958c69bed1afe2abe5b83f72416b4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x280020011020000080000000000000000000, 0x2000000000000000000008880a0e280a08000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3d7196b70766354eacf95b9daa518f7e8a3ca7236ffb779d3195bb89ac425897efe9ead9394f54657ba1dad4bdf6a8fa9d6f6b7a05b2c172a31ffd304e0fc7697ecaf7a323e97fd97085ff1db941db73b2af46794bc155bbf147d4fcb17e99e2fdc1d25c69d29b53a5b73d2bfe8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x80220011020004080000000000000000000, 0x2000000000000000000208880a0e280a08000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x18ac7702fd1bfca92ef0bd0d63e812ca869a6476d8618e5efb2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x80220011020000080000000000000000000, 0x2000000000000000000208880a0e280a0c000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x7afaeb772d12a454c81af2aa4ccb92c56dbe25edbae354d9dc6a530892c5c8ba72b7db32dab0a2266bdd769a97db7dc74993d26b165c32c2bf552eb786f58372d214bdd81978580d33cd0c9c15253c1e348350d24645fa96529a265237dae45ca6384ad89db77f297ed38622649e249e2f2585649c3d19182a5322deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x80020011020000080200000000000000000, 0x2000000000000000000208a80a0e280a08000000000000000000000) :=
  ⟨k 4 6 4 4 8 0x4acdc9468af773db7fd6709f97c96672487f9d2fe7b3309991868993df25992eab32526938e33f2ee7acdee7be5e8cf6a73caff36b54bc205ebb52949a0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x80020011020000280000000000000000000, 0x2000000000000000000208a80a0e280a08000200000000000000000) :=
  ⟨k 4 7 3 5 13 0x2068df6eff5b98b31ae7d6e51a97a862d86ab502ad21958d639d5db94f07f2b6e7353d6f73bdac782613f2c76dbfcb9a53d5b83fd1d6ff2e616a955a85cb841956f73ecb8a279cc9578e0cb1daa41da13549f736b5e25773d1204917058d00ba5a9463d93e4799ca4b832c5295e0bb5a34db9fab1fc465b9fe90b9fad9773d92c68accab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x80020011020000080000000000000000000, 0x2000000000000000000208a80a0e280a08200200000000000000000) :=
  ⟨k 4 6 5 5 11 0x3172bfd0f6fd2f6deec576ab708b777b4eba24bfe9cc6fba5ef6e17bbc5fb6679664848be23fe166348f34d29f84d71e5a5781a9bd301b59c2ef5fcfd27094e63b52f6a603598dcc2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x80020011020004800000000000000000000, 0x200000000000000000000888080e080808080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x171d36f1dfcfcc8cfc9bc2d1ae3b8971b5cfa184ed2bd435a5d0a44b2990c123de3bae7286998f54f65a4dc6ac84bca664f76e5304305ba4d01c245730e5406f7364817a3b9a4a941e634825a6934d86b406eb3ece2e5221d73baf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x80024011020000800000000000000000000, 0x200000000000000000000888080e08080c080000000000000000000) :=
  ⟨k 4 7 3 5 12 0xec98d03dc0ff769c3963973ecbd1aad23bd78492f768577ebe57bb02dcfbbee5e474e6c354a77f2c4857365b3f465598d726e2a76bbd5bed97d5489472db965b5f1927ac0b3cc95a6cb21dd663676947469ede05b8dc3ede259ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x80020011024000800000000000000000000, 0x200000000000000000000888480e08080c080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x156f96895a2c0fb5b1ea07b9ec3e1a67e8d7247d8a2d0799e4d1f5bb5cae746c360943e5a278b28b02fc6c776bec193cad86a05dae7b7337b4781c5985b5c8d1639f4594c0b74ae6c664c99c2b095d194e14865590748fbc97fccf1e58db2e9924661fdb7c5ffca59e525ff7e665817e3733a4058d10eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x84020011020000800000000000000000000, 0x200000000000000000000888480e08480c080000000000000000000) :=
  ⟨k 4 6 3 5 9 0x152c92bf39ed26609aa74b14fade5801641a9b969933a57c2b2e16dfe25d9a25cd64b248b8e6a58179b5f9b4b1979510e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x80020011420000800000000000000000000, 0x200000000000000000000c88480e08480c080000000000000000000) :=
  ⟨k 4 6 3 5 12 0x31b4ddbba72d2e5e902907c1639c326695fa5a730b79b57d02ea6df24c48c7b8db1b25c6bd252d970745c8b4b1ccfb64cd4539959330b71ba5b79928b9163⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x80020011020000840000000000000000000, 0x200000000000000000000c88480e48480c080000000000000000000) :=
  ⟨k 4 5 3 5 10 0xe4a938d0a11f75de5bdcec7a4f9b67cb7bbc9f6440c8d5ccd31a447bd6d4c9489af62253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x80020011020000800000000000000000000, 0x200000000000000000000c88480e48480c0c0000000000000000000) :=
  ⟨k 4 7 3 5 12 0x64d41a45ccd326577923cc68ede2547c871a2bb76b63ec976c518929d66af04b1785c846418d89bcd6ad2b26509ae04764f923ec57078c5d17735afbdb7dc9b20ccf8b235c825d89d57d37b8c5c29fcd3391f634a6e5826afccd5fa4e5c5373449462dc6b0a3dc61b52bbcd23d14a0f36a66390f59ae1f452186e1f444ac35a98a68bae7ace9691f4de88d9db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x80020011020000000000000000000000000, 0x200000000000000000000888080e080808880000000000000000000) :=
  ⟨k 4 7 4 5 11 0x39699f231a037d4bf0bed7e5965afd498f96ddf40d6c7244af002a57f1cbb5f484a34d5dd723ce7db4a9a8255bd6a7d7f54af2c0b2ffaad12ca7094ae944a95ecb10e3399d3460f57b5a25416bf6d5a796bb46fa2bb3afe701e138513c870a27aac775e09f94c0b85f3f0eb970232cc8d899ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0x80002011220008000000000000000000000, 0x20000000000000000000088a080e000800000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x26d1a0ae635f864d92e437bd22c7e002f24d2aab651aec922d123f8825e969b5cf4da541a78a85df8c5d8f97288751ba5ef0a0ed7bd0955b0de292b4f807bcc9a285ec663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0x80000011220008000000000000000000000, 0x20000000000000000000088a280e000800000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x85e2abf182c8bf19abe0a33f5ed66b78aaf61b7cdcc93f590635022aac61992f0a8fd4c614ed3bb5f66c33b0a20b6260b57c10d769d2d570f5da2355220d71e1b0c9d289d441653d7ae4789c6b926821ac1c2e0b585330b44f67e9d564dd5e5cfc9285f5c16d5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0x80000011220004080000000000000000000, 0x20000000000000000000088a080e000808000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x5e4abb6d426db4cff175864c687ad26a8d36313b5e93382e783374b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x84000011220000080000000000000000000, 0x20000000000000000000088a080e00080c000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x5af72972d5c0d93c3395a55f5d8648d4f3649893a50abe8dc579936fbdc972bdfb9aa52baa64782ff6d5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x80000011220000080000000000000000000, 0x200000000000000000000c8a080e00080c000000000000000000000) :=
  ⟨k 4 7 3 4 16 0x1891e0a84db69110bae6eb0a77933db987a50ce0afcacbdee4a96a40608688f09f2882fddd64c22fd6ef7e053326791be79e3800b8d394bbc9711f34af759c004c7884c546be1e94148d76ad384cca689763cc0df3ceab5cea5ab1a5a538c4729263357375a1046db592d7937c2d2863b194f68f1035dea548f5ef8580cbb4b8f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x880000011220000000000000000000000000, 0x20000000000000000000088a080e000808080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1a6ef94d0d36a6dc631ef5e17a972e634945fecacc2fdfd1c8c342604c7fbb5eaa7cae5f996b2d53d81e7b5dd7a923d00aa030a38cddef494e42735af86e2eaeed9167e37c847b51072e32478b1aa4111ebbbe794941a991a730e6fb7ef724e133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x80000011a20000000000000000000000000, 0x20000000000000000008088a080e000808080000000000000000000) :=
  ⟨k 4 7 3 4 14 0x49a54aca01e40472136e16e9a3c398344d2f7a57c9427d7a973d8814e32f49dc5509d57c962e4702b1b17297beef4e4a5381df2981edb48665eafd757d48134db7584f6fe4a10866384a174da9ceeb56edf2994877ca605bd6a3e1a40922581fa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x80000011220000800000000000000000000, 0x20000000000000000008088a080e800808080000000000000000000) :=
  ⟨k 4 7 4 5 11 0x5a58bb9610d68162370835f6f02266e9cc8d70a637cf381a69026a26703456df64c7a7e273aac86a776aba3ced64a94bbc9dc86056334e17d1bb51902e79aa97fccf21b84eebd2f3244d2e5fbdcbbbede4ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x80000011220000000000000000000000000, 0x20000000000000000008088a080e800808880000000000000000000) :=
  ⟨k 4 7 3 5 12 0x72425375f0da3c9f055e9ce79eb85834b1542ee5864584346ac69273d1a4c1a9e6194ef74e9d3c993cc66c17c9ba74e9e4cc525db979e6337cb2fd817a99e1331d6ec40a705c34989c9e4101619b0f9b09cc86cf3c27b5f0db3dad73c89578d6890c893e1b67b34e16d5937ba21873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x880400031020000000000000000000000000, 0x20000000000000000000088a080e200800000000000000000000000) :=
  ⟨k 4 4 2 4 4 0xe555b8b45c0eebaa5dd394c5873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x80400031020000080000000000000000000, 0x20000000000000000008088a080e200800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xbbe9b725bb59d032c59aa1e0b6b75de349d1cbb310b62cd373f08ed2e133a7c5e9749252e6ad0e6d48a6cb8359bb543d009eef458d76dd35bcf89e89fad9ff7699093306b8046458ed059267315a608ec72b7c5330842abb9eeeddbeff78873b9c164cc87b874a7da87e9e97af335ba345f1b2ff6cde46b904ba2f86a1fa785132a8c316c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x80400031020000000000000000000000000, 0x20000000000000000008088a080e200800080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x332c78ada6025c99de8b99b454cc18d7ca2a85f1696f90a25a1b4124362c9447458a468c514c94699dcebd960fa84a4a5ff02f84e53e5c0bdd516736192f9e669330a32c39ceda3c8957dbdd97a10562a87e96bb709b782db7df358793ce64cf5690bad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x84400211020000000000000000000000000, 0x20000000000000000000088a082e200800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2d05ab5c275baadc2b7d82dee79b6c11f2599daefcd660b5537fbcad6bce6895ab5fbe47b352b9ac8f4689dbdc60d12c3abed509e46086517bcf03b738d85c0c913e5ca8501b4f1aced5f885fd60981bf59b28be1c241be858cf2e0ab586d69b4423c9906c36c3323c06a5ea5f92bccba2c16cb6eb328b2f1770e0d619f380dd6795c4feb26eaf2890fd67e5f9ed2c703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x4080400211020000000000000000000000000, 0x200000000000000000000c8a082e200800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1932b430fdaf3985e0690c7695fd8f95c1c0d250e6d4a21191379f2d1f23606fd784e5779ad749c3c39d952f0250a6b26c94bc024da6d47f2bc530470b87c2937f088f4a66322e89057ef56616812b81ba69bccd63e49c4d46fe29649a9389b67a6e2381ad3589a56c9abeddfd2847cd36253731b0d227c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x180400211020008000000000000000000000, 0x200000000000000000400c8a082e200800000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x24680fca0b9d8ab9e3b6999b3e9bbcb7ffd60b5769b722c89cad30aff6ff5ac2c96a37039b7a2d96eb913d6dcee468edeee1ca666cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x180400211020000000000000000000000000, 0x200000000000000000400c8a082e200808000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x6364cac4652096462ef33239bd0bcde73ecd1392e69988d86b932da2db6c531386d23c862f5697ff788dcfe499cccb0e7c371acdb2f379cec691173433b6db4896cbcd88f56edf2b9cf0b348adce6a4ea6b9110cb5ad96b38ceafb7595d14fc3319b2ed3ce6535f834d52958ed7498edac438fa5676c36e2ef39927e8898599703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x80400211020000000000000000000000000, 0x200000000000000000410c8a082e200800000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x199a62234d123f69b0d4af56dbe31f36b36fb09888cc67322f56e77da526b5b243bd109f3294ace2ecc4cda3c4645ba68895ef3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x80604011020000000000000000000000000, 0x20000000000000000000088a0a2e200800000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x316a16f73498e0e567799d399a99362f3c76b7140a6ef74db9cdd2bcdc693f104d2694db5b7da66ff79cc9779d17ab74ba1c895857ead69b9cf26e9f1d25869392d325dd0bb6edfefced3c1ea13c66ce0643f365e4d42a8ed4746bde10c56a3f4422e4687159913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x80600011020000000000000000000000000, 0x20000000000000000000088a4a2e200800000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xad1bd8863588631536fb41a192e6086315a3788c8b15beabcde6c4724ac5486913526d364f62e63468c6cb8714b16935c8cbb5625abdec4b8d912d5598bf8207772c475973ed6d70f6a3d704cc645b4d5da95cc88fb6d71d93c8867d137aca6b9695f8d82e135c40c8f404452664c146e578b04e8b173371bb29b34a7c356f6a6c3769eb034acd4cfadeda66180620e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x80400011020000000000000000000000000, 0x2000000000000000000008aa0a2e200800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x7f5529492f637988d44e71eb2ba6630c6e919729bbcf96e737a745bcd2213ed4c7f6ffce64009e66b2e9aade6f5e915709b9fede59c3eb996e91a2cbdd90d63f0bc62b73fea570b7bc32ae136ff1be12c584ddbe06a062c2917c65585e928be254b2df192c01145b2556f17a4daedc664634c7c30cbdfa42b50fd5d7f9d72ac2b15a879505ee505e8d66ded6a71f479361a55a130f79a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x80200011030000000000000000000000000, 0x2000000000000000000008ca080e200800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1289d724c526a9da290d82badcc0258bed352196a31daf7c9ff922513520b304cf35a2ce0814df6f114d6a19f25bdfa5de67982746500fda551ee8cde7291ee392145c7bbd30079e2239b35adb22dc66ef04858430e6d9e2e42154e1c9eeacc6694d93f8994d219b38185633596bd3584a65cd1cbb6eb9d40565950c374923746f4c668b322763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x80000211030000000000000000000000000, 0x2000000000000000000008ea080e200800000000000000000000000) :=
  ⟨k 4 5 3 4 12 0x8a33459b9c2a1c75260913a335ccb8744e7fae16e786a4d8ac66b0146b931953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x80000031030000000000000000000000000, 0x2000000000000000000008ea0a0e200800000000000000000000000) :=
  ⟨k 4 6 2 3 9 0x1651b964cb06aac5a7f28ae5e8425c59ddf40ff21082c2b5ae324bdcec2adee58e2f14aa76a213ddaa32fb10585703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x80002011030000000000000000000000000, 0x2000000000000000000008ea0a2e200800000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x2ed2ffe70c807d1dc689762257180a3d96956235cf94e9056bb68f71b1164c6a154cb61ad70b4c98e99cef45d72fbb2d3512d96ed6cb4d44b0adbe4294b92e54cf51336b84b4cbbe7cc34db2d22d8e6fb92d3234de7799a64f19ccd3201f334c9875c6a61cd5217d8e22a00d7a2a0f711a0370bce6f9466b932c4b65b9ca392d466bcd3695107c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x80000011030000000000000000000000000, 0x2000000000000000000008ea2a2e200800000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x991ce72139c01bdcc670407d0cb7b5c2adeb4ca0e39a579f4e391c2b7a0c94f64bd5f05a35c98d3c2a64c70c51e1f4e9a7c2d97fb98e8185a7a2cd6ead3668f86158674ef7ab7d2f79a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c786 : Box (0x180200011060000000000000000000000000, 0x2000000000000000000008ca080e210800000000000000000000000) :=
  ⟨k 4 2 2 4 3 0x2113937⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c787 : Box (0x580200011020000000000000000000000000, 0x2000000000000000000008ca080e250800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x15348aeb69cca16a5f0aa4ea68b71232d86536521dc69c233459e85262345cf94e8526e301bf90e133656489647a7351b249bdd75c05723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c788 : Box (0x180200051020000000000000000000000000, 0x2000000000000000000408ca080e250800000000000000000000000) :=
  ⟨k 4 7 3 4 10 0xdd725fe649dadcecb4c9464a4a65dd744db6d169b075a12cc28de9ea8f2a68530aa9ac3d50a4908c59aaef7beed0819a92d53c0d698649c6eac5581aa8d3119172a67a225fab131c730433c47eb4cbb1c409645873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c789 : Box (0x180200011020000000000000000000000000, 0x2000000000000000000408ca084e250800000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x335969b870a6faaf0c08cb7b75facaf330e34e645c31b54e887361b24ca6445c0c99aa6462c89255baf917034e634d52f4354aae28d9375a0e9368665c24a897a6f916665ded0a6f75a808451b0e5282fbea2fbaa359c38bfe4c13b6db8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c790 : Box (0x180000211020000000000000000000000000, 0x2000000000000000000008ea080e210800000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x54e71eba258b9178f97da2ae2c5d0d6618ccb87ea946231ec1ea381ee4c14d73dc6daece113a4c0ccb29b442c5192df5aa362d87537812a33a1b85980538f91f0b559b960a71f5cc538194d22fb1615080a311953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c791 : Box (0x180000011060000000000000000000000000, 0x2000000000000000000008ea0a0e210800000000000000000000000) :=
  ⟨k 4 3 3 3 4 0x56950aa8f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c792 : Box (0x180002011020000008000000000000000000, 0x2000000000000000000008ea0a0e250800000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x18a85dcfd5423f12b5ce9210468b856b6d776b441670b5e63c549577db24d099cccb4521a5c28f911e70c8c5f6d83a29edfa645928f087594220df6956a3d522c54268d658b25b9fed6732a66399aa97a5becee416b0e0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c793 : Box (0x180002011020000000000000000000000000, 0x2000000000000000000008ea0a0e250800008000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1e60e0873a3e255c06bf302643d2af7b79bd24490b21c55e92fcde990d721a21106db50923e1a6d7e01701afdd0fa1ccd0ad25bdf6c0e8b74a1ebdc56b37df41a1399a6178f5df9f0dc6092802ad140977d52f33589b178400a98a81755bc342623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c794 : Box (0x180000011020000000000000000000000000, 0x2000000000000000000008ea2a0e250800000000000000000000000) :=
  ⟨k 4 6 4 4 11 0xc368969c5edda313c4b38b169471ead1ec5c461965b6bfd3dbfe8b57564674db39484c30af79a1374c1d0f2a1af3b508b502eba84d23a64916e818615cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c795 : Box (0x2080000011020000000400000000000000000, 0x2000000000000000000108ca080e210800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x179babcdd016336dff999e5a933ee63340bdac17b96a4ddd345a736db1dc96c7722d418ebacc99a4d384c946f9e649bac09ba566f728fdad7264eef826ab48f85d2def623a788289415a0bbc99bce320a71ffbd40e76f1c98efb9b4fc416db7888fb63246bd50223deb32eb346f0ac12c9b67a5a04e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c796 : Box (0x2080000011020000008000000000000000000, 0x2000000000000000000108ca080e210800000400000000000000000) :=
  ⟨k 4 7 3 5 11 0x129eeeb79289fdc29ec1e1cf86fb57264d560b2a6490211f708683b8166346aafb3edb71afca65e97c31fee5193dcf496aa434b1a35fb9e93861c3269ce9247a025a148ce5283074354b8dfa404c7359dad6b9e6098cb95ad2bc69916494c87379856437b8e92ffae7884b0e664eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c797 : Box (0x2080000011020000000000000000000000000, 0x2000000000000000000108ca080e210800008400000000000000000) :=
  ⟨k 4 7 4 5 14 0x21ab4c376fd2e122597dee2d7f37e6a33e1e276a341f446cc1fc5b4fef722a64ced5cf8268a57d8de2f5681192168172fdf298ffb9c31af5692f5cb6be054d39f268bc11576266a043b70b9536b02f44f9aae1bd791d92e3c8f7a625b008436d56b0e1240f22e814dde7a5d4dd3d8814eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c798 : Box (0x40080002011020000008000000000000000000, 0x2000000000000000002108ca080e210800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xf2c922f36dc7c4f77de228c8fb8e91e35c298de892b2fd35191ef599344287b5ef7e2d64a1cc59d8da1afb68b63ec6e0c49ae589b6bd213258ee458586b1194f5935bbd61051d56e9c3f386b6f7a45e6d0ae859ad7a635aa48e84c722ab5aad0e62cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c799 : Box (0x40080000011020000008000000000000000000, 0x2000000000000000002108ca280e210800000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x32898daa3166f7aedd3a65cf460b30ac06ff256ed7aa64d92a20bf9a2bb09a82c94a9e0b2a64ce1d3a1154882cc930099b253685e218b2492dc62529dc0d4635cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c800 : Box (0x40080000011020000000000000000000000000, 0x2000000000000000002108ca080e210800008000000000000000000) :=
  ⟨k 4 7 3 5 12 0x33329daff591152d485b5de06bc16cb46ba804ab755e26e5fd532ab1ae66da663cd40b7be09ae5170f80c4dea96afd3c8de684e921474a4d20478d613d02a2e3a133274912a4b2d12de9c8e521af4c580d2034d92a3a21ac56e7f04e38af1ef404e8909d564b4d6d990db4fe1e3dd02e05bd62a05d098b34e70e7176fdfb5c99957851ae35cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c801 : Box (0x80000011020000000000000000000000000, 0x2000000000000000042108ca080e210800000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x276ca76990748cd8211ea4d94f6f1c089b91634c33f793782e551bcf20844c96de40bbcf0fc28d9698ff41d0c84df9459b9635ced8202f1f55e742426c4d5345a05bbd76a69c9ec0eafb5dbc59bd684544db08b0c8f59510987db4c9db459bdf3345b953a2ca695099a73e491f7dddae478b1cbb615794b13b6efcda67258c9e2cdeb25bb5ee3af5f1845997bccf3e2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c802 : Box (0x80100002011028000000000000000000000000, 0x200000000000000000008888080e000000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x8a978a08d11ae589e2b4db2503ada84138d389a85eb254cc60c8d36c8d2a6f92a064a9c7954d3b26b952697d219ef1f47aa92cab9172ba792d2a6595251372414c34a172e6234468550e7925e56c5a6d71be686258f942a665cab1f22a8d4a9b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c803 : Box (0x100002011028000000000000000000000000, 0x200000000000000008008888080e000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x6ef6da84c582340e036ebc26234000d91ac7e12de5423d4988d1a775c375f426595bcd3a8a931a1531666cdd282152f49d2f26e102f166b97e6cc222d75b5737dbc9a1cc8f5ca0ca9ca70b4ade2ec92940c5912ab95a67a2b16e92a6c4cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c804 : Box (0x20003011028000000000000000000000000, 0x200000000000000000018888080e000000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x11327c0392ae3dc70970ca07e72468c8a31e640f365270f8a13e07ad0834f1d5a079b108234dbe7a6d8acc76cc9237925f9a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c805 : Box (0x20002011028002000000000000000000000, 0x200000000000000000018888180e000000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x911a0365a895325a214b36623606ed629aa5a76e55e1311a85c006559a324be29e29aadd9e4d81a54ed40f55f0d13bdf0b44e62d9c6549ab3c9a4b463fd45675444f6b02c33b5f9c7df5c523bb76779853b7e5f83d5aedcb86c8cab3b1aa7a4daaf2b705bbd7e95711aacf36ddff2bae643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c806 : Box (0x20002011028000000000000000000000000, 0x200000000000000000018888180e000002000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x10905c3d94e15bb592e9eec8217ec0f11a43b5ead3b72bedfe79822b72a5511017eaa7be58b21e572aededff842bf56fe4a9b2548acea80b7cd8d521532194f6e3e636f11a4b9c87fb6ff22dd981ec976e55924688fa60a990c06a9c1e78736f56f77dc2eb5bde2b552e58d775d84e148b673368f5a526e972ca99b3119e5ef2a31b95d65864976e5f896f1ee435a240f74851d997e7ac06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c807 : Box (0x102011028000000000000000000000000, 0x20000000000000000001a888080e000000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x903e1715b89cbedbfd66372ad7899109e8b62876910476cc0605a0d01035eb8f44cad31137a62792fd38f07e844c8b0c951368ad2a72a24f2b44ab890076ccab1cf1f2bc7d54ac5210b9c664bcaec6b01033d26edd4569911f1763592236044c0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c808 : Box (0x6011028000000000000000000000000, 0x20000000000000000001a898080e000000000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x3b7956b8482df15b6d23ad7227a94563f892dd5837b6d96eac825d6b4c67ac78acaf8b5491db3ab87b3d99db6a172a5556435a60aac4cc9f88c4d338c63e455715a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c809 : Box (0x4002002011028000000000000000000000000, 0x20000000000000000001a898480e000000000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x5b6f8af203b7b6d970a156db658ac21ad319b6dcafadee2d1afe2db6ee773c21e569999a09b65d67676fb49a99ee76b25e796fb8188d219b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c810 : Box (0x4000002011028000000000000000000000000, 0x20000000000000000001aa98480e000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x73203691f64bef9b72b19fbae274068e564db218e656f03bcab45bbfe1198037ac94aa092c1cb2d11ad2b691056bb759b0311ad0abc4ca91fcc08c866cf36d972bd9365ecb6d7408a9096b73e671321e57ab6c6bb3caedb702e090362ff1ac3104301953549b7b1b14b4839100b41ac7c975236d3bcc6e455ae7bbc24efbbd81e4401bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c811 : Box (0x2011028000000000000000000000000, 0x20000000000000000041a898480e000000000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x34a2a59ad7e68b601b74c916272a689d65e031428634688b02c968de43e2d122b649b8d8394ed0ba6dbae2dd261f9bed7da47af0829344a91fbb17a90194c7ba99d49f169b42b888c916f433bd7f5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c812 : Box (0x80000200011028000000000000000000000000, 0x200000000000000000008888280e000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x6d22e070a1971632dd75ee1b56b4282dd2235944614068fd56bcd9035264b489993dc910f225b29178ac598d6536329785399ba489fed0ef036e66416a5fccc56b519e1ce0b6260980a963c38c4f1632804994dc263f6b566b4db79be1f4a54c5ced8394d22764e1e5cdc44c6b6ac76ad4572b240a1d615966c680f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c813 : Box (0x2000200011028000000000000000000000000, 0x200000000000000008008888280e000000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x6ad756daf46ccc698d36fb5f7382f56ad4134b11bedf091698ef46e3fe54af7dc23dd54ba53566379b98e46939331a234476aa4e49634418e99a515d8f48f221d3d073f1b4cf1b4c1aff6913d68996e75db844e2754bcc5336265412cc9eab9e42df63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c814 : Box (0x2200011028000000000000000000000000, 0x200000000000000008208888280e000000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0xf2244256ea589eef69d1ead7ee09663b39a0dfbe0f820540cab45a3360775d76fdc81b5d0d0bc6a0e85a9152978933f5c505b13366eaeb69126acca967d41bf79b20bb4a57897bc8814d89993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c815 : Box (0x200011028002000000000000000000000, 0x200000000000000008208a88280e000000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x36d2ee79b5ef736db84dd9b6d2ff98f56b2ef5b529dce06a36043b785f7b6098997354b177a83ec77336629b4fe1e14b4ee489a58cc76f731ae1bcfbd7f9752e61c1db2479c2605cf186305926c4ec193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c816 : Box (0x200011028000000000000000000000000, 0x200000000000000008208a88280e000002000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x9327bf0ef15a25ea3a57ad615bd3a5af4bc2989925ef24a4d91e05a6db44897c8a5aa4f00d028eba52205e0b6798ed138283fe33d4c4895a90c9b6d6dac382dabd519a51f5ac2fd2b1973f9a1b46f36d3ab5de73e1b99ce7f371994fe68cee066976f6ffb4d8f6f0319eed42db4a9b5a160efb9dff60fdcc666cc969d3a89159da9d2176bd52ed78de54cf304b5ed3bc497b56c4cc9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c817 : Box (0x2000031028000000000000000000000000, 0x2000000000000000000088a8280e000000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x12d25a35f4d8cb101e5414deb254aeead5230af4afbbc451b7bbc70c592963d491931a031b6cec04dd2c0b4552f6c1a81a15e910f6b150283c283983c2974d5877e929679abee38129c2e9fd3d769060d78b60b2f404315b4c871b893d5e94edef3272906e43979b8377ad06e9655a92ab35b57fde1981bde8ba5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c818 : Box (0x2000411828000000000000000000000000, 0x2000000000000000000088a8282e000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x65520da0942f49073245784a92385f8a15e49f2dee45fc0c6c1f6f970106e7362e16831cf8a0f856b897aac549629a958e3eb15fbf0b55f1ccc719ce78b5326c8ac2b91c2416c112b8c76af36aed3e36af0a656c34ac9694cbc5ac7d510d52c483258a665c7033923c4b579763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c819 : Box (0x2000011828000000000000000000000000, 0x2000000000000000000088a82c2e000000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x3b6faa6559b5623459e25a91b9dd821ecdd22b7f51085b16192a32b9e85bcdf6616abf8bb9eb1ee1afe2cae0b00d7299498e526ce5224d52a931e931e7b58f809594f7ebd823c1c2abb49813c25799654deb4cb5eb46cd8239b36b41ad58c523263dae32b5f284994e360294f5ab2af2695e1372b21b955619eef22cfb146341b2b95cadb19910d0b0acf283⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c820 : Box (0x2000411028000000000000000000000000, 0x2000000000000000000088a8282e800000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xe3617bcc615c2694f70b13c0c7b9e3e149362c5695f45d06e7eb68c723aae170a13d4227de2b5b992f7eb6825cc40e46a922403c95ff5b70cb82f73141c9502d2199679a21ada25573370a2beb62c2b05adc66f546784b9f01b865e37fffa206cdce1f243064d831763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c821 : Box (0x2004011028000000000000000000000000, 0x2000000000000000000088a82c2e800000000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x425c25e79ca62e06b1f5b52b21d2d63c970b06093b3efd0b376c1f8157cb44f806cc12e421f28376cd9efebc68b3e54a16f62182c87b5fa6170929c2632a3662d822189342d17172e6cf71342994ec5e89570498ad29dca24cabc9b93468b9fd3910eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c822 : Box (0x2000011028000000000000000000000000, 0x2000000000000000000088a86c2e800000000000000000000000000) :=
  ⟨k 4 6 4 4 12 0x40d6a87e8cf059a4696394a96ac15b8b84fc3e8de667c0468b3860b71a0cabcc99a40b7acc6cb70a09d92e5c5c18f35e6ed30610eab821ac76c0d52dcf7a03c16bcf68b32af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c823 : Box (0x11828000000000000000000000000, 0x200000000000000000008aa8280e000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xb9e12ededfe642063e9be7e1de6906c3e466721e9147149c1789249510886e5e4d82d5565a4c361422ee7620788d3260313fb6e7702f2c96f360f4b7647dce23a24792d92664e2b74c971260c6b1c977f3c469978adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c824 : Box (0x800000011028000000000000000000000000, 0x200000000000000000008aa8280e800000000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x11739a98f8f15b449213c38038c99ca68042c1aae0b0db19c6f03a54ce33a502c49a2e2cce0e1c000c2a683419236084f0e00f2836e376aeab7ad1aa84a309e276bdc72ad7c1c4bad7a9f4a541187345c70d498251a2cd44e537030e06dc62c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c825 : Box (0x20000011028000000000000000000000000, 0x200000000000000000088aa8280e800000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x7e41bf9e5ddd7c838038481d112ea41dcb21df0796d37cf95a1ce1203daf09d8d05a2bf31c5cfcf4cbde030666cd1739476d6872331ac5a92141bbd0d00d3ac93b782850ce0673365817d8cb992d17feed41b7fd68c9dd98a0ce8603f2c96cae718b11af79961966f8c0ac3981769823bf4a76b0de3c2b47558b1af320cd2c4b05afd3d8f19ee775aec7fb02b320e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c826 : Box (0x11028000000000000000000000000, 0x20000000000000000008aaa8280e800000000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x2d35788da27f4f7dedabd8688c288a9452635b4d69af5def82b5067619998d848734b018161905f9a58515659b4b9fd3a580c2687087e4bf6600c26294219ffb34f56643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c827 : Box (0x2000200011820004000000000000000000000, 0x200000000000000000008888080e008000000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x4a9d4d79570e5bcd3a53d8ad5c6656a45dc84b22ed609d5c610d057239c9addadd7c6df84f788379a64ea15f2c166345e96407e1379a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c828 : Box (0x2004200011820000000000000000000000000, 0x200000000000000000008888080e008004000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x25bbc322df84b90adda17ed7f26f0c8b5da5c82b0b32d52d403d7385bcf47394af96a9fa3082f14a1057519723f1bdc9276ed5c0f727570ede4e65e0dd25c02dee6414ba5cb8523faba8d9640fdef67b2ce1eab706952ce6663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c829 : Box (0x2000200011820000040000000000000000000, 0x200000000000000000008c88080e008004000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1534a95871cfc530b7b152439e85266b4c87b6c397ab5dbef3ab6aea6985bd16927c725fba516fa72cf629e6785a8d85866ab4c723c0f35681cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c830 : Box (0x2000200011820000000000000000000000000, 0x200000000000000000008c88080e008004040000000000000000000) :=
  ⟨k 4 7 2 5 12 0x62d12dd436e7494ebd4d7f13a85624ecfb85d1120f3054dbc5f4949e2e37364d31223324a973aec9b64d9ace2d1b5378b0acf68f72cb52333ab26b9754a6aee9b8cd2d4c2fe70bc9347b9e72c5b0d3bfc48cd6ef0c894d29ab91a25e46cd3b254d56ed4f1b972a1b68b63d2956e10096b09abdd0073d0a4c8b61a97f873d16d2de5b274c3acf385fc615dadc6e95e149913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c831 : Box (0x600011820080000000000000000000000, 0x200000000000000000208888080e008000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x31d625412e5e8cbfbc168b3c62b44e9504e78d2ad564964ab97a32c8b32787db9e9d35a225a96bd6a297534a9f7341a4aa5aa5599732ad16ade7b48f4a5662346760edaee67b5dbc071b85dcda99b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c832 : Box (0x600011822000000000000000000000000, 0x200000000000000000208888080e008080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xdee7df6bd92d5bec44917f4f58d193fcbf12f5a957a3aeef85c2239a482ac93a12b9a4cf23527e52b05119edbef59adbdceef49764659a5c7ab546ddedf99b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c833 : Box (0x2600011820000000000000000000000000, 0x200000000000000000208888080e00a080000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x3469b133e02bc5a275205113eb11b6305a95daf60b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c834 : Box (0x600011820000000000000000000000000, 0x200000000000000000208a88080e00a080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x9cf9cd37b62ba5159e2b5fd68b7bbf8c272ab4acbdb4760eaacca8a990b591669a3ad517d664cb2b95678ad6542aefbbdc23e48cb95024c6d1ee9f5565e95996476a9653deac9766b77acb907f465f7c1b2afa64d84e6c633b3da25d52a42456774ea25de0ec9476f9e0929c2a57527394acc765ce7384a1b5182f822af16c1b3c512e5bd193c6703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c835 : Box (0x2200011820000000000000000000000000, 0x2000000000000000002088c8080e008000000000000000000000000) :=
  ⟨k 4 5 2 4 11 0x590c34d6fd67b586e10c9b5ab315aa59534969caf2f130bccf659664f63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c836 : Box (0x202011820000000000000000000000000, 0x200000000000000000208ac8080e008000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x834d84782dd27e7336b3848791630acd6d9cc3a997adb635e64785293c553bd1ed539d6aaa4b1913d5a1340b325912d354bc78c5d8f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c837 : Box (0x2000118a0000000000000000000000000, 0x200000000000000000208ac8280e008000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2248a4f1e197fc8b774c9fe3d1aaac4fce964b02f09d5c2a9ecb85a80b40b2a33ba6ebe0799faf1e70a67983be1c3f9d0b3247c802fab92e0badbe154e9eb1a227c589de45c6826f13485cdf2f5f1dafd9b27d7c1e036c63cc69b3273bec889816a9f5a45e4a46778adb2febc6cac15615a67d587ea3ddc7134882385738f77e28dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c838 : Box (0x200011820080000000000000000000000, 0x200000000000000000208ac8280e088000000000000000000000000) :=
  ⟨k 4 7 2 4 13 0xb9c5727992e94f5e2856c5965cb26d01e6597222665907429c946b4e525dd6f7bd722ce21bc76ad3d66cc5689f6311824d40fe293df82cc52dc7ae15d97295e729170ac72178a646824fadb297af10ac89997aa4912e401f009313749e0327e08be4d7e62b62b8d6a3a4a1c9237bf08f166a4ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c839 : Box (0x200011822000000000000000000000000, 0x200000000000000000208ac8280e088080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4a428f9b2d33e0780afcfab9c9d11e445bd49c2e1ffe8aa4f221df8ad34af0502cd83ce53e00fcda44559b24beae0be2a541cb2089d281e6c1e639f03dc6bab01be70503cd9c5e079c2913b2c2b25e81e6c83c58541ee34e5a25f6911ceb7a930a5db64eb4cb211374f57d292ccb25a239080c963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c840 : Box (0x200011820000000000000000000000000, 0x200000000000000000208ac8280e08a080000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x3f2134a7eb429efcd2dd8cef077ab6bb44a5147511777d1a7e71359be782ebc16f8323ac06d8f47ab87a50f744bf35e7f96cf8df9d9e2db3250598c56a90157815ba8d68345a17f17e48905c8d5557030d57af7a4a66350316140348ace8ad00ff18a48f326545941c979b4d40ff1608b40547e659852e6fc539de593ab1ad04113fc85e4491e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c841 : Box (0x4030011820000000000000000000000000, 0x2000000000000000000088a8080e008000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1d2671c81cc1d7ca072cc845c198df36fbca029342d972b040f09b1ded3e4306af9485303ceb24ba77b9061e8a09b7870a3c81a1639e0071e656a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c842 : Box (0x30011820000000000000000000000000, 0x200000000000000000008ca8080e008000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1b3936ab43c96a0c139c1e51e0a94f15088f922931661343282682422d4b953ccd50023e10ab9ad8ab21ad126836ac322b578f02b25250bd0601ab2a6560ac70cd73c5003cc5456af42c1f2d1c562a63d723662ac78ac59c6d81c28909a8f9681e40768f1011ea4ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c843 : Box (0x40200118a0000000000000000000000000, 0x2000000000000000000088a9080e008000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xa4d7723d8e44ca4029e19c0854e958355af4746319ec77f22d70e80166b4c7a05906af2a2e16bd257c5e3d032d2b96894051c254ec716e8307cbd40cd773a30d134331acde3c8d0bf55db8da4fcce6639973210cde6890cf5183a8e91ea0c703335dcc76372397287e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c844 : Box (0x2004020011820000000000000000000000000, 0x2000000000000000000088a9080e088000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x8da57bb744b1c1bba3a20db63da2f18cd130c6a751df3e17b98948dd9e66468fee5317b918f4577b19ebb16a884bca605a8dcaf1b7017ed28096a69ecfe4946f6b80bc630cf227d16430da43d33db915d261be5f814bf5919a707a53b3a38e9204c12863d1c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c845 : Box (0x80004020011820000000000000000000000000, 0x2000000000000000002088a9080e088000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x20d83b52281267d0d71aad8a695454136c38cc12b4da934c29b2e9dabe2b5ed3ba36a5a7492ab519bf00b1ddc2946edfefb72b81a533553e813d76a1e6b5f88cd1d722bd5455a703b9edaf65243dcaf9ccbd926f768cc0b51b73b18f4da9b0c7239c6649d46ec76a733569ae602d7e1b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c846 : Box (0x8000004020011820000000000000000000000000, 0x2000000000000000082088a9080e088000000000000000000000000) :=
  ⟨k 4 6 2 4 13 0x63d5afc3142fc42f7795166844bdd4fb9546bafa07cad7d055c0d99bed34ed56542dea3a3390bf3e1367f43e065cdd24390ff263f0e52eec7d1c56d34498e2df971587a0ab85f1a5353a2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c847 : Box (0x4020011820000000000000000000000000, 0x2000000000000008082088a9080e088000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x87829f26c1c8f65ca3b78a41d4694e153c8d6a116c3f9bdb4c7f89bdddde19e734dbc36cda506c8d09a292fc9393f723b34ae8351b92f7cb61b333c82dffecbb3761c97032ad331b60502fdbede1b6ff76f1b7199cfcb4242c0d29c6dce5bff55b90361973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c848 : Box (0x2000020051820000000000000000000000000, 0x200000000000000000008ca9080e008000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x11b5dbd5f616f9ecffb5e13a5b3da74cb0c86a358ea779a478c3516d451a5fbcb55b942115e57adb3e91162ac772605aed3253e36d9e3af15b8d1c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c849 : Box (0x2020051820000000000000000000000000, 0x200000000000000000208ca9080e008000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x95a6f970980a311bdb4830d89c6b57b26aac494cab42b3e98edbd8fc145b65aa121f2dadd84861b26942ad07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c850 : Box (0x200020051820000000000000000000000000, 0x200000000000000000208ea9080e008000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x14f60f8902d1698ff13a35a41cb986f74e9798f71be85a40c969e6b9c5643a5a67b8d4ae1529e06a64aa28b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c851 : Box (0x20051820000000000000000000000000, 0x200000000000000000228ea9080e008000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x75b5bf23a5f57d921e7e50e4405c25cdb39382895d56a02202cab3cdbfc96d3657db506aab5cc75cf44f8ad1b500b55aab40b2aeefbdb40b4a21679a2c8763bdb548589eee55c2c5fea222f41b03e1dcd23cc9a9e2f17925190e88a9aad95b2415fb6d33422e78955aecc2b956d358ed5e4f858acaeec66605eab1f2a94b4da6429d66df2502586b402f192368b218b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c852 : Box (0x20011820001000000000000000000000, 0x200000000000000000008ca9084e008000000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x424ef34ec7303dfba645bc25dcabc6d942e5a97fab1f43538a1660a3de14bbc97e302debb5b27f9c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c853 : Box (0x1000020011820000000200000000000000000, 0x200000000000000000008ca9084e008001000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x12360e150b4ebc1fc77b6cf09a67e7c91674931fef3c605bed63d28a368b854984d6bd2b41ad7e52574a32c9686d027e7db43233fb276351fab170a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c854 : Box (0x1000020011820000000000000000000000000, 0x200000000000000000008ca9084e008001000200000000000000000) :=
  ⟨k 4 7 3 5 12 0x191d1cbf37da7582540c9633c016aafcf5690426c4dd5d6bf722e56c32ab526192bc57c689aa5a7a356a17b2fbcc5a9403e1b5788294e1856eb2b15a2a170cd8d898ad55b75c8fcdd207e16b1a11498e50f3c95615d4d23bd745ae5eb6ab32adab5a4da67f4d62f8f20b354a35a649d41a05e0ee5aacd3d4756990fc703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c855 : Box (0x20011820000000000000000000000000, 0x200000000000000000108ca9084e008001000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x20d36e3c2bdd5a6a902b2b7c91eeb54d91be48b42ec6392392d7a42df9aad215b829aa51fd24d7cdba492605aaa517720c59af0de7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c856 : Box (0x2010011820000000000000000000000000, 0x2000000000000000000088aa080e008000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1736ffbfda360886646cc14edf26033da432bb4e3146dda996e560096a0c3305a8f26091cb91b4c35562b232f40a5d8ef86088d106df170bede4007cb48e832bc630c175b559790d191a0e1a16d96a0bc59a5199af65c49559ad35a1790f2b40140ce1187cce2463c43d62b05ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c857 : Box (0x1002000011820000000000000000000000000, 0x2000000000000000000088ab080e008000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x112fdec1114e64cb4af33d9f2933f0b51ad799f3b629ccd31c8d88f325c321463cc8c7c325a2de6d968dabd59ced0a00cf36351b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c858 : Box (0x6000011820000000000000000000000000, 0x2000000000000000001088ab080e008000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x206daec41a2e4342e95a9a668b972afa9a858b7d536e637ae52090e52f5e968a6ddf690f1bbc5cf68b30646834010cab35b8780f1f131334e521f1942b7fb1323d8fb6b57aa2c95659cadab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c859 : Box (0x20002000011820000000000000000000000000, 0x200000000000000000108cab080e008000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xc4b174e36d0a81e08ca0d43f882b4c9ed361967169b13e2f190bd16ed67189ea97308f5ad7b3d98db6a7106953b331a4a947bd386cc95d855f73de0b33ccd7e3cb3c3a22182e15372bd535b788abedb8545b1354bb744ad3a211bc37adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c860 : Box (0x2400051820000000000000000000000000, 0x200000000000000002108cab080e008000000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x8932e6b78f56f4425a67636dad415b45d28c1937ad56e5f9b55ba2709f8c76a9ed42af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c861 : Box (0x2000051820000000000000000000000000, 0x200000000000000002108ceb080e008000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b34cc2e09b331aaac4eab41a035709e96d9d5bc5a0d7bd06defd538cd89d56aad41ef734dbc5eb47bd5589d5767b318656bb2dbe0922c57734496bb0f2ba5019978d13a8abd8992b1f2f01a590cf6e5faa6cd52274ca1256a0c9899edcbc4680f4b167ab979b734a1ed4aa4a0672f32d2ed3b6ffca1dee5692e9badb4f80a26c4c8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c862 : Box (0x2000011820000000000000000000000000, 0x200000000000000002108cab084e008000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x2553c305bbdf4b6aff55a68946517c189c6d43cabc38de3c530be6244790158ed5ae21ef89b67faab30ae52879518998e36b170a15cbca86342adf6b4f3217f8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c863 : Box (0x20010011a20000000000000000000000000, 0x200000000000000000008aaa080e008000000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x2387d65ab6c816738f6a62ca6b31ebc7019dea0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c864 : Box (0x20010011820000000000000000000000000, 0x200000000000000000008aaa080e208000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x55aab40b55acb7c98168d56b1d0b85749b735b4c4054466aa65f8a0b61c65c603258c9b046f93d188dce41516d59ab57116971986503d6f24e8d4982ccabc1661732147daf43ba17a0d4bbf96d34158e03b6e9c6412b41d9f966a8557880e605a8ceb3da09d11f6b649a971da55ea94bc94605aa92d566ab55b910d9a17334532788df3c06aaacc0b5521e8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c865 : Box (0x20002011820000000000000000000000000, 0x200000000000000000008aab080e008000000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x1ca397bc400c398df511e16ecc147fbdc12c5a54df8c4cc6c5f8c91b87b1bca3e203df6bdfc455e1eaafdd95ab92d5607bd78361fac4dabee8a7520654e648b72864c1c24c6f59d7eb87fae73079581f43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c866 : Box (0x200400118a0000000000000000000000000, 0x200000000000000000008aab280e008000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x4933f0f0c4caab0f42ae143156e0dc6574aa9c1ab38af72a953d560ff2cc82ecbcc9b72ac3dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c867 : Box (0x20040011822000000000000000000000000, 0x200000000000000000008aab280e088000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xf9b87f135ec1dbbaab0b9bed955ae678d8ee4465e174371325c5116b8f06e963b96600b5cd9354779554b579445993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c868 : Box (0x20040011820000000000000000000000000, 0x200000000000000000008aab280e08a000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1fedbe75ee78f88fb473bdd9e7332b4ac366393bcd98795b6505b9173f3e57bbe1ff370f51eaad5dfd9be53b4b112fce7f376b1ca9cce45d2bd8de5489e1780c9c566b5db82d41ae4d581b436bb3ee68b719816e348b88dc6664ed6e53f26a05c533532d8b07b98a1920db292df905873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c869 : Box (0x20100011820000000000000000000000000, 0x200000000000000000008aaf280e008000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2ad522bfc3a495c6392ad52199763d5e56a72a47028af2b5a66548a7a2d2be46f936a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c870 : Box (0x24001011820000000000000000000000000, 0x200000000000000000008abf280e008000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x40d32e6c15b69bf5c2de1e03508bb9505345a1df86c561b7083bb2b1d6915b51f9e3ab1dc3bc528cc889b291f583b3ce79eaa1cd57ea2b66605e26e7accf8b69a0a55bb7d9b17f931e8b32fc05da6295a2a58755bb304b1c96d1794c0b0c86569aad5f4599301a678892675a7cb45e86a06db7f890cf9b62f8678395a9b0ca68adca9631f2997e03fe681e14f8a8643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c871 : Box (0x20001011820000000000000000000000000, 0x200000000000000000008ebf280e008000000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x41da532e5c9270c34f77c3feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c872 : Box (0x20000011820000000000000000000000000, 0x200000000000000000008abf380e008000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x39c3c72ab40f2af1c96b9dafa42a320f324b1c0f95327a48c81fb4c073b6d3eb5cd987817660f04e16c351bc584dd200f2886e940fccd69035a430fcac1457136fb3daf4e8b0b62f1ceddef698ab5cc9f675ccb3e2dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c873 : Box (0x100000011820000000000000000000000000, 0x20000000000000000000aaaa080e008000000000000000000000000) :=
  ⟨k 4 3 3 5 5 0x8b87a02aefc⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c874 : Box (0x11820000000000000000000000000, 0x20000000000000000001aaaa080e008000000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x7b7e80fc3c8f752a0187e003f369df4703cabeb318e713b63f6601f8de01930589a05e115757a9c888354d976ef3880c582d527f954c919301b07454a2d731fd6f582a909569e53a709f44aa4aac87d3473c78ace8066900478914b92bd71e2b32635f160bd2a64fac9253bd1137499e0293854bf168e3f9b221e24abc480d47d952755953046ff5c2ee6e0f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c875 : Box (0x2200110a0004000000000000000000000, 0x200000000000000000008888080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x624cb99dd20b178b32e78ea90f1267a582b1232e78a2df135cecf70cc54cedcdca9517ebeaec2e70312e76c4dfa1822db265de9bed1ae0c1614438db67d83c2886641e582a0d0b31541b0ea3a2dec02406d916e5bd91b5cd0b522e62bdc101ef3273b6bb8954621950696b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c876 : Box (0x2240110a0000000000000000000000000, 0x200000000000000000008888080e808004000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x61b243cb3b0dc3c67c9ff36a3fd9bad99350798b325e89352c30d6ac06ab7b23cec6a8b302e5698d96e7642de7680e550643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c877 : Box (0x42200110a0000000000000000000000000, 0x200000000000000000008888480e808004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xbbef9c01e459d890d4ece92d769cda3dfc0383bf243305668f38e70e0fc8b79b29ccc7386723f1b67c05add2e991d8cb9d2d0db6df91c8fb71365e235daa8bd28e609610d960c79b9c6d97f9e943311a6403d40b64da6fb3d992e69a524473da70e911643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c878 : Box (0x1002200110a0000000000000000000000000, 0x200000000000000000008c88480e808004000000000000000000000) :=
  ⟨k 4 6 5 4 10 0x1d6c9f65c8b373a40616ee6e266bdf0c7ab45977a2b58e3c4f6619b05a802409919965cf332a05b2e245ca61987c832cb98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c879 : Box (0x2200110a0000000000000000000000000, 0x200000000000000000018c88480e808004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x367f237e9193748b305d223df9c82a7647bf8163ab5703b664bc74a2ccb9e215f4b73ab4c6c992e893184c59914892cd4ce478f3326f5ca4bb80ecc974cbae91e5deb24799391b478b31e79b75bd31669772014c948b7e6c4c76d108a9983d23c06c345bf8a5070998e8be669606959110c970bf80c517cda95c9f996db25a12b386888b326d5b6d2083⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c880 : Box (0x800002040200110a0000000000000000000000000, 0x2000000000000000000088a8080e808000000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x8da6cc4ebf4e0f9b9a75c75712b2e368d7718752114583e7dab8521145ca7cfc1a8d1a3d7861468335862db703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c881 : Box (0x800000040200110a0000000000000000000000000, 0x2000000000000000000288a8080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe54363bc8090d66d97e3cdc1ff92c7e035490f2ba2f3397aa79bd951487cdd7f16f139043c9aaad603f1b6dd5aaac9b8b302ef6c37539d202a6b91465b14ba6a93ae86c006f8359b23a1c263bc373661d544f52d46e0fc73f039488e8b84e3146ed31bb307377b7d3e7b333376da39cadd279315e828eed6b61ca6e8a78ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c882 : Box (0x8000040200110a0000000000000000000000000, 0x2000000000000080000088a8080e808000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x3b241a1b2c3a5247f3acd1f6424d1605951057cbc71573c77a2d6ac7be7f2645d8f6e34a7bb90ccf8ac73ae7e784c330516eb729e403f33be442d87aab5e235036c75c692c99c8d66743596bb33499c691c2f0709609da3a701e6b8f86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c883 : Box (0x80000040200110a0200000000000000000000000, 0x2000000000000080800088a8080e808000000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x252c7a5bbfc6db3d89709b3c6ac38e62b2a34e5215db6d578f0931c25f93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c884 : Box (0x80000040200110a0000000000000000000000000, 0x2000000000000080800088a8080e808200000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xc4a9f49f394df36dbbceaf0dc9ba82bd60ecf84e1d0e0c51a2f2c5147a50cfc9c6d91b77b35b3de573ac60f0f95d14714c4bf596fa4f35c18e520306a7812b44acfd2a1f65470d6bb3eb53cb54a7f63b15edee43fc81639aae4c59cade10354f421668a8312967ea023680d210ec36ddfd6859d8ed46aa197ae46e514f95e96c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c885 : Box (0x40200110a0000000000000000000000000, 0x2000000000000088800088a8080e808000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x46d9ea1d50797a2d56568b29ec1d42ad1771b9555814567b55a2f272cd0b5575c0fd1097e5fc6d4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c886 : Box (0x10000200110a0000000000000000000000000, 0x200000000000000000008ca8080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xc8b213067b0d33c718bb1d9f58eb507b265a2f56cfeb557d5ab2eafb4590f56a5eeb70b497aacd9b57f983b5e6dca7a8790c2b7dbf933fc58db6a6d21cabf74ae5262001ec78ad530217e66cfc557ea078e459856a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c887 : Box (0x300110a0000000000000000000000000, 0x200000000000000000108ca8080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8dc4e979529d211ca7079b6afa5c3c18235db8dd08cbe2d13f8dc72943f16f8cc6d5ca42b7c99711b278b3f0c98a16e878a4458fc126dc0a5995375a84d2caf858f5a68109fa5e3751689f6dbd2177167e3aacd6b1c5b856a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c888 : Box (0x200110a0001000000000000000000000, 0x200000000000000000108ca9080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3321942de6dbfe1b977f1b5e4936ef5c325cc3f7f4bf7d5166f5a2bd099235288e5c42c972bd26ac67a2ddef1a28ed245feae0aedcc68ed80d5a8ea65cd5556199b3f1c97cb64b8b730fde8699c18fdc16421335be3a5602cdeb35a3c21f87e8ee8b72b9832d8fc1a6f8df2fcaae526069a8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c889 : Box (0x80000000200110a0020000000000000000000000, 0x200000000000000000108ca9080e808001000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x6b7c8eb6dda67d4fceea44f413de689ebc21b0d8e0813d68c7c30523d9df234c1320c3d62af40ae863b5791c63e43a89ea5a8d81a2cc2b04d9d89c25486bb6db11cd46228b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c890 : Box (0x4000000200110a0020000000000000000000000, 0x200000000000000800108ca9080e808001000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf9bbcb5e4b49b320c9648ded1767c0dbba89e64c326dc83d351be4e8b94e66ef6b5e4b8ee5e3421d2df2426cf432e685b271bb53b2f7f9313f33c313dcc01b364f10876dd16665abcc8d32e76dd6e53304e27b800d9ba6cefc2e64147e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c891 : Box (0x200110a0020000000000000000000000, 0x200000000000000840108ca9080e808001000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x1235a68015dc247d8eeaccbca8344da279b1eb62cc68b7b0c4c2a8b049881a5421eab5e84003c367c305af7a36e0d9cebb381876b1f45d31ab2e7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c892 : Box (0x200110a0000000000000000000000000, 0x200000000000000000108ca9080e808021000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1234c7e0b67aa6a6a34bb8ab1fd2c7a22e767b6eb91f994ece88598d63c51aba8d6a63bed639d342e88c988d55afccd9da6c197d218fda94b5ef55b3db6eefb67d1af5ab384b51efb0dccb9aad367e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c893 : Box (0x22000110a0000000000000000000000000, 0x20000000000000000000888a080e808000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0xab5ef2230d7a03d96960a9905b74c0ee5bad46d659fd015e85bcdb9ffd39fea75b5382e7691313167f85b3fb8c15a967f6180e16cbc4d9fc4b123decfa036190cf3a5cdf08c9953ab21278b554ce14c88a5d9ecab0add5d68989d28168972bc2b4c90ada57a1705b57ab76f73e401f63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c894 : Box (0x80020000110a0000000000000000000000000, 0x2000000000000000000088aa080e808000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1d91dad4c202fd3a501d6a170b4c557059e5768938416ebd1352f26e5fc00a0a29ab0b9484da6eac6afeb0ad16b561e17e224c176cb76a33da9d9f63367fa5bf5e8c56d9fc857342e0b3ae7688d16e6451ca4c556ac55aab459e5ec345b9001b56960f6580021e4db5ca7a1550b30adcbd50641e83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c895 : Box (0x20000110a0000008000000000000000000, 0x2000000000000000008088aa080e808000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1545be93de6b68fabde6a2f93213363864a00b0ac972f2a11f12a7e005e96e584d5017e94a42fb5ddb778a5bb91100f6a66b68f7beab949125817bd46d0bcd317e1e0bcea59dc636769843be8bccd992dc2b21a1705ced3220dd689c29e9be7108f1b74211b3aad1167294ae15ae74b0ca92141639807b78997df34596e57b5a8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c896 : Box (0x8000020000110a0000000000000000000000000, 0x2000000000000000008088aa080e808000008000000000000000000) :=
  ⟨k 4 7 3 5 12 0x42d10b7aaecf64172d76d47e59a17058a72f12d38172d81a742cd257fd3d9f628b8cdae6a420b95e068ed3c342e0b9da7443d86b9e19c2793b3e9d10b2bda2ae68b867f58565931858073456b9a8ab74e85c1675df77176df592bde6d12eb225e4c0b4e1982f19a5afbef98d33b872e276bb872985bb7df04e2bdfda47b86457c4ed728c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c897 : Box (0x20000110a0000000000000000000000000, 0x2000000000000000808088aa080e808000008000000000000000000) :=
  ⟨k 4 7 3 4 11 0x624b27403f2ea975a3ecf60f9312f33d93a0bf4a08178f448b44a505bad8f4a19f9334e280df223cdb84dbc01d76a77832ef6eb47e8b3d89605864a98b57d16eb17f8d538cf3e640b46c5373ae38a6aa8bf26a90ce12c76b902ecf625993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c898 : Box (0x1002000110a0004000000000000000000000, 0x200000000000000000008a8a080e808000000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x133b40ab588d5a267f9949773221e0344fd0acf6b95927e2d6d930dc2807e18dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c899 : Box (0x1002000110a0000040000000000000000000, 0x200000000000000000008a8a080e808004000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x10bdc81205ba99307cbb2eed8acb9f572bceae455e258621b8d4ca6b14a40b5494e6a35e00ab73ca9e6f42fa6e6b036e38d8bc414770b1262fcd4f121cdcb28e9475cb6e407044e52622fb2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c900 : Box (0x1002000110a0000000000000000000000000, 0x200000000000000000008a8a080e808004040000000000000000000) :=
  ⟨k 4 7 2 4 10 0x1d30535e76a37a1b233515bccef37cc4634e15cf4ab2c488e47656b71bede611f40f2e2e559ed779726a72a6455b270bdc8b9d0eb36421943f0061435acc699e26a0546f24be2334c8facc538dcb654cd930ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c901 : Box (0x6040110a0000000000000000000000000, 0x200000000000000000018a8a080e808000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x246c511743feb5680eefb07d10abddc48e558b0e04dc2e296896cb21d662fd00ac592a51961c62e4b0c8c49834dc88a99103b25acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c902 : Box (0x46000110a0000000000000000000000000, 0x200000000000000000018a8a480e808000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x3cd62edb5a8459ed9262e2b50b2e6ab6afae4db6b5239bededac5da944f69f8d0689bf08b21aadd6f24ab7b841cb917b42add5ca06d7c5bc481091322d6b69a8a568c54ae9515e13ed33c40736278b8a57bf342f3689f990c6a6eb17805afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c903 : Box (0x8006000110a0000000000000000000000000, 0x200000000000000000018e8a480e808000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1387c86a02d62e83c55980dfa42abeb176dae465c97ac22512ad461d452e4e8cb1a4b311b298d7232d92535a9457cfe983a5c6316db6543bb96cac54588e15bccfa06963e1e035390494a66322d941449986848985da8f5a64bb9d7fcc97b4e91703f1b474a7d6c4d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c904 : Box (0x6000110a0000000000000000000000000, 0x200000000000000000098e8a480e808000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x30dd5b7c496167f64ddee5988d2b570feb7d11108b5ce1ec37576b622d308c9125988e95e861b6dfec4c6f411917abf7b174acb9b6d61bb44ad56a530b131cfa222cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c905 : Box (0x2010110a0000000000000000000000000, 0x200000000000000000018aca080e808000000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x34890d245a24c51c56893c265348f5afd70f4439fe6269134ad89b644ea9318d385ae954977d19013d0d924ad89e2c3715401de39b1774d1d4a4f74cb342c56c06a70ad74b7c854b527fd77432de6f179115b5e122c97a9527fd66382d56977a2ec8508ff5eaad11cab69a69fa116892489689fa643d179d56f0c2d0d6aa363c91913c3e80fac54f5a2ae121a0c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c906 : Box (0x20002040110a0000000000000000000000000, 0x200000000000000000018aca180e808000000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x173d25c2b709d6db3fe104b058bda9e656893b15c8c568adf9ae3b282c0be1b07c2ad38e16cff15aade65061824bf07321aa7568b852cfe4505d2dfe385dac3b3fa0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c907 : Box (0x20003000110a0000000000000000000000000, 0x200000000000000000018aca580e808000000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x156aa4382354b522be504d16e3c9a0ba76b0c574456e146e792af723f3385d8f12c96cb46a169eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c908 : Box (0x20002000110a0000000000000000000000000, 0x200000000000000000018ada580e808000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2cfa0bb4d86916eb5c6a5116147ad869318897f16db759146352b1a1135da03659953056387226b1ccf4a12d69462ac5de9a6b11e86f70ae78c97761933c5e97eca689d29934781dccb4a902b8798d9707e0ae4f563899e4d462582456c77c7abfd65cd8353b8eb9e4711bc4f68db48fafb8ef9b4bff73f85a8c87d9efc9957e3489f4a0f2e7539337a5ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c909 : Box (0x42000110b0000000000000000000000000, 0x200000000000000000218aca180e808000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x99cca873c02e63de52e7bf32208d62e1463459c97aa5bd600a67a9e8982de26c4d968bf102b218289e3dfc08d94ed386f1b5b2a362729a2e3c0ac874a5ccc6a832623588f5135cfda6a072c5c7815956236523ddcb0afad0773⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c910 : Box (0x2000110b0000000000000000000000000, 0x200000000000000000218eca180e808000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x75ad9c251fcdfa96e3dcc78a14f898ba2fb5e814dcbf5f0f5e244ed9a5ac22b31e24c6128d8bc642bb64c6e5ca5eb326bb64f26696db7f25cdd6aaddec863dde8168f7548f78a2181716f34af0ac5644c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c911 : Box (0x2000110a0000000000000000000000000, 0x200000000000000000218aca180e818000000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x1a691e14a4d77d055a4c83a3dcbbed362fb9314b9bbab970a946f5e2dfa34c3793af1d23dcc62cdb6e1793e47e64616d0e5354f5a2265594de3c8615da8b7e293d32e78510cb244d2b4b950e0d789ae941c46361a95a5189993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c912 : Box (0x44000110a0000000000000000000000000, 0x200000000000000000008aaa080e808000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x2d425ef2bedf563beaf93fa11a50cb2fb8390f95ac0619b5ea162cc16eb70cd9feafab58cd0b160ad86f7bbe6973ebf19b36489cc9b689dcb4499e94fbdc8c619c1d2dc614f718e7e96537db09d033b2dc6c0da0cfeb5ada6d57cdfbda9fe50b905bd6afe4b5c0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c913 : Box (0x40000110a0000000000000000000000000, 0x200000000000000000008aea080e808000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2326706f95e936fe3a51ca9c198b385b632b1a380e154ee46a0723ee6603c53a2118177340e2c63c2a9c19fa48bb9e3423906cca9a2d03a65c01c468b04ce37700351e96e9d9b43a5321778189f14616f40192860c331ca8d2acc90332cd6a1f0837aac538a5c3aff5a4e193d98859931befde45ca0ce4156cb23ef0198ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c914 : Box (0x1000110a0000000000000000000000000, 0x200000000000000000008eaa080e808000000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x1a6957deca454ad5ba7ce034ceb3389903e874873f188dcb95b8dd1b821cf8224c9e206996bc060d8b4cb2831cf79a0833b2aafc694a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c915 : Box (0x100110a0000000000000000000000000, 0x200000000000000000008eba080e808000000000000000000000000) :=
  ⟨k 4 5 4 4 6 0x177dfbcdb8132514469f1664f1e5106b5460cca6d297329a27366d58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c916 : Box (0x110a0000000000000000000000000, 0x200000000000000000008ebb080e808000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x67d58ac609721ed619d14643d06e2487997caeaedaacc80355a2238b311b9eb35a865e07eae9a208d42a2c47f9f4927eb11fafde95e0f1683773f16d9ea54a9023facc757d5c8b329be391b47a5156f8ee6e37fa01d28047eb40633665358bad351cf47bbe658b91319d0d1103c6ea2d1198feb2aec70c4d1ecc58735be74a7031fd74a83aadab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c917 : Box (0x8002020011020800000000000000000000000, 0x200000000000000000008888080e888000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1a6e5f4b7bbca4b9c07aed967dca59f4078db1b2a3d1b4452d56cb28963469b4ed723375b44c489fe96f732e6d35521e0fb2e5e686302c36be569dee0a60a8c6ef7bd86ea3b270b772634a7e3642d76a12fd4ad35a75299720705c364a2d34ce141b05d9309a62d88951d5683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c918 : Box (0x2020011020800000000000000000000000, 0x200000000000000000808888080e888000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x217bd8fdb72f3a1ad56d9e63a0e1717ed4c218f75619973056c81e35a012d76dae8612f5ce25435a9816c304972d7aab7406db3d97119b0e0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c919 : Box (0x2000011220800000000000000000000000, 0x20000000000000000000888a080e888000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x8b662ba51471935af5d2d13a862663c44fe05459219644f2c9564049ed56d2127ada63c6c0c469925ec0cc28d89d660eaa6362fa555c16aa6782c6b6c1f5455aed326c4d06eb6bdc229e579b01da8105857830cb24bb8970b0f170bb76b89c69c676b857046cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c920 : Box (0x2000011020800000000000000000000000, 0x20000000000000000000888a080ea88000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x5bd6aee46381e39eae5dfc74b4ba2cf01643c5a5de98a11744321618deab54b06059b32c9d29ed431bf5a045fbdef0a3182e78a61cc3dfe358fa5b57aa82cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c921 : Box (0x8000020011020800080000000000000000000, 0x200000000000000000008a88080e888000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x1996133569a8b395057c714e798de2352ad1af1454ed2f5e392e56d9c5598d5a0c36dbe5a7cd6769b378a42f147325e9337f2c26885aedca2e1636f96b45ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c922 : Box (0x8000020011020801000000000000000000000, 0x200000000000000000008a88080e888000080000000000000000000) :=
  ⟨k 4 6 2 4 11 0x13b4e80f9dba527b516eff2e445b6cb1c041fe1aac77648093dde0f03c73d903c2905a021965041ed4c7157641fc301b93a5a15eefa3bdbff90c0f67b7cb906d94d8ec8b60b65a002e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c923 : Box (0x9000020011020800000000000000000000000, 0x200000000000000000008a88080e888001080000000000000000000) :=
  ⟨k 4 6 3 5 8 0x2d367cad161514649d067702b7b8540b15866a3a282dc691d9967ade894a457890599e5a8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c924 : Box (0x8000020051020800000000000000000000000, 0x200000000000000000108a88080e888001080000000000000000000) :=
  ⟨k 4 6 4 5 11 0xcb56f23d67ca80f1681e275a5a2107740f29c722301897aa0b3269ca88e54bbad7e5926cf6a73352bc911698eea3a02c907f8b3d88f45406d4b215ed8f477625bb755bc302e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c925 : Box (0x8000020011020800000000000000000000000, 0x200000000000000000108a88084e888001080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1d955a431265bd9ee794fb263bb3ff6772e4d112d1f2c12ddedbc5605c2d65a39ff2f34d82509909727771203f67bb894560d2f13b6667c15ac12076e65cc936378715b9d1a82181793dea7771203ee6c9a9e2515c986dcddd110ecf70ce16408c659e25cb8225a8d16b97b2cd3aab40f266ab40f619734a1a754f0b658979663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c926 : Box (0x80000020011020800080000000000000000000, 0x200000000000000000808a88080e888000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x2f25dd06d055b67b13d06b516b1bdaad2e2d5bef3237b32078b9aad55a5cd06d15dec4b95ab5da8b5816fb4a8d52b7071ad9cc8275a7a2dbadce6491a9b9119def74e53d5a6d35a9992d76c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c927 : Box (0x80000020011020800008000000000000000000, 0x200000000000000000808a88080e888000080000000000000000000) :=
  ⟨k 4 6 3 5 10 0x13b6a3232f38dd171bde5d98eee1957da15dd2aa368ab48cdc68929ee3705cf1ddd011b24172d00ef5cfb5da8c4b91a07932f7e3bfbc97219ca4b7e15874151b9da81c919b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c928 : Box (0x80000020011020800000080000000000000000, 0x200000000000000000808a88080e888000088000000000000000000) :=
  ⟨k 4 7 2 4 12 0x2911aa731d0d4606d9a0cec0fa38214f1aad9afc34503d16b482c164f434468b156cc485916e8a079301f18cee5351b518d7894a45651ad2e03dba6f8972e00269338a66a63ab988ef315c9237f7670ae6a355a2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c929 : Box (0x80000020011020800000000000000000000000, 0x200000000000000000808a88080e888000088080000000000000000) :=
  ⟨k 4 7 5 4 12 0x5cc5e8b4536b1cb6dab22b1cf1c98e4ed6c1f89f193337745caedf2fa639c9a2d9f1586d03c566ed16d70d3e32612ee168bf263921fe89dba76a70be22b2e70cdc6806afa75a38d65ae4c97a4d91803e1aab939dd45fa33b465974345a2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c930 : Box (0x20011020800000000000000000000000, 0x200000000000000008808a88080e888000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xbca2468891a08ca7bc372d12e5f0607b57213c16d84c5ac77a8b8cc1205b0da9dae08aeefacc63cad91bcb25f572e64bda0e461ad369ad344b1998ecb7ac76a63503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c931 : Box (0x800004000211020800000000000000000000000, 0x200000000000000000008a8a080e888000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x16b5f57daa33db06bcce917908f975a6ac1545b06b12c0e29b6ee51b4efa51ad461ccf6d50ad46e34d5e3b6e1903f844a9d2fded598f95af72eb6f871b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c932 : Box (0x4000211020800000000000000000000000, 0x200000000000000080008a8a080e888000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x41be3468e9b1d56d8ab6c1ad125e8e5cb5189f20a980ed40e4919a75e940cb9c67c19dd2671395346dbe96d4c538dc36e0d181dc56b7714a33b6ed4d109a22d9c2b6d8a6b4a3fc925f99776618e07f36ef622581eb6b9fe30e21a9f2db724b961cf45ad85a2d68e829d8610e42f57e968b9c0dab55b1aa1548b6aa5bbbcd8644f0a8c4bd2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c933 : Box (0x100211020800000000000000000000000, 0x200000000000000000008e8a080e888000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x154a6e0dcac6cf0a6b9e9580da6e1c45b7a1b870488dcb948cfdcf51f8ff36579db6ea3ef9281acd29d57b5169cb2ad944255adb3a551993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c934 : Box (0x211020800000000000000000000000, 0x200000000000000000008e9a080e888000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x14d15aeb5591c126cd462a27b968b57b29b7f023b6716e9b155f956297e5ca99a1650b399bf78b2c78d8682db27982d8d86d560751b334cf558b3d9e3366b9fa459689d6b73e46b5039f5d8c160e1c6db25d650755956d5c2f81e0b7151614d445961cbacedf6a2598c066cf4689e6c239ad0189dcfa5238cd01a8cc9953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c935 : Box (0x800000011020800000000000000000000000, 0x200000000000000000008a8a0a0e888000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x595838700fc4d5717058250f6a0265b9700f1437dfacc70b43bc574d0e30a0d4f061b428045350faae2da86ad493d87037ae944f2ad5e86b570025b92018c520b550f0ba2b5eacdc6090db2b04f79504b01c051824cee22b551ca9d861cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c936 : Box (0x11020800000000000000000000000, 0x200000000000000000088a8a0a0e888000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0xc685627ef7bc28c603556816c7651cf97a31ac56f1f950368b550ee2b6cf5be8649a2c0b350bc0f8da1c03d2905a16d34d9a321d66d96354bb264ea8568cf26ade850785efb7e9eb31d9740fcabce80df8f78213439c5057832ad56e1dc6f140d921374bd5e6370535ef2a28c6b04a6c1ed4d4f0817c2ab60b02d2ed3c52b7098d643fcb5729a2557be5a9c16392eff5957e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c937 : Box (0x800000031020080000000000000000000000, 0x200000000000000000008888080e888800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4b554ca0b35a2de4351d61e76bd17bf29520a4619fa6ae06f5bed809cd16c509e42ad1209c69dcdb9b7fb6becb91226b0e3dab9504769a3cc7e33d81a96a4c76a91504f13549c371f6389362e068650859e0eb11a0535c4ff01872b15a8c6b25a8eaeaa96d79d293442847b16c92228c6b35a134c35afdab7aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c938 : Box (0x800200011020084000000000000000000000, 0x200000000000000000008888082e888800000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1d5d6eb0efb222e6b6c9c93a90ff6c2d9aeeb4312c0685da9ac8123ae17a003be2ad766b4ef8a42d6bd9b34c045d01de13d93e2f1a0d6acd92442a74b7482b456f57d20b3bbd25d0d63b7259b14a41365eae935bcb0eba192c0d89a0d45a642358e0345e96312dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c939 : Box (0x900200011020080000000000000000000000, 0x200000000000000000008888082e888804000000000000000000000) :=
  ⟨k 4 5 2 5 7 0xb1a4407996e645b7522d62b5398ad5e2269fc8002d799164913823b8cb626adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c940 : Box (0x800600011020080000000000000000000000, 0x200000000000000000018888082e888804000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x36d3275c1e910a82b7584bbbfdbcd2deddffeb044bd9b96237efda15ff96209286996bcfd5cfe6477f64904b9664ac445a1376f9a2f18781cb12ead00c173ce8cb22c47ea2b48ff62675847fb2a36e5fae1ee961b1382f1756c925badb1d99daf9de28a991644dda879d6a4d72b96a688eec6ce7ab359a754735b77f32c958644c4d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c941 : Box (0x800201011020080000000000000000000000, 0x2000000000000000000188c8082e888804000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x84d2b58b138a6e356fc592fb4627d929d27917b20b32c174c93b668ede34dd371d1a4085a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c942 : Box (0x800200011060080000000000000000000000, 0x2000000000000000000188c8182e888804000000000000000000000) :=
  ⟨k 4 2 3 3 3 0x3b74f82⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c943 : Box (0x800200011030080000000000000000000000, 0x2000000000000000000188c8182e8c8804000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x1eb25e11182ddafec82d8bbe5b305bd679f1a25dcd29ec736990dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c944 : Box (0x800200011020080000000000000000000000, 0x2000000000000000000188c8182e8d8804000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x44cd762ec90a252920880e7c0d71bc46ab08ff512dcb71a15ca9c78f189c162c5dd25c5adeb119b31ce7e76103c8deab5eb7222d7bdac8fd7abc2d76625ae6d484edc8cbb47f63c22d79ae5887fa8c5ccd332c4b61ba487b75ee492a4d3084b8ac06f95eee7ca5eb1dbf7fac9305a15e5823257213c908b626e962ef505a52d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c945 : Box (0x800000011020080000000000000000000000, 0x2000000000000000000088a8082e888800000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x32c72a1cd160e53230f038b7575aa6a30c16b02ae936c81e0f9b47c1eab481b5106e4fcc732a07db30cb1ec6fe58655e17034b25a778278ec3061457c7d5f4ef55b2b41d9c50162cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c946 : Box (0x80000300011020080000000000000000000000, 0x200000000000000000088888080e888800000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1291eb90a51b24cba5b674bc346f2f049cb0ab3eda75597cd78c3a51bf5516d9ec4f72c460325bc53c8cdf78c8b30aecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c947 : Box (0x80000204011020080000000000000000000000, 0x200000000000000000088898080e888800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x23244b923e92f6398f616ea91a14c731ec25cb39492f16acd698ad13e5bbad52e53c4ace2b34b0e6f0252c58ed1aec80169ab84cfe522f01a9da559d0d0ae00cf52c4bba4c0a7b4d7650d47db7029d6b3ad5676b678b14c1fc425b55bec9bb7dc58a7f1345aa7926fbb73f62e6830c498a749da70702cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c948 : Box (0x80000200031020080000000000000000000000, 0x200000000000000000088898480e888800000000000000000000000) :=
  ⟨k 4 5 3 5 11 0x39bae84a7fa8b7e26bd59c247f1fe04e1463ed2a4d40d649860f51a90eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c949 : Box (0x80004201011020080000000000000000000000, 0x200000000000000000088898482e888800000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x4a4ab36dd0bbd94d303f72f34cfb2c96d1603ec99ec3a1b654414df6ba429913063b88c1c2c5e26997852ff6dbff0692877b5cbad6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c950 : Box (0x80004200011020080000000000000000000000, 0x200000000000000000088898582e888800000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x37301a6fd4d315b35e009dd69970d051ad3a1a89968b5cba8fd943587c565caa1daba4893cdbbd9546dfaeeef3556fd6f4fd54979bad79b0cb9d8976592f57825c414366a96af13ab1cee6bb7b3dabfd644034cd9ed51cb4e2f72fe5c7674445b0d0680b4fe240e25a8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c951 : Box (0x80000200011020080000000000000000000000, 0x200000000000000000088c98482e888800000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x69b4ce6f83d72516446be95afa3db844c60d7b99a3ad05b240a644b4dd2d5b13b1b9dc28db44695b923d499d6db4524dd49d97ab4218c5cd68d7ca87cb77daa5c8b621d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c952 : Box (0x80000100211020080000000000000000000000, 0x2000000000000000000888a8080e888800000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x14b637ce55dcc07cd19a858463ed8ab7b9f8c6680f6bb5c2b5e2c56a8d49037ce8901b96a932c470d529d4965ae6324492ff3878d0b3f573c6806c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c953 : Box (0x80000000211020080000000000000000000000, 0x2000000000000000000888b8080e888800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x64f17da55e07c7dba92d396af7a0c335aa5c68230c89d828c59ba7b345f0f74d1e358b3b543c0155578a5507ecf9cab0bb18670e076dbcb3cf66937d199de0f29c2ec7e3fad103e2f708478dcb6ad1b7ff139eb9a48de34eab54a92dfebb6dffc4ecfeff1e65422d5dac7c1ddaf50bc2c59953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c954 : Box (0x80000000011020080000000000000000000000, 0x2000000000000000000888a80a0e888800000000000000000000000) :=
  ⟨k 4 6 3 5 9 0xe7e96b85e74aacb4cf5075854164b68fe3d06a1635be6d3a50386f359fb4eddabc16aaa48344992f406139da858d7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c955 : Box (0x200011020080080000000000000000000, 0x200000000000000008088888080e888800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x66d9dba4bcdc6c11df6ce924c8231e856d5cedb047a8d91db0c7ad46ae36b6dfaed215e94cd6af633a7737583ec2f723ed8058cee9247d6f56bd841db2c973670aeeed5e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c956 : Box (0x200011020080000800000000000000000, 0x200000000000000008088888080e888800080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x9da59b7fca67805ab78af9217b10925482c88b4d56c82ef434cfb611383db6f3059850d0eb15abb5c96be48161ec710d4ec75b48924d4549320fb16fb55b07d816773c3edae51b6fb148b2ff65cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c957 : Box (0x200011020080000000000000000000000, 0x200000000000000008088888080e888800080800000000000000000) :=
  ⟨k 4 7 4 4 14 0x18aed3ac77b15d958d5e45176b966ec4b5be7692592bcc8b31e9771674b62fb665fbf5f0a783c2ac8c6faa710e15cf22bc60f9e08dd56fb1aad10a50788db1b576919a54e768b0efb233cd6d6fcb8c36a72b078b02a78a5ae618c4fb9ba5b69b3f583c296f5201fa826d8dc922d6c422e9114b1a456e9fc8b361ca640d0476405bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c958 : Box (0x31020080000000000000000000000, 0x2000000000000000080888a8080e888800000000000000000000000) :=
  ⟨k 4 6 3 5 9 0xfcecd018f313278e4062de43d6fcc48a42bfcfd7162df4b55bca67a83bc999670f0ce50ae4ceef9ce55939476456d3038162ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c959 : Box (0x2011020080000000000000000000000, 0x2000000000000000080888a8082e888800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x8a2bfe239e27c2b5eca1c23ad070a9c496cdea32bb606ab17a3176b0f0b2a6148b5790072015315db3bc897a5a2af1cf54aa68b9160a0ca9e958c46ad45e21dbf0df3ed69a66a3b303df6977ce6c375118446280b76e8c51d673c18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c960 : Box (0x100011020080000000000000000000000, 0x2000000000000000080888a8282e888800000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x5260ed7daf5a973956a17735ef3b7e846d796ed46bedee78476f29c2ce70b606c3048b7429335af126a465a85a77b48f73d16c1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c961 : Box (0x11020080000000000000000000000, 0x2000000000000000080888b8282e888800000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x34ea9311556b8daa7ca7b924a8cb7af35a99476584450b5aed52d88059270fee6ecd530c2499ec42279cdf69143315a5251c0d52e4d37eaaac2a5b6a94162cee60b5cfc26ecd4684dc2864176360fc1b6d6db6bb6a2adb1b979ce56b5249a6a0da6907e56c2598b4c47d70c82f570bbbfab53b1c0dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c962 : Box (0x800202011020000800000000000000000000, 0x200000000000000000008888080e888880000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x2ad13aadb231ded519553358791da45a0da6d31568f355a15f8999d956bd8f4d9ba9b0b837b8019160ac447a891e93d6e9900da9172146f444e18beb9a342bb1320eb17c5a2d9b3cd84351aaab4c8b72cd69ad35a0322d7bbad831a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c963 : Box (0x800002011020000800000000000000000000, 0x2000000000000000000088a8080e888880000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x15902c7acdba58290b1fb268b2612d9516e65ce4c6c4558a92d22cc2881f6d549564c16f1931e0e4b3c8245ea99df9e97d7ab95ab6bdc3cc75efe8855d308b16265eb7e3969935f2fc72a62679a21664b25f0be450d5e1972d46fcd070348e63501ad372662cdd3978d78a45a2748d3abee1e0114a4cebe2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c964 : Box (0x800000211020000800000000000000000000, 0x200000000000000000008888280e888880000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x45b279da2dc96b1179a3394c8c18a4abe4b8c749166e616f093a53aba2dcfeb3188f64f4583dadd6b23ffca3ed30c77c6628e329dc16aa9419d7592d3bc43cd3bdc28cc68a3312c0e99bbe72eb4a992dbac8bc21a44ee0a77cb24d520a8cbaec76ae1811304171fd6db4a9d7ee416a37c232d296372df6af77af6cd2da9ce7a6dd6b4bbed0d25aea9ead99d264bd66c7d7be6cfd4236a703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c965 : Box (0x2800200011020000800000000000000000000, 0x2000000000000000000088882a0e888880000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x65d0fa9216664f6bed263a26db732f5fe5ef1ac29aa69bea9d19e48dcd10a51645e2758bc8d96614ada4591375b1e24c7f6bf426cbafde44c4dc2ddaf441e496c4fa6a13d705e25efd2ec6d822b1a44fef4435ee5cf3b6cb3ad49e25dbead1be819ed9ecf96817ed94e98a8fd931896a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c966 : Box (0x800200011022000800000000000000000000, 0x2000000000000000002088882a0e888880000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x372c5c96b9ef910290572c8b8e6f91ab631249f56db5b6bb207591bd88e59b30533c170986bc6e4654b8504688db6cf4cd905b96db649d582578f5d9759fbf95b6c9196e583f58bed40db6b93d596d5be406b9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c967 : Box (0x80800200011020000800000000000000000000, 0x2000000000000000002088882a0e88a880000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2b32370bb97691aed4eb74f561348b08e78d35fe35cfb2d534447f567425c8d54a51cbacc86277b44980776d773ecbc4eb6db1dc8bab726e93a0514a93916ddc1106b8ac8fb77f1feb9380b47ca50a837c57c34cf8e317b2f142b8d1d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c968 : Box (0x800200011020000800000000000000000000, 0x2000000000000000082088882a0e88a880000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x25a33b07e638affab4ab39b6d560ed6218ec671b3e9b9ce9a25d8fcc7a55f56e973ce8a3b236dbd494d496c7551bae13c66db49672a71fde70c6e35c6b13ea819298460d6f925a75e2c4d94ca16c93c546a481b8dc24a19ec441d3a526e119d258bbd16fd52c5d4e668cfd86241fdeaf5ccc65ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c969 : Box (0x800000011020004800000000000000000000, 0x2000000000000000000088a82a0e888880000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x12350a52e4c8f29d203dcb88dd21ac076ac733c564a945af03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c970 : Box (0x900000011020000800000000000000000000, 0x2000000000000000000088a82a0e888884000000000000000000000) :=
  ⟨k 4 6 4 5 12 0x22a1151728956b300bc72f3a92fb3448331efcde3b072647abedde95ac3c503f08ab6a6e59ac0d5267c52b2635a7aa03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c971 : Box (0x800000011020000800100000000000000000, 0x2000000000000000000188a82a0e888884000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x2d347b71c82407dce37663b3b9c7b4b9fa455b53e5acdd6be1e0371bd16d481d8f4af8af12eb71918134c6951aaab81ba5d137c8833e11a76c92f0bb1b831531a2cca8d5d472ec68d7b4ec68d607da2407a2cc6e1f65b2588fded5ab81aadb4ebd06d42e1fc95ed4ea3634d5aadbef95372c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c972 : Box (0x800000011020000800000000000000000000, 0x2000000000000000000188a82a0e888884000100000000000000000) :=
  ⟨k 4 7 4 4 13 0x1b6897abca8d4db518ea24eafcc9537e0176992df2d5c570f12dcb15b660ec68d72316c912d41e0b3c1207a2c96b11fbdab5703956ae43321b50f2a31b56bb4a9b96db4a8d423432fcc0bccc97697e60d058d2a350d6db58e546a6ae2a25b971cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c973 : Box (0x800020011020004000000000000000000000, 0x200000000000000000008888080e888880800000000000000000000) :=
  ⟨k 4 7 3 4 9 0xa3748a93b8a6cb0f0242639bee85d0f23486e4c95c50c142477e4c96e9d521bd1cb51afb539b2dc3d09a0d36e90d625cabf7b053dfa60371ba1354a9398d5a9d625cae37eae4cbdfe2b90a6c68c703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c974 : Box (0x800020051020000000000000000000000000, 0x200000000000000000008888080e888884800000000000000000000) :=
  ⟨k 4 7 3 5 13 0x994da81a98ed4e6695fe269930d36a70ab52ed2274cc9362c77b7c7192b8a18974cf1e11f4ab9530fa6634af3619ed5c0c1f592e874260b56cb635da6503a06305639b12b25af992196d5e46e1f5c01a8590ff247904e703646c97b0832084ef395e864ff0311e423a68ba600c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c975 : Box (0x800030011020000000000000000000000000, 0x200000000000000000008888084e888884800000000000000000000) :=
  ⟨k 4 5 3 5 8 0x1f28489b25cd6c972262dc69138e26c1cc6d5e2e511495b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c976 : Box (0x800020011020000080000000000000000000, 0x200000000000000000008889084e888884800000000000000000000) :=
  ⟨k 4 6 3 5 11 0x3933a8d3083921cd2917124b51b2798cd6957ab812c326341a9341b25cce0b44dc691f99f1e949781eb31b44f47ca519f995272b58b3162eff25fae1ea3506c97b3db1caac9a0dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c977 : Box (0x800020011020000000000000000000000000, 0x200000000000000000008889084e888884880000000000000000000) :=
  ⟨k 4 7 4 4 13 0x5cdb3826ce478f772b526234cef5e644fccb0dab951bdc9139812f92c5db374be6c9abb576931da58843e489e3bd6a76ce4b34ddf583d691a75582bf01f2477ee46a763689098960592d35a279515e926c148c929e6a17eae4c51a45d5e99d8d4e663e489f4341d2a10cf21d2fdf4ad9b8d93d035783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c978 : Box (0x800002011020000000000000000000000000, 0x20000000000000000000888a080e888880800000000000000000000) :=
  ⟨k 4 7 4 4 14 0x4381d569259afd633592c325520d00639faca81bc5f08ace2b64a90eb1ac568ad63aa44bf26834b9daf456ab352d15265f64d4e540fc3cf2836276a424765cf6220ed955a13b4ee37639de01d4cf838701deb492fe9c9d6fcd80e4abcebb241b51f98237e143c4c4fb563c565fea03b67a5aad6221f49f963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c979 : Box (0x800000211020000000000000000000000000, 0x20000000000000000000888a280e888880800000000000000000000) :=
  ⟨k 4 7 5 5 14 0xa36c9115af5f888f15e3673b502f0c30da9dad63ad3b2a35866c72d46b1ec90643b3eca88b3f8141603fa01a07c66cf701998b559d6034161c0da53600119d3a6cfaa4dc7238b81ac73a71058d62abdc105e9ccdf0644312f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c980 : Box (0x800000031020000000000000000000000000, 0x20000000000000000000888a2a0e888880800000000000000000000) :=
  ⟨k 4 7 3 5 14 0xa715ab078a0b9da246c0503c1e54e129fed41f82ab952e41e873b6a87307b1c48070b1dab6a6f592f6f827aad523eb8d7f2a6dae6d788d367aa037add69700e750598d16bd597ca5a51d11aed13df322c13a7511c16a4c32898ee3ca8459a9504f95b162344e44da6f97b6c47d29159159e5206bd084a6a4b2cc47aa09a1a93e2c182dc66a279d02601574230dc28c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c981 : Box (0x800000011020000000000000000000000000, 0x20000000000000000000888a2a2e888880800000000000000000000) :=
  ⟨k 4 5 4 4 12 0x1d58e4788f3b50722988b1caa9863848e0a8351b1744b5f21ebd2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c982 : Box (0x20011020000080000000000000000000, 0x200000000000000000088888080e888880000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x44d04e9e60cb1cb65cb927af1264a4fd5460a159902f329dd56fd36dac46372f921921b330883b1fe70bc78b5b255d7695731b978316e0b5ae590c142bb1744d568342623496eff63c70ac883c5f125b57b96aea96eeb472625bbb9119dad19d90fb3b9721176096a8d99d142c3751fc9084e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c983 : Box (0x6020011020000000000000000000000000, 0x200000000000000000088888080e888880080000000000000000000) :=
  ⟨k 4 6 4 4 9 0x43dec80b1b95ce9c4d52d5ed3d9b231fb8573bf525bc4daad9b4e19f2a37e5e66d415d8d20e5f66896a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c984 : Box (0x4020011022000000000000000000000000, 0x200000000000000000088a88080e888880080000000000000000000) :=
  ⟨k 4 6 3 5 13 0x2e6b779affcdcc77b0c779b34d19ae4cf04b731185d8db9ec771065e0e444d73ed96b549c334a5cd46ee4078b76d3b4e4631dc87bfcf53614866e3cced640b3738ef5938d1de18ddc8bb063⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c985 : Box (0x4020011020000000000000000000000000, 0x200000000000000000088a88080e88a880080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3969d26b9248f8581c9227d0d8ef2dd78a5ca89e8b40f5e29789b8dae3900714e1faa43fc2866a95bc73850cc67733753a67db14b79b1b5cbbeebc71a3321b93d51cc9797dadd67f6678fd86e040365b63619e031f919dee51990e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c986 : Box (0x20011020020000000000000000000000, 0x200000000000000000088c88080e888880080000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1d36c58d25e91d38c7d8d72808ed5b936cd87cd2d8567aae4c074aa35ab2bd1a95a590c4b71a67db724eed7aa5264bd23c7b98c10292f1c0decb976cb19264f40d5b53d5a27ead0bf4886896af4689e604690c96144bb660598d3a33d6d2bfe5600bf488744ef3b6c6aaa4a41a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c987 : Box (0x20011020000000000000000000000000, 0x200000000000000000088c88080e8888a0080000000000000000000) :=
  ⟨k 4 7 4 5 15 0x46d6da84ca89dc1367af6f52199d34daa3cc865a9e900f75a208f33ec9f4d13ef8c58f3126cb7f8f0c66b547ab8b99b3de8e8679902c078fd0391fdb79bd510e1ba0dcc80f468f368d4c0bb188dc5ca767f06cfa50cdab25ce5a4cbbeef318f925eeed207c7dc3711ac34c6f921eada2f7dd9668302d09b979b61bcad7bcce41f36cc0b4085c92072c81e4f410cc7735783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c988 : Box (0x11020000000000000000000000000, 0x20000000000000000008888a080e888880000000000000000000000) :=
  ⟨k 4 7 4 4 16 0x13b4c35705b25336cbe5593249b512a88e44e7fd03db74bd9341d8c143cf32a70378827c3647483b636d31d5f61f9a0dcaf55e727fe7e8193d56898976cc2c7344c1e969ccb354196a0bf494b2a5cf5441e14c4f16aa552831573f098ed8bec876c5f6594febaac72a7b102b4e78aa5540b5018dd40357aa82e79a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x40a0011020000000000000000000000000, 0x200000000000000000000000000e000000000000000000000000000) :=
  (s 147 (s 79 c0.h (s 93 c1.h (s 87 c2.h c3.h))) (s 135 (s 151 c4.h c5.h) (s 144 c6.h (s 150 (s 93 c7.h c8.h) c9.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4080011020000000000000000000000000, 0x200000000000000000000002000e000000000000000000000000000) :=
  (s 132 (s 100 c10.h (s 80 (s 103 c11.h (s 81 c12.h (s 93 c13.h c14.h))) (s 95 c15.h (s 105 c16.h (s 85 c17.h c18.h))))) (s 118 (s 138 c19.h (s 144 c20.h (s 129 c21.h (s 147 (s 105 c22.h (s 96 c23.h c24.h)) c25.h)))) (s 139 (s 135 (s 161 c26.h c27.h) (s 105 c28.h (s 100 c29.h (s 95 c30.h (s 130 c31.h c32.h))))) (s 83 (s 188 (s 129 c33.h (s 135 c34.h (s 100 c35.h (s 85 c36.h (s 130 c37.h c38.h))))) (s 174 (s 100 c39.h (s 85 c40.h (s 95 c41.h (s 130 c42.h c43.h)))) (s 129 c44.h (s 135 c45.h (s 147 c46.h c47.h))))) (s 76 (s 174 (s 150 c48.h (s 130 c49.h c50.h)) (s 150 c51.h (s 135 c52.h c53.h))) (s 100 c54.h (s 86 c55.h (s 74 c56.h c57.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x80411020000000000000000000000000, 0x200000000000000000000400000e000000000000000000000000000) :=
  (s 74 (s 87 (s 144 c58.h c59.h) (s 86 c60.h (s 95 c61.h (s 85 c62.h (s 88 c63.h c64.h))))) (s 86 (s 144 c65.h c66.h) (s 80 (s 129 c67.h (s 79 c68.h c69.h)) (s 92 (s 129 c70.h (s 137 c71.h (s 138 c72.h (s 130 c73.h c74.h)))) (s 140 (s 82 c75.h c76.h) (s 152 (s 62 c77.h c78.h) (s 122 (s 144 c79.h c80.h) c81.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0xc0011020000000000000000000000000, 0x200000000000000000000400040e000000000000000000000000000) :=
  (s 139 (s 122 c82.h (s 135 c83.h (s 86 c84.h (s 92 c85.h (s 158 c86.h c87.h))))) (s 132 c88.h (s 83 (s 129 c89.h (s 124 c90.h (s 99 c91.h c92.h))) (s 160 (s 69 c93.h (s 62 c94.h c95.h)) (s 167 (s 69 c96.h c97.h) c98.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x80011060000000000000000000000000, 0x200000000000000000000404040e000000000000000000000000000) :=
  (s 140 (s 74 (s 85 c99.h c100.h) (s 79 (s 80 c101.h c102.h) (s 69 c103.h (s 99 c104.h c105.h)))) (s 128 (s 139 c106.h (s 125 c107.h (s 132 c108.h c109.h))) (s 86 (s 80 c110.h (s 85 c111.h c112.h)) (s 80 c113.h (s 74 c114.h c115.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x80011020004000000000000000000000, 0x200000000000000000000404040e040000000000000000000000000) :=
  (s 98 (s 129 c116.h (s 124 c117.h c118.h)) (s 122 (s 139 (s 150 c119.h c120.h) (s 125 c121.h (s 141 c122.h (s 69 c123.h (s 83 c124.h c125.h))))) (s 132 c126.h (s 144 (s 69 c127.h c128.h) (s 140 c129.h c130.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x80011024000000000000000000000000, 0x200000000000000000000404040e040004000000000000000000000) :=
  (s 150 (s 99 c131.h (s 139 c132.h c133.h)) (s 158 (s 124 c134.h (s 79 c135.h (s 129 c136.h c137.h))) (s 78 (s 130 c138.h c139.h) (s 70 (s 130 c140.h (s 138 c141.h c142.h)) (s 62 c143.h (s 166 c144.h c145.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x80011020000000000000000000000000, 0x200000000000000000000404040e044004000000000000000000000) :=
  (s 122 (s 78 (s 125 c146.h (s 139 c147.h (s 83 c148.h (s 76 c149.h c150.h)))) (s 62 (s 96 c151.h (s 88 c152.h (s 84 c153.h c154.h))) (s 70 (s 139 c155.h (s 125 c156.h (s 83 c157.h (s 76 c158.h c159.h)))) (s 150 (s 82 (s 83 c160.h (s 125 c161.h c162.h)) c163.h) (s 158 c164.h (s 54 (s 166 c165.h c166.h) c167.h)))))) (s 138 (s 106 (s 140 c168.h (s 128 c169.h c170.h)) (s 82 (s 62 c171.h (s 158 (s 80 c172.h c173.h) (s 128 c174.h (s 124 c175.h (s 140 c176.h c177.h))))) c178.h)) (s 130 (s 74 (s 158 c179.h (s 140 c180.h (s 164 c181.h c182.h))) (s 62 (s 144 c183.h (s 129 c184.h c185.h)) (s 78 (s 128 c186.h (s 76 c187.h (s 80 c188.h c189.h))) (s 70 (s 144 c190.h (s 84 c191.h c192.h)) (s 82 c193.h c194.h))))) (s 150 c195.h (s 158 c196.h c197.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0xc11020000000000000000000000000, 0x200000000000000000000008000e000000000000000000000000000) :=
  (s 129 (s 100 c198.h (s 125 c199.h (s 145 c200.h c201.h))) (s 125 (s 141 c202.h (s 147 c203.h (s 153 c204.h c205.h))) (s 134 (s 145 (s 138 c206.h (s 147 c207.h c208.h)) (s 100 c209.h (s 140 c210.h c211.h))) (s 131 (s 100 c212.h (s 95 c213.h (s 145 c214.h c215.h))) (s 136 c216.h (s 133 (s 95 c217.h (s 144 c218.h (s 140 c219.h c220.h))) (s 140 c221.h c222.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x811060000000000000000000000000, 0x200000000000000000000008040e000000000000000000000000000) :=
  (s 91 (s 120 c223.h (s 95 c224.h (s 140 c225.h (s 135 c226.h c227.h)))) (s 145 (s 87 c228.h (s 95 c229.h (s 75 c230.h (s 67 c231.h c232.h)))) (s 125 (s 139 c233.h (s 141 c234.h (s 133 c235.h c236.h))) (s 95 (s 73 c237.h (s 133 c238.h c239.h)) (s 135 (s 139 c240.h (s 121 c241.h (s 133 c242.h c243.h))) (s 120 c244.h (s 140 (s 139 c245.h c246.h) (s 150 (s 75 c247.h c248.h) c249.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x4000811020000000000000000000000000, 0x200000000000000000000008040e040000000000000000000000000) :=
  (s 139 (s 135 c250.h (s 100 c251.h (s 95 c252.h (s 145 c253.h (s 140 c254.h (s 150 c255.h c256.h)))))) (s 125 (s 151 c257.h (s 145 (s 147 c258.h c259.h) (s 133 c260.h (s 157 c261.h c262.h)))) (s 132 (s 151 c263.h (s 157 c264.h c265.h)) (s 153 (s 91 (s 78 c266.h c267.h) (s 73 (s 95 c268.h c269.h) (s 145 (s 61 c270.h (s 67 c271.h c272.h)) (s 135 c273.h (s 100 c274.h (s 95 c275.h (s 75 c276.h c277.h))))))) (s 146 (s 135 c278.h (s 145 (s 86 c279.h c280.h) (s 133 c281.h (s 141 c282.h c283.h)))) (s 76 (s 181 (s 135 c284.h (s 147 c285.h c286.h)) (s 145 (s 159 c287.h c288.h) c289.h)) c290.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x811020004000000000000000000000, 0x200000000000000000000408040e040000000000000000000000000) :=
  (s 132 (s 85 (s 81 c291.h c292.h) (s 95 c293.h (s 100 c294.h (s 80 c295.h (s 125 c296.h c297.h))))) (s 125 (s 146 (s 85 c298.h c299.h) (s 114 c300.h (s 106 c301.h c302.h))) (s 139 (s 135 c303.h c304.h) (s 146 (s 135 c305.h (s 133 c306.h (s 136 c307.h c308.h))) (s 135 (s 74 c309.h (s 88 c310.h c311.h)) (s 136 c312.h (s 133 (s 150 c313.h c314.h) (s 128 c315.h (s 129 c316.h c317.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x811020000000000000000000000000, 0x200000000000000000000408040e040004000000000000000000000) :=
  (s 78 (s 122 (s 85 c318.h (s 135 c319.h c320.h)) (s 142 c321.h (s 106 c322.h (s 114 (s 140 c323.h c324.h) (s 150 c325.h c326.h))))) (s 142 (s 98 (s 135 c327.h c328.h) (s 106 (s 80 c329.h c330.h) (s 122 (s 88 c331.h c332.h) c333.h))) (s 122 (s 70 (s 85 c334.h (s 139 c335.h (s 76 c336.h (s 160 c337.h c338.h)))) (s 62 (s 135 c339.h (s 120 c340.h c341.h)) (s 150 c342.h (s 158 c343.h (s 54 c344.h c345.h))))) (s 98 (s 158 (s 85 c346.h c347.h) (s 150 (s 135 c348.h (s 81 c349.h (s 144 c350.h c351.h))) (s 70 c352.h (s 62 c353.h (s 166 c354.h c355.h))))) (s 106 (s 150 c356.h (s 158 c357.h (s 62 c358.h (s 70 c359.h c360.h)))) (s 114 (s 70 c361.h (s 62 c362.h (s 158 c363.h (s 150 c364.h c365.h)))) (s 85 c366.h (s 135 c367.h c368.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0xc000011020000000000000000000000000, 0x200000000000000000000008080e000000000000000000000000000) :=
  (s 97 (s 74 (s 75 (s 139 c369.h (s 79 c370.h c371.h)) (s 87 c372.h (s 83 (s 63 c373.h c374.h) c375.h))) (s 102 c376.h (s 88 c377.h (s 95 c378.h (s 130 c379.h (s 144 c380.h (s 151 c381.h c382.h))))))) (s 139 (s 113 c383.h (s 105 c384.h (s 117 c385.h c386.h))) (s 91 (s 153 c387.h (s 146 c388.h (s 132 c389.h (s 76 c390.h (s 83 (s 188 c391.h (s 174 c392.h c393.h)) c394.h))))) (s 145 (s 83 (s 70 c395.h (s 78 c396.h (s 74 c397.h c398.h))) (s 85 c399.h (s 87 c400.h (s 75 c401.h c402.h)))) (s 103 (s 129 c403.h (s 137 c404.h (s 153 c405.h c406.h))) (s 151 (s 85 c407.h (s 79 c408.h (s 100 c409.h (s 70 c410.h c411.h)))) (s 163 (s 85 c412.h (s 73 c413.h c414.h)) (s 157 (s 79 c415.h (s 85 c416.h c417.h)) c418.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x8000011020000004000000000000000000, 0x200000000000000000000408080e000000000000000000000000000) :=
  (s 126 (s 139 c419.h (s 146 (s 133 c420.h c421.h) (s 97 c422.h (s 79 c423.h (s 103 c424.h (s 85 c425.h (s 73 c426.h (s 133 c427.h c428.h)))))))) (s 102 c429.h (s 86 (s 146 c430.h (s 122 (s 154 c431.h c432.h) (s 114 c433.h c434.h))) (s 78 (s 122 c435.h c436.h) (s 70 (s 122 c437.h (s 130 c438.h c439.h)) (s 62 c440.h (s 54 (s 166 c441.h c442.h) c443.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x8000011060000000000000000000000000, 0x200000000000000000000408080e000000004000000000000000000) :=
  (s 129 (s 91 c444.h c445.h) (s 99 (s 121 c446.h c447.h) (s 140 c448.h (s 139 c449.h (s 79 c450.h c451.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x8000011020004000000000000000000000, 0x200000000000000000000408080e040000004000000000000000000) :=
  (s 114 (s 95 c452.h (s 137 c453.h (s 144 (s 46 c454.h c455.h) c456.h))) (s 124 (s 85 c457.h c458.h) (s 129 (s 137 c459.h (s 88 c460.h c461.h)) (s 79 (s 144 c462.h c463.h) (s 84 (s 95 c464.h (s 144 c465.h c466.h)) c467.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x8000011024000000000000000000000000, 0x200000000000000000000408080e040004004000000000000000000) :=
  (s 79 (s 130 c468.h c469.h) (s 144 (s 85 c470.h c471.h) (s 130 c472.h (s 137 (s 124 c473.h c474.h) (s 151 (s 46 c475.h (s 60 c476.h c477.h)) c478.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x8000011020000000000000000000000000, 0x200000000000000000000408080e044004004000000000000000000) :=
  (s 78 (s 122 (s 88 c479.h (s 60 c480.h (s 130 c481.h (s 137 c482.h (s 144 (s 46 c483.h c484.h) c485.h))))) (s 130 c486.h (s 114 (s 144 c487.h c488.h) c489.h))) (s 82 (s 126 (s 88 c490.h (s 130 c491.h c492.h)) (s 130 (s 146 c493.h (s 128 c494.h c495.h)) (s 122 (s 88 c496.h (s 144 c497.h (s 137 c498.h (s 151 (s 60 c499.h c500.h) c501.h)))) (s 114 c502.h c503.h)))) (s 114 (s 92 (s 79 c504.h c505.h) (s 80 c506.h (s 84 c507.h c508.h))) (s 106 (s 84 c509.h (s 88 c510.h (s 80 c511.h (s 76 c512.h c513.h)))) (s 70 (s 130 c514.h (s 122 (s 88 c515.h c516.h) c517.h)) (s 66 (s 126 (s 88 c518.h (s 92 c519.h c520.h)) (s 88 c521.h c522.h)) (s 84 c523.h c524.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x800011020800000000000000000000000, 0x200000000000000000000808080e000000000000000000000000000) :=
  (s 114 (s 79 c525.h (s 73 (s 86 c526.h (s 80 c527.h c528.h)) (s 91 c529.h (s 103 c530.h (s 67 c531.h c532.h))))) (s 99 (s 118 c533.h (s 136 c534.h (s 145 c535.h c536.h))) (s 79 (s 141 c537.h (s 117 c538.h (s 81 c539.h c540.h))) (s 84 (s 122 c541.h (s 86 c542.h (s 126 c543.h c544.h))) (s 124 (s 86 c545.h c546.h) (s 64 c547.h (s 74 (s 139 c548.h (s 144 c549.h (s 149 c550.h (s 100 c551.h c552.h)))) (s 144 c553.h (s 134 c554.h c555.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x800011020000080000000000000000000, 0x200000000000000000000808080e000800000000000000000000000) :=
  (s 130 (s 153 (s 126 c556.h (s 82 c557.h (s 60 c558.h (s 38 c559.h c560.h)))) (s 147 c561.h (s 141 (s 149 c562.h c563.h) (s 117 c564.h (s 99 c565.h c566.h))))) (s 125 (s 144 c567.h (s 141 c568.h (s 147 c569.h (s 129 c570.h (s 153 c571.h (s 117 c572.h c573.h)))))) (s 100 (s 113 c574.h (s 78 c575.h (s 134 c576.h (s 120 c577.h c578.h)))) (s 140 (s 118 c579.h (s 102 c580.h (s 134 c581.h (s 114 c582.h c583.h)))) (s 120 (s 118 c584.h (s 146 (s 86 c585.h c586.h) (s 134 c587.h (s 138 c588.h (s 122 c589.h (s 126 c590.h c591.h)))))) (s 118 c592.h c593.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x8000110a0000000000000000000000000, 0x200000000000000000000808080e000800080000000000000000000) :=
  (s 129 (s 120 c594.h (s 125 c595.h c596.h)) (s 125 (s 141 c597.h c598.h) (s 120 (s 124 c599.h (s 134 c600.h c601.h)) (s 100 c602.h (s 80 c603.h (s 140 c604.h (s 130 c605.h c606.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x800011020008000000000000000000000, 0x200000000000000000000808080e080800080000000000000000000) :=
  (s 97 (s 74 c607.h (s 78 c608.h (s 98 c609.h c610.h))) (s 91 (s 69 c611.h (s 118 c612.h (s 76 c613.h (s 78 c614.h c615.h)))) (s 67 (s 145 (s 114 c616.h (s 139 c617.h (s 134 c618.h c619.h))) (s 139 (s 105 c620.h (s 125 c621.h c622.h)) (s 133 c623.h (s 121 c624.h c625.h)))) (s 61 (s 145 (s 102 c626.h (s 144 c627.h c628.h)) (s 139 c629.h (s 151 c630.h c631.h))) (s 121 (s 88 c632.h (s 102 c633.h (s 74 c634.h (s 144 c635.h c636.h)))) (s 55 (s 145 (s 114 c637.h (s 144 c638.h (s 149 c639.h (s 134 c640.h c641.h)))) (s 133 (s 144 c642.h (s 102 c643.h (s 130 c644.h c645.h))) c646.h)) (s 139 c647.h c648.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x800011020080000000000000000000000, 0x200000000000000000000808080e080808080000000000000000000) :=
  (s 105 (s 86 (s 151 c649.h c650.h) (s 78 (s 134 c651.h c652.h) (s 82 c653.h (s 80 c654.h c655.h)))) (s 75 (s 114 c656.h (s 159 c657.h (s 69 c658.h (s 78 c659.h c660.h)))) (s 100 (s 78 c661.h c662.h) (s 80 (s 99 c663.h (s 63 c664.h c665.h)) (s 65 c666.h (s 130 c667.h (s 78 c668.h c669.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x800011020000000000000000000000000, 0x200000000000000000000808080e080888080000000000000000000) :=
  (s 99 (s 73 (s 63 (s 84 c670.h (s 88 c671.h c672.h)) c673.h) (s 55 (s 88 c674.h (s 82 c675.h c676.h)) (s 121 c677.h (s 133 c678.h c679.h)))) (s 75 (s 97 (s 159 c680.h (s 143 c681.h c682.h)) (s 89 (s 73 c683.h (s 67 (s 106 c684.h (s 133 c685.h (s 121 c686.h c687.h))) c688.h)) (s 84 (s 86 c689.h c690.h) (s 92 (s 73 c691.h (s 114 c692.h (s 134 c693.h (s 129 c694.h c695.h)))) (s 96 c696.h (s 86 (s 114 c697.h (s 69 c698.h (s 74 c699.h c700.h))) c701.h)))))) (s 83 (s 105 (s 73 c702.h c703.h) (s 100 c704.h (s 120 c705.h (s 130 c706.h (s 125 c707.h (s 80 c708.h c709.h)))))) (s 81 c710.h (s 63 c711.h c712.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x80000011020800000000000000000000000, 0x200000000000000000000888080e000000000000000000000000000) :=
  (s 125 (s 141 c713.h (s 147 c714.h (s 105 c715.h (s 159 (s 87 c716.h (s 81 c717.h c718.h)) (s 165 c719.h c720.h))))) (s 113 (s 124 c721.h (s 122 c722.h c723.h)) c724.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x80020011020000000000000000000000000, 0x200000000000000000000888080e000800000000000000000000000) :=
  (s 87 (s 102 c725.h (s 86 (s 81 c726.h (s 74 c727.h c728.h)) (s 74 (s 156 c729.h c730.h) (s 98 c731.h (s 82 (s 128 c732.h (s 122 c733.h c734.h)) (s 78 c735.h (s 70 c736.h c737.h))))))) (s 103 (s 141 c738.h (s 93 c739.h (s 129 c740.h c741.h))) (s 79 (s 93 (s 117 c742.h (s 147 c743.h c744.h)) (s 105 c745.h (s 117 c746.h (s 141 c747.h (s 129 (s 86 c748.h c749.h) (s 69 c750.h (s 81 c751.h c752.h))))))) (s 83 (s 86 c753.h (s 122 c754.h (s 98 c755.h (s 134 c756.h (s 106 c757.h (s 78 c758.h c759.h)))))) c760.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x80000011020000000000000000000000000, 0x20000000000000000000088a080e000800000000000000000000000) :=
  (s 105 (s 87 (s 121 c761.h c762.h) (s 79 (s 86 c763.h (s 134 c764.h c765.h)) (s 143 c766.h (s 107 c767.h (s 83 c768.h c769.h))))) (s 130 (s 113 (s 143 c770.h (s 79 c771.h c772.h)) (s 117 (s 134 c773.h (s 146 c774.h (s 140 (s 87 c775.h c776.h) c777.h))) (s 129 (s 122 c778.h c779.h) c780.h))) (s 100 (s 129 c781.h (s 117 c782.h (s 113 c783.h (s 121 c784.h c785.h)))) (s 140 (s 129 (s 102 c786.h (s 142 c787.h (s 114 c788.h c789.h))) (s 117 c790.h (s 102 c791.h (s 121 (s 75 c792.h c793.h) c794.h)))) (s 145 (s 70 c795.h (s 75 c796.h c797.h)) (s 150 (s 75 (s 121 c798.h c799.h) c800.h) c801.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u28 : Impossible (0x11028000000000000000000000000, 0x200000000000000000008888080e000000000000000000000000000) :=
  (s 121 (s 140 (s 151 c802.h c803.h) (s 137 (s 120 c804.h (s 85 c805.h c806.h)) (s 128 c807.h (s 122 c808.h (s 146 (s 133 c809.h c810.h) c811.h))))) (s 129 (s 151 c812.h (s 145 c813.h (s 133 c814.h (s 85 c815.h c816.h)))) (s 133 (s 113 c817.h (s 107 (s 118 c818.h c819.h) (s 118 c820.h (s 122 c821.h c822.h)))) (s 107 c823.h (s 143 c824.h (s 137 c825.h c826.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u29 : Impossible (0x11820000000000000000000000000, 0x200000000000000000008888080e008000000000000000000000000) :=
  (s 129 (s 145 (s 86 c827.h (s 134 c828.h (s 78 c829.h c830.h))) (s 130 (s 91 c831.h (s 97 c832.h (s 133 c833.h c834.h))) (s 133 c835.h (s 121 c836.h (s 103 c837.h (s 91 c838.h (s 97 c839.h c840.h))))))) (s 125 (s 124 (s 134 c841.h c842.h) (s 134 (s 103 c843.h (s 145 c844.h (s 151 c845.h (s 159 c846.h c847.h)))) (s 114 (s 145 c848.h (s 133 c849.h (s 141 c850.h c851.h))) (s 84 c852.h (s 144 (s 69 c853.h c854.h) c855.h))))) (s 133 (s 124 c856.h (s 144 c857.h (s 134 c858.h (s 149 c859.h (s 114 (s 130 c860.h c861.h) c862.h))))) (s 137 (s 124 (s 105 c863.h c864.h) (s 121 c865.h (s 126 (s 103 c866.h (s 97 c867.h c868.h)) (s 128 c869.h (s 120 (s 134 c870.h c871.h) c872.h))))) (s 140 c873.h c874.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u30 : Impossible (0x110a0000000000000000000000000, 0x200000000000000000008888080e808000000000000000000000000) :=
  (s 125 (s 129 (s 86 c875.h (s 122 c876.h (s 134 c877.h (s 140 c878.h c879.h)))) (s 134 (s 163 (s 141 c880.h c881.h) (s 155 c882.h (s 159 (s 93 c883.h c884.h) c885.h))) (s 144 c886.h (s 124 c887.h (s 84 c888.h (s 89 (s 159 c889.h (s 154 c890.h c891.h)) c892.h)))))) (s 133 (s 129 c893.h (s 147 c894.h (s 75 c895.h (s 155 c896.h c897.h)))) (s 129 (s 140 (s 86 c898.h (s 78 c899.h c900.h)) (s 130 (s 122 c901.h (s 134 c902.h (s 143 c903.h c904.h))) (s 120 c905.h (s 145 (s 122 c906.h (s 128 c907.h c908.h)) (s 100 (s 134 c909.h c910.h) c911.h))))) (s 134 (s 130 c912.h c913.h) (s 128 c914.h (s 124 c915.h c916.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u31 : Impossible (0x11020800000000000000000000000, 0x200000000000000000008888080e888000000000000000000000000) :=
  (s 133 (s 125 (s 147 c917.h c918.h) (s 105 c919.h c920.h)) (s 125 (s 147 (s 79 c921.h (s 84 c922.h (s 144 c923.h (s 114 c924.h c925.h)))) (s 151 (s 79 c926.h (s 75 c927.h (s 67 c928.h c929.h))) c930.h)) (s 117 (s 134 (s 155 c931.h c932.h) (s 128 c933.h c934.h)) (s 143 c935.h c936.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u32 : Impossible (0x11020000000000000000000000000, 0x200000000000000000008888080e888800000000000000000000000) :=
  (s 91 (s 143 (s 113 c937.h (s 129 (s 86 c938.h (s 140 c939.h (s 130 c940.h (s 120 c941.h (s 102 c942.h (s 100 c943.h c944.h)))))) c945.h)) (s 151 (s 129 (s 128 c946.h (s 122 c947.h (s 113 c948.h (s 134 (s 120 c949.h c950.h) c951.h)))) (s 117 (s 128 c952.h c953.h) c954.h)) (s 129 (s 79 c955.h (s 71 c956.h c957.h)) (s 113 c958.h (s 121 c959.h (s 128 c960.h c961.h)))))) (s 143 (s 83 (s 121 (s 129 c962.h c963.h) (s 117 c964.h (s 129 (s 145 c965.h (s 97 c966.h (s 151 c967.h c968.h))) (s 86 c969.h (s 140 c970.h (s 68 c971.h c972.h)))))) (s 125 (s 86 c973.h (s 114 c974.h (s 124 c975.h (s 79 c976.h c977.h)))) (s 121 c978.h (s 117 c979.h (s 113 c980.h c981.h))))) (s 125 (s 79 c982.h (s 134 (s 133 c983.h (s 97 c984.h c985.h)) (s 89 c986.h c987.h))) c988.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 127 (s 134 (s 125 u0 u1) (s 118 u2 (s 126 u3 (s 102 u4 (s 86 u5 (s 98 u6 u7)))))) (s 119 (s 118 u8 (s 102 u9 (s 134 u10 (s 86 u11 u12)))) (s 135 (s 134 u13 (s 74 u14 (s 102 u15 (s 86 u16 (s 98 u17 u18))))) (s 131 (s 95 u19 (s 79 u20 (s 103 u21 (s 87 u22 (s 91 u23 u24))))) (s 139 (s 95 u25 (s 125 u26 u27)) (s 99 u28 (s 107 u29 (s 103 u30 (s 95 u31 u32)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
