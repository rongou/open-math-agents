import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4`

Proves hypothesis `H4` of `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x201000000000000000000000000000
private def initB : Nat := 0x20000000000000000000000001fe880080000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
        i.val = 108 ∨ i.val = 117 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 117 (by decide)]
      exact hp1
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 117) ∨ i.val = 91 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3 | h4
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 91 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 103 (by decide)]
      exact hp4
    ·
      dsimp only at h3; subst h3
      rw [hc_ofNat 107 (by decide)]
      exact hp5
    ·
      dsimp only at h4; subst h4
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xb0b534212a2cafb335292f30572ea6a7a4a839a5aa532b83a0a2653237449d557f3179983da99f9e3389a13a9b5e694b4d998c38663c616894a35c3f6249913e9a5985646a3b819c407a765296488b425d4690587c867b434f5695978f5a806045508d88478a845493927d414c874e8251788e4a
private def palNc0 : Nat := 0xb52a35b3a62f2e39a7aa77af44a2a857323aaba42ba5a0989d33533c9979657f9e3e379f3da948833169556689613fa1943b81384940644d7b91a3965d9c429b52624568845e58859a4b597c9590477646608b8a5c8f7a504e6a434178978d4f80875a568c934c8e519288827d544a86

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
private def c0 : Box (0x14000201002800004000000000000000000, 0x20000000000000000000000001fe880080000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x3648b74d73b73a9ce45be16db62a398a41b9cd8237365afb769916667835c78f55e6bd38c0bc4f8c4280b91ca4c63ce52050b71bf8e69b6e9efb72b99ba790be709c3d1487a36da4588f7aff3e791ed33c8f7b1a962b5b691e0484c15d37d8b36736b917e933b3321dac26401117599ed3c2f07a84daecc2dbb40a01763626b98e65069d6db8ea4dda605b2ddae2422fcd7095efa48119d92ac4fb655941b35798336e116e26b77060f7eda0df0b84bb119df6c8b6db0c2cb778ac661915f9163ae398a423a4311b390afb4bed93f7b696ec188c22d917a930fde419b802e4743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x14000201002840000000000000000000000, 0x20000000000000000000000001fe880080004000000000000000000) :=
  ⟨k 5 6 2 4 13 0x5dbd9d3e00aaf7c25a10bfd8ac33beeb6dea6f4cd4199cc8b89a8a0594cd8c32ca0d3a22ed40b5ac5717b85b9db997d41a057db3115ea987f2bddf6efa53b85ca77cdd395f39c8cd9e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x14000201002800000040000000000000000, 0x20000000000000000000000001fe8800c0004000000000000000000) :=
  ⟨k 5 8 3 5 13 0x6cdf49adc6ca70f33cb13851bab2c5c758bbed1e7d4e46d9778bbed9e48be035cbad2fb747ddb65dc2d898aa910050f3bfdbad6d1e75b459a4ddaf02fb7b37a9db6c8b05b0366982d02d98b461e3a780d22f9d60b78b19a5547524669952d1b793acb3e0b78b4261dd05b3cf8fa1bd60b4a3e3535a9a1bc4c0bbee916cc21d654851d03f26f16592cf9533aec659b5a05911deb4e59c2e533333a8705b1dc89eb1a24cc4d2dd2eb34f268b08b3ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x14000201002800000000000000000000000, 0x20000000000000000000000001fe8800c0004040000000000000000) :=
  ⟨k 5 8 3 5 15 0x45759ae4f2a239e729b2459b9c52d679c487942b50f7c7ae0b91a8ca1b84def91af44dd7a765f540d63b3374dc7646d065bad79c8d7aecb89a45b2b9b3ab05be7821b3212a51ff2a5a339188d06ecd00a4ef4ca92350232cfc3d645d40ccdc7a5b2952170ae9033399a0af4e46a4d157bcb208895e0d7ad5ee55f4eebc5a542b48b70a55c6b6c328e9f08fd57cf668d3d47febcbad1f099a175a64a70d187f4e26a4d9ad26f8d997cdc77903c8af3e39a0e51b8e622ed1d486934fa7b357b82df6635b61d8d74f1689faec339dd645da1bd4c8fcdb2c2afaaf9c8ff37c6197f3115dadadbf48f68b6cb66b1445c8d93b33da70ac5f1a1cd6fb47bd0f1a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x10100201002800000000000000000000000, 0x20000000000000000000040001fe880080000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xa6db703cab9b9527bde646836e96a8824d9588a8fccd4a86c210a79d0d44bacd864ed4abe66479ce065912e63606f5e9c56e9f93473af03a598c1a9dfb4c86298beabb6eaedd0778aaf306a89b781b7513c5735a0e069df0b4877995a43e29a61b12e747a91cf739e2f75639cb3c4dccb367458e50e2b11c2a0d49eaceda1f8d93de64edc5e621b3264dd70b39e8e0eabe96a7f3e213f0dbefd982f45b536989369adb6f37cd337bb2ce3321e668b0bc4ef5a7795ee8c71434c99de3c35126b4a1b0c46e38ceb698219ad0f1381f9ad066ae16beac9dc50d8ba513c794aa5d089a444dd666e354bab74997fda45a30eb7db6df661539188d66e4189be3930bcd5b96f7b8b5b73baf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x110000201002800000000000000000000000, 0x20000000000000000000041001fe880080000000000000000000000) :=
  ⟨k 5 8 3 5 13 0xc5cb91fb3c7903acb277a2b979a466987658860cd92d5f86c0d6a6059174d6da45813939a118ad5ff922eb0c86635979bccd7acebe2c541b8a91d86f4cf3c266853811e122ac4eab727096e0f73c9a7e09dd7d9e39b37db3588d49a6608c344f1e01754eaadcf2b5f241b9d6471506eeb15d56e4cd95bd127da45f23e8735a0d33c7139d5c77695b48bacb0e190c148faaada1431a0ce280bbadf6f658fc33664952b3ce6d0e6b2cdc77b33cd7bc295664c948f559ce07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x10000201102800000000000000000000000, 0x20000000000000000001041001fe880080000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x8a27ca3179adda27cf05683791c315bc14b55a0de0b925c3736b9aeeba1aa407915a9dee3297ce17082bb61f3bda965bf481e4594c19dabae10176ac5c8b11c170bc755a079109c4bb1305a0853a9b77f0d4b06cbf3b60b98bae6b527093c88c56912d77dab4465d74368785a5f640f13bacdea52320a4d8b758224dcbf6b6be57626db416b979a25d814b7862970369bfdcd9b5cb33c3e152b081d78d5164862019c1f4348bd23b48775c39a52739a60ed56107d6b6981f796db6fb5bfb27cda8ace1fa58bd151eea6bd2e06d0d526d35d6fbe53d2e06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x10800201002800000000000000000000000, 0x20000000000000000001041001fe980080000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x32d43b16674779063734b6c8ed12165c88352650c9a1765a87521f73aca10c4799b8d393bf4b156221d291dc82a47367a584f4eb3b5c486368391a884c86108e89de64894982365b6c3bf4b05cf0903dc1dfa5af3a9ba3e99e4894905a48a758a8462c8c6ca8ccd2a5a54e202db729c75993b6e9f73aa26f4e16c1fa34b39b2d31a75e504643849973bf4f5a76b85b0c1ccb0d23c1624d18a58b91a2313fb5abcd373063174a24c966987a5b2d49a219690e6b851014fa6a1723e8c7c8605a0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x10000201002800000000000000000000000, 0x20000000000000000001049001fe980080000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x549468a5e0847f9a26b599d3a9015b34484ee919bcd03d3223a18a5491b506cc21b0f369086f0ba52cc52a5d788cbbc76ddf59218a54bb15df5ceeb76b84c4759ac8376e6962369569907a65919b5b8960865e59e9e6a0de78a4eeb2023a26ab516aad52680ebf4cd197bbd69c7fc817a34cd57061e738db419c784953f00b9a32775ccdce3d169e960c9e11eda4d6666a340590e113d494bb113361c299756f64cdf4f4ca372023fcb9e280ba5b6d8a9d651967cb078f5ad663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x800601002801000000000000000000000, 0x20000000000000000000100001fe880080000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x2f6f579628d5ad32cb52fc23d79c22e26f530ea6a1e592203e56232575da1331231f21b55f0cf982b4dc1dd5291cbd8d151409d9f654be521d883cb97266c365c2ebd7c4e8df9c0cc992748fe64ebdeb382dd2a73b4a91350b1ab2ba6cb5ef266e39da4c14f0cfb8235d71c7d93ab62dd6c8434a814c8680d42cf980c86a8d3ee85da76ffedcfdb6dba035bcd6e12d0f0a998277933618204143c9de34e4ea992032a0f750bb1de4550b820081833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x800601002c00000000000000000000000, 0x20000000000000000000100001fe880081000000000000000000000) :=
  ⟨k 5 5 2 5 8 0x112078375dae3c7e98e58193a3e8da0ca64e100e40af75fd6c81805b8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x800601002800004000000000000000000, 0x20000000000000000000100001fe880481000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x3b54f2c9b18ad5c00e9786203e24276a0319bd74a39e3b0366fb66bada77bd7d007432515b206311f7820176a45857636db7c9f5b0c9a2c771e033bce0f62b4c8e7c9f03372755f4d9e42d0afb422de6bd1f702c56e980ec6eb742a03f46b92abf50ae4781380600f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x800601002800000000000000000000000, 0x20000000000000000000100001fe880481004000000000000000000) :=
  ⟨k 5 8 3 5 13 0x25a5d2f8c7ac52740aa4066c0a9431492f72b46e93485ba659b8b4e8373ac556b1247bfa0ef6cf420638c2f97281b8175a227afabbc9df798bc19a374e103742c0b01d6d8380f6f3b59261b26297cb4483e203c66c932e2b62b060ae318fcdef7153c3ea1fa1680ba19b351a8a8d5e767c242f2b163d1d968f8464eefbcaecd8f633af268142d2ab2cad08c69df652ce46af73e4f0ef71bd6e996ee0efb1ef0b3bd2160cf8b71b07521c9dfa370be51873e4f855c9f1193453bd0be9a3455c9f11930676315e5bfc4bf30c64f46833c2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0xc00201012800000000000000000000000, 0x20000000000000000000100005fe880080000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x6d7da65dc4852fd35cbc9797093ac870a947405dacd2290ed5cbd5f35240cdc5932d9a921270b379d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0xc80201002800000000000000000000000, 0x20000000000000000000100005fe890080000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x3b6c8272da4385818671bbdf63c6d6fee6c739608cd6f0d42f190dd5ef3a10140c700583e5c970970c524b7a2b14908d132f23c7e5a5ce6a6d0ea68131db2de6b6ce264fa0d4c77bd7811f38e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x2000000000000c00201002800000000000000000000000, 0x20000000000000000000100805fe890080000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x126d536d93992ef12d86c8762b07e019b2f55b2dede1dc77d3d485c0c077b78fe34be662a00369f1bba8d43fca0ee4d16520ce180321c25cb8f146ed303b37b5f188c93a7ddc88accea327290398067a58ae171065c1955bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0xc00201002800000000000000000000000, 0x20000000020000000000100805fe890080000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x22442b4b54b9d10c32442392eb691e2701db77072a83391ac4278aeab2dba09fb2c119d636cc0ba9a15c8f028573b73c7a5aa5b6c8d36e96f4d990db74b7ad27eaf5c4f56e6d4f0bd5d205d556f4096d8422d7a5a0a78fdae1936a785e902ea8ab226df3e83534db85d86e76f9eb43cc550fd409ddec8777b49be595e781fec9976e393b59bcb2032ca387a9804da9e10ad5efd926de07c9405922bbbdb2d9bc00ff68fa5d92c3643b9da35641521ad4a4460cf99ccd34deb72803b5a51ae8879d3a66b7480c0bf5af5cbe475359e536e319980c4777d739d2d715661550e53d7bd39d132cfcbd2d968065b0345cbb2d6e3a41980d99b6d03917a35cbe20302dd275eb59b9108e53e5cd643ecdc769688cc998d8aeab76759b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x400800201002c00000000000000000000000, 0x20000000000000000000104005fe880080000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x32f9eebc7a8d82f44ef2159c23de5b16eb65edb5a7eb3a55c59c384b899a2cdd2ccc09ded21f8b24fda733586030da498437b7eef535861b76f5291b73c659d3b0f236193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x400800201002800000000000000000000000, 0x20000000000000000000104005fe880480000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xc373235d9179bcac85f678ba9b93719d031b8ca0a5b5c878561878d4bb24e906bd633556ad3ab157bc0b92eaab7aa35b2f5bb3a5ae5c99a6d16e54c875b71d27e345310cd9a577984957849571648dc955b286459cd77dd0cff336679827a315916b66fc4ec871e13c66ac5ed5e742bf1317821e25ef91799087c6d1638fab0c90e4be4f9ccb83073e7da91d56e976f638131f854961b3f2db391de2c53b1786da3833708586d6661b685edcafc056d36b4c368b10f66037948b1c6d9b2de10099538595b1475dab73cbd1eab4a261b50f66364a98337add612d4ef33cc58ea4214a8cc067b404c5305c59b4e463340bda7c6b336853badab4ca66c3afd6c88f2347958af95ff5d9ff775826ea51f3e4173bf43d709e6fa2a6f9654c53ba7caec603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x880201002800000000000000000000000, 0x20000000000000000004104005fe880080000000000000000000000) :=
  ⟨k 5 8 2 4 12 0xb6fa8d52f77f1a9751ae726f204e6a43f2e4be4e8f212f35c20f95926bc625d46913a76b9802d99536fff84a20871be3f291a2d13f875aefbade6da99e64b71b17a5fa814d79627af84a1702e6859e574d170ff601bb8db1a3f24526fa9e4397b92746b5d311bd63b6a6bd792d469530599b64a9c459966ccada05833d2fd41bd6de636d3ee14eeb88cb3a391ba5e5759d070f6d30262dfa6337b97bd3e6bcd56e9e9b7b99e44f9d8f9bd63b4b6e333aa1ca47698c8729f2e4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x800201002800000000000000000000000, 0x20000000000000000004104805fe880080000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x429e4790f1ee4e6654b4f8fe70f1ee48497709522a62ce978f724953391c2dc7edbb958299e6c9a5ec47ce97afb22216e97e8cad36822cda6334123fa9db95019c54a4efb50608eb37958215dd205e20454cf20dcf254ff9a6dada04baf15b8154da0ccf375dc6eccd44b810a9d66cf980d53e00689080cb8c18d98ee0dc0f71b0c85ea9aecc5b0e66a91af15bd4238cc84bb1672906ee00f09ddae362c72c3c654f4b65acb25933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x400201022800000000000000000000000, 0x20000000000000000000108001fe880080000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x376f9c05b0ebaedfc8566b7c4d72cdb217b0ccf2cd763ccdbff55ef8e7a99668bde8580cd68060c435d5680827ea0b40ec04361590c09b6594d993781359b7cbd911fc673617c9d91501625e0f4ef23a32cf5db648dedf013150a2380d03f87ac9fa8ce59f0c322b6761f9823defb4eb21f27808e4b6ca17e39825bbc2b6dba5fabf5e74fc90ec47301ead163cd54efa9a073a68bc00e2a4df8496d93bc493588c564f4cf9d85d75360b9289efb6600645d9ac866a6a77ddfe344c9f34778558e26ad3d04630ef0a1230d06e3712064eb2a0181743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x601022800000000000000000000000, 0x2000000000000000000010c001fe880080000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x4354fb4817c4b09aa1c12a6812ef1dac286a5baa9ec12a066cdd2b953cc5d6ab4362c46d2a57b5e2270a23c58ff78f96f05e6b757596413da02f458ef20cb24511e9f887fb2b42697b91e23caef7ae979af574c598e5840d36cd70985b37f7344b0e8675da952363a582e3cb0cf5a1639653bc973a6eba181603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x201022800000000000000000000000, 0x2000000000000000000010c005fe880080000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x4dbc12f0ca97a9aa7c9cf9a18bfdb89d5c6fb98b42bdd321a43579dd10877887ad168ebdc84241ee614ba649dc2e442755a75bd67cc52477a0a0b744f61bcaca3b9409f3d489ce9ebcc9f74c9d17982f5dd6c912e3cc5a75d0e46038261994d53473edda794ba72b8390f0677990ea359ad82684d368f133430ae1b4d8dd32a23775366c365b037e66688e635eb652a7e355a47e52a799429180d49f4d32e24c3cec534e4652cdb3728430c967deb74964599035f61d3a1b250ac6031cd9e542b43367a319b652ce1a840ae1409f1d76a3716feb65cb2c71d5685472dbe4b2cc0980c926cd2b81fe7f215c49e26f9a3794df7fdbb4c8684a34084ecc35108913993966e35c689c074b94f190d49ea9b215ebc2cb047c34ae1ce1377c72745e023d4d92289c0fe180f321e8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x4000000601002800000000000000000000000, 0x20000000000000000000108001fe8a0080000000000000000000000) :=
  ⟨k 5 7 4 5 11 0x106c3437536ea5828f3802c0fe81f038fb185a2d51a04a5b2d16e4bd5ef842dd0ba180d36db1d5c78471a67a281a6cd062744cc2c008f169f0ef5671d008d8678828603750259616b59678a8a383fd3bd556980cb277b90c86cd36c1d36f0c0b0b42e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x4000000201012800000000000000000000000, 0x20000000000000000000108005fe8a0080000000000000000000000) :=
  ⟨k 5 7 3 4 12 0xd531e1b3e73087c2476b01ae0d9c3cdf954f8ae8bf2f960fcc9c88fb3278a7a6959ad62f101d50f3521a0cd63977d8f185a93ccc939fce0b7ce34ea398ae8bf2db260b32350b0915c8f1a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x4000400201002800000000000000000000000, 0x20000000000000000000108005fe8b0080000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1d9ea0bd26d10d3d4d97709d5c4db2218a81d99ca7cfa5e6df3c281d9988c09a6dabed9625ca5db890d40a1aad1af843de8016081dd79959b550034da6e15dec0eaa7834dc203e36c6fab4b0dff3e66aa00320577b550161b1a643bda4dbc04a80ae8c276914f9c077c6e6a9f388eeb9182d30936ffe23fbdd0d007e9b2f29bae487baa4098a72f180ae07b1439a0ac569680d3d99f647bd002dc60cff284b3ca954abc86b6d9dde2592aa79bd66f3387bb316ee13269a69023bac09aa68bc6f8d06733acdc207a2ee2d494e45701cc566f53eb44755fcdd9aab37039aad303b8cfc775d0e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x4400000201002800000000000000000000000, 0x2000000000000000000010c005fe8b0080000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x169151ce4d9e7e7d1f9664680715c2cf3cbce194af528780dc72a94193ccf3cfa3520ed84ebd003718643274f4ecc75aeff9fcbda8aca9e6416d9605b358d76eb24d03663cf3f977fd25fd1723f17821b859b12be53629301a8dcefd0379b3330b7c6a5eaea8d619dac09dcf6abb2da2e8404c79df746f3615f136f69d7a00b164d3d1094301c8eb6c0df1b4340ca9604c794199637c6d0170c9b14b0c9b28723adbe7a1278a78accd461dfe33650e2ba2cc694deaec8c6b337a5a77ce54f56d33fcd10f00fb56349204f4e39acedd7b4fc74c918334b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x4000010201002800000000000000000000000, 0x2000000000000000000410c005fe8b0080000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x1390dbdcf9bc4d99ba3f5b0b74c0846038db34027a6cccdaacee79ee805d4343b5999d6a344e299264217ce193a21859937a6d42a9e04a0ccf4bf1bb43436664574af53924af9319b54f0bb1b2575e27cbc0cdaae240a018f30cf77a64ed0af29f1953eca1069ecdaef650a179f3f6bd2dbfb403661d3302cc3690774602eb52c5ba792a79ff9eb740f7b40fdcf48103eaf9c01d635ccff6d505bea454c59eae9fe68fe9600eeba1c8f33e781a14f0f55bae04ccda0acedda79789bafc6a58a70f366a8bf7fbe9c499ae9d13e59d7e385b7535d0e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x4000000201002800000000000000000000000, 0x2000000000000000000410c105fe8b0080000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x2936dddc045e5b5c7994bfc9b3e7f8c32039cdd70a25fe299866d3b25e9895a67c00eeb91a2556ef380f351bc02804cf99e6723cc0fb4eb79b0dba813c5a030af1c9f269d729f8f703ed4e6ea98252953e8853ff6013f1992838f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x80000000201002800010000000000000000000, 0x20000000000000000040108001fe8a0080000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x7e46a0beed465bef3c420cce1b792cc3ae55e7b16a5ce6efa5eef99aaa667cccd5133f4897d5a2775e169b42fcc901a60b64b3e20d36fb11935ecb8e6c81a562b0b77893cf827997bceb93543beefc4893f2e7377e8f0bf482d8249f3443b1489714bd7c93aeeb41dcda5badef463ed1c9b30af2de6bd683ae43fcd6fe8703bdb244a05c6aeb94cd2848df2b2eef8262bd7abbfcbd35bfa1c0df690fc96f905ce86aeb41ba60e436ef826c5e97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x80000000201002800000000000000000000000, 0x20000000000000000040108001fe8a0080010000000000000000000) :=
  ⟨k 5 8 4 5 13 0x19243f8e56fd4b86d0c2dd6affcc9017c99ad064364bcf350319a044bf0f858a09badb01bdb1c3a76c5da8dc09d0b1a2d23811d2d8044ad069b50f03067c9bbcd6bf3d533e10d659b3f1316791183d5282785b56782cd69addacd903accae101759c3c686dc99c04ac57ad9f2e8f64bb576813b2a102c689d702ed9b2d2b41c0d2da75dce96689bdd41374fabdfe5e8bbf0b94d9ef790df2ec0a733cceebbc9d7b221e276870395bbfca696541b341d6ef92b4c15ddafe5dcc49e172994f134daf599781e97c93afede53a7bed93eeb76e9674c09d9366b7f5bd6afe5c0a1a0fc6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x604000201002800000000000000000000000, 0x20000000000000000840108001fe8a0080000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x3264e0c02d27e48bf35c265bd9109b4d19ad40671595dbada71bb40ce2909f0eb6837703ce16114fbd08eac6660372b95d1658a9de4af7669058cb6cb74442c97bb1de6775d9694fe69d9c4d46fb35d9f11ebb1ee9196d96f0854dc60379b866d364c36d8eee9d17651969b2de10a9ea43254deb74e5715c26d3ee132f5de70f06f7474f96d0ff275e6919f8da91813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x204000201002800000000000000000000000, 0x20000000000000000844108001fe8a0080000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x15b54f15e5ee7430ca2dee6337fb853027f9625600dcbfc5104794ada2dc698c28e90c1bac6919fa956977690809981a7960828cfca5b8e509d0e4639a392f9ea7f0db7fe5e46604e2b1529fa107285f52e429de97291614feb681742775c255d368dfa5da713b5ec0f3cac198e68f89da01311af595a6dbae2b751e42cca5878bf845aad7a6662ced3fdfbbd66da0530278b54ff1c8f0bfc82dc3d97819cb7e9aec25db40ae24dee84c4ca77bbb339be5d08cdeeb067f9fef231e78b43685366e4a142572f55f93a6ccc19fa9d19bf871b259375f891cd013b9a47e2dc2dee89f26cb747e04e5355a102988d7123c709acff8d1a77405b4d9ae8683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x200400201002800000000000000000000000, 0x20000000000000000840148001fe8a0080000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x10a0dfcbe5e96ff906e0f948c79bed91e7e256ba1a265879064835baea879a393d8af132304e688ee5925e259375240ce410c09a56d94db35ba816998226d726e902024209c96eb35f0db64edc0ec963ce8017f90250aac1996609422bb182d3ae05cc34d7da04b27a5ce77b8f702497342372751f352405df6cdf438adb334ebe7c555586e47e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x200000201002800000000000000000000000, 0x2000000000000000084014c001fe8a0080000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x6cd8f3d564ac5d66b449e116df2bbea6b891eb74a5e9705f098ba5f3f4fc2266d78b4989368885e504cce4344b86d62d4ba514dde799ae8b4e9c13fc86dc1fb17433183c792a973af3f4f7586d62d4b91ba99c95894ff2e2ba2c79390dac5d1ef45b47237af6d8eda704c47a43f1ad85b152bf3d2e968fc28ac1d1e4fb74fa18d2e498c5c8fc6435c92a4fdee79593073e5c7804bacf8c5878e7d6ff1d00996d2157d42f75ce4abce4c733ba52c97b69a95497474c09c8c169d7eaf9a14c9805dc745a572abb6164797d465ed426040669945a4702785b12562347ba2dc2027a9c4c65e87d97a8206d1532626e871586dd2a3ed48fc703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x4000201002800000000000000000000000, 0x20000000000000000842108001fe8a0080000000000000000000000) :=
  ⟨k 5 8 3 4 12 0x765b305ceb83e0ebd96cdc3c498b3948b259a96cb6d32484e78a7b2d164e4fbd8427858f319b598082e36335f9a4d5beb32ceb6d979023fcf97cab782cb301de64156baccb32c88c5f7dcd182566b23db72771d7e0672bf2e4ec936cb4a7e35b5a725e0dc2e8729a5b8da5da4d87cd86de7ff9f377971bf9b59bd3f06aedc0f893f99f3827d9523e4a54f69b43fe77901b5db94ff3e2e8becf6532996a7855dbacdaada3ff39489de87b9abdf2ce09a0d26c13abbacb381813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x201002800000000000000000000000, 0x20000000000000000842148001fe8a0080000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x14a89658bc2a3fcb53ea6a9ec798f3235c9bbedbbb49a7210d469308f25f13660be12f77daac2668347942e988e0bb1c28f70db437582496c40b47b8af7ca050d8682744ef4e15eb524002763419e50e4370ba536612974a6487a9e1f535074b64c3d05d3a5a3c99f660604d2b9cab775026a783a7e812f94b10ba7b1704ed21b449ccda3d49ced53e83add7a5e16fb7e6de61af8404c7faecf3e450d07e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x880201000c00200000000000000000000, 0x20000000000000000000000001fe882080000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x28500bcfe48c94d3cd53c73b65da985cd3ddabdc9fa4bbbdbccecb0defab05a23bf54eeb44c0639f1de40e39f1de6f1688e354bc75dbd1e0766fd6755c776bde6cc69a62a68ca6e076bb7a26fae70b66fd63b3966bb467f3c85aecd5324bcf2fa85e8016633cbab5363c052897c2e0b2ce02c95350cc263cd92e73e39481f440c0b6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x880201000c00000000000000000000000, 0x20000000000000000000000001fe882080200000000000000000000) :=
  ⟨k 5 8 4 5 13 0x4494ecdabcd4694e8efa356f025e60cf66c2579927e73d4e468dd199f36cb91f58fcbda999725dd6506deeedb11d7691385b8591f4cbcd014cb8300bc5c1aed7bf6b051240d09af374af73c913b2e81f8288bdd098a4a7ebb7c2f35db644380bc2e39f56f35b26915dd65799e72a39dce2183d78335e6b2c90ec7fa4d536479bd5f9216af26b15a4ffb202fe690db22f381a13d5baaecee7f1cf27cd41b3ccc69de84fc69df1cc0ba1ca89734e0fd56e0fc9779b579b174b1dec73cd0678b8301d8f5e6a1381eb33da0dcf38384e07a6ab7cba9216bb78fd52473918e4195dd25d8175709e2c33b9cbe01cc94b419e8dd6cbe264e0c018920bc2c8ba5a54896a7a722ea348b3dac7828321b03eaf12443b63b8576600d07906df1fac0c19a249f85d1d5c8e5642f7e1bb7c822ef68900401c92efabc1ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x2800601000c00000000000000000000000, 0x20000000000000000000000801fe882080000000000000000000000) :=
  ⟨k 5 7 3 5 13 0xab2d1acd29dc0945c1a2f42c99af165462c11bdcbd1759a47810dea38b12682959685365a397205322d06af72251a4464dd70be4d9c605e05acd395dc80e8ca32daa791d9efa4da614ef365eb68533529b54c0944d8bc711e6e43aa180c72b7d9739b5409a44b63fb23777b68044003348ffca6d736e64740b6a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x2800201010c00000000000000000000000, 0x20000000000000000000000805fe882080000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x2739b5061983b4d83f9c420d8abb61b58fa6727c50dbe1077b64ec5c7335abf56af6aee3a52aed5c14f99d2f3d53e37305aee179d016c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x12800201000c00000000000000000000000, 0x20000000000000000000000805fe892080000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x13bcf225cfb9d716cb44877f8f038d12053031f4de94491cd6b99bb35197188fdafc5ccd8e791d84dfec8f71a0785047a301acd22d60b729b546a65b512a7746ceb1a8bccaa66a25a981675b8daaf074cddfe7b89369b6769634498b3018e745bf85acf8c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x2800201000c00000000000000000000000, 0x20000000000000000000100805fe892080000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x2d8db8c0702d9596c981f077b44bbbf5d5a9b0fc6a364f521bcd78f1bd8b0cc0c8fbe735f2d0699e25adb32911c770646737060311a179d08d018ff56b61ce7289c9ca9649a6f45cd222cb856c582434c3e35ae37dc8effb63bf1056a403b2ea00cb153361f339db65d02fee799a725850971c8ad53eef093f186d5aca20dc6c905366894dd6b62fd72729146dc7d19c5d2e8c06efd6a5579ff6a0e7327d11c6d86c06c325d8b3c4869ab8019178bcdc5b9b6d13b8bed90d16734e96b70f6a95f6d46c73a85991614f10af0800aedcc06c7166c77ea6e6542ccd41963ffe6ccd526a2c01c5c0c56e3e45abfc859e2d16eccf1355c4803949170620d866acdd685685339b25e323409314ff05903f48b7f4ff3becb4c3f1953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x800201000c00080000000000000000000, 0x20000000000000000000020801fe882080000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x129f76261b4a9604715a00898b315aea379b74732d6c5803dac36a709a9ac7a91dfaf4e8996d9ee47d571699dae61866344ba251686418675c2bf30e35a65b8e31aaae68953e8fac34e26f28776736dbfac9ca13720b33da27d632d61b5301ce73b12eba0d77e9d7b309719724b731cb8d8b6dae046634811186b5a8e5493d7d532bf3298cd69a2caa60351c0e116f3c720ed22ef4d4c5493a44ec989cf6a2d1c81d67342bf1fa6dbe45e968570b473ad867348bbd09d84b2dbaa701b9c21b6598f58b365abc2db95c866aa77ae7980de6c291699ebce888c9b4d30cf5e82299371ad683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x800201000c00000000000000000000000, 0x20000000000000000000020801fe882080080000000000000000000) :=
  ⟨k 5 8 3 5 14 0x6da881ce694eef7a470fea2d4d09f575b6bb950fb8d1ae001ccd3ac8b475bce68755a8de6c2af7eacd40f95c41161b685568334f5f546434d37ca218a91f4382f92c3927deb254eafd02341a214fc5c2f8fcbd20a14e04d7660357933f2f4a1d478e470cd0b371e03a957be78d9913419155f4dca6c36b6d5f5cd96f99f31a51de6f901455e4ccf6c2dd7eae0b3270e0c16084ec1cf59d190f2c9b39402961a8f6a12e7d105df30513b0f221bd35ce4411f900d31e4c314f8da982cd7ca654d66d93c1cdf2cd26422502105d6dc3a8c6b2542ed48e31f4a24d81ed42f414690e0ba5af5e5284cc3041ad6dcc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x80201000c04000000000000000000000, 0x20000000000000000000008001fe882080000000000000000000000) :=
  ⟨k 5 8 2 4 14 0x424dd3532625ae76b8b0ebcd05759d3512c28e6a17b26c90a6c79ad176b5c4b790a3c1aacf56e3eab672fcd468b95ed7acdd68fa231ee359be56d60b6efdbc4bf5ba69b3425c6b0dbb5d12e4aa732ce4b0ace6def7afa2753466ed7ca193a5d674ab4c4992997a5a2cc96db8b0cbc91d3bbec9f6594debcabc659dd6a331ae6e3f25f6f44cb2668be39a04ca91c2f6a498245d930d9465e744e46bbf6cbed310fa0d7ad9bd5b324493cad46f533248a3b5b4c3f4bfcda146e4b84ead7bc49d5e5637bac94639b224b5e614d17d646f3318fdbffdd4cd11c7355ebf3245eb2810712cd4603c5125ef0902d588b4484a25d28902b31a273559eb5681bb8c4bdac942b92856885ea0437f3966f3436d911723ade885490dd215d69ce4061649d1a41efc0ddd7d5ded31e41b7037fc667e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x2000201000c04000000000000000000000, 0x20000000000000000000008801fe882080000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2112f00e6b85bd11ad59aa34acb26d35e6987c8b71e956604f599cd26ea04bc01bc782b4098aadd6aeb62dae8939c38b44d484e490af2fd768e6ad763409dd703c72becf3832a69f7186538ccc794159e205c792a0cf18654b0ac72395e6e37037e75ad870a05c7908f2828ef6e2d1f641ac082580db2f74b7b0e0b65addddfa05b6d021e013abc4866eb1a2894f33c9a3450f4e7299e60b71a013eae39ea8239bba1a280db6786dbe6504117737a84bf0acdcd36f57fcddfa47ea92fd96c9146dcc0b79c8e4682da2e232005c7899fcd0e9409853c8ee47429dcda621470586718a0a689314abf2f6376824167acff2a7c56679cb9aa729accea989079a37d87ff994cddef6986449d0e8939a2f590a7f9c6604d8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x601000c04000000000000000000000, 0x20000000000000000000028801fe882080000000000000000000000) :=
  ⟨k 5 6 2 4 10 0xc56231a204f1ae95bbad6ea65d8ea159ea79365d28de5589fdb7690bb0ea13a65c6acd39ca9811b13686acff2a7b2da1cf755aa0699575b47bfdb68eb49260d1c283581603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x10000201000c04000000000000000000000, 0x20000000000000000000028805fe882080000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xabb445d31b4b5d2857ab79bb9add734301ce4cfe16fe5b003384fa82b55e0358972a14b449bbc48491e2942659e53e2e736cf1e2d66315be319b77c26e30f6d947bbae2d1a7acf29b8d06e233600dd600935bb4d9e290cdd66031ac0b6513d48cf0b48aa89377b119fc4aeb3e27f9be6159275ba706b91bc41af0df24f09967430ca96032ac6bb9ce9a84d1a99364f319c03f09c0672de954f4ca7301d59cdc0f9b1c849d6607c2b1e5dfaac59cdd2e391c856f4b8e5091ceef62326bceac1e2eefd5adc74b6effa5adbbc1999744eb36666374d4d42f55acd39b598d5e7172a06ff932fd5a311849934633361ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x201000c04000000000000000000000, 0x20000000000000000000128805fe882080000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x7369586adc9bae40afceb344f0abbc9204c3daf57ce191af6a061919bc4d5680e9673cdc6b12c732a158e76b99ba81c08145340e3415ccf66b2cb08b656608aac7362cd06882676b55673ccc730d6885625dad2499c2b55ac00634cab9521d417d6745834018173b42f1c811098e4c501e4f3a9bfdd66981fdb5311a4cd769d2db8114f21dd78e626a339660ed63c0dac31a6ace8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x14080201000c00000000000000000000000, 0x20000000000000000000008001fe882084000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x6674eccccdf7ce69c8bb24ca6793c9b3426d389a24dd242ffe61906534b714fce6cd3d388c8b21ac99a7e374f9453beac32f7da6ec91eac83c9355a45d583cc568e83ccb4dc3daad1e7b4cc56d317f90935e6b149cdc3dbbf60296535a60cf536df23efbf87555bd4c4f08c8b6b1dfb87a9067236b3084e6cbcdbbf68eeaa5cd61ef46197be7bcd68744f54c2f79b6668c6bb489ef20894d3e166d7245f87662bd2143584bb966e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x16000201000c00000000000000000000000, 0x20000000000000000000008801fe882084000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x3d7d78b1305ed3f58e2660bca739d6e79daf0079d061d67a87b08e66864450c11e7a36516e1483f13e33dba771b95d87acd1683a5cf3fcf06dfee69e260f6e6154319a14e9b03aaf895eedc566a817b4c79833653c8520b046b47c7891da579d1c9ef1c6e8d80902b59c2af7cc816299a6155946490f2234e373cc917fa844eaa86081eccf4d70e80f665531e723fca774242546582ce9cd05b94d5a59629c2ee57c5b73381a54e682df86d97acc103d98147240dae29c9f850498f3e1abdfd249f5a02d59040ef24fc505a2e362b53834e86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x14000201000c02000000000000000000000, 0x20000000000000000000028801fe882084000000000000000000000) :=
  ⟨k 5 7 3 4 11 0x1965d6729138cd61c772dec92731e67930d051dd161d0d76a37524b3e284332dc16b0f59ca53b82c73603ce36aad03fc114b351b05b0a1c4d8e0a7c16de6e5bb08183387584368723612439b8231e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x14000201000c00000000000000000000000, 0x20000000000000000000028801fe882086000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x42cb2a91683301a4796373a3c2c9c8f1bfc296390bc2f11fd439d658d1e60cd1e2eabbb799af78e64403569b730ca9f47751e6e3ccc36fff6f0837e2f2cc3335bc8e74374903513ad4b3c50c32ddcc4731e6d4cf68283355a608b906e71dfd23bf3a23c887b47fecb433b4c6a6985033456cc9239eaa1d098f1b9fcde5be16ae368f85ac5db8e861973b6d85c75573b422966b3c42567fc6dcfcd5a9d53d662cc0b45a5b71bdee727450972e5788d93e641995fe4d96c1c0af3addefbae5c19ddec172e246ee05e4e59dbf4838d63ef32989059eb3b7ec2659dcdcaf3371beb3b9a6cf698ad03d998368bbceeb3166e37c73376b90d42703456e6375a473a18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x4010000201000c02000000000000000000000, 0x20000000000000000000048001fe882084000000000000000000000) :=
  ⟨k 5 7 3 5 15 0xfceb0cb910ce478af25a2e0a84eb2a5c72d6d779a337ea318b3fca138939acb665b6599e4ce3cd168635d415955326b574f46f55f321927f241968b78e6279e7d375dd7f866325bbfc6535c975f33c4ddaeab59bbf655398b7c2d66d0fd375f8e401e60cdc698b1b84e05cf596b77b0fe5059db14b19bace822a50a631e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x4010000201000c00000000000000000000000, 0x20000000000000000000048001fe882086000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1cd0cb572a6834cfb47cd16a8db261b34c8990c24716b1506edca38654bb5b579ed32e4346af22357949f33a918ed6e6259562a7ca224bbf4871319badda9b8d16eb01998d9583c70a994f926431a4cb7df10a8d43e6495adb98a9f1a6df73eedcea68332ac69c2c704f1e7a41beb31c8b781c5c261325f59f122db6e93359f1106c8a38034cb8813e9175a033708b25c980df59f15733e65346ba64d173b8e778b99306799d622d52d16863c719d619556e6b58174b4bc5e38603686337298af48fea89bc91addf2c37ead4f287b62690fd4b6e57ebb586f29d5ca80b0676fd6a0e45b8f2b98640b719d649b3f5b8f36bf03e6db539eaddc19e35af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x10100201000c02000000000000000000000, 0x20000000000000000040048001fe882084000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x8fb445269a9c31c70e6a2cd345bae82f820abf53a7e4ff287103ce46a046f2cea6d0d55554bb2a5049a62b6b44674c59c299c79d2f1f437196d1c99e385596d72ec414678e1258bab460b3fcf0822927259e5f472631e62bdcbfb14b7a1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x10100201000c00000000000000000000000, 0x20000000000000000040048001fe882086000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x1d3555bb8d3248372ac528114ab0502ea68cd15fdb7122db61bfcc0e2ea46a6059e4ab066b94505beda99905a39b2df6889ed4c0b719d6ea99d2e2c4c8aed7a1bb3752ac69bbf6dbb7ba682dce941b99ede9a47aa066eb57c8cab12c8683790d5c56782cadc27bddaead5eb768b571a0b38e0963347845dea7343118164354b0ac63a45c8b16ebcfe2089149dddb98d305468871816b5b4d93e65c677baf52d77914f538e53231275b75759a940f0b79bc51dc92bdca7477eaeb693663eeb76c0c48b4d1373f8e5172ca9645ecd14d6ede6d17ee20523d54d2017cd5736a6d342f13daa2302f0ab68dfcf2bce076b638d5c4b0662b44f837aa59eccb2a59662c8972c8566371c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x10000201100c00000000000000000000000, 0x20000000000000000040049001fe882084000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x2642f12ec81e45b5f5429f062d140f73c81268bd96e799f25138e067b40f2206f05f0b32278550e0c5f65cf2049d2b7206b8e0744d33991ae24ac71caa66eb066fceb2278f1bba65c4805b678f369aad13c682b50bd1239850b302d13596202e96f17422d1b9fe6f2c5f50d83c91f0cc6b9825d02bd6d13ad712389971aad1a6636ab5a016b9e1e16d3ed96f0352d3377851bbdd7cc892940d39ae66bb9d38efd77ecd3b233b6dd5bbc19ed605ae76b8ed62c69a2ddeaa17a104aef06704e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x10000201000d00000000000000000000000, 0x20000000000000000040049001fe982084000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x46ddbcf32ce55bbcacb1c6c5ca81e25848b76f1a6e624df6ab04f79b678f00b069636af2eb82779d8dbb4d9bf05660cc96d6b9cf6b822c5ba698b725b2c4b41b2c1a68340b6e66305564a6b8bcc2d155be1033554129c2db9a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x10000201000c00000000000000000000000, 0x20000000000000000040049001fe982184000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x6bb0c7206f119bf6d5e775a26bbcb00f2266314e8d7d9bed6aed3318bd67c97beb225aad02cce836588c95f4e16ea6d1624c9375eb371ae44f24a17e3e24cf6690e56e65d999ed3201663248d7fb86346b40da2c4982d33ed317acdb9ca44ff9967e97daccbac94948f64c81eb324eab74e679c8c799664919a27f2479ab34e7f933ed4aa10c4b37a6b36e79ccc6cb3f3040cdb96dda5a2dcc992cb37a7536a68e6b72f3bbeb22dc4f022260ce72c505dc759ac897c1b988fb32902e5979daa7eec5bed81bcd56fc46e6fb4ea468ba7962a81ee33cc8f54cedcf0bd3c314f57ba1acb36998e0c5f676bdad02dcfaadcc4988fb2e782fabc4c6ef51168ceea6f1771c8826c59acb276857037a7ace06c140f5baeaddb9c8756ee3475bbe084b81b8588cb689f84f4d39d13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x80201000c00010000000000000000000, 0x20000000000000000000108001fe882084000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x2f3a34a9799a702f9b64a82303b8d13f8c16569759d132ccd755c26aa5b889d405f174aa7eb1cfe5bbf6afb35c69c2b53853cf93020d769b6dc591cfab4db29b6f843a734bcd97bb76bd12875b77bed316e3f18974b4b4b4a23ce6b3a268dde37aada2185262f8b85ac7f968036851d636a9790def134369893c68aa6cf3ea20c586d14d1381f8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x80000000201000c00010000000000000000000, 0x20000000000000000000108801fe882084000000000000000000000) :=
  ⟨k 5 8 2 5 12 0x10dd60d79aecc260ed366d27726e3dd021d3738705ca95763d9be6ddbd8ab2dcc99f0c2d949bb3054abe3726ecc63ca7838aac6f4cf2d39a0fb24c1c8b7b289a758518c76e1e638b02fb2e3b205e2053360f80c4f4d66c1eb370b11d131add576a0e1d129262aa0fab2ac5fa57f5e8347bf34fcf33524cf33ec2a75cdc785828e7b235c99e4f9282d98a68615828d6dce12e7eca01af769d0d75ce0fc68637e9c24d36e30ac0b9cb152e46ae67b60ecc43eae1654c83ba42a61e75d57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x200000201000c00010000000000000000000, 0x20000000000000000800108801fe882084000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x4bd02f43c21d968b8da2dd01fa2ad09768b5d98b3267a7ce33679b5c0747418164b1b408a8066046f8d98c078ea077544f8d19a6d03e534188df383acc998d386ef1a028cf495604c79adc86a97a91e5e48fd392f40b8f1c784fc8171e5575ce53136f994408b94817a1559570bd51f59391e60580e1798342bc722cf52e073b65ca9ccfee342ac09dc74411772f0d7163d63dd2bdb83fba1f8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x201000c00010000000000000000000, 0x20000000000000000802108801fe882084000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x392ddcab8cd3afa9b2d4fd60f219af79df1af399a2dc86a95e407e009a2071e75cf0b0c8df08e6d987ed600c0b55abb6ab5a3728eaa2de8f52c3205d0ea985361d745c2c29138522d685582ed564a9bbf68fb9a8301b731a60b45ace277ee77e2321d609ed2105e8da3a6489904180c0bacdbe21943beb30b6a98d048033e2a4e9a6957e5c334a141200f1aa3ac59eb30cc294fd097fbd2d4ceb3e70f116feb5e83fb25e9a7f096594d1de9500e742ce6994df494eca6cd3fee7b50986789c75cdc6eb703d16d41205a6adf195604c524bdbcf95f57814d36e38a1dcd83f0c4b378157bcd3a38eb992f6080edcf46d57400702c79e16c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x80201000c00200000000000000000000, 0x20000000000000000000108001fe882084010000000000000000000) :=
  ⟨k 5 8 3 5 13 0x2e652e913ad0b315a27a201734634706b16aba28bdad66391cd71d94b5d9bce59d6da22968d86d10c7b535e39c89ec9b7d2e8ddb85b5eb35cfe76b79a2296ad68331967524432fb4cb2a5964cb986a276344ba071b83f0acc74b35fabe4951ebaaafaf36cb066ccdafc704258a456bb259d2cd60d5ae51bbdaf5e0b7ba32ce4bc652dfdaf5dcd2cfe9f0b8054d9803866b8f016bb779d9a13ae54fa2097a3adb7b6b8ec11cb3f1853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x2000201000c00200000000000000000000, 0x20000000000000000000108801fe882084010000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3f3c7ae7bb8334e8d7702fc580f5841de3e96b7347b5e30c809ae199a2f0098f066aed2a605bde98f4c722dc7371fa181dc6f8f470e904fb34d6775d9aebdd12af5cc09ca576af302a1aa479f179b6a83cb8eef7a181e0b0a6b9da12f05c7d2d563370da4cd39de69b9e78b41a07e8cf3b5eb34db79f1fe8b74b3641b74f570e8d36ed60ae599bd1538fdad024d078c4b20ef8f20cc16f39db54de6e66ef792b9815970b67af795b0cb7ecd01e52b9caab32da158b381a74a97a153fcb579a62df06d97acc336fdb9a54566b3579540554ae61956e7534c59d90962a69fbbd02eb6836cd3e486db2d19516e27c26447a4d35e6b9ccea936f32145e7e3ccf1653f9c851b2ebce39b14ddfe7daeb981354852eb94d3a5775633381bb78f00058f359aadc0a86c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x201000c00200000000000000000000, 0x20000000000000000000128801fe882084010000000000000000000) :=
  ⟨k 5 8 4 5 15 0x323df583368f95ca0f3b1a2df59b0f168f35815aa40b8a7ce14c3205d8739f3b11977490aefd300bf102829dad139077ead0eb15666c3a2e09d9c6d1a71e636a8f55025041ca78f0db4ce8ff541e640f05853ccf9e4deb7b45a304bb46bd16a5c2d0db77f72e2ddf9ae4737434dae5fce010f59d76f0434a2c7982dd66c35660a3360b03f8d602dfee63880e335dfa34fc7b547baa0c2bacd16afa7c6010e3cd14149903a18cdd66c302cf303539a3b582d03c4e0b599f1ec5c0dbae05034f688f33c79937a33361ca98656ee9ce8f804cc66931bba7782e068cd118ab37025af03bb7c930e52334cbb370da2dc99b730da4dd98acd39a0dd549f90052c5c90ab0e068108d3af34a0adc0869e65ab8118f03266db409dbd3761b5d97cb9c8b7b2a063aa41f8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x201000c00000000000000000000000, 0x20000000000000000000108001fe882084210000000000000000000) :=
  ⟨k 5 8 4 5 15 0x32bf77aa1e7855ba73552bf4695e3c9a50566aa05f9f6869b4d42f54add33419b98f43b53638ead4d978e04a06059ab325921a60305a25037d44b225b6d368f349acd59ae4c92344e353a1ad2abc73408f7a0ab4772fc9751a7b4fc6291e626860302d07a35ebf2c79276b0263cd6eefd9561f16db47b8cd7a40deaf79a6d1eec33dba387583c02e1e2c06caa42def69d2b8adf03a619e8ab0275b74fc54339bb5ea84bf1e179bdc203f8ff20dafce4a028de2e4403f8f69b6de81e493f2cd59acf92a378b8d00b9618d8b77e928119e6aebf281b582b4830db072da07e84530d9c967ec5a34db4d171b2ded8fcd050bdb0741fccf2efd9222ddfaacfab0b698dee978bf1c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x800201014800000000000000000000000, 0x20000000000000000000000001fe882480000000000000000000000) :=
  ⟨k 5 6 3 5 9 0xcb6488f0216b6d92e26d7661b419da724f381957aa25d072cab8e4bbdeeaf1792c873981ace099cda65a64f55b289cd4d585736576755c970d9facf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x80201014800000000000000000000000, 0x20000000000000000000008001fe882480000000000000000000000) :=
  ⟨k 5 6 2 3 10 0x111251146c2b73564e6c7813ede61c60364f206cd648c4bbde91e8932e726e90e8a6b5cc1c49acc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x2000201014800000000000000000000000, 0x20000000000000000000008801fe882480000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x19940c507127a4d9b7d126d62e946be55625ec43414f06db6d5598355b78cd5daedc09f56e39cd5e412f9cf8e724139f6df3a70ebd648c4b3502e191672b3402e3ca0acd723de83730af33e7dab50a7a60b27eb0499ac5e6bebd4cd32b3c1ced661d62a8bd5c8939766dcf1a7286c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x201014800000000000000000000000, 0x20000000000000000000028801fe882480000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x658e15178ff42f718acab0c28154aca9cf684b0cb1c294f59ac712e2b2ae26b1dce2a6744f57f913f6b1e60d599af9d9539eaed7ca9dc93e9a38530fc6c545a913d849dd5c66cd33ade8a48d9b5ab3950a36da3f9d872be70ad97cf444bb5897699da77e0e562b56655c0fd67223ccc91d79c65c48f9c34d9122b24cac0d66fd32248fd227a77f0c76cc8db2f25755dbaaab13e4655acd31c342f8ae7323f1a14c78be450c78dcd06efd1513c93d58e4eb8b187aa77ed7741238fd4eb8f3d68f3638c32b9dacebc1d2d11b5c3afa9a1f532248c9baadcf9eb2381b835c8f7a015ce47b85fe7d66dce1758036968f9da2ac329a15f8faba531a30368bdaf07ea88cff56b99d10e4691373cface46558d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x4201010802000000000000000000000, 0x20000000000000000000000001fe886480000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x24d0ec8370ad1c206ee593760e6d81bc148f56e1f8394f6600370adc9122307eacc91d65ceea6bc31e6d1b7600560cf1c3f829384c8ead5b23ab0b3159d121e6d66be3c181689a8969b5cf098ad86b360e0ded54985643badd58fd952f004beca052f0405e831cdbb7fd02f430f1a293ec88c4b91c2dd241f6fd5dad4e07840ddcb04ddf406bfa71eae440c7fa75c0bd0c2f066cd975267a62977582dc6e48b14a34cbf813c538d488c13e8fe3a0173c9972afabc1d166a35fb6b324f0306e1fd139b7483217d7ed48c1eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x4201010800080000000000000000000, 0x20000000000000000000000001fe886482000000000000000000000) :=
  ⟨k 5 8 2 5 12 0x85a51af8372d1b07837523d1e8130cf4d6789b13e9a2148e37a6a654c928ac4f32444219ba548e324c29921419b13fcc33248d1d2cce86a9371d734cb4d36f07a0627c4cf9a3052913e167b6802cdf0bb270b47bf64877d44324b4de3a0e16f881dc768e3c661130bbafb203686c31c3e8f94e8b8ac1cbc852d565bd23d51167b487e5b6ab27e96e9274d06645d7334e1f57ae7088b8ac14158f036db878aa2f89dada3b107981c615d0d63c28566badd032c30d9bd777ed0c1c0c926b5790627eae3c2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x2004201010800000000000000000000000, 0x20000000000000000000000001fe886482080000000000000000000) :=
  ⟨k 5 8 2 5 13 0xac91dbb8cda0d5c0855f368173e7f9a28ad86ead5c0855dd6af8adcbcda47d57a458e966ec44791c09d734cd06e615ba7550bca3535d2e6b5ced6cbe14766e4c1b59180d115ce132776764eab7539ac359d6638e4c86c4fd6cbb92899733235266348b2bd0d6a655e0bacb978db559b207eb75ab45d2d4da14cd9bd6e301b75d17aa46bdc33addb9d2dd7f4c8ebb8574a47a25c9034db2bcd22de9c5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x4201010800000000000000000000000, 0x20000000000000000000020001fe886482080000000000000000000) :=
  ⟨k 5 8 3 5 13 0xe5ac89f02285d0ba2d15cbf52e42b21c387b572d16268d105755a2c5e1c1a6d72cd9b2b57e2f6b83f6a27341a0942e1c19b3d5bca1f8207accb690fc2b1839f6259a178d757eacdd8b8990eb3ab05ab030678006c1427040e468c775221ff108ebb489c5755c30936fa0d930582c116d810443f4e63b429c6e4ed69a45ba9273b5ae3a2e569aa7781eb36e625e6d73f5707cb80d9eae5faa85e0d676b55419a2c8c2f21ccd0a34ccd2ae7c0abacd7284a159f1c990fa695f402ff38ed4e7acdb98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x201010806000000000000000000000, 0x20000000000000000000000041fe886480000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x1d9ebf16fe7ab910311a27d062c66e6706d165b6438bacc9d66865b66ba67ababdd68bc2d39e2bedc262c33f4bbd4f99dae06fb50bc17636cd85ce2c1329acdccdb71e0b14775a937db418b3186714c72aa782bbec955c942da38123ba91ad4666cdb26c24812c69cc2fd6eba63754e745b0e135df849d066c217b5c8f513a9d66d1679ebe440c66d140daf970b61eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x80201010804000000000000000000000, 0x20000000000000000000000041fe886482000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x224962fcf9b64ec7b13ac95fe5d88472db43318365a0f5db63fc219c930cead8bb1c24459cf39412293f506fdde440e6bc406bd685c87ed23e178cb6bf72dbb4fdd8b31d168b14ada6fb4c7d8cd9ccd751bfc093951591b5ef9e2f8ebde6b64db157b583381eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x2000201010804000000000000000000000, 0x20000000000000000000000841fe886482000000000000000000000) :=
  ⟨k 5 7 4 4 12 0x248275636256d118af37aff1e53ba52759a1a796e50dda69b6eb60cd5685329af395baca01faadce79ccd0cdd72381faaf78a0a953be288fb24da1df1574ed5b9cf3b5bbfcec4d61b1492361daa77cdb24c4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x201010804080000000000000000000, 0x20000000000000000000020841fe886482000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x2e752d40ad5fa62b2a158331cc8f3b641bdd6d794e07ebb4499539a6352c5899d64906f15a8cd7cfb477850d3d51145b0d559363621def35abc5705d0d7ae497aec5e0ba26386607434c78a1fa45ba9d73d52207acc6b4609abc5e0b6882bd54686359b18b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x201010804000000000000000000000, 0x20000000000000000000020841fe886482080000000000000000000) :=
  ⟨k 5 8 3 4 16 0xa1ac1888f4362f6c8d705d0d23c0d46a778a51a15d16191becfd672b4b666dd390158d385ba92a1b6072c41a21c940e16aa0b4497abf38e46f6a18e8bc5956380d39a59b9542e45f3cae8b11bc7019c0f59bac3c4d67078262311b3a58247abacc026eb082478bf8eebf54eee4c86aad5f8b8a85f48ef5d790eed789dadd2771939d166be74dac4f54c76b76baad36b1f07b3c34d44c792da82ce6dbf679c863a8e1e240d36b166ce19e4853b1f07ba442917de16e703d6625ca8af9cc7576b554eb650ae8bb5a779a9de15e365a0a46321a239e0c33bd961960099b3c5f531e3d6634cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0xa01010800000000000000000000000, 0x20000000000000000000000041fe886484000000000000000000000) :=
  ⟨k 5 4 3 3 6 0x1950f9ce1ec7627e7a2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x4000000201010800000000000000000000000, 0x20000000000000000000000049fe886484000000000000000000000) :=
  ⟨k 5 8 3 5 17 0xb95cf6df56677caaf16bd087395ca17eacddfbf6d7a6436e625b6d1a7e926cfdc48accc69adb9a45ec136df986449f2c248bd00e6f4c0b59ad962ef4f0b9506f759e4dbb65079913f3207c500d72f874b3de8663c5cb91e8a172861b7724ada2ee8ab6c8b75664a34d39db75e8ea63b1dad23cdecb48e89f702556cb48f3ccab65a37fd723c283335a2302d89da92682736261705fafd08feb4abf10288e0a155f6bc42189655e65cf1487e6646cb4d843f0a3532ff4f15cb9b3cf7cc8709bac7247f25e266b60b11ab3f4e3769b4306cb9b24ac78af5c86c5f46f521d0f11e302f32cb4d843ba1a64b94560549f7585a93f5ae720277a29c136f24e78af1cade19b468579aab34e72b6c6796266a9dd8985c16b943e11cf90caf7594d031e285ab3a1b7dd9985bab9c16db08605a0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x601010800000000000000000000000, 0x20000000000000000040000049fe886484000000000000000000000) :=
  ⟨k 5 8 3 5 11 0xe5a84dbdc6b16e35d4af155ee44c4868859b371aa5db44f889e4b41f2b9fc395ac598de6ab7c243e88f373834b670c04e9744d56db66b3da879b3e5904312d398af2cad01e65e842392e13479aba02dd66f82e276cdd016a35e8cbde70f1ef4132bdd04df04c4614cc6fa50b7db7b5067c11896e3b1b26084a1ddc09f396b50b02e46d31c86b5c93cda68cd6a5972276ae46af6302c0689eeba0cdcacbe1755a26e6889ac550f7484dd0c98aa17d911b9321c2ed743e9689dad43e893ce94fb8d52b5302cd9b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x40000201010800000000000000000000000, 0x2000000000000000004000004dfe886484000000000000000000000) :=
  ⟨k 5 6 3 5 11 0x1395dac5c28c7aa6b70b99f573364659b398dae1415668599b3f8a675efb42f31b8df6d10b26cf1a8f15d86189d0d91a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x400201010800000000000000000000000, 0x2000000000000000004040004dfe886484000000000000000000000) :=
  ⟨k 5 8 4 4 17 0x8a773562e9cb2603408d95b6db68d8e62ddeae36c5ef4c86d906ee0e6b1342ec6d99a0bd898bd7b64c643f19276f7ee6b64d8682428dbfd59b75f9b5e6446ef77e056f4ec60950a36395d8db7566dd91f8ff357db1fad6daf4c89fa4afb7e8b3466034d4ab21e30b24accb3758a1302c79b0d7a1f158235cbcd3f70ae86ea6b5ebc9704cc6ebdc2cbf3125ed4285b63b2c27a60362acbdedf085c8fd3677da15e2d82e04f5e4b31b13119e72356e13c31fbc242f7164fd5cf8481bbc311ccaf09cbdc6d67966784232c9036612178af4ec70a2795f0aacf0a189cc12a25691d1844c295aa2bb72b656a16ac8e7d5966afa3ce09f9a198fc67993db3351cd89aac548ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x201010800000000000000000000000, 0x2000000000000000004040404dfe886484000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x139baa3e006419bed13fce353b44ff3d8eae06b70282947c10c6e307522c56f3c84b70ab1e0e494598f28989cc70af4f4f4cd1e6ef1e7043608ec635d855571df3cae0c20ee6639f5e59ca18c47e351e28224d9689d4e636274344e3523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x100000601000806000000000000000000000, 0x20000000000000000000000001fe892480000000000000000000000) :=
  ⟨k 5 6 3 5 11 0x648e70a0bf678684d80e609a341caf1804ee6b9286857372829d6d5180ce6b8a22526da084d8496d370aafaa5b2e1e04cf2c3883ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x601000806000000000000000000000, 0x20000000000000000001000001fe892480000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x199a275b66d936e7983dac97c3fcc92975dd93cd8c543426e3601b7749979145dd747865e9925880a7536ebf6dde84826d9e18f1b34436ec5431618c16a8c261a2df8e04ead0bc227aa29f637d58b027410ba66828e8b7ca1750ab546933669cc12145c81739a05d72a5c942659a13baeb9390723c96693bac605350f582548794b99809f5e39a50269b719826eb3a68cc730973cb0e9788c457ae41d35cfd77ab485350231cedd24bed06a42f212f581743c3eded2bd694b3cb77be29c2943edb55c798242bb16660278580d369b1571807b521fa6d427d5a3339abc4601c5688021bc0ed4e7943ccbcd556a73cb4ded155394ceeb54bab53fc8d3a2c136f449c4ce0dc6fb4a18100785b0c72d350ba77326637a935d56a16aad5e7884c64568ce940b8f13b9af50a92bc2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x10000601000802000000000000000000000, 0x20000000000000000000000001fe892484000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1d945abe1f437519b430b52ce6bdfa5cf24353e7285c72e41662b679f0cc75dd31b42de58cb64879e668b8b369434e6cb55f96bd108e77fdda6167360eab64b9162bb5c58c3eda4711f656b4ccb352fb30a559ab97bec4765c3cb72d774c1690ca066c951a43119e45756dcce7386df391c8dc3d18e3ea70983c933ae860305944373700c3a239299f8beca9f0b46f1e50c0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x4000000601000802000000000000000000000, 0x20000000000000000000100001fe892484000000000000000000000) :=
  ⟨k 5 8 3 5 17 0xb4dd67e1b74e21080d7548b3a5a45ca81bd8d06e6c3ac76dd277b2ec042755f9467d75254d22642a9a9da469c8f869d78af8709ba66529abd14091d2de3b578ac09acdbbff28c212370b91a6a99e63cf121c8169a622c9dc016b35c98b3c48bedcb5bc7624bd9680c0ba2adb0f0f8fb5bc1c80381b53a1fa52f30d5d32e3b1da95ea9738b319b2755a57f978af8679b9e9b3c4d1787dc699f0b570d4f8bc4550773429b4c069ca18281e4fca422b85faee35a1e62a85236ffb34c103f57eda07c6f4524edb6e350bb1723e5bcf55b7e9924eebb9198b0648dbeef1e856dbe1b7598b11c5604f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x601000802000000000000000000000, 0x20000000000000000040100001fe892484000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x146f6d72e059d7beefd7a5c252627056b9a6a783f5c875d766d3e3d9c990d1274331a20f3c4d688e3cdd70b85df89ca6335f3c5d0f44574567371b4ce5804c66f0d73437ca66ebe716b69e6419a0b669cc95018ca6fd74dbd4e4e234af42c94668150cf6d1cf6967cc854faad99d62373244c9539758d770bd4951e6a0a24912dd605d0c19a57cb993cf1313eda50106d1ca743427636b6a140de68176cfb6fa4e885d19e26ef4509f1c89a24ebc2db5221570ca9a2f1d080ba1a270b0668c100bbed02caf43e0b56b940ee0a45f5bc0b84c0ed9c8dd1a57e17d7a211709b6fbe6fbe72098135a0a6f580dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x2800601000800080000000000000000000, 0x20000000000000000000000001fe892482000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x6076cea207ac24382b50bb8d6a7d5af31feade458e6191b8dd5abb0f8b047215d09a25059cf6f53177fd15b659458c15a62d79c734707b63f72f64a585735b1cf16a899b55ee774322dc6dc7438a54371e27944b7e363b910fedcb1225fc48fef69e2506c301ccd2a0d1d59715ba62c8ca9039344936c1eb15d722c400e66f10cd5201b0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x2000000000800601000800080000000000000000000, 0x20000000000000000000020001fe892482000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x1e68ad18c17a569932ba47fb223b0e1555ebb16a4761ad6bcedbb1dc8e735eb367d5dcdb141d7d96ddbdc2cc6f39b04e26d911ee6d8a11cd6b8a5e6dccb33b606634187cd96b0c8e59b1b0300c4f5f8d65c1fcadaddfb31e50c47a8af38b7501d8dc72c55a4bf4ce6af7e2c7fbcdef74d796266c979d0f97afb27aeddea6f5f83b4e85fc78740ce2887bb6f302959d3d6e9a00b03efd350631ba56183be9a7dc975cf70766cfa69f71da4bb55a7df077c5993e26eaca475da85ad085e75348b1901914e485c4cd6e3fe0909725e6337d95c1db2cea6e0ef1685ef8980cd418e565e1963659929f79183ac3e64cb69f731b74d6bf523a12d3930e122336644eb6a025057af009789c96db3267378126c982db7dc988c8fb1dd876384b95cd8ef79167358240644eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x880601000800080000000000000000000, 0x20000000000020000000020001fe892482000000000000000000000) :=
  ⟨k 5 7 2 4 11 0x14b62ebbd791e831f03b6a17b1d934542fe4cf69f753e128b273e373adb75c18bce073596f578458b4f91cc67a0af79af1bd5f49f2137aee6d57404314eb95ad42ffcb9b54c5507ccd56d67fb9b4d1a8321dd0ec7b00f885ec603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x800601000800080000000000000000000, 0x20000000000020000000020801fe892482000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x735c3e5d6c9e45ef1cc73dde191d77612e4cf9b8f8b8573e2bc0eea484e6b84dd10fcbe8d60edbb4c4aedbb0c62c76c6dc6763dbdd912830c97c6ed33ee3423a565a6703e7935f2a57bbba6b59b3f9b3370faec9afc26b36113258bdc823d2dce5cf9d8eab05a552b267dcea13e47252e0fc569d2175e735bd7796565c667378bd72956b4263b6ab9ac89da58857c9d91963bb2c0ca775d62f4935d6d2cca447b2adee372643064fa7ba44d73c19bd108e6f4d5ac0459a789d8f5c77962e58f580d23d080a0b74f437345d221019e0617350bc5a0b63b7190c076b58f4b57bf12db71dd1363a396df1db8cc8b70358b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x4000000601000800080000000000000000000, 0x20000000000000000000008001fe892482000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x62d2a3e165d74f49e8b51b10ad45a631ae1bac3741b40c66cc97abcc1d618ef3e2d0d20d54869cd521e18d470a57a4c7c355419a78ea46a6b1ce191c35221aadc7d35c14889b6d79a3798cbea0f691ce12e47484d56db771d0c062cc154f60d86a85df2bdd69e4cebf8d45a43a699ad731666b2cecb878b719381c6bada49a62575b64f0ccd9da48ee589d6216a72e485a0e86d4c552f55a25192b163b6ef53f81b3c51ef6315bf93a5a1e7c10757dc6e81480634da6ccd756a715ce5696da9875c262fa3b57c6a8ebe2f16a0b0c77b52c7cbcbb4416ff42773d1675b5002e0eb9ad4dc7931ff9a5cba1e2508a580dd4789923ec8d4ada34019adbafb9fe52fb0835af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x601020800080000000000000000000, 0x20000000000000000040008001fe892482000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x352c9bbedb9572c03e26dbcb2c75345807b135ae4d88b54e639a44d958c4b54af799ab9ee763dbbff224a2b8df72e982b7a11f31dec12e3bdc82f4574f94f98d355b75e0b8d31f080c59cd36db271ae6c967eb34e55e635c89d38742b6f2c36655e38e66d9f90698b2cb52d5696606a782db2ed49269b35d8ce689c19240b508c598f0faa79b3c4c9e6dd2b5592e3bfc6c96be264f112eeb6f97acdddc2975d4dcac12320ea1799bdcd462dc6f938977db7bbdd7db646695a20f88772b5034bcceb1ee9def4337ab83372d46af3bb8cd2ac973a6468580d56c9e97e266ac6095a64cb0a875a100d0743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x80000000601000800080000000000000000000, 0x20000000000000000040008001fe8b2482000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x7dafb7094b6cc278f1127c1c371a295af5bbada65fa9c7e0b6d9ed11a8c1324a1066385aa72e0b35bad5f57bf773e41386cfc2d040da71aad87cc699f68eb64ddf2504f96c9101af076304b673364e477fd32f6455c3b9713ca6d37cb9869a4dbccc9dc19335c5a988e2b257290e3b35bf05b277b6db586f29d4f1ea1cfa0d5a664cd2233ad06d05555367233e6959ad55badc8e4ab67da718ed519ad5273e16094bcd9de69b8d1ad51b920d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x10000601000800080000000000000000000, 0x20000000000000000840008001fe8b2482000000000000000000000) :=
  ⟨k 5 7 2 5 15 0x23dc6be14d428d761ab42ce1a2d1a296634cf1f3408f79a25a047aa726d4d32ab497c9b93c2ec68c90b78eeab5c3270bb5b93ae9a46db7fb6da47716dbccedffedb616db4699166a87a21ae6a47a8935db8d4e59b8d16e34c2d39d26723f6d9c62365b54ca15439a6da6d66d6ba1ccda3853b373f420b31a29603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x601000800080000000000000000000, 0x20000000000000000840108001fe8b2482000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x3b5487897fe6ab4ef99beea0b90ec7d962e2db38c1c93768627d1f100d46a8dbae0bfe4abd3107673638d82e2c01b13a8f30b5af868b18f15a95a23451b8b64b23eaf26b82785636cc17755ee2cde6ad7a38f30b7a01da56b976bb278603fdb943bf2bbc755a180d46ad634f16c8e3e652f1e50da9a8db3b72db0f752c2c145a45986ca4203f2dd72ab1c13427831daa5c71dbc7318e5a69b361a24926ae34e1a56f3626d1cabfaf25d09f6c972a1a9134cf05e66a6a54ee66b79b2aa1e8ed6ad7bce9c53b4e8675bcdfa2af01667b5ab9edb6e34ef3c4fa136dd459d4ec983764833d1afc4226b49660b48b06788b08876ad6f580c16f1c16a1793e8697e23423e1245c16ad3966f3508145ac0683b55a4ca9213750a69782db2eeaa44582ad63942639d2f47aa200a603c2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x80601000800010000000000000000000, 0x20000000000000000000000001fe892482080000000000000000000) :=
  ⟨k 5 8 3 5 16 0x12b466d90968beb835a54d2c96669a2d818970ce2d4badb44c3b1f39bdab4d0827d6dc1f0cc73953c4f9b70f21418f99ac447c0f8b626436890de26b978054abf108c1ca09719d605e743c4dd3043704f1f9b4db61ce86916e006e5e8423a1ae1324bbba3268ba101711836c9d117d5bd79974873b9b6dabb955d08a19de5c6c479b7422eadc6e508f32999a61ce191305b7bdaafc49b7ab627a9da0d1c6ab5898314a131705b45e4b0623c2e95eb8862f808603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x6000601000800010000000000000000000, 0x20000000000000000000000801fe892482080000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1d586ad9228d66f50868ef50b61fa47ff7798ec4d56ba8f1477b58982d739061b2b16458b36daeae34cd063b2b13ba791d04d93a2714911755d96168ea3da75ddccd45c09ba8d70369a0961f2db2f639468b3aae436c7f6465bbded352d9500f3adb43adac5a2b9ec1880985365bb4b1b45d8bf4b0c5255cdb107a4e22446c543b6ebab131371ac30261cf96ba957a9a1b99bd48fed6fdd7d1e8aba1b419733783979df365bae92fe795ca1af79d0ab027418b1cd05ee3b88f4357b88dd47874c0baa78f3ab6e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x2000601000800010000000000000000000, 0x20000000000000000000040801fe892482080000000000000000000) :=
  ⟨k 5 8 3 4 12 0x42044cd7132eccaac31df6aede8ed4dc6c0457bf92b9ae42855b8d9e6e37b981361dc742bb2b5331ac113e41e586d95a9c566913fd365cd344d8675e268f36625876b8385ac7db6ebf13c574b4c4b02695a6572c405c7983b5a2fc4a3fce5641e90e6f9c521d560c4b249a479d03bdd62b61a73adbcb84026d4cda75835dd6a31635d2820acb94ec6b532a6d3729822b3ab2643416c9892383727558ac3c582b9321b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x2000000601000800010080000000000000000, 0x20000000000000000000020801fe892482080000000000000000000) :=
  ⟨k 5 7 3 5 13 0x15172c004cd225f0bdede5c99d139e6586f972c005cd225f0a54bc0bb0fd9de50b79a447c3a7bd0999e2a5f67758a90d4b1531ba48fc5c1a2d5f6e3ac5e0ee68730267b483fc305caf6c6dbdcdb6877810cdc6d1ea3d4e0e878b808603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x601000800010080000000000000000, 0x20000000000000000020020801fe892482080000000000000000000) :=
  ⟨k 5 8 4 5 14 0x12cd3062f1e134319bd7c21cc0ec4c7bb7bfea867ad17014b5e6eabde39c281e46bdfdb486c98564cd3bddf9109d0df2f1cd79b6d9611e46cb06fe5bae771c72645ead2dc85e17d9a6df6e33b54fb179de43bfe73372ac5d8b71b2cc8ba1b87f6f1ceacd9a6d325de4360e39ff505c26c590eab255a72b95c08346ca1ae5faaabd6a8d992eed2e943f2b8bc6ec966cb5aaf97af4dab4ed6ab25dfa53bed7f4b0c7b7c345a8b787f9abcd934c7b053ccb055abdc526ccc639d6223e8c1f9b74e70962be3d711a2ab0e7695eeea379d273b4a1792c5410e70f566cc1ba676da9cc6f3a21d560c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x601000800010000000000000000000, 0x20000000000000000000020801fe892482080080000000000000000) :=
  ⟨k 5 8 3 5 13 0xcbab74f9ce199e1908b711b65d00e2733daa5da4c0895bd5c96b368fa1ad5e162ee3fca7311cd79b72b8f334f8349cd66bd44d7a32213627c5e0d557a7434c717a911a1dd8988e868df8334a564345f5b7ce54a99f7ccb1d41d6d345b8cd3ac4b1cdf724bd68d17bad9719900278b6dd76c26f9a254ce9c63cd66d970215744eba19cd7aba2009b6ec009d5f5c6a8e8603c5bae2922e554be0bb5e6917f952f850be6b35872cd74acc2ed0e223ce82918ca78b47bf1e9460f995385b9b7581870d56ae719ea5cba180db98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x601000804000000000000000000000, 0x20000000000000000000000001fe892482090000000000000000000) :=
  ⟨k 5 7 4 5 11 0x10bd734c05e6bd0f5ab565c2d5272e0f500d89a0d05b2782d01f560b70bb68317988db9dac2d4563e94a36f58c76d3364a36d91fdb73eae09da9d192199902e6b4eb65a6c55aa069a2dab73c2c070420ee67eb966c6b11824a6dc0b9d713ccc13e9af7bd093a0ce480324e1581afabfcaa409098aec69b6284bb5bfca30baacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x601001800000000000000000000000, 0x20000000000000000000000001fe892486090000000000000000000) :=
  ⟨k 5 5 3 4 10 0x74a25e981fd44b09eba574357be1fea55a5efb50167ef8f4da5500ceb7dbd7cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x601000800000000000000000000000, 0x20000000000000000000000001fe893486090000000000000000000) :=
  ⟨k 5 8 4 5 16 0x14f6af302eeadcc6ba2aa6866013a9621017ccd0c698a967c3825956436bb92eb5b3787054a375347f73cc16cd5003984183d3607d7e2401b32ae09c2d75b0831e68945ee033248974adb69930f7dbe4da82775f235019b17898188d13ba68126df20cdf301ef22413bcf53cd4015c8f0e08cf6f5713e446dcdf2440cf0b01b4d63ed30321b07c3d112dc992762818235b80c23d36c0f0b84c54130190e544e4152d5ca3a808b8e4139ad18bc86be5e9fd019a2ece162f13b0d300ccabaaed30119e66cd8988d0e21238bdc4e81f2bdc1baacf103731a78bd1dc0723c380de868e7f6a2b15040f9406fe98ad7982dce7992c5ef9038335ef77d1481c59b73ee7859eda1b4594e1275f1e2b44ff691f8ac70b60f99c4dee722f7364f3848d3a1b6ddaf234190365b8414d4b01956a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x10400201000802000000000000000000000, 0x20000000000000000000000005fe892480000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x109dea461a57b0d2bfc98b1a6d9e3b8f3e1415646d34f820d4eb6190f4bbdc7db40af7ad488b20ebe09904ebc76b5c18c0b1cee07f29b40de41dea4aaeeb75315368f6336725e915ecf31662713e1a9ea99c59c736da05eb48e6b2ccac466af59e4f22bbcded9693b8ea675d0df32c64c9e86d964a137e47382603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x4000400201000802000000000000000000000, 0x20000000000000000000100005fe892480000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x5baab40b8950bfd91e36e4b7564aac8fadc422125aa552e3ec81e2b31b6b21c7d3a3d8c473a07027c0e6d0d52943cf0b42cd6e94b5c1262b7efdce666aa34db77346bc7330190c47cb137b6db7c3359b2a6a9acffd7f4957ccf36fe5d843ce1a6e2bedb134d36e3edaebf5eb366980fdb5d6b3624e47b4a973fc49c124dd03d8fa68586508876aedc6fa44ca9ed40fcb15a698a87368e2b48f1e64b41a9e4dde7f794dd625c56337535c0270a69914a9d0dc641d54a73cb55bcf50112f4e980d36a51892d0bd1a6de48c9c8d49a6d551e68b437502e46d5ed9a2e27f90cd1743a9a9cb060d9aa8160b497e99a3bb334fc4d2a60372fd3234072352b306340bd5b7ffc278d5365daad99c8f33cb6c01ced1cc54d52ccd5205b8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x400201001802000000000000000000000, 0x20000000000000000040100005fe892480000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x4e799279dbb5748c960cdd4d4d9eacb33ad32b91af0b64ba1c10586316e91ebbe55ef91e79d5168d6d8ee1c12cd9a73b5a0cf57bf46d669175817eaf7ba9d7458ad57e3749d22144247764cb3a3ba43b850099b37481e9b4d9c962be555d8ed36934dde60727e5fa41f398af6c7180af934a9630660b6bbe0c361cd1db2de3834ef7a042ccf2cc96e4565b94cb7f047ba1c2d0bc79e665bf570fd70bf53db8dcf885e5991f7c704ceb3ca281f093a7233c8b7d4c131e18c73b35d9805e09d5bd603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x400201000802200000000000000000000, 0x20000000000000000040100005fe893480000000000000000000000) :=
  ⟨k 5 7 4 5 11 0x109b5b6fb5521b6566d1699f9a479180c09ced9398a1c11548ff8372f6aa34e76ef7c2f56acd424262d01c8dd21b66b9d24663a1d5f6bb52b32463374b5330260a65eb82614d102f42536ca12a1dcd99a90d39e64e94058636cd8c13aee5c8e6bbde4b9da04e5327a1f8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x400201000802000000000000000000000, 0x20000000000000000040100005fe893480200000000000000000000) :=
  ⟨k 5 8 3 5 13 0xdb25b427f4db05935e879e9cfd6dde0c3af409601d7a04bbc4832588d36734f94c8200b666a6ab4adb287f91d0acd7ae557e3c9a3dc089b44f02eaef247456669b63b88dd998da820aa92769e4c6aaaa23557adc990ed510cd9b639b2cf1e9755696eec6d347b8918e4b4c813794c4db41d9ed6a45833479d031d569974f50cddeeecef387db74598138e757d165031fade74c3153ca7502e5980c1986d3c88ea690e1af1b48b758486aa05dd7e346b912124b4cd0aad2bd491ea9398a86d92c3690c369d557e385b5c3a0b7dee334a7eb348b966336d4a7754443cd66d50b7d491d4834c1fb1df0b42013c1bddc1c6e14cafc94301c8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x80201004802000000000000000000000, 0x20000000000000000000004005fe892480000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x4a8e706e0dea644f1c8c8faea3cf261993c968b12403a615926079c7307a2dcb35967855b77bf0c783bde9d71aee382e6cbbe63804ed9a284dcf01eaceda9b45e0ea6c8ea685ef912e07acdd275cdb5122f439b664a84f6a89cb4758259b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x80201000802000000000000000000000, 0x20000000000000000000004005fe896480000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x22c7018195c98dc6a35991dccfe086b8b1da9b351e64eb8528d4cb0c72352faaa28ff160d40fbbe8bd5c22716ef42193abeaf3a145c918ca3baa47d33cce57634dba931ed48d4dbffaf6605f2cf59b16b9baccd8d36d37da903368eea34e59eb381e0fd6c1e4037ba2529f9377a934ed99e7f20c81f04269b56b588d1773a9b537ab44d9d8db1b75c08e614c8fa43f17c0bdebcebe42974b01efa11cf96aedca72cde6ef244726be1684f06aaaadcaa42c9cc08f00535cf51891a75b96e34ce57bad4d57c208c1b4fe6ef049aad367562bc596d23e051d0bcb331cb5569f7816ce597fdb2d7543161819b74b2f9ed03d7954d481c1271cd4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x10010201000806000000000000000000000, 0x20000000000000000000004805fe892480000000000000000000000) :=
  ⟨k 5 6 2 4 9 0x1fb539e2b6d77d3bf881a65d3bcebb7518065980c9548ceeb2cf1b17a977edb39676479a27991cb286c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x2000010201000806000000000000000000000, 0x20000000000000000000104805fe892480000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x2d20156b16494205116ca73a8126b9d2473b4c08d9aec3699b101371a4bf20ee90736a7db3eac15da39b13d56a9f6ceffa2009ed7ea8cd5d5be777c0c46bd00c3217f2d25cefd13d8534ac2baf523cbdad3a5241df849bf2e26893690bba8102b62e5982199196daed8570a1e757d5dbe4b60e6c2b625e6b93f2bcea13c252d96cb7d66a9366d6131013d5f3d8db6273c21e6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x10201000806000000000000000000000, 0x20000000000000000020104805fe892480000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x1669813da8bb6c6f9e25eb2d9aa493a452d3804d17afbdd3c59bacca3ae4d2ed40272cc926769b2ce86799eed41e6efdf215f65d0085c2952c30278993a2641861d0cb68f3ccecd6a7a42bfa92ceefae965ae65404f96acd363539670b49fe15d483ce83335513d56f5e614b5db2ac425eb2d9aad0da25a9e6ddd2e249ce942b02623676cd33a49c93e731d0d1510bd39dad42e453cf575bd06a72cf574bb507992eeb7b6debbbbc0275bd2bce96df56866354f866124c799ead86efdb6e04dae5479a648f361074a7e2393b9b1a9e92598e6eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x10201040802000000000000000000000, 0x20000000000000000000004805fe892484000000000000000000000) :=
  ⟨k 5 7 3 5 11 0xc6b371ee95086f5fb7b94c02e79a61852c8fbc44da34c86f5016258e6db86d314ca194778fa60130a6e3d489ea8a7b2d1ae54026ead5f49cb716a64bbd9b35d4f1e15354aa48b4e3b354981a61592ddf837cbb54e60df3e69d0c46c5fe535c0986d2ae15c08e9897231cc9e10ae6bc731acd90e02ba96230629c78ea6d1d4806a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x10201004802000000000000000000000, 0x20000000000000000000004805fe8d2484000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x89eaa9b7cbc9b7e1da750a06758974d3f940c817eaf6a55f9ccdda018e7f204f8fda81fe479bd6e9f4f56d057cb9c4cf73b1a1dc06f97e64943c840d8715827ce14edb17a1e0b6f97425fe7381c8d839d643769568e041e3af1fb44bb13d75a6469bd6e37cdf67cda7eebb4f574cfd32a6f91a7ab49bb5b45f2f3a992ed3249b6edb259fcee809ed1d9a6daa7574ca66fb7f4ca9da74e92bf5c883ce8073d6c9726fcb31a703057874eac1a3cf968975325f92f7d7a991069bd7abc791b2c8192f4124bf81d4df19a6e46c1fe99d723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x10201000802000000000000000000000, 0x20000000000000000000004805fe8d6484000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x43536cd7a035ca887b8dd42fc492ef944802144f7cb03d72b24c4bb0bc97a258d39198d12ef44dd61c2bdee336eb244f1e44b94498d37ae466aa7750a93a8d1ecf4e342fe6b093982180c4679fcfa89615e3559651f8739e3d84b206192afc7866030f68c7538d56817b609eab6a944f4f9d382bb6536743f5bee4391f8dd5f3c0e27536ef4587436564c4df5accf181701eda2e992f91bc62bba1c8d218d48f530702e2f1b602640ba1ca46b7180ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x201000802000000000000000000000, 0x20000000000000000000004905fe892480000000000000000000000) :=
  ⟨k 5 7 3 5 10 0x95c4a7762f0f0af4224f2a0cc2fd58392428eb72c19ae3c74ed69b479d5e0d2b047b8d02799e1f15d9ce69601f009a270fab5475dbc5dae3dc09bcfabccda6698df6b3b7404c483ce47c403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x480201000810000000000000000000000, 0x20000000000000000000000005fe892482000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x18a07cd3f73cc94d59313ad5ed13a128802ab5d08556b92d89ca44e2a058ae242bc489dcb92ebbb01083405a45cd60dabd67459518ef65446e59b3b2a9ac4ec62b83bf6ccd0ef838299ed167a3753180d10e91e6c21a247844e470a277a9675348ad6baff3426db5dbfabd7734775ce21c7339addf07a0cd69b137c88ccf56f7be486b49ef0b279650d86c73bce8325c28e7c331d735a8df245d684dd7a20dea2dbca679621175a33313b9603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x400201000810080000000000000000000, 0x20000000000000000000000805fe892482000000000000000000000) :=
  ⟨k 5 8 3 4 12 0x8369686fdd068f2c989c556b15a9a2539a1c33044bc09da75b960b416f104bfc8f3fcd0ea82b4ac1685ea3cbf0d0bed995f648f10c36adaed850c6900a056a07982429d9aa34c5274a3a1d8c15e112142b508b483a5981691e7c957226bc11b96896ee45d782715a75a8c120c13aa9d70ce868b4f6af1cb8670c062a978ac9754293da2301ad5a676e8c2c80b376e636145bc900e26036ab2a66b4cea98e6273a51b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x2400201000810000000000000000000000, 0x20000000000000000000000805fe892482080000000000000000000) :=
  ⟨k 5 7 3 4 10 0x4acc4be16a9d5db953a833c495e05c27b439180d36c5f630ac56058f4fa639e8052a4fc37474391bebd5edb7ab1dfa9dbb330260372e534cd02914df6ce681f36c0d52ccff9bb3fdb278ad5789928eeab5bbc0d180c59b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x400201000810000000000000000000000, 0x20000000000000000000020805fe892482080000000000000000000) :=
  ⟨k 5 8 4 5 16 0xe9bdb4798db1d35d830596262375b2b5bc78125ca546bd314b97928190d2bf49b0d4284689c8577f44700ea3864b28779ba0aa9ae780f86734526356cf4239cb006734c09eab6278a6de8aa8c31097b279498c06fd139c189d93f4b0d36552733085db77afb5b42c93bcad9084e8b6da0c6248219b006d5695ca5cba9c8e0d576312cab61b0a15fa980bd448eb6a5ee5fe52ac017867e368adbba6dbb975b5cbf50568b642edb6ee5a215d0c07ea0c0be188b9697826c21637cca6866384ae619a2cc72ea6a9de6c33a9ae5837dcea474384de75cbe180cab61b6413ca44e637523cad13c976304be44fd525cad350ac8695b656ba9b0ddf2e5be54e156913b96cc056ba180db98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x80201000814000000000000000000000, 0x20000000000000000000004005fe892482000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x534a681ec3638c5c67a6319ed8c69d5c96ea67a2df2836e9c805a559b75eb917acf164b8735bb0d9ef9590bc5f633679945a05f640989ca9b7b19a9b7dbb9b748b454db1cc695dd63c97f64c06830af7e72b63eac39ace072a2702048f617a378bd9ee4f5a24dbe208f0e74d92e1c6e7acca6887ed4776535b80b4d9436c7743bfd9a22b3655bd60b65b8b286c73d6783714a74732235a6cc6985f56ab59f518928d8fe9ee03406c9097e05d5dd35a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x80201000810040000000000000000000, 0x20000000000000000000004005fe892486000000000000000000000) :=
  ⟨k 5 6 2 4 12 0x5c90d86c68503c9a0a8c1f5badf37d9ba0c75583628e19a24f36cdd707f7c6268bd4a30663b654ab8a0284f56f4e5ecd8522faa4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x80201000810000000000000000000000, 0x20000000000000000000004005fe892486040000000000000000000) :=
  ⟨k 5 8 3 5 15 0x1e7aa6a57aaa6f54f316ddd2a6f5e15c1855a6d9ee8b4cfb559bf56ef14f791087ae16735699f3627a348be4d5a6e9b2fba555eaeb67cc5b60bd8efd453916d9eea88736ebb34c3644c95eb2adcbecf5eab789911b281175ef22ebde632c8938e6a355b0c8584b738e6ab46853bbeee2bd6846cd769006116891df8b67bc87572301afcbaa201b75cc6bd72af599b05bbb4f7d1713c8d72390afab75fdae56d17cb47255a8f8b5ca9ef9d670dd8885cad872b6ab54e43b2bcf9637291035cdd093a9b1b5b844c8b3315a65dbf56e9425865da6dba9b689cdb75086d56b3e3b893614c1855de742b80d16f89def2210bdee16b43e6c4e5695feaa34a88b45ebf5853b426a378bb533cd57124733cbd7be2d33628fd5ebbd1171db348b4afe1966119ed2bcb3016e5c29e63bbe4a7689620f75e94645fa9b311a148c07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x2000201000814000000000000000000000, 0x20000000000000000000004805fe892482000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x862a18a5e655579b254f315a0da0b5dd7f98bc2a8b953bc6a57aa2bb50a4a8d32adb969dab4ed456498696805c0ddfa0477ed10536cbbf64ab36379b00825a242ba0a2b3bade4bd7982c514cd89b16efd10996259757caf5fd68abd391c25e8b5d5af33523fabd57b91373fcef2bb316b402df239f757a5039f74df725fda440e6ff992f45b8d028a2bb72305a3bb5b812bbf8a39f8e7d595603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x6000201000810000000000000000000000, 0x20000000000000000000004805fe892486000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x3d2ea0585f5b9a2c70ab4ca2b734cd002ce69560cd368f28373e6c70ab77e95e3c23c0b158511d5723ada47f549cf3b5c73b7c1660cfd7d6fbf158eddefab7ab7637316ed762bf5bc3431e48c4789ba1bf13a1d138d66ca1dcf48f02daf0079be646b35a68d47235ebce6f8f475a2666dd4d35c95f27de073c9a19f2a5f0482cd980423752bddfa478534cc0ed4d322d1395605e8dcb841bbd28d23deba248fbe675e2e574490fc46cd3eada623adb87fadb7df76f75d4a2a623ada75fcdc3fe50e936ba5dbed311f73bae89d471ce126a7906675f16f98daa08771dc06dd7ea51b7db2a52c01668977ea13c4c73519162aedd42d3d1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x2000201000810000000000000000000000, 0x20000000000000000000044805fe892486000000000000000000000) :=
  ⟨k 5 8 3 5 11 0x62f1f4597d923d7b3bbf5ab85716a78182d87ab85b98a9f2abcc9de24255281bab570200d8115f7371b4702096e59e41bdac8218f705a881316157391a03cf327721a7434cd019aeccaaab0add549f2ebc58a950875b6e35567cc76a703bd004883aaac49dedd648abc524385a1c5c0d89a56b34f2db4abc6d8af096a55f16c4ed486a26fb8d48eb3b1585679a6e79d18cd3c953e2e36bd71155b134ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x201000810000000000000000000000, 0x20000000000000000000024805fe892482000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1290bd4b6f306b63d6e72a558d379ab479a2cdd44ba10d302c16c378ae3ed50b77ecad77e85f9451f1689911485c0e942f33a6d52c498e54e1bd13cb1cb9513b9e0a8f15e6eb04ee58b302c7361f24fb6d44ab0272c72a399a61f1394d9a070afbe723b21a603d19ac1d133de57a86857813968902aaea9180ceb51a45e682de854db60a5099ae9c2b864a6530cc52e5ca64625957fb6e80beb092dcff6990ab25256eeaa558562a25c8f33b5db5ebe86e62b5dfd5eed655b9634dd44ba11ed549b286e7c8d1cad90f4dd5cf45919d605fa6cb4afd6c7b6b52b01da8d096ea0762550a7201d558b1674a6cbaddfa2deeb6f3039b5045d25fa8d22dd5a34abce7805c2b6bb9a6c31897eb5df548518e96000dac3834cabfda151497dad93170b48f1a3aaf30181783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x201000804000000000000000000000, 0x20000000000000000000000005fe892492000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x6c971ec5b86f1477aba9b537c7ac31c4fd5c6e34d3484bf14c98b4d368bd52361d86c730033b4c328eb164fd2391fd9325572ae3ae65b7cf4705a4790ceb04f5e51f8596f4c2afb6eb72174cb345c43d7c4ea698f5426e1b98562bfdf9b9af55d7aba79ce9dc7fb4d9f8dd4c715eed41aa5eb1d23cc06f12abfb079439616d80ab68f44cb3a773e0d23eaae76aa84d4685d48bbf76b72c59825ef21697bc82974b2cd66abede59431a7ea0b629b9b161603b586027ab79a53485c7c87fe34776dcc13d58d3a9a6093acc030d92e33769d298f96e77d2d4eb06585580d09f131eed6e63fd6b71a6ba78a07b9ef8f466a2322ddfbd9f1e9fa9e6ed775d03b118dc65b6ef20498d9c13550199a5f63cdabdc0b301d0eb7aeb342cd1679e28b7738964961cb359e207c2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x201000800040000000000000000000, 0x20000000000000000000000005fe892496000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x5cf20d4d4db0dec1315205776a1972f89d910d7a40f47d951ae314c8d5546e810e351ae7fafa246a379a59fc5b5be322e3cb37d310e580f26fa6145bfeb7fb26de241e9c8f26b9dd6890af4ea6d1c8136e46158a748fb9989b6aa59b10e153a39651ff69b372d2b55a3b9e5864c66db7b54bc0213a39b1536be3e03c0aef688320263851afe312d07aa6a45e7fca881d0d1b1ca59b133c5ea6dedaae8699f48ff48ba1a97a68f6582b91ca8040e3166ab2aa5a3954189651de2e6c964877ef173638c69e388afcd947b2f18a64ee059e16c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x201040800000000000000000000000, 0x20000000000000000000000005fe892496040000000000000000000) :=
  ⟨k 5 7 3 5 14 0x54db223d4d11ded2cf9060bc48abeaeb77a7ea43a5e3d99de7b2c5c588dc6eae729af7894102b8ac121aa59375982080d3c635d8a71a76654d1180d47537b2e3e3ed6ef1243753f5944c928ae02b050aee72a71495d4da9a340ac151f654fb4d0f5759b8c0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x201000840000000000000000000000, 0x20000000000000000000000005fe8d2496040000000000000000000) :=
  ⟨k 5 8 4 4 14 0x3168f071222a5c3ddf9bc061bed0ae17a8b50bd431680668d0068974a6ca1b0cc7ab0412f8b42f1a851a27abddd86f4c438d96142e47accd49bfc5f4a205e09bbd27eda27c20ae6794c4b9a9104b90d2adeb7da7b48705793608fb7c815a1779d2cdc0fc7398017b8d0bf94a9c8db685e7ce2fd952f6570a9b8dd513404b3dbfde8f85c5695a6516e160d1cc6130ff68cdee6eb718d30ed3023ddb47ecc13d60d6c869572021b0a7eb51ca6f5c430dc60caddfcf88413c6dabc6885b0e948f7037de1ac1a615c8fd395c32dc4571f177fd85b9461d8dd66f4d1299caf449188d472c7da55d525f97eb8394d28c3e6da466986ba2ddfae59bb4ed0b6119530c9171f79df195f6846f5b9603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x201000800000000000000000000000, 0x20000000000000000000000005fe8d24d6040000000000000000000) :=
  ⟨k 5 7 3 5 16 0x650fb5abcf6de78824ecd0e4342c46be4721a855ce58ae46f5a56a98a7cc8e56ba98d13f35128368c3fa7835851f29c9e9698df22df182788d35da6dbdad988b799225980ed6ce42b358afb2349380f26952599b12b72fb27df10ad550839159171623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0xa0140000a000000000000000000000, 0x20000000000000000000000001fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x5269275fcf262168bc3174b11a654e0b4593cf2ca77934cbe275c8beb45453a6f582d03e10f2bb5316b44e8d461d319a07a21e685ea652a94aaedad623eaf66e2e1aee054c9e8de1b34d3e14def31a53f3ac8bc7afb2d9ac37a9df199ad7a97385187e1701453b05a0750b5e207251afcb119074b3e47d6e54ba4c3fd5e5ad37319b291a6e342e46f9eb44c30fba4400f3d68a7715b5720a6e8f922c6a2a5523ce8b47c991913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0xa01400022800000000000000000000, 0x20000000000000000000000001fe880888000000000000000000000) :=
  ⟨k 5 6 3 4 10 0x113396a73cbfee07ff315fd3568915c8415ad7c564bbc51a15a2cb362a89039f2895344a372c26956569645f295e200b89b600e9503⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0xa01400022000000000000000000000, 0x20000000000000000000000001fe880888800000000000000000000) :=
  ⟨k 5 8 3 4 17 0x3b3d9038ad62eb992f6bbcf709a892ec1fd7312e8641d14f5334cb9b7fd00a7391bfe1fc30db03c0d5ae61681c568fffaf42eaac494258b3ae6aa27e2d704f167c2870b979a6b7f5c12ca6fd0d32d7d187f93cdf2bab8adab4671b4dbda44f42233b7d6be362f1289a2ceb988dfa7508f74311a17c544da3c025497ca115cc46ade47b6ac0be5a3c952bf5a479244df2dcb484024867749b7cec0830da8d26491c8a76c3b57ef47d24c3f85da80ed4a711624d334adab4561aa7a2266a374b31e009a0c039b754ec48a0381c41ace6092201193b5b83d19375fb826c6a34060904bf34ad4698d9213eef84df07d59562953c09eb6b4d35cc737fffe15653bf5ab515cf309ad4cd64b83126e1e07f729d94deaaa456d5c668f3094b425da7633a5dad53da63527f893b4b1e499335ac2ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0xa01400002000000000000000000000, 0x20000000000000000000000001fe8808a8000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x32884cc96fcb5a2efc71b25f9f0304e174999d71aeca578976b4dfcf8182659a734bd8a524c49a0b7ab902011de92ecb379f2cf9285f0f46f9ec59247bd17157e137d5e1f972c9ca16d5e8a2ea68a73bcb272cdee8b58e5f8b7b2e976ba3c18f31a5182d05ab5b902dde7b37aa7b8d1862350f818252c966ea3d9ad9e6634d6bb506f9c64837ce01651de602d2cddadc0d946dbea666e5cb3b53a61c094f8b8781d4d1a7a323ef92d21626ebb9c2919ca54bd9a152ccc6a9d6f49accf061b6ef81b5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x2000a01400020000000000000000000000, 0x20000000000000000000000001fe880882000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x4c644fb1ddaafb9571348fa52bcb983f2e326a55a334b1ad1fa2a3b72e6676d37cd88ab19a57b96b485d2d8a35a37d138d038d5f371ac5a8db6e85372ec696d12713689d8d61e9655e8c06f962e97ea5b7cae9dd76f224fca11269734c29a24b9e5a583cced9e8837b13274bf281d971946f14936cb04ad5ff519b264596eccb6cd7b22e6ca09b0ddf7873996dbee95d8b4e8b7b242e4bb6565b061b9ca1725db535055f0e66dd5a72a4a068b0cf6f56812743408c75c987e36b536ad19a2d513b9a46f5125e13b9a94351b4b8a3c5cae47e469934b70f02d9b26db6a31cdda75a8a5e36971e996d818a54b9a676e5c127209f765933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x80000a01410020000000000000000000000, 0x20000000000000000000020001fe880882000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1daa5e480688d8eeb44e468e6df4560344e8cc098e63d5926392f6ffffb4c3624d8982fdf168364edc09f9d13b9e926bb7dc7af336bb3f361e5f73bd5f44ee4fcc4998da615e0340b44810939db25e0e8bc1b73abbec7049b025e9ddf4af15fd72d5ebf00a693d1af40a0511663623f336c0d5f44e64a2c684988d5a5d32b36fdf435fbbd30729817ebf7bd3293b5f9757ccabc1a8ce6d5047b6dd86d331277341b5b7a4d3312f39a2745d26b7f39c67672dac364ce699d13f341b84c0fc55b7a27c335b5b1dd49d9fad372af089cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x88000a01400020000000000000000000000, 0x20000000000000000000020001fe890882000000000000000000000) :=
  ⟨k 5 8 3 4 14 0xcbe832a9535768fe21f86eb670c1664bdabed8fea983b29a94353ceeb19a671a51da46beba9b15d5f42b3fb5425dcad9ae3faa6fb09776a1bbc1d8cd52f8b9594d10b951b265bdb79ae2cdf9b53767bb45f1af96c946f5b9cbd16589b3fe587440a5272b64bd6fc87e8ccda756454ed345f5a2dd1f982a656aa56c575ae546fcd79e3f4ab8a7eb75baca6da83329ad5e85cfc7f3b35cfd74b75bf365d3dc947536a9da5182ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x80000a01400024000000000000000000000, 0x200000000000000000000a0001fe890882000000000000000000000) :=
  ⟨k 5 7 2 4 14 0x236e94be5f136443149f596f72acf22aee5b54b465a576a33f98aa292eed239b9262ccc681eebb4a93eb1c94d7afa5e851c50165b794977f547dcd42ca01acda26279fa435a562698ab94a0c5c3a5a8cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x80000a01400020000000000000000000000, 0x200000000000000000000a0001fe890886000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x3274b2bfcac4e5ce69455e30934f8ce9a68c04cd7c266da2fe6cd30fe6339a2401a515645aacad95ab4632da03ce6c4bcd4d8effcee9458cd6b1752e35a54e68be7226d831ce692a5c6b50c4ec6ce6c2930196dbeffd0971a4aec77cb9dc1355df9e39dca6e51d43770fccc6291dac7a22971ad89ba99ec6a1fa04980e14ac598161b5fb96d46689526539da292a7226b810d6035c689304e87e6a311b657368b817bdd26b13079a24d4673b0c795db7ded32d3123f3a2f06b5012792ae7223aa781d5eee34ab71a579171340b7e6895ae89d1a73b8e9575279409866502456dd3f9b7405d5339a7348b95b77db672c02df9a92c609cac6a9e2f796dd6f234d752783539a16030a73b68bf958fd86ad7023534a62eb36d3fca04cb6b26d9cad8db74a4c29a2da1d8c0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0xa01400020080000000000000000000, 0x20000000000000000000820001fe880882000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x9cad29217ed7b04c6266356a9c345aca35aa95f0e9589c0dd46b54c63b68e84626a3d1ea9f17f1e9bad2c806c8e39b0d7dbf1ecbb66881e1a6fc345474325c5b3a2dce603254ae598a54f0af2775d7af206ff9a0380cb2c7ef534f9a8d89ba81d86ef0f9d4d53cd8a331cf3e5a388dfe66ed25204dd3d49438e3163bd9ee5c066b8feb66eb2c9e2138670cf699c0e7b58be07ce16261a9569466ab4d9f0d94070355dae399db2501e9e8559608c96009339bf38da4df466f4cf4383d380c34498a262901aae85ad46d378f08979e70c7711aca23729e1b386ab4b767cd951be5206c4c598cdcbcc5f3295bad163b50b41aa9055166c62cb68a6cac76a18bd8d26cd711a558e6eff87acb5398c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0xa01400020002000000000000000000, 0x20000000000000000000820001fe880882080000000000000000000) :=
  ⟨k 5 8 3 4 13 0x1ad4a2db6ce3ce42980cd20354bce5f9c94b2470e8baeea571dd54bd9dd40980e062b5136c9670c2a828e72fdd93c97e67cf3294032a06c4f958bcade3bf795a444c62635ce52b9ca1e03cc8002128912f2501b1381a4d1bc989dc536c8670e8b49ad37870b616f510639564fd63d13099338562e6c7ee57ae4afd25a4e7a300a31fecd73eea314a77f29544332acb6cd7966631665b573a3c54a27f91ff3297d11375ce8dd9810abb4d16ae1e76e042668ced363d066540f03174da6cecb49a5788d0615f646995a14eb99a748986db5198c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0xa01400020000000000000000000000, 0x20000000000000000000820001fe880882082000000000000000000) :=
  ⟨k 5 8 3 5 13 0xa1bc2c2512aaf01668bc05bda429f3325bac0693526f0f329592de6e969fe6c603819a68e152c2db2544f57e6225815c3a2d16bf7b3a2c061aae777a69f9565f2487c9d233fadf09bb0c47436cf85fbfa8b35552fd7ef8abe75bd41aa5d332660364be559fa5e0dc8947fb9dfe88b966a31fe937125324996062356bb0dc1fb507f6a49ccd8d371f29516e35c6bf20780d3459b18b61a246581e0c1fe3f6183fdaa62cdd707f3caee41a8b6534e8cd9a8eefb8f866a970b748fdcdb1370a48d27d33733f6d996f9c2d33267a5835198c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0xa01400008002000000000000000000, 0x20000000000000000000000001fe8808a2000000000000000000000) :=
  ⟨k 5 7 2 5 14 0xf6e0c49003928d00ecb3348b7a72cc06c7383df6553640d6b4c180d7bfe6e0a24b71ac4724d2d769e589e28f7b54e64ab354e2ccabc19337db2cc5627a64fd23b118d9674af4deb01ac7c93bcde659f53d2cbecb8d01c2dba28f46b5c2de67834a57a6b4c9fb2de9529e9bd6b9266037aa49ca6482ddba92caacb9db3dc69c78231139bb70b1afcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0xa01400008080000000000000000000, 0x20000000000000000000000001fe8808a2002000000000000000000) :=
  ⟨k 5 8 3 5 16 0x16bf32b8ed3589a5ec990037db437e98d4cd6648a3ce6b1361c652b00f4f520992caa8f35b04ef397d9ce8e50c01a2b51c898c4f923cd0b79ad40206ac1762516476c33051933f563c06d97ea35d2b6d518a68b5cf0d880340754d95a8c3e8af4e4228de035464ce4b9272b57ba8d7afa08b2ad154fa43cf0743576b124982df663c227ea4403a50f05243b1ae7b5eacb42f35ae56ad395cb4bc68d7b9eb969116b46ae8691e0704d171ccc36737db8ab1d7991209a4b4f4e15afa4e52311b260ba53d700037a976b5e3c4c917d461bc1c6552b5c6b4b7211faad6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0xa01400008000080000000000000000, 0x20000000000000000000000001fe8808a2082000000000000000000) :=
  ⟨k 5 8 2 5 15 0x12923f0e2136c1309cf73dec8b7e661422e92d7a73f2fd64417866fb40ea90a3170b7af027290a3135f296be098d62fd1dcbdc8b0f091ec4e19aed16e0712ee5a17f923fabcf867af9e8b0cc49a1596934c3e47a2f54f3d4f9ee4c35cb4ae7647b57c32539b2209c3cdf23ec7e21545e203f3ef397ff6f1c61aa358b502ce04336ad69a8d227ae646523deb80df52a603967a9f5038d31342c7305de6b5783d1da6a6a100dcf7dbca15f0284a6ae19d8d170ea72deaf786eb9f3d46df299834222c36a12d36adb301c6b5f45aad22c3a8e09933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x80a01400008000000000000000000000, 0x20000000000000000000000001fe8808a2082080000000000000000) :=
  ⟨k 5 8 3 4 16 0xd95ef5c04eedae6bc2272c5c9cdda7c9b26935af8e687e719f522c69d9a2d41a93fc55af9270ce4b49abddb8e3c18a76c37709bbf7a205613a70e2c93dc35f2c1ae3233bcb82dc3d16c5f9719d165195af65a18b5ac36e88cc9f1971d16e991952b569b98a70f235af71a30dd6a4b5e6c5a16691269f689e10e42ba5ad7d4d5e5704be970c1ad408d1412dcd16e9393d3ea8ee835e8d2bc11ad76da858d2b73560b659f2d948c588afc0492ecaea69a579b8f4603c504fa9a56b720ae031a6ad9379fa5eee3d1cb09963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0xa01400008000002000000000000000, 0x20000000000000000000000801fe8808a2082080000000000000000) :=
  ⟨k 5 8 3 5 14 0x2b6c806b29cd60f4e4753cdb2d2b652228c99acd91d435a2f0c56b958ef3a58bf6a3d79039c9d55d3853f6c913ae61b49fe93456906f989cd16b8ce98b7dda44d2ea9e177ba5a53fc3d63c9d9683717ac1285cb334f29313980de1d6750ff2724af92a31e634c76d5716ff4999be04776a59789c5b4cd6b90a6f5cad63da58fdc9ac28858d334a894a4d0a7459a6e3f0006b4f0fa35d69a4e4b40942f86a9723481d42d76345e6e3416eb35298935e38414eebcf1adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0xa01400008000000000000000000000, 0x20000000000000000000000801fe8808a2082082000000000000000) :=
  ⟨k 5 8 4 5 14 0xcd42e9cb521d8ff5eb90fd3b913a5a52266b7069730da4dc3ea4d13dddec8f1c89fc88e1e9b0f1611ca5b1c7aca89b5cb41a4cfabe49177123f55ad15c89845d6b068cd50f05b37a2de1c004c3e8af4ca9a2ad38e0b66b4cdf0e853829bd7e5e8c562dda35f8703f2071e053867eb299a0534ccd6b588d59a032834ee846a8c63bcbccc6943619fd72306e3629abb67ef3af54ae86c9e9c1afcb45afc45a37a2fdf9451c962a47ad139e0d66a648f4ad0b266d5af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0xa01420040000000000000000000000, 0x20000000000000000000000001fe8808aa000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x292d7bb1cf8a904a17aeb42b579f73e49d0cd5512ee362b7b9dd31aed17c123a1a6a2cc68032e69b5e6a96f3707573868941ad51449b406c504d5688782597371b47801e1d383b769abcdab8afd46be28010edd3ada21ffa91973b2d15ee5453b172601d30c26f2602f3249b6e8992f4933dd4ed4c4143630ebbac7d15137a6034c9c8d2a75216b9fcb9cb8c5a64554f5e7d4e7cc9b7ecbd5339a7cb9a8f068a28df3320e706a362b1a28574db0335b079e7cb670aed58e5af221705992f6b85cc180cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0xa01420100000000000000000000000, 0x20000000000000000000000001fe8808ea000000000000000000000) :=
  ⟨k 5 7 2 4 14 0xd2e942aede2d33ebf1403d31dac798cbb910f686d7be49d5bd0bb80d2a38ce984d51bcacce6a09c57eb615285eedebf8661c016db54f691afdceefa041af77d1ae24059f3aee8d70384d0251cf3b2cb3c22f2534dce25766dcecbf5ddabcc870d78e3802dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0xa01420010000000000000000000000, 0x20000000000000000000000001fe8809ea000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x5aedfd6412a5744b00136d77548f331c8d62ec7aa80d0bb4f1c465ce369b764e5ccd5b991385b05cd8951c00fb5f6e1d2bafc47ff747a71c002ce69e2da699aa639bd711a2dd5361b45b5ce47435da8bd5d2d921f11b831eb9adeae99c88e313348df58fa198c0b7da05cd6863c751e18cd4bbf0e2be5470669f5c3d3351e6688879ac171bf06c5e652b39ab4019cdb19e516c920981cd20d11f98051eae1d41f18b24d2d0ec6632ad328b897ee63621a72bad7348f7cc6c462e523df92e895258c064a958178935b0303a5708adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0xa01420004000000000000000000000, 0x20000000000000000000000001fe8809fa000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xa6c172dbdb7afb8ef70ebba7295e64a67f201232e7234bbb8db6b885a59f30fc8d63fd72db3dd99f57934b3f75e7943579bd32579aa362b063fc91e85232e68cfd6913ebd649d6dfaebd332310edd32e765927bbaa52a79c70a3a247358bd949341aa4dc7568364f522e6780b52a8a4b99b27f7762c032cf7b8ca39274974af330fb2c9e9524dc6f4e669d05bd092ee173a951fd6535ce24f4cc683506a164963d28968b7da0392622460584d812358401bd884f3664953e8be484d23e47ca4c02fd5c131e4e50f01c39992e4c7aec3e5a5b86fb2ead47d3508075f6309b0906718504f0a7da24e752d4f8a0319af354bc502cb8c5e2c12c6632ad554e0314ebd1bd5905256e048f2dcd35531dee77a91ee3bb6e63bdfbe3bb50abb2f536fd8201f83d2ad4b1e38dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0xa01420000000000000000000000000, 0x20000000000000000000000001fe8809fe000000000000000000000) :=
  ⟨k 5 5 3 4 7 0x2328b468dcb2dc436993f8704c9ac5c8d4201973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0xa01400000800000000000000000000, 0x20000000000000000000000001fe8a08aa000000000000000000000) :=
  ⟨k 5 7 4 5 14 0xb3576fd79451dee6e9ca3e74ae523f5bf5e7e8c56f45d1a8d72c5ca4a9f435d8252af940380d5e2349e02d9eeb5c2dd1973d9aa925f917c1668571a66fc20313cbc49fe3c25f91fc3478ae7465ced6f52640e45c64b7e45c3fcd1fc745beeb94aeb3afcc07e592c0d1cf32ad954f19018f701b8ad464cabf5556ae8f44887ffbb5ff93e63401a872c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0xa01400000080000000000000000000, 0x20000000000000000000000001fe8a08aa800000000000000000000) :=
  ⟨k 5 7 4 5 13 0x464131c2ca51b9eeaabce92677a1254b36c246ad46958735a2703bed422251ea3eb54a538dcb61b640a417e0c7aab08ced183d351c65e82401b2a9c7b80d2ac8980d7e511af71bc371ad7b8deaf1cc88f4019cddae25da86b11e9631db0c14e65d12d41a00c92d7f0bdb47b16036ce44cbc7bb59b1e00d0b7db8c93131ead223d3a879a8e323de32a77180f07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0xa01400000008000000000000000000, 0x20000000000000000000000001fe8a08aa880000000000000000000) :=
  ⟨k 5 7 4 5 14 0x11982feb05c78a34ac3c6546d168ac5a50e60e03a50105e93d463c03565cc1f9689111376987c1bbd75745e9e246999911b6b5e23718207cadf69863ca6b37d1b9580c5fb79dce116d4783d2ce6c17e56ac0e947b546f47ab4cd6a9622a6dfa8c01aa5a8e0980d39bd594d8a50953cdb9a4d23f9d0b9e0df682d8e6f474e0689bfce487c6ad32678dabceaf3c6ad4694ccd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0xa01400000000000000000000000000, 0x20000000000000000000000001fe8a08aa888000000000000000000) :=
  ⟨k 5 8 4 5 16 0x4d5bf2a46e96fb43694ec16b5fd4f068b3ba64bd76ed791701436d6bcb3f195e6b41374bc1a4d902b64356991660d4cd9344066b4a979b1ce953b9c91a4eb6afd6e1f15cbf55ae09b7345d3e14574b91e58bf48ba9454db8b5bb319aaa05d1b6e158d244132e674c26cd71bd05e2bb4a2bed9c8b380c580d1bed0094a34eb916968b036843f2cabc6d387ca267294c98fa96b7db875ad2c73b4b53bc8c668f1d9b4d1a571b904f15885bc10b99d3e9ba75a29a2b64b7104e2be5d3d2c4d51c055538d58d1d3b900e098a626e9f740a70aa71a2662960a71a81a509655913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0xa01050000000000000000000000000, 0x20000000000000000000000001fec80880000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x119a4da50b22313b4c8d161ad5d6d66e97bf339600b878e9c24f9f815fa340b81a65a6a33b2c2d66b1c6f6af06b361689792f3a702b2495e05e74e40ed217928dec36ae2b65b24625e0df57076344917e04bdabd53ce130e06c4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x4a01010002000000000000000000000, 0x20000000000000000000000001fecc0880000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x25abf08d7fa70985bad5e850391a4f999941b48984dd74f075a6c37968d35f0359ab961ed2d30661583a913c9399897e581fa44b9481f57e102b91f6689669b7dafc2066f9062164472d06d0c259a243cca81dad1bec57656df958e254cdab4cf9d39f94ee25035a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x4a01010200000000000000000000000, 0x20000000000000000000000001fecc0882000000000000000000000) :=
  ⟨k 5 6 2 4 10 0x9a9b6727dd89ea44f1789761e16c94e40c26c5fc017efd369bf73dad868178efc35f82709a9cc49bcd12f54d89a29ddf957a100d2ee8340b11b0d369e62b72dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x4a01010008000000000000000000000, 0x20000000000000000000000001fecc0a82000000000000000000000) :=
  ⟨k 5 6 2 5 10 0x34c1da6c1c0b61a179a46f0ae1825398d36db390bdcb00f385863f589b9273cac2fd2899084c3e50ad727358982d66485e6050cd17ef6615e055484e5a26af222e45faa35e0dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x4a01010020000000000000000000000, 0x20000000000000000000000001fecc0a8a000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x922c0ceaf0e7bdc753b89655ea97365e5a27c57652b4fb9cd7e4f365e5a39df1a71a98509655dab246ba1a7cce6cf0482b24c8c0b8192b1303b4dd9855a3256e8d6d10db74368bf33c0c0d6b0aa64a4b83f25d9e579cf1185c1266b44fdbe072da26b94e093e1736df30da9c573934c5fb5a262fc3a73ca60361b9264e9cce6d37123133e7635669ad37aa6c31ad86c239f4cc576ce86892d5c683372e3bf366615b56f372f048f330fb25388d8d1275d9898e497a23ca04ccd61d536ae148f355e6692e63ce2bbae837728bca9397a12e11827948b1e6058ed4419c8fdac309ad49df2b187e9be0ecb8db5412f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x4a01010000000000000000000000000, 0x20000000000000000000000001fecc0aaa000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x6689f4e07d950d13c59e582077903ecb820d4e634c3257db02f41a3dc92835899b0abd38642f1ac192c2079b3cae068ba95e17f8c26810dfc31a60d1708bc962f916b65e8f46977f221c25eb82d3e1500b39bb7f08af2b01a07f1306d5c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0xa01014002000000000000000000000, 0x20000000000000000000000041fecc0880000000000000000000000) :=
  ⟨k 5 6 3 4 10 0x366835595eb9f1b419dac272ab4d72b9dafc30e2bf4a275b5c8d54c94c29b61f32ea34b3eaa41b30d25ed739a641f0bc6635af63bf06b6c8f20ed5b7b6479e35a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0xa01014000000000000000000000000, 0x20000000000000000000000041fecc0882000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x172471cc176a1a09be3c1ced27c57e9e12bf06893beca86f9da916adacafc1864865ce3322c9f6b5f47f821c570ccd324fdc4845d6a1a6638906b19a57c679bc653927ed60df9eaede57dadae0c2b49ab61d175dd2a5124826da95f83f1c2d61b804b2bdab6b819a589089734f9f6987022bc2eab09a535385de06b9910b13c2e1fdb0dd12eec4f6b6af976f1a7e50d81c130e72346bed15e89dbdab84576f7e70209ca85e137ce75f644bccd1aed4c31ad56850978104f0771d8057f8d7e224b8c3a3f576b6aff3030f3358785a3802a09c57834e8d7bf2d5868f8c67a57971fbb5f0b4b87503dad89e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x4000000a01010004000000000000000000000, 0x20000000000000000000000041fecc4880000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x16a1557e12468578d394370bccdaac6fe27ed448d79409bddda9816d9119b47237c55565583245ce79c2d72a1ab4c26c5f55897a4a311b2b2b63293ce168b32adfba713695f54b412e067992e2173993a51d662ac32b4e1aaf49acc4a37d532ad570fe37a73c2634cf39b4eb25c2456671ce8178bc2aaf6cc5e1584e8ba4d922d513984ef6d3752164cd03e4bd0d2aea9ccd4e66bf788eab1adab0cc9e9c04f12f84bfb55188d06d778cc5e05c93b1b25ed539e13c2dd5aa4ba2d7769b47c0a1c2d5c5619e6f27da987faa49a33b5f0494e7b547a2d771a51dedd3f56d13681956637af51b24cd606d765a2394e30d92f03dac6969ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x400000a01010004000000000000000000000, 0x20000000000000000040000041fecc4880000000000000000000000) :=
  ⟨k 5 8 2 4 15 0x6a532935fbd8dac168f7f18660b8d605daede35f798d7ef943c4e59019d96837990837f5029ee8cf2b35b23a1771e60b44683209fac173a02ed6f5e190665cecabbbd7c81ad069734655b543399a4ff9249e9b46ba6d19fda93ecb98f341a40ab6a19aa74e6b37c3f06bc268344f160a78b98dbe7957b64b9efeb2a04ec84b2ae76f170bc93a739b73b380ce2b02f56c29fc6166c61b44d5f67c06689f98d755e6754e148699df0afb2b55393fcaffa0f3d5bc42aaef86699f5722768171279edfbc5d120cdf9a66c66c249a7c880decb22db5b0ddbc69abc51aaefbed7ef0b72a490989056d72133a34e3559169ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0xa01010004000000000000000000000, 0x20000000000000000044000041fecc4880000000000000000000000) :=
  ⟨k 5 7 3 3 11 0x22dc219e429ee6d5ed7bf7dad32ac222370cacd51d969b7f6f8dbd599ad1c2b41a35d56192bd3837c1309a2df4e163406ab93f6af8659795de8a3b527ed570c01aa7b56ac9fa89aae19c4c9faa7f157c32cbaa7b5dedcdbf47a78e8bd1893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0xa01010400000000000000000000000, 0x20000000000000000000000041fecc4884000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x24683772355399363b0d0bd4f9ce12add4fab218903c2f19e43bd536d13c69047e6ca41faee634e9d927389a29a23f783dd78e92147419da566c33e1242f62037839a832c9475595644e540f90c48cdd6b9da618a5f9e1c9b8a79009840f56513d4d9473c624f5365f7d8decf13539f702db6ab361873ccf2d067214e35134481ba9df9f8ecae689e1cb9024cf6e7188b9049f75628cab8ce2ebad5dc8b14288819c6589a33b261d5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0xa01010040000000000000000000000, 0x20000000000000000000000041fecc4c84000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x4adecf649f6e5d9fb344df24410f9c26172b440d3f1d2666d8da279ccc9b36bbbd322edd11331be736ee73d57a755beda2e23decc5e4fbaae3317ab03988d464999aa70a8ac16a9f0a857672fcfaa0bd29e2ba2745aa95e27f09ccdad4a2a67a6d4e9698960361be10ef2e67b44016a33da8343383f22657c33c5b10df098d3b5a27e067b1a9c7ae759b61b8b352a2d66887af578d6d5e2d10a9135c9545e235665348b88e6126af9eed4f4ceb0b61acd0a6551158648f6462720d439c0d8be461384af020c95e15cedf3c2fdcaf4e0930c32fdc93843cd4715eedf38d67791da8102bcf0aa362755c6506977f6e25c662fb22ee3cf2888c36d54a96bd3f73da25bd33278c06d13ddbe77e5adc1fa9d88d46c27da6699c1339e5267cec936d5dfba51d8cab86703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0xa01010000000000000000000000000, 0x20000000000000000000000041fecc4cc4000000000000000000000) :=
  ⟨k 5 7 3 5 10 0x13247b27da25241cf2a1bca4af029daa7b3caf8c92c38ae1b06dd19ebd33db037336344dbf1c39347915816730676b84f3c8eab11a6c62e155ddb1b081b55b7c724ff1b272bcae570ac1bb0a2d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0xa01000406000000000000000000000, 0x20000000000000000000000001fec90880000000000000000000000) :=
  ⟨k 5 8 4 5 13 0xcc2d53c3689767824e9ed639dbf13af650902c4a98c351c30f96091e62ed6a58df6129db524c7367b6d4669cc06d5ae6bb91e91a0c2e39db8d5c64a7eddee98ad79818dead13d828dadb681246b1da8a7f85c93b2c9219dbf0b5563f6800d35609fbc5b31da8dba3425ed28f154c93819d341b545cf6d51a73c559a24cc0d08e59873eca8454f65a0d0253986e76917d9bb96a986bfd85a2bf719e897e0c351ed709b2021be94e06e578af6cb5198d669276b64d318bd9b45973eb56f10dbfa4b3ca918237eb51e24286b6aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0xa01001402000000000000000000000, 0x20000000000000000000000001fec90884000000000000000000000) :=
  ⟨k 5 7 3 5 11 0xc37b3c5e4de9ad4fcdf2f9427c5ed78b85e33c91e44c2e1c7daa35479cfd257b8f189395cda1ce3d12d5c6ba05e0dabc3825e7351c4da26adf3137c55785a270b91ee361c4d03d5599e292e9d82d3c2113d9b44a2af96603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0xa01000402000000000000000000000, 0x20000000000000000000000001fec91884000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xaa793ab2e2c66a771e11344b1f6b53134e9b5f8e2e328dec8e8b5ad3a4d51392dd56b506b16cb792593304988c3983046afda57cb092ecfebf261f2bc0b0b4523c37de215637d466043dd1bc7c767f434d5d56834e8edfe694e4c997be01d4b47b444c5207f668989d6bc0ad1394dce7e18b94e51ed326700bc201d5f4f26db2261c4da6f1378635033cf8058b4494fe269b6d87004baaca6b24c698e5746230e6a30670b07ba15f19820a9538b3a619662d75bdd5a05c66e9e0e988e558053170fa22bfb2d591e5349b791d011d3e2d148f0df42bed30fa219a14ba78a3348f6ab5798178a2dfc674f523cc4647d0a6a478a35af09c24ebd26cbf3ca694fc5fb25fa9b72cf95c3e160146ac5fb84a33a6230e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x2000a01000420000000000000000000000, 0x20000000000000000000000001fec90882000000000000000000000) :=
  ⟨k 5 7 2 5 12 0xca54058b83fc957249a579a8e466999a25d8b0f1c41b5403f79bd319b811c385334856d5c8d222bc0966d97231ad1209042fc1c93446b0cc9d4f82cb522d70c2691f426853bae6b9dd8845c03da359264f9de1627e391b73f4c85e44f865592917b1a47f2262605aa73bf80660d71d97a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x80000a01000420000000000000000000000, 0x20000000000000000000020001fec90882000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x26dc3e8801b13e42825e26fb90651b8901ed5f720cecc09c6a9d015c2bc4b30af5af4a0346c4cd7415e04c7da6489caf020afaa0798d73a301b97aa25e9225c38147e63b46fa578118ef3a316e1c618cd29a240e66799a14b3449b4dcae797a754f46790aeb4c07095ad46c3552c189a6da668c49030da028856ddec146cb1344e15c8c146039c02f54ab72f878a4a15fe546f3325c0354725c06334cfc0ab552e7835496d100ddc0567973c8d06607519cd19ed170231679712049a8c49f3627029600dff1649fd0df6489c0386dfa4e0938055be5884900b9e0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0xa01000420000000000000000000000, 0x20000000000000000000820001fec90882000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1945b867eb89a3fa78b5c3263fdba312d86b9ee300d107704d7348573cc76b1e0786212c0b867b896a8948e1c197365ca1573e22d3003c0aa07c035ca8570b6f215a3bc9f2cb0c98f00966a2a7c950ac02d37ccd79e1b2169f0e84bc1b25dd8241598e26b10f9399e057c385a75897ee15bab12868b3c1ac49e603d1ad3a8ade192d0167436798d6059a68eaad5f8eea9cb0c358b32569a0cf01a7814ee96b5189c3a02b9e709c06784e8c4b2e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x80a01000600000000000000000000000, 0x20000000000000000000000001fec908a2000000000000000000000) :=
  ⟨k 5 7 4 4 11 0x2aa32c8523427e2fc80b3e5867066a309a45a21d1230631391a05c884e4479b435557988fb225c112e25f9765aafb00b7552b3f15d9cb371bcd29b9344bae66b7cc7225ce6a81262c93031ad068918f079b736f77b600dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0xa01000600000000000000000000000, 0x20000000000000000000000801fec908a2000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x25c4f194b9aa9f79c811718f1ac4bc48be643af840679e642fe435c6ebc1a9dad23dece2964f302c768d5ad1a2e60370e37b7312d467912dbe8810aec401aa688a35481e5cd18265b86dc075f085ced689e580598f15ab977e183e41b4061b641812d66c71bb86d99a2400232e6c4e86fe446a3454fa3f268575003e1435474d126020173c18d6d5e22754e0c894450791399086d304b84d3e6bb646f1e0b5624c2990d12dc74a4410c5cf36425c8c934952c93f49cc4b9cd1262e060e72f5c028c6bc6b85c3db6596f48bf1017a386aba9e1c1f0dcb0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0xa01001408000000000000000000000, 0x20000000000000000000000001fec90aa2000000000000000000000) :=
  ⟨k 5 6 2 4 12 0x2c6ae429de6c6f0cc30f468538e34bad137dca835d12478169f848d1a6e945118a70f2272c1eda2e9cc13eea98247f6489e9c2980ea689f4e6052bdc102c89c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0xa01000408200000000000000000000, 0x20000000000000000000000001fec91aa2000000000000000000000) :=
  ⟨k 5 8 2 5 13 0xc48a85635c16817bb65bc32dc78dcd1f02bc5e02ac6bd0d6ae9913e05a1a605a8c26e1e1151a11e05a02eb7a25d66d1371a25d669f006a3602cc1682dba1bef2c5973c5c51ade9b9cd7085ec2074a35440ad60053b8d7a0063c0a6d586d800b58bde50dbe1e4a88be2e46c8d142bb5637a2a640f2e08d3244f47858380a3a25cc3f55ca6b17b5c815be539818391a5797259c81acd279dae41acb06b8caad2bcb92cc69bd6ab4af023180d2bcb827d964d779a74c8847a3d4b1089c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0xa01000408000000000000000000000, 0x20000000000000000000000001fec91aa2200000000000000000000) :=
  ⟨k 5 8 3 4 14 0x1f6eed222eed5acd2ee44d7ef25835d4d23c89a309bc38515af87d12e006b6acf2754a63156ae15c315227a596e373bf87bec804b364a2d4e63cb8ee506bd9644c94c015c76cbf0b5a32dd9353649a716b1ad46dcd329c59a996e674d66b1f7c7a60b5a8a7e9c0ccd0b9cb391aa70384d66e9cd54799135dabdc0a86af78271962305a7891aed1701c3ecf8cb988e463bd921105eb3668bb8d0f6d779e0d02b65bee35c5803518ad25453980dbbba4a7fd42e6b36f845b568a441e628d00f67a73c2d76b102b853cd226aa5cc8a4691e55a6d91a45c938260b548a682d2ad3824c1695ec5a9d5699e5825caa4904d148939009cf0bc5550bd55d553b966d4849a2a7006d5ddf586b73222bdb691493818d783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0xa01000400080000000000000000000, 0x20000000000000000000000001fec90aaa000000000000000000000) :=
  ⟨k 5 8 4 4 16 0x62158b242ba3f1dadab99bc5db699d81a893807585524efce619307794de2645d2de205ef4d468aa7f08a8b476a0ac93b2362e0413c5f69812c6b9561aac580d48240641d73e47508b89aa4eb351adab4563eebb1c72d15c789d791c1311ea4482f548f7548d0cd19ad4eb9956a3359ae27d590e455c132270c3a91bdc4d726124c0719da2498c8ba63c7102b1a8ce2c301a8dd6f3ea7f1f9eee17d6d0a78a137512e3964c5d244f4971893c5b5b509c646fe0b829a801e26a649270382783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0xa01000400008000000000000000000, 0x20000000000000000000000001fec90aaa080000000000000000000) :=
  ⟨k 5 7 3 5 11 0x52df04f2cc05c8ad8da230185360d5c642bc13472f45da71967d8592e6e745b9b56c4f1ca94fdee1af82797238c91ee32a46fd65033136eb000ce52dcd6b4cf1ec11225c1089a8f1301923ce3c8fbf59738c8937784058fe3234ee65cd460817ba31f19daca6e5e03bdeb300be5f03c4a2af047e309a45bb8a382783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0xa01000400000000000000000000000, 0x20000000000000000000000001fec90aaa088000000000000000000) :=
  ⟨k 5 8 4 5 13 0x6f40bbd7ea177d5a5dc68a35da270650d0a29dfb088553bfb1b9a20bba84bd7afd49acb9b561340bd258f34f881b5927646c4e86ba4198325f971ab8278a3dd13feabb32e1af1f814634c3fb296a79348bf2932779521e0b3c06981b73d5a3dd2cd8edba643706cc2e6d582d19caba179eeda2805ce099d394c17d560447588d82e8b577cc5515468a0b409b51abe2caba4a653234d325cd464919eb1376e6b5ce09eabb72e2cd1642b771e6a31ae0b5cf8ad08cb95c82674e7685e2ac31af0b1e2580d0cb2966e17a60069e25960625a8e920dc93b2370c7e224c86c0ce6ed317700382655913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x80a01000002000000000000000000000, 0x20000000000000000000000001fec90c80000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x5354ef48372bc3cae1c06e9c3b966dd90c79ed100321b03c441d7d48de8af07a30cce586c940c2b126cfada67f4ab44a064991e0fcb3da885717a78cc65c7e5aa74fabe7f2dcbc266a071383c563f6be3227e2a1a8c36d8fca7e61ce6cb3c4b0dae5c648f58f42b8248ff43c572b1fb5715a2e7360df6c7e53fdbcc39cd825852cbc1a2f1259873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x80a01000010800000000000000000000, 0x20000000000000000000000001fec90c82000000000000000000000) :=
  ⟨k 5 1 2 3 1 0x9⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x80a01040010000000000000000000000, 0x20000000000000000000000001fec90c82800000000000000000000) :=
  ⟨k 5 6 3 4 10 0x3bd3a8c966ca857aa4f92117010d42de855973dda8c73a248bbc97321b236a8ae184021605f4d021db61bb1e9112f5b8540271d8f66bb930614d068dec425a2c7189873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x80a01000010000000000000000000000, 0x20000000000000000000000001fecd0c82800000000000000000000) :=
  ⟨k 5 8 3 4 13 0xf28a63e3c4584286fcb6039e2b5eb3a29d7ae4595e6ddba70ce321ce46250bd1d77794c9b5f231b8f84d91a33552cfaaf56e72e111570dca6cd0b3e2307b2216ad199264bed5961cf072ad58a63903486ee5ea47d9d091409fb82db198e1bcad9c12630e68a57910b989b39100b86ee4b4c46135c2af5ee72e157ca6702e16c65c80badb65ad309ad7ed59e32630e78304dba6dd2a0b323d76aed22c2995f150cdca56911e81cf46033506f0951f588de5ebdc74943cb995ea928f84d46e85a25a88b02f06a9422bc088b84d3645ec34269b6d46f5655c3315c49135da5ccaf86f2b62be2f470a5495b2c0b4e834dbf830e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x80a01000000400000000000000000000, 0x20000000000000000000000001fec90c92000000000000000000000) :=
  ⟨k 5 8 4 5 17 0x366af72e23773d961e970e411654b360dc7e5e207b1fa395704397470361aa369bbd7da71d2e094b1e08d6e30ac26e1d86b7385c6c4f44e5cbc2763d34ad342dbc16d012fe374ad16f4579b4b6e3017ccd4481ded575aed5a28b3c274b5b8e922ebee874e32b5dea9691605e2335cf24f369166794d71eb2af07292bf0f2362b09a16c5e28b7c5aa5d57c5a1d6d23dd2897e6a74591f8d8bd1e6d9db6169830c95e0b7cee3c9a57bf3d19250b81c338cc003c76d4d42e56cb12ed91bd0ac7b1ca667c62f472bf1c40d89baced1bcd285b170236c0d005ce7cfd101cf4b030799dc8da39baf72a48ecb12d86b0da2dd70fb5ee9b1ed97e40d46e41cd16469d32ee044118bdc537b0c784d8af1e8e96d90114ebc8971bcf90189c3039a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x80a01000000000000000000000000000, 0x20000000000000000000000001fec90c92400000000000000000000) :=
  ⟨k 5 6 3 5 16 0x39576b9d08a5890d114ce84d582d0182d81a921be1fb237a970e62ae5aa5cf042f5024e169e21cf472c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x10a01000006000000000000000000000, 0x20000000000000000000000801fec90c80000000000000000000000) :=
  ⟨k 5 8 4 5 11 0x4ed124830c959a5bfc4d37736a62515ced09a69ffabbdca89d5554637b4e3126cbb453fe23124ecba489f779953b94d63e16394e4012ed990daaf25c40e7648204ba19d31c8979274d5e39db88cc11c8051ca97304c9042f7b2face9fad2eed5f1539c56d5c244f29feba69d24bc96ab78b88e964bed31e0366021751a4e16ad39cb341a6a834a8976834e87377593f53b98dce1565cca69a646ff5a662f9c9572aa348b68da6bf280e6d324bbbad158ea372eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x10a01000002000000000000000000000, 0x20000000000000000000000801fec90c84000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x4505a3df839d38c320713b2488a30c89dc7203259f21b74ea6889e67b42f4e15e04d26089715ad3fdac743f292ad5d2e791193a7522b11cb3478b8c84a11b2a17f587347140f022b9155be568148b6bb717eaf9c53b5690aee3c261c7afd36ab5ea987ab19d0e760ebe35a68ac7d4dd7f0e3c2614c5bb8b0c3980d95f9e6d63891d70b44966ed3a9a17e9331a7473c88a65aada6d67cb9f4e7c2604f52e759b23bbeb1c2984c69c0db29c44eaab59a15c8613e1f96f936e83359a57d51d7cb85c386dfcda1cd48777e6f5fa4ebf2cf339e1b2a9c2bc739c2755a34cf1d33a7226b372a59e28dd0bb591e792a771e68d3275d56e922216130e00dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x10a01000000080000000000000000000, 0x20000000000000000000000801fec90c82000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1080d924d7b4fd1af5e1d31e0a956e36580f4178217c8ed2a04828aba2d1cebbcb5f204754e3042f516358a66f1ea312e2bc62806b4f4e2ac76ccf7120bd2bbee89d09afe5c522634c07790015db681eb954f099ed0392a168548571c19929d695da95030469d5263c1d56e5aad538ca428501b25f2b4af54dbb19165578462f56d395f2d5703fad9633c0c57384909562d93c7b678c2649d6750bb21ddba41b9064b1619d23cb9c7b675cc06034963959d1a7f36cf7af5984b62c16bd7b6cc7f6d24d730fca36190dba031840c6bc1c3304a172aa78695cadc60695f5fed1a13c47a62f51aa647a9b5ad788ea9c7a30e7191213b9e1872b8481c6fc1c333da37c672b70c2f14b8ca6e9f0755a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x10a01000000400000000000000000000, 0x20000000000000000000000801fec90c82080000000000000000000) :=
  ⟨k 5 8 3 5 13 0x2d65ba2c1d76911132bed659e8d159857dab8c88e5c6632e3c1b351837a2d8aed56b9a46b71b0c948f6bf0994af71f1fa3458bcf955ed6bb6e5e1346161aa8965346fc18cd63b5fa38cc5e0c0bca69115e17a1306a4eaba5b192aedcc16c2a8d91a32e6f343697370d59d3f4f1c0ba6d12cbb9a817428384daae1b5715a2d6bf0be04ce876719c390e5d3c2dc1df302e7c2e7659245bd8e63fc4e589475b59bf0d1afe30ae72cc1da45b1cdbb61b6af574fcb55ce5af5a6cad781314b0f2e1781069c0e32c4d933a66cf2e217c4f36b50919d082bc19570cf76b5e75ef3b79d766dc6bf0906c4d76667ca654e3224e07cd9672c791a81ac138adce599258f8013446e12c9b85c6ad872cc1873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x10a01000000000000000000000000000, 0x20000000000000000000000801fec90c82480000000000000000000) :=
  ⟨k 5 8 5 5 15 0x1ed5af8409bf3469b521433ec873c5a89cdb15bd3e3f07bddebb00d42ec9e3618afbee891ae44e1ba261be0dc26e587007792cc87f2cd689c24370e113d50239f368178af8b81e8ce8168904d55e0d5c560b4dbb7dcc85cc0e6ad59570de12eee21bc67082b03d56a4c12434af46225dc0bc5e8957a311b83d2eed7c57c38661c04c32ab4af54cf091adc9e6c82ef8c8d2e667c5197dd0b09ac7c771ac789455c335509a61a86b0e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0xa01000000000000000000000000000, 0x20000000000000000000000901fec90c80000000000000000000000) :=
  ⟨k 5 7 4 5 13 0x68d0284dd7c6f620ae14e38499189c67a91bfa957eb65e0f26ddf678c89d596701b9708a6431e258a58fbeea90fb8de79d1a56c4c93085179b71586b34dab2e560251778af0629a1b8781a8dcb0fb35d89278e35025afb1825af5db65c0d7645604e86a8d180c39da7e98be26d315d2a8627a70e71629d1a55ef85405671a01c46e5e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x80201404000800000000000000000000, 0x20000000000000000000000009fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 13 0xa5a57ac6ba16aa243bb56359a6b6b8108129e38f739da87fe61ccc6cb46f12ec51941c2e940f946f2ca0f691925b13bc877bcc564a3cdf28b85f8655ca5f365bd38c95eff9ac412725de6cfd4f1cf68737ac46e429d0ee25e062d622df024b6c8778164d06591395043bfdeb7ae4ceb953a688d29c2c5ee46bc18e784d0b01a246f74829515301de64f2a70c431d28f950068106be5cba0e06434482cd78bde1ce146f4114c4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x80201004000800000000000000000000, 0x20000000000000000000000009fec80880000000000000000000000) :=
  ⟨k 5 8 3 5 19 0x5c824b99150d0e74a81143f77b39b32a1a4cf45a67c70cdd22df1fca9e3cd356199186507a9106d9c3de8c842c0f443b6ce35b66c1841ae7c7dccd6f203b5a2c40283426b9206a23e2a533a9739f1c288b1c08c86486830ac12cb30a99f721a23ebbcd81240e544887aa4c723550ef27b54d09df3cdc3264e410d06c4d29c648687356709ad866b1192dfabbc6f25ac5d9cd9a28817e1b5b0d1ae1da0e7c590a5b3f8d1e66141e6694d59676220e29a299e11a18d2bdd2579164442783557397189967cec48a64351b901c83374c334fc19dc7aa875679d4a29b2deaec4d298ef432a5d8f62849a790b939a6261cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x4080201100000800000000000000000000, 0x20000000000000000000000009fe884880000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x2ad5265ec952e748592d4205193833a7ae1bf2b962b9b72fb1b1381aa3c5623270984d422ad1a66c2a867a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x80201100000800000000000000000000, 0x20000000000000000000040009fe884880000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x22e9b656f0cc264d93f2bd4e9ef866e5f5e654f9250d2bc0bf58aea7cbe19e134689f3e9c728e8e0a3cac09b217ead8d89ab4588d1fff775678c76ddf37f1c562f867de3b5bbb0d8aeeb55aa40cc3223b1a8d29e2a57c55661cd49e2a17e38d027c6a5778664ec47281d0d83827154f8a77587334aad461120784f4bd572348de348672b5c8399a5cb5529e114b2da37c06276ae90a6594ae77c5791adca2257c205775c294db2e2ba57c212ef76201f15e181cc46c911bddd068538a6c44af0cfafd5ef86e1cc19e5ef09b3471b14d0b2bc5a7df86f05226e88b8d82fcdd285c53c5a15b11299281e1cc19d8e0b14c370243a21bd2709a6d1a25352f97e91395c37a4e103983b1be528c4e86d0dc2694d2d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x4080201020000800000000000000000000, 0x20000000000000000000000009fe984880000000000000000000000) :=
  ⟨k 5 8 2 5 17 0x3ce5ee509cbdc8479b4cf104394e5ea4b3ee4410fc16d4ae6b51995970e85646cde3295cb9c33533c39f8be66304c1e4aa5f2b926792e4a45fe270284de5c9b8bc89cebe9d0e66957b1a533c837f50252709ea32f6b4dba3311e57092caed465f311d170903f12a76b4cbdad46795c67099963fd33ca81350695c384342e14cfe523c88228ec90f1c1d6793a0ef6b3128dfff9eed3e6437083250211a538533cd4699b039e64dbf09eafd48167298ef5c05725a84e068305e00366988f2b7ad56e5f295067e51e64998c12efbb4417108e0785465c27afcaeb235c0b363d783f5062971e62f5c6d25ce72a66370e55c6d1ae634838cc690e266c74a65b9cd3abfca1db689fa8f99132acaef2856b44753d11086560904a9c910a0b2e7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x180201020000800000000000000000000, 0x20000000000000000000040009fe984880000000000000000000000) :=
  ⟨k 5 5 2 4 10 0x1a40f1552028877f990d29d11a5f28725a878125be5299c43c0bac0b74d17f5e8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x100080201020004800000000000000000000, 0x20000000000000000000041009fe984880000000000000000000000) :=
  ⟨k 5 6 3 4 9 0x8fbb429e2416536175ac5bd725aabd14d8a62923fc579ac5307b2546d588c1fa366e9538d10c1aa5664b2db0524c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x100080201020000800000000000000000000, 0x20000000000000000000041009fe984884000000000000000000000) :=
  ⟨k 5 8 3 5 17 0xac9f7b5a8c43eabf2e5714d56ba7ab04defec36d74221683757c9901313d34748af5b62b8704f1d26907495da23629bad43de8c9d25ef8ae5423cadcbab92cc6d650bd382e87af2fc576fd76e713478432d299b50ffac1512f5f5873665250f9b60bdcde7e88e354a69cd79b60f5114f802fde1cd98298252623b7ee120701db97b91779a6ccdcc1288a7d5b56e9139501741b750b3aea1c877d0f5913eb74a1f072da644236daed32fd5964dbfa190e23cacd9966330343badc0c4dffe39017468a578629e1331adc89af587332d133dea52a4e974e60c9ee4479590df395ca1df962bb565705f2fdf038c87046a1eeccaccb28ea1f9c7521c6c1ae1cc26fd11995a93850e39024c9c2d04c937a11bad09aa5df99596f41bc9129b94660685a0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x80201020000800000000000000000000, 0x20000000000000000001041009fe984880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x18bb4272db2a85a002a57bc0b96eeae4b05c63562942e57e20c868d1ec36ef62ee6d0bdbb4a529d9ca26d2c37998a3f302773469a17b93583c4797d0d9399e1cdd69b3a8f324e94f344cf2fcdebc18d779a536ecd712627cafeb46a5b0d7cbf7a20282993a1be77344deb11f5326eab209427748cf52f5d16f992dd227422dfd0df6695dd25cc0b844f3347b2e50b7c88df9d67543119f44c8759bbe4923519e25c7adc6ddec7a924bf5a26ac09d26790f0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x80201000200800000000000000000000, 0x20000000000000000000000009fe9a4880000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x7499e2973c96266fadc8333d5854c14cf7202d73a40bb374fc196da52ca0f4b718532da25f84f1481e16126e8e152be920e6b519e74f1481ea5a4d8585b9d89e6a604e29f8c13c36f3a421abb5aec9ac968168bb9326697acf36b44763225feed6b91a96b5abdc817fce69a24cbbd6e5c92bc70464b63854d14cf21ee78805c562954ad667ee6471b6e695667c6d03f89190cd5e8a6c9eb988d1207c00b7b9b2dfe66796547a5b8cc6636c112e7ae2390a674a627bc4012d218eef1b3a30842e0ec7a95cc6d59cdd3fe867e199e6196e663526cd0ceb4f5eadf6fc43390d29cd763569b2cb50695cc605b13c541b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x180201002000800000000000000000000, 0x20000000000000000000000009fe9a4a80000000000000000000000) :=
  ⟨k 5 7 2 5 13 0xb30dd677a1cd6a14d22815cbfad5757131ea62b813624974973cd41309742fd69d735a1c4744aa779a89dcb04e8e3019e4429375ac4438e68803ada20037bfe64311a33f20c87f608d21cceb6a1cc982d902a34c8572374d97f353b4dc7035cba48dfab506c4f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x80201002000800000000000000000000, 0x20000000000000000000001009fe9a4a80000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x8a3c92c4a16a42bb3341967abfcd19c47f9343a8e06b96834550b7194d70c7992a5568cfdc75375a470242d06c4c12634cb35526f4cb5ce678ed561ad463d39ccbfc9d6032a6092a1a9d303de739ee77254ce864e8b15466ed92e06c1f24ee3b3477fd46d9239720138906685a0c0b35a5b66bcfd83be6950cba3019d2a91b85b419a8e52e3c5e5419963b652048372c15efa0cc750fc5bf02d8988d03e4623dccdf8e397b2dae4dab25c60b3a3e62a0711232da75cc6b973e333b8eb3016916e5f0ba7ce6b2deb971bc05a0c862bd1fc85c16699650bcd1460b8d100ce4056bb548a952e45ead9a016c4c97e94772e1686bd765b4e903ad4d371e9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x80201000000800000000000000000000, 0x20000000000000000000000009fe9a6a80000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x42a1c9ba55c80b69ee0b5aba1a84ca41937406a332238c06ab703855a8762851bf06c4fd6402d71cdfc2925791e447485ec42e6e971e0cc6135efb213e1d56dee626594388744714d546816854000a10663746c4e3faf1e9693433ea45cc7a7fd6519186f53a79a44645ec0f6dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x8002201004000800000000000000000000, 0x20000000000000000000000809fe880880000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x420a53154bd8a466a0a94d3225e4f4cc1297ed5f7ef38fb81d26cf0c59a546b24ca6952b34aec6c9046ab362c96a5e8305d1b0d149d767521aeebaaf73b9abc47e42955c6bb1a255e4bd2512a7037ab7e695b564b6d3b25e0efcc96dd629afcf8688d8b29a55d2bbf7f20d68a295a0cd9d26af4a55704df7c68fce0fe94ee24c968ed7aefbac1fbc0f6ba4b0d4a635f16d36a828680414d93fce6d860d37e62b77b142db0fe0634fe8da262bf5bd5de4b40b9d40c7982ac84d5e6c3bd09298255243afadf9a96eb5df7af7349fef5da6af3af048dabfa9a8ac01b57b53eb7e7a36bbfc5e991fa559c0fd3001563f3a269ce8b61a9de8bce6af4ee8f1ec461ed60b133690758955a7362cc6bf7abd8883054f71b57a731af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x800002201004000800000000000000000000, 0x20000000000000000000080809fe880880000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x2cfad1bc4e5559b35d271a2d4293fa46fd2dce597beefd2f2e4b6b3623f1c2e1219e5faaab36d52569ce1a56da1dea86b119ab8cd9a2d93fd2b3490b40f3ccb52578cb0d0af55d2a27b81cf03b55d33567fb7cbc715b99077dc9d3df84c69c64a6d52b3a5d2ee68ad57f9c27f58d60d568e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x2201004000800000000000000000000, 0x20000000000000000008080809fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x9b7425f836298f0c05a044ae8b49be992eadf36a17a12bdaf7395df3e9d278412702068d68caec370b853a2e06a1680ef1b619540ccd74b1379b6d9ed69cfd44b9b1d3f40997b58d58daff4ba5086be134ef390bcf6cd1d207e314a77fcb0e06966d1a7b5e6d9bf36d505634f3a0ff3b481d3c7b95dfe97a42f1a0fae32acec63ccd61fad16d57df21a9d24832d011d289c8217a336c37e2277f619f8b7eb1ae6be5b1f7c832dbc7695710b5f431689aae67e2dacd55feb1adab7c81743c6bef906cc46b1fabd58f11b6ff25b84d8623bce17909421a0c96ef7b1b84daf12ec575dabddbacd76f84c06bb7c2ec7ea9ad07a5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x2201000400800000000000000000000, 0x20000000000000000000000809fe884880000000000000000000000) :=
  ⟨k 5 8 4 5 12 0x193c732e537298fe38d32a0f0992aaddbf8ed48cd8e236089546a588d849d713dc395e3b0ff6e660e241ac955ba8d4b0e7093e3527ff0c0b16870dd665d7325d73c74ef8aa5ab3b2251ad19d57c5fa736adec7c2b0c492a65f0c86d032f57e8fd3845bf031eebc7e012635d2717210b2f442f84c46b1df947aad06c4e06e0d026843cd567943d926d0e62368f55b1305a17ad428dec4f09fa8171a18dabc39a39dad91e237aac10e6ace76c0ba55a246db75c0c26334cb9e519d5635a97e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x2601100000800000000000000000000, 0x20000000000000000000000809fe884c80000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xf4fa5af4acd68d3d2d582d52d472b58eea8452cd9be51bbd7a528f97c90e830c6b25a3788d64bd7658934c9700936e56b58a8dfebb1b9313a4df1cf4c96627f817979a924a6a7ad369b3902e769b363e4d55ac352bad2bf2d912256f58249ff6a05fd679e608d8ad6bdad9684f524118aa17620d2ad13fb57027674aa1ac346b3ca1762353cc81361a6d52d368579943d48f98334ae35d9083714d6912eb69b449c9311832d375fc6497123d61cf26c9e9c65b155cd6b12cb605952019c335e131484e181a15e698a91e840cec7f5d57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x2201100000800000000000000000000, 0x2000000000000000000000080dfe884c80000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x8b6aaab87166dab565962749b3f0d47496278e894897dbc654b02fa5ac55ca821230e7e95a64d449a6d4f9354f441cf168aab02cf69a6b3d0aa3c9a65a7f5e8d86c90286f09b166a9eacc39c65fb952cd53c3994d32e47aab8cbf72a29b55e32fcc39865f9934abaac0bc51ca9e8969e57a36488e02d6759b459b2c6dbe64ed635e92bd869ce1a2d7a45bddf06572b4abdbf12d5d9729a8d89ba7c281a52feb8188dabe1947ba21f479954a6b3619bd7f91a3df6af7c8c3205cedf39b15bce50acb4a739aaff227925a6a5ba536a1679d1a359f924ae3b64ffad69b1315108b51b990ab9df79bbc4694c5688560605d8d4af5477c8e26b339bc52b742abf8693e20eb9eb5d5812d3227d7caadcf31587745b278935457f208aebb1b034a709ba93d6b7add242195595f0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x6201200000800000000000000000000, 0x20000000000000000000000809fe984c80000000000000000000000) :=
  ⟨k 5 7 2 4 13 0x20688051239694def0cd510fcf2013a212d95beddcb0215a43baf86dfec399e2b6b764b5c84fbb648b7b97564b48604e4be38a58f602789a95c7688c97ab92d8992d93c56c9fe31489e76c96c4d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x6201000001800000000000000000000, 0x20000000000000000000000809feb84c80000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x2b5ef25a793669cb1a6d4ae1c42c569de44034af1095c3885be5f3ecc9f49e4b438237af86d93bf54e92b8738659f4dd70f09a0f420d26edafb3be3df0cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x6201000020800000000000000000000, 0x20000000000000000000000809feb84c81000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x292840409caf8ef9726af52e41c52c2a68f20dc412a07eed44aee47582873ebbac128dc57ba4b57611ed189ce93bdcd9a26539cadf3f7c041a65ce72b23dd8d3c986ce9879a919f0f324a8cd4bb1a2df7f8fe366855c1559df74ef812373c3903508cb81ae7ad657f4d92b3559b9f0c46743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x6201000000800000000000000000000, 0x20000000000000000000000809feb84ca1000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x72dde18db3e9d9381eb6ac17a33ce9cb43a4086595f0ed5aff533f87ca67951cbf56bccf5af09e2f447e3bf56e41d13ca7ef15bba7eb36d8e6938cc734346e443dba48a7af726354f4256674e8b1db20c873675672351be1292ac0270db6ddf0587d115c674bd042deb118739daf7dcf40bdd6addb23dbf2233a58cdb88db5422a773d02ef7dcf6a805eeb04e8a7d8d08d9d1357136e91bd247327bd663692f5dd66cc7baa7de6bbc736336f634a6e56f3fcd8026d59533532f4992e8ceef1cc9e6c7ac47c3e5ac4d29864d823d56e6de89ab8c850abd5df62dbcf14be1b1094d91c6bc16fb1a6c97e1d67773c311ef35cf07ee4afdeb308e06c0d7ae4b52c9589873a1a4b5ef33ceb870cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x102201000000800000000000000000000, 0x20000000000000000000000849fe984c80000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x12d23e6d72fd295d584b5680b95a079e66b6264b7099d64b6698be11eb43e6688394b47c90775660583f4a9e2b378f70e3e6ab02f46693cc0ccd87a626a494cf327b6416d16a587304cd09e8b09f6d4641e86a0dd51847839da9d11eb3c33aafeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x2201000100800000000000000000000, 0x20000000000000000000001849fe984c80000000000000000000000) :=
  ⟨k 5 6 3 5 10 0x25a1ca4a51b3d7fde945a6c5d652bad186791e4cdd1b4dec79b72bc5ac36b92ccb3cfa81496ca64e5b9b262bf525d568381ae52ad7c2b561361b0378f05d5665a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x802201000000800000000000000000000, 0x20000000000000000000001849fe984d80000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x29397b96e5976ba120d16e6d7af41726b11a2c4a1c6edf0563c4d9fa8441ec4f5b562925facd9d299e74ca859b66b4190cb28792ef5b91a42c0b75210b64c9681497cae442141992d11c167925a05cb25a0ceb7cb2a0c46a503965be48ee4835ab05c9b2b5d9df6cb925d8c568e43b68e48694dc90b7ca310b826862bcc21d8e19960a3453726a1f7c1094f9439d8d128cfebdcb51b2921cdca82cd720e464ab02326434755e6d86ee5b9fa7292d16d12285335ee7721cdca4b11d24386cc2699073410e19201783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x2201000000800000000000000000000, 0x20000000000000000000009849fe984d80000000000000000000000) :=
  ⟨k 5 8 4 4 13 0x69d3fa60fa242c7be2d16d357cb27dd19f95f474c93a3d6b921b9faeac9f60f871b7eb291dae9287cde83503dd9279ca83fd3940240db367997b58a60f51b563b60e6962ff327d9fa06b0fb424f62ccbe1d8eefbbde9337e131ef8b673cad36acd408ef43828562e9a8cbfa5a664cb4799f6f27fa02c1f0d864a9c33f9746335fbc9eeb75f1ccf1ac16e81e417b9fa61a67fd5166c62d1fbc442e8cee2911b0e88a3a4d9e0ad37a022accc9fd51688f2b29ab402c6bd1839cb11958d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x80000201200004800000000000000000000, 0x20000000000000000000000829fe880880000000000000000000000) :=
  ⟨k 5 5 3 4 8 0x4ad65ba3d5e292ea93a33c335da15a302d582b408cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x80000201200000880000000000000000000, 0x20000000000000000000000829fe880884000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x2e2cd6a5b99bd4b4609bfef0d89ba4d48a6fd5fef96ff372c1265a39a60a67fe45b48d96c910f9423ea49cb648307e50330532f461598d16380a3c96caa8c2819d6647c5a24ce820f44837925160a0dcea0f72c122f8cfc40ad5c132cf9638482996200795c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x80000201600000800000000000000000000, 0x20000000000000000000000829fe880884080000000000000000000) :=
  ⟨k 5 8 3 5 15 0x15892a34c4a241e5d0d1e2ed71de4008d018cd44f44a4d57940ab9406372d961be8cd41589fbcd18d32a59668fd5a55de907b50139a2c4fcb89a6762270abad609650e638310a9e558c136ea0c15170368bfcc9b78887261b56939aede0cc22cacb7b791064deb01bb31499fc83681c29d0d038d02ed0b3551a59a830a7e7b3354a653be474970280d89f974371fee4d2433818a7c8cf59001594ee195699dee9dec40e1e7c6d4cff7ebdd853fdefc381b37af5ac16ab01ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x80000201200000800000000000000000000, 0x20000000000000000000000829fec80884080000000000000000000) :=
  ⟨k 5 8 2 4 16 0x44c375554f1eeccab464b0df440858fe5c24cf29619572b58e4b8431973fad5209509cd59cad33c2c35485713b82cdc21b83f4e5ad524b9cad2af2b11a9dc192159a0f54d40b8d28f1a61a958f3e190bb5c7e7e25066345cbf12872d4e5ee2953e66b446176673474f9f037180e52435ef2a48f2c4425cbeb466906c4d29d24a959478f11267d1c257275e552494b998fd6d268be2dcb65b0092cd35c06602598a681d99e572991d242bae76a0655eaddeee42e70ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x80000201404000800000000000000000000, 0x20000000000000000000000829fea80880000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1cb85faf4ee4bdc2e1c71d57085a0b606b09e26a61b36d55917b3614b7e5393983c7660d395a35ed6d80ac34e61cc16ae457b6cc67b34f099168a098c15cc968a144e635eed25f8ce2aeea4ba470f07ccd0ab8d05380c4b6e88dc674059b53353a11fcd0755967081cd3d6699cb2830ef23d9b8410f59ae940d12f4ccdc6ecfa690fd1c09cc69335efb2d22306bcad8cb247a2c0d060a35c14298d784c4688b0f79adb2e868d6035eb16c915310830e6dcd3329951e3d634d322b7793564bb51bbd695b0e1aa469c28f05a07e095a163b5fb95e3cd4b8c418db2c4ed2c403ed58db2e06b7ca0d29a4d100b5efd3c16d16bb6134da24c988e407347d53b833f5bf5c81155ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x80000201004400800000000000000000000, 0x20000000000000000000000829fee80880000000000000000000000) :=
  ⟨k 5 6 2 4 15 0x861c27c34cbad086a2849a6c0e6c1bd07d1c68a0b24d2b870550ee3c0c3c52b82d21b83c260799b830bf031856a95498eb7b870e09734d67cb354c0635e354949a801c41ed313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x80000201004000800000000000000000000, 0x20000000000000000000000829fee80c80000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x166c3ec36db32d31a9053bc85761b02198255c39b96aa15a261bb91570a058ace986350c3039834ca1e2403a05caa50715aed0afcaf5358327064bfd654b4807af87cb797ae064a7780258115a0e19ea5f347c8e9a279266a5cb2d870a99b2d736a8342de86829b8e540b8d10f5c81c6b548579a41e38dbef088df146e202bb9331c261269b44837bcc8d19ae64bbd08f8615a0de3c46ad25c2ce525cf97a894fde48a99f74da1dd9923cdb14a5f5da892c40d76f3721fca42bb978a2e7f48362694d12e783f44bd2ad868aa42b6155aa62fbcb964b471ec5cea65728ad192e756523aad07a9e203985ca08ac4688d8ad73c7816a0391bc7318330ad29ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x180000201400000800000000000000000000, 0x20000000000000000000000829fea84880000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x4ab4d1a229cdb9952ede0059592950160dd32bf439762d77356ffaa1a64fa2acc654f136c44bb7bc95ea5d5f6d68643bc677dd7bd66b7359a672adc990d5766d9edcd582395a4386baaf1302d57861cdd364b7d0d7be19f4d818039c0568537034dcdf297be61995784eb3cae7f600de86d98820e8b2879ae456a1bfe1e562a2b83b25fbe5a9fd119f596d722cc0976e47d16edbe25df11d8a5a30e629fab50387028e5916ab17f0cab64913e4cb95fa34295b2b5a9bb795aa3418d2a5011e84bb7fa43d8ba3352605daf1cceaa03254bd920372c16578604b5ab3aac10ee14abec300b71a67e097ed0d5d78adff93adf3f5f1bc8d21d4b7e9b93c21d10df2055c20d75f33b1046a354c336f1a05c55731e2bf31ca87eec4ca9da588a47e5a76847f5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x180000201000000800000000000000000000, 0x20000000000000000000000829fee84880000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x18ae584b57640b506e5b6aa2805a9736e053cdb039a68e57b0d178264200302e19e2b9026ab5670fdf09e589833448fe8c81a676499f8a2b51da81ec4dc293abcd2caabc4a35670962f578d00b0e6e9f1b5787086fd3bc884eef5bb3b54efc46e76b79516bca59b9af9607a3c05ce36b726bb329287624d774b330a7d3486bd68503c1959a46bd50170ce0b451b2de50b2a7baed592c4db9c0ce799a2c9645b7c386623a1ac9018a90e631d53c575e500839437eb904c91ee840d7ac46a3527336e6f1ec370bdcc1bbe015772d82578b65a39e98a0a72b5898b65a3935ba62f0a60596d33a9c39cad81a0ed54ee58aa4f8846820f7346ee5a57ca87b4c06047bbeec5e97bd70cc55490015eb627f5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x80000201020000800400000000000000000, 0x20000000000000000001000829fea84880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0xa12ab1349d07533e2a8992de2c06e5e9401dcd64fd69376fab72f2e69405a0b97a50064b78b2cdcd789502da3f2b4a33314f4dcbd288381dae1336c2a91d9951960a57d61cfc694e76ea943e5e5cff6c9f8c4bd4157d54bf8bd54bf8fced884a62a979b3e194d4bd89edce9292da0dd984bb15f6734ff6b112f400b444a32c933a95e21000cb770a67da487635f960f3661cc0b3c8a60bd9a35d5539950119783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x80000201002000800400000000000000000, 0x20000000000000000001000829feaa4880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x13214051e0576dd43a8f12c7a8a5be7b93a7abaa648349b49baf3bc4d36d8464e33202351bf3dcdb605be6e3739ad60b35e2895cbc5056085794856e39c8533b9d26b1bb2dbad460331a642f51aa7581f8b3c89db688603a021950964f2a250211a07161b85a2fc7076b416cc86914de0a076281f2dd0374490d48058809b45f869571005e6aebc613741b90e00938615a57fb402821ab435ee4c682f267b2a4a5e6435d6745803da417bb19b77dbeddce33e6d303404d065ed96df746b400b8ccf2674079c6797bc9a2dd54a9deec8643426897b3c068167906f6454d3690d2bb4ad19679d299a7599400a00d56c8468349b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x80000201000000800400000000000000000, 0x20000000000000000001000829feaa6880000000000000000000000) :=
  ⟨k 5 7 3 4 15 0x6da6934a736db87904b34a331def589e96b9e3d6926b8dd48a3beed2c8cec0f764d72cb731a6b975b669ce123b8d2f05b6a9cef2e3c4abb54ee34566046332c14042566c548ce73503706e0c639d2f479b38b518cf46f4127d25532cd267ee48416dcc0989873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x80000201000001800000000000000000000, 0x20000000000000000001000829fea84880000400000000000000000) :=
  ⟨k 5 8 3 5 17 0x2368ff489b8ec1ac3ba924e0b5bf03df736c1dd4929f4ad6b9038732a60ac425c2608664b735062039b73c48734d7266972e8cb1d99cd26189c26df5506695dad118772accbb5a3483fc68d7e21961dc0b14daa71db9841c37e2cae152e1135d98119d66b116f7cd8f783772ac198f09e969933e522303bd349487529e0a389a9544e5cf85b4412ecb6b973e33311ae762073bedae58e4ddce6b54cd527df8b8f007b92c03aecb356c81268cb4bf8f4351394cd369e893adb68f732cc645e30c453ee979535503d165fc1681c16a56e4cf865a17892f40fc02f620333a4bf103ad697899635e6d15a2b42b8118cd5c22c3324ac12eea189b9341a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x8080000201000000800008000000000000000, 0x20000000000000000001000829fea84881000400000000000000000) :=
  ⟨k 5 7 3 4 11 0x23f404db40bea8bb556769c4c665e91e4b6ab3b5fad736a74adf29cb0e20f9681dcf70a90af4b7ca1ed786f9021a31ae4497dde1dedde793d44e0ecc6034e19755e2a654bef3add350d8d46b773555a246f1e7160385002b108d48a973d6afba268835a032c15f2c7ce7b95ae4688feb31a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x8080000201000000800000000000000000000, 0x20000000000000000001000829fea84881000408000000000000000) :=
  ⟨k 5 8 4 5 15 0x2dac91556f94e5a0e46a1c0e626ba281cc056edf578bb9f200b21ae7a89afc3d2f06e37508781a2b40b9a31a70cb8da8ab3c502cd3398bd598205d16ca67d2ed2a9c1fa70686332c39b2dbe5919d0b4129501196aa21f61b73b71979920e198ac317d560b0cc0e4aa5ca86f1e01f8b05a67dab049b75b0d9a32f28078990d6c3429348331a530584bd1cf83cc92b59ba48ae004634215bdc8e39f944341bb910d76617b8d2f546ba6b1d06f92c871076a1ce1a569c44ab008cf036b7bbcc66830199755a38dd2fd503ed6f999ed72beb4705b6d0232e19f2d2f16c71da157377214f1334c35a41b28d663f4c310e090af17f0bef6a67827cd0b1da4592e966384a97449dec3503580d29fd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x400080000201000000800008000000000000000, 0x20000000000000000081000829fea84881000400000000000000000) :=
  ⟨k 5 7 2 5 13 0x314968d365504b5b9ff2f317b1c292f4af24ed2f97660445f0d6699695a85253ccff096994561555ab365d573dab8aac96ad603250ad532d2b1af1abfd6d5e95d5915f2d06ea77193f3ccdf9583babf14a652d603c5cbdf2b5a52734183794a40758287841b85e95fd695cd5438526795220d22f4fdf7cf11ad29dab8101cccbc063⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x400080000201000000800000000000000000000, 0x20000000000000000081000829fea84881000408000000000000000) :=
  ⟨k 5 8 4 5 13 0x946fe3dca163b90737c99c49a219b242b81dcf352da979375dba52900795c33c220c972f54c0cb267e20bc1b8281dcb02c1754c6aae70bd40d784c86873d2d668f206f00ef0c4ae26bb0ab8f348902eaf2dae5e2f27c5796d72fa47671b40be01ccc6e36af338d665e28970226d44a5e45a4d927c3b5e3b1d2fb2ed3aa4ccf1e6b4fbe62445b2be5a7c480315a2b232a6525663d54bcef35527885ea34b321ac18bd68b26386164ef5a03d2b41a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x80000201000000800000000000000000000, 0x20000000000000004081000829fea84881000400000000000000000) :=
  ⟨k 5 7 4 5 14 0x43c7e9eab27facc816e3168b04ae52b41e297b10f254106332d974b0e6034140f04efb7d80d0a653b8987015dbe9ee30499704a0cad89c57d128721760772ae86b5743912124d1ac0bc48d4d2295999755823b5154634659ac2d0a60483158bcc8d414eb1552779bee23ca31ad00e1dae2c12dbccd97579b824bb32c59ee4a9a2c74dbc732c72e5fd695a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0xc00201002000880000000000000000000, 0x20000000000000000000800829fe880880000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x65e9af4f1ee56b49a19766232da5cfa9bc1325a162ab7bb7222da85870078952112101fd697057eb92ec6cb553c4e8e93528c3613613472dfbb335926233270b5a95ddeef497a7a4d093784d7c986e4b15a93419dff4eb0e00c43d689778216f98d76eea4f80f0b5c996eed2b445dfec7698d90e4fa6c00acc3643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0xc00201002000800000000000000000000, 0x20000000000000000000800829fe880880080000000000000000000) :=
  ⟨k 5 8 3 5 14 0x46dadacdddbbe7f9b9345abb5a9e1364d642999da6bb72e79f0ce1da439f2c5ed5ed205c28d5d09c3e57bc39c979ddf3864c9d1c33f45cf2ce6877b2923d64dd0cf1f49dde5a73588f368575222c324228ada6cde00ab862ddc9a77d96d968a80eff70911bb3a196d3a76e4a5362b0cd87662335b84cc98afd20d11b324797558adf10b5db8ade1967782b5c9bb7f4f0cc9d0d541b9d2dfe1eb41b35ab7c6d98187026992470fcbd2db3e7664a48bd327cd086f6ba2d23cb2cccf9e9376e21d31a7cff9e372edc8bc261b60fb921fe37c269519d13ecd264fb2c8bf5a69d37a796b4ecd99ebf5997bb48a9aafe645b9315a9407ada7c05cedcb925b5764ca4fbd9392aaf1302e6c962b7c8f98304d5d86e4c338ff1eeb31dbd66c560b9ae36e17d6f6af3c51f0dd3cdc32a30e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x10800201002000800000000000000000000, 0x20000000000000000000804829fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x76cd0ad15d9e72f1e40ec0fbb2d02cbde3321ccd320409eb54c1390088684f2fb9b47859cbdb672f19f8cc86834cfc5ac4ccb280f5d28821a130cd3028d5e978ff13ce87c365b334c9a1774a17a1c32cbdf658933ce9eb7c8d15a0cc07891d867c1af1aa65104372e837835799b29aac839339a734972f6fcc3394cd9a93a4b5781c27168f0a9fbb83ad4883408382301a24f247526e5ccbb1eade3d1265fd2d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x400800201002000800000000000000000000, 0x20000000000000000000904829fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x32df3ce96be7e8d9bce8f5f17548a078276ee5f73e484c2643acf172c1310ac1193a18a8a953f74bf888b21b6932ed254d0b219e71bc27288697d278b7ad52d5dd2fdf69278b38561a53b6af87b49aedca886901ed94d13ddc6db26cfcbe1ba6b2f7f9553a40b42e66cde74aad2b2c49c2656b0e0f650641e0149b0d03957f2d323fb6f2dac34783fbf1fd64a445781eb2a4ccbb1fcd23d2ff0d9f3d89b3f5f16397be12a454d2f949d352f58ed9495654fcb01ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x800201002000800000000000000000000, 0x20000000000000000004904829fe880880000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xa916e4a87d972fd303d0d86d930d921381d0bf2d54c6e9689338f778605a0d11bd6790e19e5244edfa99dd76e2c31e8d34f977c3c99c208f8603d576ec590d86bb72bf97813fcaa4b520d7691059acebb721a243719d2846035a7e9fa52f6371bca07aae211aa58b852d330780d1f3c1e99f83021a277e0f0f9993a18ade5a7dc5851b2ae7403b8d2a02e7202cb0e689e97bfe9f7a1a138b4488deb4576f842c9f766e99c6e7dc0f0b50f2261b93a56047b2d666a5a66ffe05e10c77b4293dc1dc8333e6c53b586ad0b305a9b0f86c9a632bf7707cc6b2190d64b9323e2b523418c1d2a4dc7165b7082086b2d43df99934ca908755d6d7499ea90f5a7e6e0067cc169aa5dc7178f1eb44371bdb72b8503bf3aae79d8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x800201000000880000000000000000000, 0x20000000000000000000800829fe882880000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x29a8597e02ee6c99a678877ceb5a5a1efbb4a7dd01962982ec62b4cf21b05d9c1267b2d510fa5d0cc9d25462a1ddbc2447d1510b32e769f7409972e7dd058d090594d43d1f4b4668986ee403dfeed432e56b574182b53f853467ed4fe2334262cc4681d890fd1cba206235466796deda8c43f4197b946fb9bfd5432747d2d073ceabf48ede39b374997e9d2fd3a733e79873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x800201000000800000000000000000000, 0x20000000000000000000800829fe882880080000000000000000000) :=
  ⟨k 5 8 4 5 14 0x8586eb48dacb7864fde3b2b97de3b764c970c8621698287f3dcb46132543c0e9a4443aaccbf5b8f94d11dc7445b6d0fe782d57a59ad463955f0c35b57b2daa91e30dd9690d01d5795c164bdd01c227cd662fea423155aad0eee557916032dbea64e810423157de43bb9116e4ccb458da43f227eb970e6299271d198a6543f2aaf4b250ee6ccb259727bc7503cd397de4168056e37dcf0b1f96e63699321a43f2d2609d064f2d3d0e4a65d0eab21b6705d3f8887e4d349f5cd9ac57784cb9cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x810000201002000800000000000000000000, 0x20000000000000000000808829fe880880000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x173c7fc8d2d64bab38e8cc9479ed717f91a16d74d331a2b3f1ea4b2fdc15a32d86337ce9ea4214b9dc19adebc4cde0447b15b7dccf52233bacc600d40b880785a6437d3070203ff31a42eacd78ddf346588d2134a4cc65b7c763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x800000201402000800000000000000000000, 0x20000000000000000000908829fe880880000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x2c9f7e591b59b1689ff224ce6fcd08c7f90508a9f4fcfcba2c1c6e24a3dd2e5c8ee98bc280b0db55dd70b66b61bf905eb25d05c969582d2ce104945b1769c6e8de9693c5c8f1f349ae71034fcb6cad30da34827ac36c0f6bb4b0da24a42d333dc668cd7e6c545cac0cb27cc56ed77abae870ff3ca7cc49a3593e6b4e5476a5634c0651d7bd6a02234b9a7cc48032da408fc66bb1a05c1e8b04c434cc60b606d763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x800000201002000800000000000000000000, 0x20000000000000000000908829fec80880000000000000000000000) :=
  ⟨k 5 8 2 4 15 0x199c4f1eef3e25e08118c1bfdc74bed3b592a2559779f2c66306615f2f1e95b52a9403edb47366e5ca983633735a67da02e19c299f68d8e3b9b0dd4be91d026c8b698c46aa93559b0f3375c45b7c7f5e23378e15e38cd2b9584cada087b908fd3c47580c13a0483354ebbad2b54c3729bc7bbc2b5264a634b3268a4a001985fcb64e38610c323de4a291456ef01c371b77f1c19a292e8ac2b61a3b6f994e2cc4bb8fcb46935c337c8d394b312e026e3f2e8bb481cd86b733c5f81502004adcb9549be30cf100ed5c797f92095d2569b0ef367f22005e91ef65ccd360f1eb86703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x8201002000880000000000000000000, 0x20000000000000000008808829fe880880000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x6ab919107ef6ed7fa0bd0fc176f1c56856a3ce60b5cbe3e3a7ca85f53fb4e8fc0af818eb39dce867ad6035554e9213d4c8fc68b58f3901f160a17b4d0bcc754958aa1e062b4d5501a4eff41e89c0f81eff20c2b06763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x8201002000800000000000000000000, 0x20000000000000000008808829fe880880080000000000000000000) :=
  ⟨k 5 8 3 5 20 0x77aedfa9aa07303bfea23349f2dc570ece8e347272b881fc906ab0c107403997440b546cb6a8cecb68f9b5d999c469f7b2d5559ecda08442d69f34ebbd71b636b93f2c077b6af04a88201d8f88298ef5c87476e6b709d8ed99c6dc202ae5cb85a232dd4868d351ed3f4fa52b65be9726939e00e1681d47aa0dd458c299168913b575aa229f9504260b4da55b4d76617ee50093c5a650c3e60321b2b5d854e4fc9fdd87f9d5124f36cfcd10f85ec08754831a2563b74b957a6ebed5d4763e1eacade18df7fbf370389cea36ab34bb0ca1523cda75dc6b9210cc96ab4190d41e93bd542b562d6975b449bdf080351f8fd34772ffdc97e6e2e4fcb05aadf9c2817ce60713ef2d43c33aaf1ea95745d5e1f802e4bde3c332188daad2b257271dc500775aaec703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x8400201002000800000000000000000000, 0x200000000000000000088088a9fe880880000000000000000000000) :=
  ⟨k 5 8 4 5 14 0xda409fa47fe7ca6791e1ce01759de6e14ab68ee5eab95abb72a026ab686d4f9515cbcbe857a4eab75c3cedef9bdc16bf39a8dbbde69860c5f202bf2f33e4f4a1329d998da3df25d7cca73f361a7cbbeb3697ace8d39ae1980d13a79049b5dca809abe07469a4d3bd462a1b4eac3615c8da6d677f8230211b55d2d7609ee6e700b6aec3f4cd28e2bf5a8c11b9cdf93cabc33a778170b76bff0870ced4009e06e968b47bf473adcbf1c6d46f0932777c4dc67cbe595024d9824e8cbdded35db8266b5a6f97ad0846d932603bd0af55162b7a04855d735964016dbaf18f7c3302f0fafdc13ab3ccbdc0d6afe4eebdc8579755e6d3a95a1785b364cbbb306196c90602d7e633c7f04366ae4c2b7cdcd72f7bb61c110d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x18000201002000800000000000000000000, 0x2000000000000000000880c8a9fe880880000000000000000000000) :=
  ⟨k 5 7 3 5 13 0xdcbd71bf699466b1d6a0b4499771dba6490deb4bb6edd61271723c65d8ea4cd51b9044d7216d9c0df272b6ef420b389a59666053cdf9b2d64e9ea4463d5d6428988cc6ab74f3624d366d4d7c5dabdf59d42f546ae423d2d76b778a42e4149f8cb699f8bc226ebe67a90cfe1a996d33f89e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x8100201002000800000000000000000000, 0x2000000000000000000890c8a9fe880880000000000000000000000) :=
  ⟨k 5 4 3 4 7 0x313dc4bf48b688d4ac48e4d9918570c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x8000201022000800000000000000000000, 0x2000000000000000000890d8a9fe880880000000000000000000000) :=
  ⟨k 5 6 2 4 9 0x6d28fc84bf68f92bc483616e5ef5a56c396bf7cab1c0f720c9cf975ee4d6eb42233b4e17842b218207f2fea8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x8000201402000800000000000000000000, 0x2000000000000000000890d8a9fe8a0880000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x7cd2beef9a63b14e54bd17f22cddf4412393f3a2db6bf72bdb6c1f44233e6e36b338d527e40e779a9cd07e7e40c1689beedde687ccc7237381b44f35ed603040e24610b55851f2a92c7bbe5c4ea445b3b6eb127cb65f93ab37baed25cd5c09c9745a248fbb6ab81dbf6ef52fcb7f6ed2cbf6fa46ac92cd558231a73b42b8577016c8eb3a14acedb39e735a56d94bcc530b691c419c015f75c075aae673e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x8000201002000800000000000000000000, 0x2000000000000000000890d8a9feca0880000000000000000000000) :=
  ⟨k 5 8 3 4 12 0x16fd0a25ea4f22da072db6f8b68b34ae465b4a836d96d13778b303aa7b84bb8681608b34ac198add2fc42ddbbc0781d520512b95fcc90ed6aefcd13779f2c663e2bfe884ac19c16ab78bc9c6d5e95c0e931790d4a91822dcce959355b94632eb4752ad568162369b8adbad5b9f1a9c5705b0db2b5ed48f1b74e919992ebd249a935f99aa5e23018cd63e716b89b2ab9580c55697495c16b9fcd84ac0bae509c0dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x201002000800000000000000000000, 0x200000000000000000088888a9fe880880000000000000000000000) :=
  ⟨l0 0 2 1⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x201000202800000000000000000000, 0x20000000000000000000808829fe882880000000000000000000000) :=
  ⟨k 5 8 4 4 14 0x11e99395fba73cbfca5e0dfea0b19ea37bcf96835542ee4cb448e913f8e6bbd57eb1a21311ea373239745e0cd327728a32e8c6ae340da1b6462362b41b0d72b4073085c67a54ec1603a4d39da5bb8d332d2696dd16fdd2d0213f38cd36fc431a8c9406927901544e34e978128eef2e05a4d66db74491e9c6e66a47f1269e1f6f7be5f108f51387b7ae2c0dd92131a745ea6879dd263d3c86e306bf8dd2745a8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x8201000022800000000000000000000, 0x20000000000000000000808829fe882a80000000000000000000000) :=
  ⟨k 5 6 2 4 9 0x89e3baf049a14d06ab059e6dffc379056bc28b0ad2698009cde28c4683745296bdd39f220b84aa7c39745e93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x201000022800000000000000000000, 0x200000000000000000008088a9fe882a80000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x2ac1f290bdcad209f2e99ba98e8bb4a251b98ccb54f8a3d2690d52193a4f974785709910d1fa48cd68a3554a03d729445c032f49a2d54a2d82e01962341be9ff9338032d462cd1683241a8b187993065d5519b973b6d3b3cf12d4c46fdf89b0dbdcf12ec2dbe5a4e36810d7cc34f30672057cb45a81c49a457b53151546664f2d26e5d16881fc3ab5716053ac81fc213b4f77f239e798ad56b9e2cd8765d101b6cbe2116f961ecd61255817936a64fddee0403a54f30ad068ae483e336e9f9a73f3ed4fb824cbea7cba2cc6c93ef036f14d16ab5072036a9046ab44858cd25f8167301d8d46eb9a1ad2917283cb4ad169f2058ccb2da67d1584632d8e2d96a1743f8d47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x201000002800000000000000000000, 0x20000000000000000000808829fe882aa0000000000000000000000) :=
  ⟨k 5 7 4 5 13 0xda2216ea44197040354acd81e2f8e8b048170973d2f35bd7da476c10d0e9880181197b9750dab484f53bcda9aadde4f303da40b41c27cf4cd17daf54aed2344e7e799699f3e36d974298312bd1a9cc55f9e372e8b51c33cb9e9786d5a32d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x8201000000880000000000000000000, 0x20000000000000000000808829fe882882000000000000000000000) :=
  ⟨k 5 6 3 4 11 0xaa67aa6070a1058ff497e8c0392c1d2b33e8a79864699299e4a071271f47994f3b48d3d1d8de3a80a83cc6e2c93d2eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x201000000880000000000000000000, 0x200000000000000000008088a9fe882882000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x66c1fa593d8ac532427c4f76dadbbed935a11bb8d325e997abe90d03f842783b2e0ed502dd9105e285e67dad2f522352b41c6d51e36a6593117856e62fa190d42665d76a170a4676279d5759a233a242f05b1545a57e2168b0690054b3dde798d28b05a15e8666b2c872a82d2f64d50b716e89ccf9e663b4cf71a78dcb0540551fc5ad3c5b20f96974b2487607919f06994d038525ff4a47ac13cd1697015ae853ccd395ca036034ccb442f4bc039f0b6abf49960b5db98d92697e5683867ab8399267fefb9c1ddd68432eab7fb86fc77a33b46757aad0dea33a06c867e919f9f0cb072d3b4a2d5398ccf29a6394c193abe1945cf304d1f6930659a5484380e7ccce5ee5058ef72b010e32e19c32b4cb5a634d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x201000000802000000000000000000, 0x20000000000000000000808829fe882882080000000000000000000) :=
  ⟨k 5 8 3 4 14 0x7572eec03ed166020fc32c8dc8ecdf05ee68b0182e799f95b41992d061981baa8d698d033378556728105ae735e9693f4ab8accbdce0c2944f35c821799e95f8166c903ddf60cbf960d0ad5546bb4ce8a57a5e72e5e5178515665ba9f733f280f5bdb660976f099fe596d33c86158b3aac76fa8b62db2375abd066582f5eeb55e568a8dce549c1251ba2d36e5e655dd100bdaedfc76f9580fc20e79829f0103a55a7d40683cac15d7cfd053b05c3d86d1199634e19f0dd240b3034f321a6a931a7b9790282ad7540732cd7d3a5e520850bfcf04a1e42561b483d3d00665a816647d5a25ed35b6f569ceafad36b8dce69358d3e1e13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x2000000201000000800080000000000000000, 0x20000000000000000000808829fe882882082000000000000000000) :=
  ⟨k 5 6 3 5 11 0x4ad5210de387322f595bc59b1d2ea1cf36ad386517f58cf7af18c379b38a534a37e0e8b461be135a656db552a14b3490d53a961b78784f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x2000000201000000800000000000000000000, 0x20000000000000000000808829fe882882082080000000000000000) :=
  ⟨k 5 8 4 4 13 0x2926b0588d32e95d233f018ed1afc6cdfd5ab6b9e645981d07979a8df935ebc3aa43fe2fb0ffa332f862fd4a95a8ca3feb0ce97a95ad4ddf40825665dad03e9f47e23ffea4de9350874ccb52c39b2ca80ccffa5ae5b2b5688695f17821be34bbbea17d20cd13f824e9a3d5c161b476b266bd2623dcbeb9d1627d0da74f19accb52cd486f960d2c369963cf09cad73c382b78f10e96eeea1cf178f845a6b34fba9f0ce8bfad169ad1e6a5bd2201e6f41f0e19e56f933acdca2afb780c5bb2046b34fbea53ba9247458256b8712f45b8ff353e3937cc9d061fe6b867f356bb2d05c3fdb26b867e5f0e812e1fc4512e7098f332c33358a83568cb52c133791704917c3861caee5e465ee4338cd46a7d00e7a5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x201000000800000000000000000000, 0x20000000000000000020808829fe882882082000000000000000000) :=
  ⟨k 5 7 3 5 10 0x1b78bafbdceae7e5bc4e19b2da061698f7ac991a7c6e409ee6a9e8e54cfb1a4d864a7c5566352d26a082abe93a493507e982dcbc0192da6351a6d2deb9366f57e5e85ae5b626a0f680e945b4c755997c3a4d51b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x880201004408000000000000000000000, 0x20000000000000000000000009fe880880800000000000000000000) :=
  ⟨k 5 6 2 4 11 0x12d6bc8f30d23e897ba7259f086f91a6cf362dc6c9716d669339a6cb01cab140db28321a47fbdf9a6cb7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x802201004408000000000000000000000, 0x20000000000000000000000809fe880880800000000000000000000) :=
  ⟨k 5 6 2 5 9 0xade04c056f2a7026316cae49a5bedfb8963c71a9ddf58e9c9ae99a0d96c29d7e325b7d8368bb1ed4e6976f573a2ed718976ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x2800201004408000000000000000000000, 0x20000000000000000000000829fe880880800000000000000000000) :=
  ⟨k 5 6 2 5 13 0x17903a2c3c6d9a495066c97ab9323d8e5cbb505312729c0c5d8dd4ec9603220d7099e7b5b9d96899745c615cf9254cc4d87eef30f56ad6635c6375c9f8f1226834649a8f5e95e8d5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x800201004408000000000000000000000, 0x20000000000000000000020829fe880880800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x8b4c69093d29cf0a3bc328d91265962e76a50b835896d94e0ad61f50658ef926497fb6482834d4c4f2ada6bb74606446d358e59a6e67fabd76db5a0b3256af34f992db6b8a671b429f81a29bd58965cdf20b338da24c76e72971b285337e064c9337f8d29a0db3e76224ea3716e5dc498e838db3c2be545bcf0017332c54a8dcc5ab5dc72976e87327e1299256bf0e2e06699a80b5ef264c5def457f335c681374ed5535a66006d9349a77986fc49b112d6e38c025c7394eb3e4b4d30e6a260306b3f8890812614c6b85ce4dd32615f1a6e490a6ccdb3036da1cd07097789a45f7a2ee64dd22a55971c64cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x800201000508000000000000000000000, 0x20000000000000000000000009fe884880800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x7da676dae0ce83051ad52c7338d4cd15e8ce6efcc7a62bd6ee6341c260c6f31eb9841deec867b51ba91298c9b0b5eb9851c120c0b11a637af7ae140bceb2873005c131c8d26638838a684e9500291f39d5a65a012cb9b4d13b31cf2999a8c166ca8029b736da39d0a18dc135f532e6d5b6db3c88e0966be011e274b9b1e73778f5d0797d63fc28aeea0d8714fd6e1c4e25f86aae397b425d362c66c5238d4659cd3083826b4cf6b7721b8de7da6d13aa62fc62ba429b259980d69c644bc66eb80f2be31411b664b884e0961db264d431635de7af8223c8a0485ee3b65edb5e6de9ca40a520564dd6db6eab19b71d32380a6478ed66603f4b0fc20f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x800201100408000000000000000000000, 0x20000000000000000000000009fe884980800000000000000000000) :=
  ⟨k 5 7 3 4 12 0x6db078df6374fc14f0432608de5951a15cd66b2a6c5b034cdf59d0a60399a136c8ef618ed62c9680f028f56911d12baa589ab819a4d58b94997baf03826b4d959546334abb1771d2eecc3a01bed50895762d14af026da5cc0675a31dad4279264b3535fa61d8a3b87903bba26c7dedbe2edbee5b88beb20ee025e96fe463932623127236a924031af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x80020100040c000000000000000000000, 0x20000000000000000000000009fe984980800000000000000000000) :=
  ⟨k 5 8 2 5 14 0x5665656f98567b64691f89132672ac50169d2c118e0984d7af216bf0bda494e2d7e144f6b29acc2e73709b0423dad79542eb4e1a8ccb69a6742ecad585caa8d8e60370b6a5a60361a51db21ad1371bb4ee6fc92fb244de1eda673b778f4f06f87db44e46ab60b98f9207e46c3c66e15136ac49aa87feebf5363b4cde75f222b9541109a8d93db364cd5f23bfa6744f0b62da6924923bba2e1585b1f05e29e54fa24170ad580c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x800201000408000000000000000000000, 0x20000000000000000000000009fe984984800000000000000000000) :=
  ⟨k 5 7 3 5 13 0x153213e1328a7a96ae378160af7dc89157c902d1bea47f2f1a680122aeb3a073a02c9fa2a45c90692999342779665c7e490ec5b9322f06b94c8ce0ed903788e8988d35ce6205264d0e6350ec455c2899b0f127c73d1aaf44c9fb25eaba8f69a7b2c532f206b01eaa080e4864bf1e17b965ce0051a23bc990d6e40655b5603596474b65c4f8ac301e34aba8f195785ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x800601100008000000000000000000000, 0x20000000000000000000000009fe880c80800000000000000000000) :=
  ⟨k 5 8 2 4 12 0x1f2677c81e55c369a250403d66872476bf58d6c92bd140b426792242358aaae12eeb5ca55215c31a4a6434c91e4797889aac93876da15ee3b835ac16e450732e6d34e68970dda68922f776a5aeab0709138c0b69a279262b44b8e56c5388e2f3457c99c884675f4df689e434a79358fc4a8867d7db6effab9f31588f2bb1e207e52de1c4a3e4d320099a8170a12685924d706c7dd31abfeba5fa4e6790ee231af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x800201100008000000000000000000000, 0x2000000000000000000000000dfe880c80800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x1dead7b0db7cbc9a27e8c3205c46f33d82586d5af25c0db359df3ec153916adcf3f16d304f70c5fd76ae409d153154bc448f94692fc58bfaf0b69a6ddeef4c92fef0104d4708513dc1d25e6ab5f0916896e3eb41a63472b5f845774ca9e5926c7034a66b545a4d6fd703e5b0b41c3cdd10845bf40857aa58873373c4e8c99162a47b708fa5ce2bd1e162953f0dd3b170751a3353695ed5033e68c0704f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x4800201002008000000000000000000000, 0x20000000000000000000000009fe980c80800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x15f234847af730e37bfc47b73218ed12e043c89f2959f8241e172b59fbec55d69d674d43827d104df359a16c3b341c2c16632de89c528574ca1ed8ad96340a5701a25ba20e3267e0344a2741e3355e0358bec21c83bdd90e96b7ea5590ae418b2b94c104efb7467464c5c1f9b4d1e72447d8ee83b1c33055035b976ea4479298acebb72e20ee9b3208869b4f3023373f0a6cc9e20db235e169992fdb897665dd072940791e6a3bdea01e40ec7559ad064a09b0d6af72aa24baf79666237dafcd46b8e72658525d8e07cc7bb9443f4017b8ef0d336381a2a35324bb21faed65accf38eceb376bd99e3b306c365ce530209ea439a0fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x4800201000018000000000000000000000, 0x20000000000000000000000009fe982c80800000000000000000000) :=
  ⟨k 5 7 4 5 12 0x1f284f98232b382c1016bb7a808f24b9b963fb9c45c135da23a9f2bc3258de6a1cc10dabe10ce53672211f05c1426c5e23020e64bdb9a25d0b3cd8fd6ebbd107c0cb5ad195ba04640123cab9661994d2af0df46d58385ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x4800201000008000000000000000000000, 0x20000000000000000000000009fe982c90800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x856e606da87c8ed287c9c0b39af79131bc2e5e17ac898dce6b5f8b53b18170cdd3d9d382bd605f64b9b96fb70836e13561b456e163b6a8d5b0dacd04e4856e1fd916f8f9ab8209342df691e1bb4d822176db247cc2d6b8c8547742491f3cb91a57be6462340baafd3d95ae36f57965cd07836aba015ae405e295e1b568b99a56f7af8a7c8e7b405cf3a5da8270ab7d8fc36d8ec1b2d819cdaa0e67c6aec6f9f2f4fa477054f36a0162b7ca7b86d3ee1b5062ccb9f0d1355d004d30cc555ef25dc79f66c20d6bc7ed959c890cf462b741cdd104efba55cd304c56e851b56b4ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x800201014008000000000000000000000, 0x20000000000000000000040009fe980c80800000000000000000000) :=
  ⟨k 5 8 2 5 14 0x31a4b7a9c31f30c327b325b15daa7374e7732e5ce56d8d946f2a1f026fde65b2ca4abcbeaf0dbe242e6ca94d06136bbe7b4a9c0c93b749e6160a642360e645ce76a770fecf762f26b0c5254e29cd629dbdc6b1680dba6dd8ad999174b30d64b4c8162b61cad66e54dab24970dbb7430fc56b362f719cd54bbaa9578392eab1aec5763a57859a15e032f5c069d6c34182a57a640f12c78af0441a7494cb935d289e73508ddd285c41dadeee643209b2e174a95e0725ea406952cb3aa498dc1ccbdd850abc1b57c576a6350e14cb9b5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x800201404008000000000000000000000, 0x20000000000000000000040009fe990c80800000000000000000000) :=
  ⟨k 5 8 2 5 16 0x13b58f847c1bd123996827251bceb41ed02758f15cef7e60660de2ac720ff8d63bf06b6373e19351acc42ec2d20c87494ae5c05d54aec2f763c21d976bbe341356bf0dac4735d2fa699c2f1e02d351bd78a90c442883e759d41f4d43fafa521c0d2982c0c1bcc39b8c5a20e00b345a8b723577f9bd96e187304d4012cb992d1bdb6c28738083c2ce6c22382725ca5dbd864a0910f15a25c4fb5a0d7a5afea5442d8bf495f0a04add8792dd6e012f76b577a4e79366b79b5df3a63fabdfbc12623660d6e916d797a766cc9a61b8de4a0761668734a20dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x800201004008000000000000000000000, 0x20000000000000000000040009fed90c80800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2aa8d6ac166b13cad21c36ac71bc870bed1a11c2c721cd73943d8f4a65eee5bd639f31adab8a74a55daf35ac7f8c46be12ad7c314eb376ae1afa67f58a4bbdf6c4d66dc3f2c35f2a05eb3e2c9db14e0935e270a9609c97c0f9da952f3f555d2f821a2dc5a24c93d790e1c97034db656a152584db241a75b2d6a667558ed61bcdc6b09b6504c32758510c26dde09a43b8a45e590c8724b826742341a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x800601000009000000000000000000000, 0x20000000000000000000040009fe984c80800000000000000000000) :=
  ⟨k 5 6 2 5 11 0x1341e6f7b9d697379997c98af0724abc8f396af5c9bf24cf3cef0f8959842d1d4bd71be98c3c1a5de4073c1e0d0204cb5adc9b2d8318742b4aaa168a878d60c9984d325adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x800601000008000000000000000000000, 0x20000000000000000000040009fe984c81800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x74dba3330e793242fe8e96842cd8ae2484f7257ee4b825e2717e3b8e6c37326a6059cdfa253b182db6849b871398281311b95af0ba495e0488e609ab344f8055df3c668de719828d3e78f658cd0914d46a38cd0805913e526ff5b92e7cb809b9a4399564ad5ef36df1ded3312c0b39b1799452f234c5f4c93a8782fd674bcd29d8d6693702650aba24db15047d456f925a559ad12c419675b95af92b435e1764fd20487877349333c877325ac13870542c0fe55a2a7ca1de18237afd382f2f5f39276608d42c6aaf3ce0c99eaa1fa1055f81cb41a5dc083bce74196b5e17099ff7ca499d5feb4902ce6c911de7a995cbbe449a160a235e6390e471eb8663903dd6e501073d4d57b203ccb5af9357f25680b7da5c0ee6423c1d8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x80020100000c000000000000000000000, 0x2000000000000000000004000dfe984c80800000000000000000000) :=
  ⟨k 5 8 3 5 16 0xa580a786e29a6e37c8fe916e4d21910a846912af201cd6b4366c74901a45aebe05954a8736cad70a5c5a625ca9adabc39e881a2d20799aee3b25a8cd56b46166b4d7b3604640399ad5af148e221be85a6d59966b2ac46a216bc66c6550cc39a0cb6ccd7d704c936118d913ece8c2adb3b7b119f14cd6b56b401b75e42f7dda3c2e7859a89f6e36135198d71982e75a3746d76ecae3b247b6bb764a355b618b32d2b72d7a37226376ce1635816896bdc689637b644bdbd5f7999a956a363dedf5ac3caeb5759d24a3289c8e326362f73e18a0708653b80d3055b9375b35acd6ad2b21933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x800201000108000000000000000000000, 0x2000000000000000000004000dfe984c84800000000000000000000) :=
  ⟨k 5 8 2 5 14 0x1cb900d43873f58543ad1b3638a6f9724910c2e1653d5b64802d8eae29e13d683726e141086dce72f52a81e9d9756bcd64006f573925b3e13d3aacb99ed2efa3c593d0b908da61849d2d568cc6912a806c9685c820e941438e4c814d7ced6824bb18170adb6cba1f0b7da0ed3ed4181714b198db2462f71490fc14c36459570523b735a6d5996fb4cf8645373d5b0db399e05bad826d1813ee50b9100b9ad168710e95d975b63e510b4ccb6af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x800201400028000000000000000000000, 0x2000000000000000000004000dfe984d84800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x9ba784ebda691e2d26e494a72364675d9d1b94ac9ce855f2e4edb645f08d499a1afc25a6f4d87a349ba37bce1675d991de4c3137e179418d10fb2e5a56c348e8b4ebc51edcc12f03ef217cc12b4aae348b5cac9b543c9b270b578b64bface9e9d8c46c265d1884c579ba1d291287bdda2a574264344b1ed7ad31523a2d1ae7324c5d8d1723521f07b25b92d006933c2d0b85e3a11ed7c92fda985e4d4ae1c21a0e143b8d70ed52480774a39391b25c28771ce816d5d8d6823⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x800201400008000000000000000000000, 0x2000000000000000000004000dfe984da4800000000000000000000) :=
  ⟨k 5 7 3 5 15 0xa2d7a13c96d5798da547ad330321c29332cb97c93c873226491124d4f7a2489785bb2915f832a94d6d4275a6e37188b64e742305692591359ac92cdb5e8935c6dfa92da8a8f497bed6a862bb53b34a08c172f24c7c62d136cd3522e96af19a0d890b2192d85aa306f8e376b40d5e0dc5a87b160df36b99a83056ae4bb1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x800201000008004000000000000000000, 0x2000000000000000000004000dfed84d84800000000000000000000) :=
  ⟨k 5 7 2 5 10 0x148d1d5e61bb97d6297cc32abb54ae465935ad5a1f952b3da63cadf2040a64b573487d10de09c2a1cb29b5061ed5904acb287238aa1da9c9638676935ac5f8d8a5f714c56742aecd0755a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x800201000008000000000000000000000, 0x2000000000000000000004000dfed84d84804000000000000000000) :=
  ⟨k 5 8 3 5 15 0x1d274878ce8cf2994a7958a47821ad5a40f26d9ce6f9c87ab6702c324b5877b968f5c8f35b2e7789a62fbfb7b19cdb3a16d5a0feb9575a8a94c96ad26b456ac8f199a02d0675e2a02afa3866796a7bc96bd79bd0e0ad582f08a7795522f38f4eb52b9d76db0541af5de899b5e4b14f1990dd6ad3eca5755a0b87b5695fabeca571a02c6ba55d2b87246c8d7264ddb9dabd71b5bb9d643e4ad342df315f09eb91e102c89a56236469f71afbc39b912426916c08138588d5ee5c8ae575287e2d8e48f9855f736e9a61cc0c97af49185c566a8b587e06bfacd7ea788d93bcd86acaf8a6adb624b976ab1973021ad1a34253980c2c992473f4ac38689d86af0bd1933352382c287c2c17980b0385c982b5763d1de753d523e65e4934522ac76b230bfafb2874a1a05219d694eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x80000201220008000000000000000000000, 0x20000000000000000000008009fe880880800000000000000000000) :=
  ⟨k 5 8 3 5 17 0x3736ff4db1ccd267a731493734e224f93dce0196a5f1726c6a9fb465b051cadc74d394cd3572ab81eeb44704d4f07ef3c933318e7efe2d8b1dbc9648572660efd990e7da35efbaa30e8554c0fe52a627daaf3c82fb4233cc17e2d4b554e7ca55f8ac6a9e0590d43f2bd1b05cc08ec63b42bc518705dbf7ef0aefb493133f6ee34f36fbe4fb3ae61b6015794bf70ae65a7321b35a264abba2c8d0cc7af636282dfd885ce45bfb04665ced7ee67d70f9b0e8b17efdf2036933a4dbe02f1302e84c4e6b9202af5c0bacfb24f11c061a389f65becb31cec68341acc15a2742b2ae1532582207ac179429957cb2a8200520b21b45817b95e72bd67454034ab906660a679d0168911e5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x80000201024008000000000000000000000, 0x20000000000000000000008009fea80880800000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1068291fa90b661d0289d980a16f43a2aca68aa0db68aebdd6593f6c90b6dba5e3ba1ec654d72990194d7035d2be54ee8315a87b1bd71b78fb4c48a736df01776687bcbf7c124ed5cf89a61b29a54deb59a05f815346f545685d164a67b104f96c5a5870e29fd6a975a233a954db47b0cb224950260342ef222f76934e24b2f138915d8d3bcbd25eb97ef3427b9e8f301f0c1dbcb3ddc2803b1b2dbbc0e15cc7aab901b039b35d677e86814e930481a0d299a6942927986faf38d9fbe2b15ed9639e5a6dd92fefb232f10ae94b753730ffdf6515d1789d20c7579daed2030fb1497f78edd25978af78a60fab91a65e4baf28eaf78a4564344dd0db1079aecd1b7dcabead0bf5d1bd7aa90d2bf520c5b337db076cd318ba3deb3ab542b263b2c0d66b375cd9695f2d91d20ca9933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x80000201020009000000000000000000000, 0x20000000000000000000008009fea84880800000000000000000000) :=
  ⟨k 5 8 2 5 15 0x6e566b033d66b033e0983a2f9251d28e8aecce4cfad94cba499e6aeb62f76a6496e56c928dda7dd6df322dd6e5ef5ae5384b758d375a94e3d8ed528635c9b7ee9ebf5b8dd21e719bd3f50ac18df729eb79b159334aed23df127deebc8c57ac47bb52b9a89c69a650bb065810a91f67a5c5a94d2f7af2b018a884e5cddce2d7ae75979937e7752495c4de4a51e992d11b0e46c1d1fad54ebc9a2325a677aec7e37724c02aa637d13d6760678876685ad18d4250e93197f5e253c54202de68708f7a8acac0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x80000201020008000400000000000000000, 0x20000000000000000000008009fea84881800000000000000000000) :=
  ⟨k 5 8 3 5 17 0xf50e47865bedbad1a3d87ba737ce30d38cba92cf863f5bee55c08d379f5592f525588d3285ad3e54809d8e0b79b871067c053cc72c1efdf3b829c33c2b07a4e8b7cad6e43bbf74e6f95db341c13c56790e2176341b8db38ed5ef8cb9af5e2968a98a4c8892dfe5623c5a55c962f11d830dd531de94eaee3cb58af5def763bdaee3c2dfb7349d976b8dc97a5515f52bcc460a67ad0161cd2bacd9e8a169f356c0f1b98dc6f75ee6c685dcc96cf61b2ca8f04cdaee3c34d76cf27dcd2a3aa60b5df040aa9d8cc37881ebb487e94d980e5689704b446034c8b48335b95a7300f6e66df7c099416330d853052ba72f702a574e693b2df6984ae1a94a41d657835e39759cdb18730183978ce0b4c6e5e3180d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x180000201020008000000000000000000000, 0x20000000000000000000008009fea84881800400000000000000000) :=
  ⟨k 5 8 3 5 17 0x8abb4abb32e9adf07c4dc42b98df261411707a6d0af6b04d07f58285129d262f3ca1c479582957cad3fd133a4997c90282ea12b060983a160a0b52901964a271cb938829a5301fa753a74a15391a23e23acb3ddc280751a74a4af888b49d795a0dc04cdf6bf71e4701bc9d795a0d26683e58a11a903e284215a82a164fb4503e2b944661baa635d4af14dbd07051bb6b7290aedd6deeecb043999664cf37982411442ccf25e95e55e49ea649442f4641d3af57a2c576a534af25acceabeabe7c559d1a8342ed45285f16dea14bfadd6c1e4b794cb22dd6f0cb28305d18e6d6f9dd5a82d22dd82bb0512f2b1182578e6688f4202dd691e85f5e8debc8899e0c86c5e0248436af4a56fc0845a122c1752c9875af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x80000201020008000000000000000000000, 0x20000000000000000001008009fea84881800400000000000000000) :=
  ⟨k 5 7 3 4 12 0x94087baa0292ba7e2b2c0f79b3c425694cd40fa710293a4a795aa46ba66cf0e2280f87a0cb91b872662a8340e94c9883b1b4b55c2807e28278a4faab8f3658a6a94adc8771e4d604e1be782712fb4e0c99be52f4e1649f050399780d6966d30eb41af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x8002020100000c000000000000000000000, 0x20000000000000000000008009fe8a0880800000000000000000000) :=
  ⟨k 5 7 2 5 14 0xf4e2543de2784868351519f16e4b42e6435c80b83ef7adc2e31c6f0af3e8ffaf16896905e4f97bd68294f75c282dcaf75341c51b900d168d38d5ae968be99b35856c584d91acb40f595adb98158ed5215c361e96b372bc1f8953c6ff3ec5a91e43f4857d15416de9e13459b2e7085016c3b523b1ec256e35f8c2c41e9575e27cf217457ea8165cfcc56c5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x80020201000008000000000000000000000, 0x20000000000000000000008009fe8a0884800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x6ae8fa0e42990998af2d25e95e7415de964ce490d12b4e46c36089bd8f6696be96e365d39316b92d63c572924d8de92b8a93371a166a2b200f71c1f89ad26ef2015a562a034a78a1ce92e7a3f464b55c38a71224b9e6fe0b4f4be2c966b4f3ca37e3e966f2cad3d2dc61360f05601ce2b5ae36bd040770550fc008c05d3883276335a877da220807595adeb72d323b46f25ac58574ba7b0e6f065227e24a613558e9fae8b0a7cb4bd7d13f3e6e892e52b33d2ce826e93d6942664b1b48fbc87341c10b37bb4947c13eb72fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x80000201100008000000000000000000000, 0x20000000000000000000008209fe8a0880800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x61ab4b98260d72a3874f71fcd0ac023709c604c8f5caf77c8d3ec88dda56e35a5c138e9223c81285d92536550b4f528b4e8c314ad7c1a2d51839cd3a102f42be9e35b8fd9a976374f63c251dd3f451614e11e05761a7fd60df32381ba504e5ae5469cc53610a1e5c3c6a0ba49d725d87f9517837ca1e35879069b07e1eb368b5a72345a8b7b3a3fac576933a3548ff40f8414c6bd2d66e1eca35d26c68505b8eab7cd54d71c06f1c00d7abb5df77940b9d08acd9715215e9606734aba96ace1f3f0beba2f5609ea8ad71e56a3d347e0df2e4836abc54b82e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0xa0000201004008000000000000000000000, 0x20000000000000000000008209fe9a0880800000000000000000000) :=
  ⟨k 5 8 3 5 14 0x81ab92675dd1a81ba4b9c2266c389aade8f868f267836f899aa229af4b0a6e3b5adc4df4a8f008b40e14e126f0d1625e0c9fa15c491354caba345ab772cb3b7a2acd72010b74a111fecb6ffc1a7396cd16f9dac99be6a965f6a98834666c70496cc4a76c7107ebb5d8f92f4c37021747dc770acb5abd553f4fa7798cd35a4186f7c9ae7d4dd9a0c29b8dfe096574069a3d8769c2126b9bcea0c298d665dcd61a7cf2bb4d30c55ebb07049e8daeff27455749118a9155697b5de5f37df28d966898db7e9bb0c99a2adf470344211d6237997136458d3a2f3baf7b504b8ed0a651ced463d1635c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x880002201004008000000000000000000000, 0x20000000000000000000208209fe9a0880800000000000000000000) :=
  ⟨k 5 6 2 4 10 0x93393e095661acd689016dbf728478cefcb8285b1704edfa4dedfaace9b8389f6556e7c3a22c69b2d638d745b0d6145e00f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x880000201004008000000000000000000000, 0x20000000000000000000208229fe9a0880800000000000000000000) :=
  ⟨k 5 8 3 5 16 0xb494e13db80c92d36da34d4694e49a61969b9e2d03bf3bcdee0a00f9afccab5ce97370a7f792e57992a53b44ab249f934c46082d6e63cc8bd9aadc3989e57a76dc1d7461b5e7a436ec28830dbd2e76090b1d9160f370008534a715c347ed00aaf925924ee9f83da2c999d3e4ad2abec91fa926f3545bed43ceb80c56d5637d29f91e4b5ea6b6608ccb49a9348bc3c6f81a4df453068354585371b6d25fd8605bbcceb82d16e147e647d576463a2caa74c1a551138ebba75279379da14e045747e38db6f927580a3c6b61ae466dd156f5e9c5cf4b9da7a5e6497a2294efaa8ff513f6b2ac99a64c933d5f2b28d745fd7e9b9c75ce6d54a91655c36dd6045b73d2e14c8db533255db7a22f5315c13c1da76b13015bd176b04dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x84000201004008000000000000000000000, 0x20000000000000000008208209fe9a0880800000000000000000000) :=
  ⟨k 5 7 3 5 13 0x56f718ad16db70a70f9923ed5bd83774a7937cb774a6f322e96bdedcee5d7aa50a9c566592dc03b5c7aa67f0d71917a5e34bddc2867e00533dc82becab77da8df0b4b719176dd25a2e094b77ed05e0a34c34a7e34abdd7770a1971581309b8971a5096950295332eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x80000201004008000000000000000000000, 0x20000000000000000008248209fe9a0880800000000000000000000) :=
  ⟨k 5 8 4 4 14 0x5c99250a9f42926d84dea765d6a9229a2136d6853b9bef44c969912bf3dcd1322d68e9f24cba9d6ee36c51c33096d6ecd227d6f42b26e65d4c1261897a74c1264fcdc116b5bcf729425b73468cb8af54cf8a1178a3734897148543996e564c96a648bdee3b6984dc49c97670c68e9d6ec16a1f82d73592d13c2b1c42bc4cf0a72c8bd58eefdde88fa5b73da2dc6e936f9508173bc99f4a15a538ac09c3fc33cabcd705c73b7d4abb96e25499e32b4cccbc4cf827791094e2b75ae16867ca933054a7c9c4cb0529c516a2b076f824a99ee48322e6b954a23b78d45315b856341e18d7b42a83c49577e665b955763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x80000201000108000000000000000000000, 0x20000000000000000000008209fe9a4880800000000000000000000) :=
  ⟨k 5 8 3 5 15 0xb7156ebc8ac163691fc39acd6bd6314c2d4becef705e66055599fe98a33f43e6af5282f03960906094f566594cb0f66853c0991cc973e4d754a3d2e36af028c0142b7dae374ab02bc560b5c2d1e682b7305b6614e078459adba5eedc51a47bd715cd6db62a552ad6a988f16b1253f31e40dd08b50b5139aaefcb1b8d4bb4bf1e6e120cab82817559966b4cf35a67c57ab35dc4501341a6b7b81422e28cf4ca8d4bcac076b8b07a056795ebea020f54a0d59b96b49cb0db18a6eb0513ad3b5c9a54ed5b990f038d2382a178a03f5b490c28690a00c16283f81f70a69b22e06dd10a2b7af5314ccccb0565c2c78e72cedf1b5b8cc41996db514b9e0e18a7a5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x80004201000008000000000000000000000, 0x20000000000000000000008209fe9a4980800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x58d12eacc3ec101a02db9b61eb213582dd5838b30bb52533c8b7ac8013658a52957ea71caaedf676dda619e459b770f74953ea2115813b5854a6eb48b7135de6abd95abad22d58434e64cc18bd3bc570e68a8a04c14e7878202c6e5e317a648b854b44ead164009c3456a34434e69b6693867c5039f262f0a72f062bcde9214f358715c274adfa961f23bca375e45e69a6e3b62aa9d761cefdf4c2a5d77979b15d8cc362fddeec59adba63d96896035933b5b58a61ccd6dd76d71a39bba1ce93744a980b1986c38e5a8d26e6dd59b63e4a3344e17f592a0fac023c1a030f91f24d6986c690ba5b69d1aceb7c932cb32f7314dca1e14e6690bc79933bcef7010c8d2990eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x80000201000008000000000000000000000, 0x20000000000000000000008249fe9a4980800000000000000000000) :=
  ⟨k 5 6 3 4 9 0x1169e4170fd3b96b482e1400bc21bad19c365637789c41e163b42bf6586a302d3d2ff22da4e17eaa1cef05d1c5694ff38350f0585d66c669d0b4c822d42ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x8201100008000000000000000000000, 0x20000000000000000000808009fe880880800000000000000000000) :=
  ⟨k 5 7 2 5 16 0xf2c7d3c2ae6cb4ae05d934fdd3b2a70acaf4780068351609a53eff2d2a46d9d3885646a05c5be24c64b6cbba66b52bc376e38ecc570422c1323866a8b54e45cf06f36eb8adaac1c870dc02e0b6dafb752ddf0557b7ca7bacc98274f6444c7ba8cfc85385b80a0da14f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x4008201020008000000000000000000000, 0x20000000000000000000808009fe980880800000000000000000000) :=
  ⟨k 5 7 2 4 12 0x1c99f958e9d088167a88ff571e5759aca135eee24704c76aade3980a6c0967bc1058d455e1e50b78fe1077cec36f348ff04fbd78edcd17a9a904f7304879d793337e739d2ed4438a6067c4ad540b851d31cc17acaf70af034506ab4f9a8b1a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x88201020008000000000000000000000, 0x20000000000000000000848009fe980880800000000000000000000) :=
  ⟨k 5 5 2 5 9 0x25b479650f00864b68f204b7aaf751f348593f68fd1a968b07a030f89e4f2ca1c8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x18201020008000000000000000000000, 0x20000000000000000000848809fe980880800000000000000000000) :=
  ⟨k 5 6 3 4 10 0xda44b5f54a7c345475dd83a86cc5795c96857e375a942a4381048c3466699e4ced4cb469cc3686dd1b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x8201020008000000000000000000000, 0x20000000000000000000848909fe980880800000000000000000000) :=
  ⟨k 5 8 4 5 18 0x169c541f84ae0b14dd685657749912df2f0576f924514c16fbdcf26499a4cb9324c1b6146b4d6c9325a5bb2de926f2986d32c1b9c16fb0da658239aae05a12dbad2dda26284cc04b62975b25b1424d9ed4da0db4da49b30d9ed85b14bad86d24d9ed85b1406d92630dc731275dba4f960e4c1126dd6d6703ad4a126cc35bec2b29bade4e08e614eb42b1b66982b7dfd375a14eb43699473aedbad0a75b0b6291cc2aeb7f4f4b6eb4b7614c9f689dc9f129ba6c45322596337825725b9ea0d66c1f82c714c47c90cf27c20ec25365b0878a64392c1541ad26f220b95e4a0e56cf0598d72f087b4f881aad9d0417758aa1d44092d298ed0526721135fa4e75952f860bac928781824b8a755822a4dc7689f24fadb3024ed9fad8683a4d5e43c715e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x8201000028000000000000000000000, 0x20000000000000000000808009fe9a0880800000000000000000000) :=
  ⟨k 5 7 2 5 14 0x11ba7da499c2c5e54f3a5137820ce96837ce4dc33a597312eb2a9d2c997926e25a4d03b5302cf307b9e8340fa5fed8bc28f9abe575feb05d697933c2ed3e3942b85e294242603d5f392a17de5d61e95aad0a01c8d29ea9d2d4579ef247fdfa55dd05ba72a55c5e54266b5e5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x28201000008000000000000000000000, 0x20000000000000000000808009fe9a08a0800000000000000000000) :=
  ⟨k 5 5 3 4 8 0x42d03c1e0b34d983f064cc26adea782c3e9679200129e217d93ebb72429b920fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x8201004008000000000000000000000, 0x20000000000000000000808209fe9a08a0800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3482fd3b52ddb7f8ca6cb82bb60a14c152f33f013ec95019f6592ddcc97348ddf15ce6ef307e365a4cdf14c96c9e65a0c861943c9e19da8ae653588d1f57da45bad8afeb9bc89c355bc5e44b5d22b7821178971fac1d86320694fe6aebe499116441a68f2da62b72678e29bad3ae94d4bdcba5086b8addefc2661ddda457d714d970b17ef5ebcc1afc8aef3e5c89ab34e74592e07044dbc548b964c9c0d0aee3c1e3c68bc0646bab2c889fb139e97eaca05de6c5111076585e2d9bda91de09f662f7159d1672c0f8090cbeccf71611e4402e83822b385b04c0e34bc0e85e05c8f4a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x8201000008000000000000000000000, 0x20000000000000000000808209fe9a48a0800000000000000000000) :=
  ⟨k 5 7 2 5 15 0x793c9083933d4f52c95377bd7a59e528079ab509b3581137c1c0d2ae7403aa50b82cd6059134ade6a1722e07ea409ef566079a05e10a8755bc39af164f4e7cbc3415779aec23c88f5d6750b8511ee26f220167b5385cc26ce42984d166479cd224521d0999e0c2e1692db3b4b3323c53a44e6a5a91044c095980ccbc489ecf03922607003d2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x80201100008000000000000000000000, 0x20000000000000000000808089fe880880800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1bb74f0480c136364db7ac89d68eb9a4abadfa33c9a3f7ab3c6c9d3a9f000e2b54c4dd3806e6a731be34f4a050948eb28b77ea5699134bfac192586fd7e5b918cf6e55169fe9f3e783c0dd380e2b53aa55544215e961c91f29854e8ef7be4faf2c43970c70a6be49324c6b49a27a12cb1a60f64eba33d99134f5a5a685a306a594dd3f0f22cf9acf698d3c12ad3fe8f69d34ffa12d156844d3e4213c192dd4be6499264b8acc110439604c1a525a05d546980d551b64d703e42d352d102e89b6e05e558e0b4db671c912140f954fe522b6e04b1b17f5a8d22e756342903f562f2fd1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x4080201020008000000000000000000000, 0x20000000000000000000808089fe980880800000000000000000000) :=
  ⟨k 5 7 2 5 15 0x95bcb73abacbde5583f57bdce44d1aed83d0b19a4374c1e62969977a73e8caba2d2bd9691714449a11a6daee6b5f855f5674432bd48d783f2fbe42bce9b5ea7cb98c0b25c4d305e395813b9edf736eaf7c19572a534cbe0d199f6fd1af059d391f93a4c72fb3c2ee06c7c15eb766b54b02f8902e85c059a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x80201020008000000000000000000000, 0x20000000000000000000848089fe980880800000000000000000000) :=
  ⟨k 5 8 4 5 12 0x528ed63fcb1de89fa8d44e74c36c10869bd581392c169501d3f2e0582829d321f2fdff9a3d56fd6c5d258f8043cba481f7b45925a0e9294d1f8e26e31ef05a44c831624ff05b63928bcef77964fd34e9d79a27ab55bddd8f4ea0fa51a1670982ac0b217586db1fb9e28eb49bd640f5a73b669fad8fdcf142ac59ca81392d4bcbedd7e075d4adbdbf6ef34f5ed463d03900990c9682f2e00a416941192a57855ef876a634eae4bb192dc1fd7745199e5ce8059c3a268a5b646fe546f65f41d8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0xa0201000008000000000000000000000, 0x20000000000000000000808089fe9a0880800000000000000000000) :=
  ⟨k 5 7 3 5 11 0x1881735716cc4099d385d055d924dc409d92d60c1e1dd696ddc4c96c79335a0defcd5a673509c162ce50980c16b5742ec5fd527ce1373bbde04a30a29a65d694f05397cbd765e312eebd2f06936886f62c9a75cab4fa212e66d1109c89619d3c0213c1c0d72fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x80201000008000000000000000000000, 0x20000000000000000000808289fe9a0880800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x14926e1c62ecd1e4dd69a301d935bad897cbea9eb5d08c5fd7aa6d22f35b5be54f9a8e775966cb7a59cd748e7fd925b5e1dc69fe36c88fc4e248bb1b66c0572268345884de691714f930252d36fa8102ba12cb9ae55b6dc6f192ba7a48108e999f8d179233d56a2d1a47382d2f067b4e8a43982ca6b65eb566e58299e59528e787d73c9159a35180d6b049edd3d09a2b9e28eb459812c9ca6b25a4b744de23b1eaf0d4a71c951a9ac5275c88e7ec9974a15a2e5eaa53a2d36e8fcebc774a10cf6e1d179bc0d3ae34dc7b7e31475a45a53d2d4b2ca9166c375dd4263366f440bdb325bb3529a58cd11a13dacb2597e724823999fa956ee580fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x800002201004008000000000000000000000, 0x20000000000000000000808889fe880880800000000000000000000) :=
  ⟨k 5 7 3 5 15 0x59ba9ace8245c515775d27cf0f0c32354976fe7d5e1db395be7b48b7de70fc9dd64ba3b235cad26fe372755ded63e7214bbdc8bb4c97788d39e3d2c77a75c96d73d3dce937e84735d299e890ac683b6d5f988e1f27470096b6df60a04a731d8be1e4cebf0dbdc4ff2574b165e15de4eef621db28c74ce6e5f6f77938acab5661fd2bc41d62b77fe796b174ddf9d2428142ded3b89adb316c31ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x800002201000008000000000000000000000, 0x20000000000000000000808889fe884880800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x725c896fd6742a0a306bd2f558f5c9022cc326e04f972fae92206fd2f06b37c12d0e091d74e4561f458666be495e20860d76b7c0348133b50e7a089a248e4ddca14cf0e7835ca77f0c44dc969091b4c2bccb44c57c3b1c95ee42cb35ba33aaad2b41a5437e1d8f09f2066a0587a495456c5d2aedb2e1997050ceb367c370e01ed9e3f6539c30cbca866b89e945bdb06958e3ecd51a48f55127de9d592f93b61d727eddeddf9965a73d2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x800000201400008000000000000000000000, 0x200000000000000000008088a9fe880880800000000000000000000) :=
  ⟨k 5 8 3 5 14 0x7a4694bc00f6e42a5314ddedb70ef5a7188aba2d16912cf55a559664ac7b5b2dc3cd3c27b95f84b358f1c56777daa9ac244d5f35c34a64bcb58bc647069d1689fbceaaf18ebdeccd2d97b22424c466902e75a7ae44634f6bf2c966b4faaf3d26d5273dbd6b5c9e66b13d58086da2c69a2d5cc043c130f95f55a534559ea7d834f86b9f2eadc36b2d218d34e669f2bdf92d727c9f25ee7425b54bac9c72745d5f45857ce68b24a72ebaaf0b4ac66c2d56567cb2795aea8599f3bbed5fe50325b0b446a53aafca8b04c6d823ef749b749a533cab74da94c59a5739abd96d525790959ad5bc56ad2ab82f0b25ba1dcbdcb86e3371b7ad60b37c6ee5b7f960d9e0441bb5c331a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x80200020100000c000000000000000000000, 0x200000000000000000008088a9fec80880800000000000000000000) :=
  ⟨k 5 7 2 4 9 0x2121a05e0dabf8fe5e3e46a945b6cec80b82f13e78245a1590d4e2d6e9019accda6745040d5f07f100e00d7a58a44be285dca06c3f2c2ebc3a5e3b54434bcc669076cb6e7e5fa4845e3495933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x802000201000008000000000000000000000, 0x200000000000000000008088a9fec80884800000000000000000000) :=
  ⟨k 5 8 2 5 15 0x31c62faa652530e390240640f24dff2e5913d560094a40f4e493ae44149d771b969609d53e1d516494e5d695d640fb54a63354fa773b969603aac96d4467495f2936c5ea35086a4e94aad36bd1cb82e14bdeb92d3ac068ab73afec5da348507a52ab72fad95cea20b696b8cd44811d7538cebab329a27ca4ebfb01d20530ce902b718d644d2e727b559fa5cf08b302e56f275ef275ea859caf9e00132a9238cf6b9d1f3ed28db9e97ab95e8f8b64b941e334ebd90af9e55598cd3ae041adc7a5ad6b913e4876a3e3264adb74502745b0e9275e06d168ba9fbce959bd79ec6ed68919a55d59275e98d7a5a4d49b4474d66e9e04e1d3e891aac5993371c0d72fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x800000201002008000000000000000000000, 0x200000000000000000008288a9fec80880800000000000000000000) :=
  ⟨k 5 7 3 5 12 0x8b7efd2e3fd3a5e5a51e7d323fcb0dca19e383cad63f869d2cac667da82db6e97d5543296aa1843618bccc97590253ee149b4a886f9d89861515e8df10358b71f974590dbbe5690d36954538f2c330ded2e5e2c381caddbc1295c160319a57aa6cb0c9298baf522c5a7638be4fe747600556a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x800010201000008000000000000000000000, 0x200000000000000000008288a9fec82880800000000000000000000) :=
  ⟨k 5 8 2 5 14 0x4adb9d2b64f7e5de44aac5377bd38f9685e7cabf96b8c97a694af4991eaeb2183b7cddfc7f2c334a5e655fed3bc28549ba0d318d273e1a2c71b7312cd73bd2707e7a5d231bcd325de735eb8678c72efe2caff4dbe0a55bbc8793e4ddf57910b345b2c0b9e6aa35874a26fa49348bf16ca07023969b4b2037bc82a719c204650199305d70cc69a4d4ef4971c30b0e18154ac70a051335573e9779338d42d02f17850d1d13374e0d2c4b2af14573c3301562adcff3d4c7f0653aca8579338712e3d2c69f96f9bbf8f74b9e05ec889faa2fd6f49b489acd957bc0056c22b20e89e947bfa503c4817f200e26bd674e3f2d42b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x800000201000008000000000000000000000, 0x200000000000000000008289a9fec82880800000000000000000000) :=
  ⟨k 5 8 4 5 13 0xcf085f3d90af12c92379d79f680b561a4a959ca75c96cb9bcd375816ca14551bf07a58d33543e16e0d289b8ad54e0f4b34fad0398d2c924902eabe2f469112f30e59264ff495f77fb659cc6791afe91a49d868d702c6b01c3382c16c9c0a1bcadf2ee4e3e06c9663da4556dd42d73ad3f1a2d31aadf000d60cf682d164d784e9fe49234226f402cb6e70345935ce8e35ac66aa89619421974615755e962985a67d5f1e0db2241902eab266a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x2201000008000000000000000000000, 0x20000000000000000008808889fe880880800000000000000000000) :=
  ⟨k 5 8 4 5 14 0x6e6ef1592eaa96e26ebc60b7adc75db6f32cbd2f470db50eee4f942d6939be516c9e0484c898a51294c5215dcb41ad48af52402b19a090e1d306efbef4c2ade6d96892199674b555a571b4ebd6f49be4455d5e441db03ef2670dbaeafb1c3a791066d245bd5734e9241768265cafd75584d14d16422b2ad39f972b65dbadc9f9127001ca19a84c66bf392ccf3ce52d6e921d6c3af340e5a6efdcea7af3e745a0dc5f80eaacd6bbfb9a67258b3a5a744669cdb35df921cf531b4571761b4777778237a8727a9f27557321c2b7720e91c40eedf2476ef8bb3ae0a47115ce4b166336b847b2d8757db1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x201020008000000000000000000000, 0x200000000000000000088088a9fe880880800000000000000000000) :=
  ⟨k 5 8 4 5 14 0xb23388e9dd684df29068de7c32ca23f299e2352bf145da503f07be53b0fe8c19b9580f8b069d79a0b7b233f29d98d345952869e252f80080e8b5caed163f04e34e54ebd90964905b5435ed30cd275e693cdbd800ec1962b50b850b7864e03779ed0d34bc54b265b0d94068302c97b83df674b679fca5b54c4a96cf04bd98130db6c2cf93b2f7327ae649ae72b1097aed4bf441f2f01eaf8c59a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x201400008000000000000000000000, 0x200000000000000000088088a9fe8a0880800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x836af103b4486bfc92d92db287e0a2f947fad5ea925f6487f9f52125a138aeb28047ab4166ab4afb24a6834b9c2d8fda957da292addf8d426258cda219bbcbaf0baac152bfa4e825cd6344ac96a1e336691bbcb9159d3cb3ca1d6b61b59daa6d6827b8a4bb817b24a75942e4188e97554167558d007c943d7243dbc51775609e13488598d3cb81b034b23dfaa61cdad53a449d76e43b0c835ae16d95dd4be556928b989755a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x20100000c000000000000000000000, 0x200000000000000000088088a9feca0880800000000000000000000) :=
  ⟨k 5 7 3 5 13 0x2d52f49a9dc8837850d359ab34c097e93389e342ac53a20ceb4278d0b9da50bc3559802e0b05684f0233b299c998656f1ad2d47c9d24ef08d355b5c1ff50713bd5096342ac7ba402f551af12e5a780f9227c565ccf6d5e600ba2d26a1722f6a3493509ef2ab5c95f5991689604f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x10000201000008000000000000000000000, 0x200000000000000000088088a9feca0884800000000000000000000) :=
  ⟨k 5 6 2 4 10 0x2efa57d91e58f23725cc5f0a15f8f57d314c3b00923c441fa0f6b71cb4b31a4db3e6be2eb245f8f30dde296b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x201000008000800000000000000000, 0x200000000000000000089088a9feca0884800000000000000000000) :=
  ⟨k 5 7 3 4 11 0x35456f97b2ddbe9add870abacd5e1b43691eeaf027aa4dfcf2acb9897f99204b06ae03438ad82e57cf3017faf9ee5d174983f8b5660ac7f3c9205ca8bbd5689025541e163c17c5a53f5e3d0baadde5576dcd6ef9cb125f45d27cf55d8d25b0425e571604f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x201000008000000000000000000000, 0x200000000000000000089088a9feca0884800800000000000000000) :=
  ⟨k 5 8 4 5 17 0x1a93087f10377d56b35dbdd55e61bf4f10f6d53e34f4da2139c58d643487c922e97ae428ebcfa9d4987c80567495d56b37552f4e556896e41e639ae2c4be4e822e59e2c9692df392d01a0e0ab37497f161755da44f31b0d537cf4956db6f80b40f01ab0e9d716bc9537c59b542dfd874caab9e4b43db048b8cdeca5009f1723477a03aafc9e968c7e78f42a3d55abd5e442af7c4ad560b5cc100d02d2e55bf9661b2ca738f44b574bef80a55ef803aacc2e7cb5a1ed85349b0368bb4ad41693503a60b01d821a94dd205cc7941cdcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0xc00201020000080000000000000000000, 0x20000000000000000000000009fe880888800000000000000000000) :=
  ⟨k 5 8 4 5 15 0x3d7ef45a618cadd2ab87f92f433a5ac568559c76fdf8ddadfad7434a609b1c603992856371678fdbff8ad1a12d92d4c591ce1694d525e7de9a12de1c04967f6bbd1d6d7682d2644da6eaade1cd5bcfa17a3b75aeb6f36b7e5071f987b8e0afde534bbc72f3eb5a53a1cd76ddc1c2727fced13c2a4bc5bb9c66e4753b638949135d0e967be0d8e7c99e6902b3abc89f7df2649763aaf1264947ca56336c8ad0a789bfd1cec6d5d24e6c57766a986c5499a53ca0e0ed79bd3769f0dae471e984d8e5921694c39953596d27fdb3296857296beb0e356433db3785471a6d0cd6d00e42da3d8aaccb757582da9a6992ce42171f71cf2bddb4770734b9475af14437aba90efd95c5e7a93e6434a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x800201030000080000000000000000000, 0x20000000000000000000004009fe880888800000000000000000000) :=
  ⟨k 5 8 2 5 13 0x1ab92abed0d29e7227b29f301a75e99220fcfd32444126a365221a44f1230b1ed66580d609433e92f5e41d62bf7f8df6917dcb5e6cb1ed7036cc170a35a410f32e10a8591e0d8b1daf9c027a5186c54bdc25ba4d7b826467cc58735b4d69a25ef18f55dcd6ac924b4cf0a7263b796eb627329cb0ce9abb1c171985826a3e77b68e697aa13592728d9b51032e560f01b036a7a2a6491ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x800601020000080000000000000000000, 0x20000000000000000000004009fe890888800000000000000000000) :=
  ⟨k 5 8 3 5 16 0xd546e441dbb5a4d966fa18adc6ef79668765b2d12639ab1d400a1bd164011319a07c5a1357915e864461b12d783488c7018df481ccb2028f8b4d80089e56c35e9299f026b1e682aab1af33996189f890aed3c780c4b5e1534c06ad337a6393e9b9972764d7e337ae9295c4a8663e5521512dc0a8a896e3064905abb928983d4aefb914b5ae73cab564dc81cf948b2b1c9f71a39ad4d0689f64e76a1ed5f944b72755e2d52a053755f9b8ca6a6940198db3d0abbbdc818038e4df25b72baa1262b4055774d93530a62b6ab2838a43a2ded9e442bbb1a879165ee39b5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x800201420000080000000000000000000, 0x2000000000000000000000400dfe890888800000000000000000000) :=
  ⟨k 5 8 3 5 12 0xe6adf55046a03aa546977be8596d9b6dd791e16ba44b41b034ae76e67ab854a6c1464b59678943e6036c80daf871b4dbbd1272887194ad89f6dcd7ac812d82f430a01e6406d663e5107b66fc1ae5cd749c978335ca0e63b5eb9a84d3e6a28755e2a53a592e6ed9f661ccaeda44906306431ac76b16d425b69999f51b9364a9c863b46b6b154894c76c77a0d4cd9ce6e3e1c41bb5b56eaa0f9b5e96a3575bd9eed453c65a9979f38e62b54894c072b4c41b83d27f8d7837af62c4bc1a8791167d12f5c131fed9ed5c9763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x800201020000080000000000000000000, 0x2000000000000000000000400dfec90888800000000000000000000) :=
  ⟨k 5 7 3 5 11 0x31247b14920a5d0689c06a3a4d571c76fdf6381d26d2d962efb72b8bba552e7cd115a95ed1d7334ef3e59e8424c769d6083b158e14575d2429d92ea4463dd1d5e846a35270b8b25d918b1ae29c327e53af77cab3c9ed5f5c2690e7df95635268a85c7b559e060a9113b4d485093bc418f2b01c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x80000201220000080000000000000000000, 0x20000000000000000000008009fe880888800000000000000000000) :=
  ⟨k 5 8 3 5 14 0x3ad80c5596272c5c1ea5fb91f72b2a17db27964fc19a58b2e73983d939cc065b9b8fe518b7e7137abb4d3a744eb998ec6827c318ed21b03fdb44c3997b58afdf0b5fbe1eab99e66ed665a8e969269eee9aa78771ae792ba61e1395996c5a966953ccf1c8285ea8579bf1a5bb827cbb5e5eabeb74826758382d54cf51d8c938733d4e3972eda679d60e0b2499f57d171461dbf778336af09a23b0636ca87261a0eb20b1deb8a50799557ca0af4f94aace6598d7a5b782e6b506758bf5768be9ad136311e57f36bb80d32e969918ca6881c9976fd2e2965704f0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x180400201020000080000000000000000000, 0x20000000000000000000008009fea80888800000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1f6e375ef0943c47ac57f5f273bf2447597a82e8587384dd0cb9b77ef8242c41b750f52795bede49b7e03d4573357894ceec13fbd0b72d18e5cd0a7432f4a3900edfb5bfde5672f72423a7d2926ba655787debf6b1681c1355cd7e9da720e6145ad92c92618eb347b9ff25a9fac036715ccd01e2f62f016dd4473649cd22eca6faaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x180000201020000080000000000000000000, 0x2000000000000000000000c009fea80888800000000000000000000) :=
  ⟨k 5 8 3 5 15 0xe96aefb42bb9cc69d639b2c724361b54d5c681ccc62b55c54ce4b79baa7e66cccf7da8792c17c1c4d5a9c9d08f1b2c1997b5ce49813429824dfe90839f299fcad4ce99995827583c489f71d0a5535aec6e54530592b4fc22c56be5f247bd2193b2cc6ade85ed77349bfd18dbaea555d6b31a47e57eb3574c1ba7ef6607742e09c17b9ccc5e746463bced75dd155a3259771d6ae24a06315befc572656ff8625bad4af4c41a6cadef0ccb3499e0b92ed4d99922eeba679113387f344816dd6df3059a49998f2b4adf32afcdd609b554df6ed55734b8ccb7dbb50b54dc25321a47f31a47a83ac8fb7423f523d0a0bb1afcc4dd67e753452accbcac06e9aca174913e07a366835290495a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x80400201020000080000000000000000000, 0x20000000000000000001008009fea80888800000000000000000000) :=
  ⟨k 5 7 2 4 12 0x2143bb936d0a51de84637d9a7d0c841e90b7effb73bef75aeb38ddfbcd4ed55cbec9ced9ad7bfed8bcc65eb464eeb7cad3d68bb0548bcbd6838434ac9693373b93a2664b48be4992168b6ffc9ed5e6ce1af3a19678092f7fa4ae1c21b0df6a0d126c26f64bf741a95e3341a14c96b0db4993caeeb2cea66f0a6b7bd62b695e695fd691f958708603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x84000201020000080000000000000000000, 0x2000000000000000000100c009fea80888800000000000000000000) :=
  ⟨k 5 7 2 4 12 0x64897c5a5434d0fdcee5fbd661aebcd964ba50cbe998eb295b277324d92bdcd2bcb4f9965493f525b0464c66d0c8b3192d82b2eeb6499f72a4cae190eb2f95a4a71e63071b877a2c56a5639dc51a74b41bdd7d2b1945e265e0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x80000201020000080000000000000000000, 0x2000000000000000000104c009fea80888800000000000000000000) :=
  ⟨k 5 8 3 4 14 0x7db45c9b9a679b208fb449ae4d8b9c677434deba55ce1de84cc86a5c2a9f8fc9b282623673b6db137a2d86e348fe93612daa0e19315b4df3ba0dc1bd78e1d6886a394e0ce59778fc18cc56f24282525d0c568ae1c3925dd705d6f4db99f0442e7b93b12bce86c3dcc1597a26e44410931dbc37798b02bc4d8674a57267d6e373b996c971a65e256bc1855d669ca0a21b1663dadca9039344557dd2ee42cf0cd84ceb7a2c36f6ae5c1987028c72a8a67a5387c34483425bc33613305a678ed266943199319a45644992e65fa4c8fdc489999de6ced92e65ee499f0e868347bf69f349a7d992d77558adebe564cc876bc7fc98d548799beed173e02de19b3131c9197899e2b0e64ae34cbc1b658b8e616b7ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x480201020000080000000000000000000, 0x20000000000000000000808009fe880888800000000000000000000) :=
  ⟨k 5 7 2 3 13 0x6a52bef0669b75ef92112125791439ac968ad21474ae75a2d1d2bfd775d6f7cf4764bf7de1d1697598e16826fb290e9955df6dee7b0494454af359b2876344f5e632f6ccd6272f7215a85d0e0b8571474a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x4080201020000080000000000000000000, 0x2000000000000000000080c009fe880888800000000000000000000) :=
  ⟨k 5 7 3 5 12 0x10d5bc856706e26896a2668e507a528e34d0b19b75870e1aed197736ea810dda9268595c2a53e196d43de8e94ae982f14a743457cc1f432aec70bc193f9c64d2798b37c8d7348b32af1294e532cd322e919624ba16574331d66efa3dbf6bba30abcbe130b429fe6f3b71bba41f43c5b475ef079d3c1ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x100080201020000080000000000000000000, 0x2000000000000000000084c009fe880888800000000000000000000) :=
  ⟨k 5 7 3 5 13 0x188d7e1b435eb97a2d73faadf8149dd6c57169d73315faca666fceeba51db95e4d66293e2d17ef74c1e64b5c278f83f06e42b702933a749c3a9292c5d291dd2a5c494ec5f5b92536cb1e6385e9d21cfea138375ab7e022e12b4f56e56ab518a49acd3ddc46c5392e0ba1b8ddbd16c1fd5758250f04bd6b422e2cd307b2dc3871cb8b3650cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x80201020000080000000000000000000, 0x2000000000000000000184c009fe880888800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x14a35778d755a8ded8351b6698b34512add8deeb9285d568387e27beeb1a66922ed9a28b32af1c3f91f541bc494311b34a16cc3d67af5e325cad934e96050f8ba50a3db87724670b70ee534f1c3b1f4392d69a9e89265112d26217d62b439eb2116f5fb5759ac97c58362df381694293f19a5298bb587bac83a6ef218b78a4a860350842d3fbc16ae45fa64d512773bac5990db8ec97224516775956c9bbe878362cd377d128f3e493242f16e0b5485855b6686c5c1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x400201020000080000000000000000000, 0x20000000000000000000808809fe880888800000000000000000000) :=
  ⟨k 5 7 4 4 12 0x116bd245b0eb96496ade1caaf27bb56f0e5b3b2d16ef75db97d15331673b616d64f4273523a188db3f33b9deefb9ea126ba1a57f192d75bcb343a556b48cdd684d4a62cf487179f2bd7abd6919d0dd43b937226eb6f7e0f8efa095c3843f4ad3618af53020ecdf474a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x2201020000080000000000000000000, 0x2000000000000000000080c809fe880888800000000000000000000) :=
  ⟨k 5 7 3 5 10 0x14a69508b448c5d0dd275d58bbd6e1f72b5d73b2e133e93818bb184d22105a70db2c5406a516b53fcdaa090d74361ba43be551df3e9f2675d56d6eb6fe4b2d16c9f754332c46d9f41e826d1fd365bd586c6fb656fb3aca6d912d93d89eb5ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x201020000080000000000000000000, 0x2000000000000000000080c829fe880888800000000000000000000) :=
  ⟨k 5 8 4 5 15 0xcc8d2977521f503bdb21946f4ad886bb25b3833a1bcf903267aae99a62dec94ff0a5e06a5d274c1a39f5a57316617a5757d3af6435cd269cacd32149f0d3a19c462cd2803a2cd325ecf9a51ec369699bd79035ed1a419a713406fd60ecb34d509e74e818e1685d490de23569b5a861aad24dd734b9bbb7cbdd765aadc61d346e88b73a6a6c909aac81a4a5d664c9689e8350ba0d3a5d634debd4d910cd2b4ff227b64d9271a7434ac668d78083684d64b4c3f319a0d9f4069cac0f06ca6a34ce980f327dd2b891266874b670a57a1d8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0xc00201000300080000000000000000000, 0x20000000000000000000000009fe8a0888800000000000000000000) :=
  ⟨k 5 7 3 5 12 0xfb66f00bb50ac979c2d72fa96ac02a649c88f633d9a497b25e7632defa69327e93acb9323d9374ebd66ab5e785e2f5eaff498d1987f6d74eeb52885b9321aa4cf0525c128583a3226034eb910f6c64e9b97695532d76f1129c56d98a64b6293cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x800201000300080000000000000000000, 0x20000000000000000000004009fe8a0888800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2d5c28cac5b9f5b270f64df6c5d14d2b1c89ea7ccb530d53fa7eb61a5453a4c5209e8c954e7c8aea4c135a8c227d192d4c86321b3400c9c3926cb9344fba6db64bfd6a4b511a165b6af0047acf6ae721dae17b444c9a39b52e72a664f47d96bd79d98a6034c9b72cbb4dd7b4f1108a6d517b95a64b9937ae0b6536f352401d66f64c1e6cc26d8d1660335ad598f2698da1e8d466bb44f1357b9b6ec6535087cb3bd36e5965bd2def0cc6d9c06f0ce9912c691e2218debbcbdfb7e2e97e16a5c3a3708954cc6c64e8f584d22625c93b57ab391149e8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x800201100200080000000000000000000, 0x20000000000000000000000009fe8a0988800000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1135eca16a4ed223c5472bed0d16dcae7c51e8c76f374ae29da70b2b41af5d9018a58f01878d7a5ead60210f31a55c05966358532ebe91262b926a9d9c77b8588c6b31bbb4e961d69d0c1f31ae9290ee2b11bd705f64836df6f150792d5276364b1583e0941fa46309ba48c53d1c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x800201000220080000000000000000000, 0x20000000000000000000000009fe9a0988800000000000000000000) :=
  ⟨k 5 8 4 5 14 0x2dba65f4e822bc115701a53629d991b908c06ef1c8c3e4b293782d96c827d65f9e8cc9eed13c74d4c16615787c4cd6d6519913084e0b0d42dcbb6a120fd19932a67ccf6e11909be2c6499bad32f674a82f466349b9298d266636ce9505e8cf9f2d2dd548afa7ca7159edcaeca9705faf4453ec89d84160f8c3f4b3da2742ece8e0fd232635b8d24c52c6f5d26f3339da7384db14911788c7af0b6294729a3444ec67361b26cb43d7148b229c9d0e58cc8bd06194d36ed932b72b19930de95489512e79a3526b0d4f24d12f4b2c6b9364f5e420da8a6b9792959e714ac8e6e16b55b3b188ccb0565a67e18dc89a1076a833d968e8c41cf3dcd65058dab2da47d35b2f4b41b05e1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x800201000200080000000000000000000, 0x20000000000000000000000009fe9a09a8800000000000000000000) :=
  ⟨k 5 6 4 5 11 0xed7eec91663b61587604b8531bece29ab848883f5691347f504c96c9ed683304bbc56831da01540f25d4d5781d325557bf0b236c04fe22b85ca1afe6ee78863e149828a78444d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x2800201000020080000000000000000000, 0x20000000000000000000000009fe8a0a88800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x189d0338f7284e5f04a4eb2698a4812685e307a51928b05a931acb693fc8f3b2f696d6a74aa0f9ad0d453f9b4c1239f0972ea4e0bd1baddef293ad27ca0dc5264e264598de5d00cce9d9b6426aa5c8ecd29e541396d9acb8c9facc066a4d0647d65007caee74b44592d25a4b6e7734c8ff19e284a9319b3cc8b1ae76ef707c69327e99703d5323fc26c68e6c13f4eb2073a1a71a8daae82bb81c689f645e8f4b052498d41d93a501c9332d82a65c182304052c96a4c26a1cd44981ceb06af1128cc4e35f8c2e93673ad7a5d963b49fecc43b163412fa54189f40939489c9fba343a53d3bda0dc96fd66b74703052fbdac58df4a478578305800dd15c78c966b5ab5276a47dad1711c6d2213b93b2416e37c592b359b9dd2d22c2b3e6977b6488f6cbb30be16a06a928ad269f361933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x100800201010020080000000000000000000, 0x20000000000000000000020009fe8a0a88800000000000000000000) :=
  ⟨k 5 7 2 5 13 0x6e9c43974489f07b2c1ed5a65071939ac3c592ccc4ecb49ffa34184d6bd96a0e0b2debb17ba93626a715d24b3e2752e5b6cbe8daefa91c9c16cb1dfc6e5237d98026fb50d495cca8e4d06c47cd869cd66ee4e490e15d658815cb9b303b07b15933260ae4bda0bb4e4e79829b7ca96dfb23564582d970495361b2e4692e56dbf3972f048368170772ae5cd96db27de660b6ad988ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x100800201000020080000000000000000000, 0x20000000000000000000020009fe8b0a88800000000000000000000) :=
  ⟨k 5 8 3 5 17 0xa927ef33e81ba9353a66dbd3257c3532da033e40e974f8b19fae0739c0c7b5ca1f207c58660fa772e2982742a5cd96a8c520cfae92e595c51060bca0ccc6a159639d32e7582cad9344d57361160aa186e5c4dbda3b7e944f322d829311ea8d0d71f6be294afcf15a8dbb65e572ac425e2dda0125aa6c7f1441d2ff776e23546a4d6bcced3829f6a5707609cbea932da2b54971be114b6d82e0ec9f65b5c97b910735c754f1427ddb311b2a9f0665925088acb46283117e623d4180d01ab5927e9db44e64f474906709d764f94e81bfd1c6e9dd9a9c1f8e7d985bbe5d3ad13ecc9b934a7cba1ab89029cd3ef01a9b244bb272913daad6c1ab526a3469db8e75af22f1b2e53679103342e2e331412a260e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x80800201000020080000000000000000000, 0x20000000000000000001020009fe8a0a88800000000000000000000) :=
  ⟨k 5 6 3 4 11 0x216570a4dca0fc1e8921526e465c3f401b37b320f5208cd2e49596d7660fac06ca89f16db639b65a66659339da83⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0xc00201000020080008000000000000000, 0x20000000000000000001820009fe8a0a88800000000000000000000) :=
  ⟨k 5 7 2 5 11 0x1539cd3ec6d05af144e65d76833267b9c1c3ca3e3186ab489a7d3319ac7c3ed33d20ad502b96cbefcc4bf3076c369b83facfa8a67432da67c509fec7a66337662b636bd2db7b965b249133c670b6866324f25ca6b0a04bb7265b6e94881285a132db64018ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0xc00201000020080000000000000000000, 0x20000000000000000001820009fe8a0a88800008000000000000000) :=
  ⟨k 5 8 4 5 16 0x62e9d06a9d2b88ea8297a48aa63099ded03ad11131098a0b25b4cf3824bbd716b4cb0c12238e3f1d6d97dd6e337e031d6dcfea859b9fd50b9fb30763c63b93e4a90ca96fbf5996b92e1277f9f72b5e96292ef09766650b6c3e275ad2c076a95e18e62b2325a5b3cce696ecb8a068470973c9ff6445824c82b1f709bf07ae4c96d72391b4b9b5361e2a5713a4d6180e92675da098e6ece36971e9ad6bcdd6dff6db13fd06bb706566d4253155ac5ba2dd25d9cd51d2dc1f93f639bb3d2c8fa33978edd09174f3bd985bbb22e70b426b931dba59333274384411627fc259f1135c364c1666ab437f6363980d2e60ce269b7ccf82638a7c6d9016b4a935b3046e5c6d257ae746ae5c36c5bb47c96670ee4b9e7019e97ca00771cdf1c6d13e0986a4cb6ee5cb0746b5913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x800601000020080000000000000000000, 0x20000000000000000001824009fe8a0a88800000000000000000000) :=
  ⟨k 5 7 2 5 13 0x9e231bc7b970ef6cd0932da6435b8d33b8653ee25a2099bec87cda99332482449a1e3bd24e27cc46444cc1287897b5ba70499217c3d583ce4f9b155099f1193427992c9b0f9851ab0d13cde736c99f38a12c1723ef2076d93d26a64dcc6ad69715aa4c6685c6d1dc645a11a32caedb1f85626c7055534996406336a635913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x800201000020080000000000000000000, 0x2000000000000000000182400dfe8a0a88800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x71bf5212f49ac58ed153e5968424c3265f46caa5e72a5fa6e9e2462cd587431dba444c6b65d02942716e50c28cc5264c97421314b2d6ae35913d2e7339421934a6a3e525aa387aa25ea84b5442665c89a38188d4bc4680ef6803251c56a9119d963b5dbadeeb54f164aa33427396553a500926ca85d0f86a97a2de0c9109cfd2226a9629ee254331b2ad11724d57c5a18ad22664f46f3488eb6e6b0d19e29134b1daa1298d665ced63bad933dac7dad8b552fda629501b6df226c33e6eb3dd1bce4cf22f2a8cc476ac79eda0e43619664c769cd6ae2cccd538633226934bbc7286c3f0a331a5411a15ded4bcf9a2ca99332d487b4926ca044327a3bdb736a844f5686c3d281933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x800201000100080000000000000000000, 0x20000000000000000000000009fe8a0aa8800000000000000000000) :=
  ⟨k 5 8 4 5 15 0xa4e2242078a3c56bc49ba5af8c90c2d2b94c5e297ae2471b16a35cf05f0933a7b570235180cb369b0c3809086c9312cc681c81d0c69ad32e0320458f3b5ea49146e8ca6e8318ed5e596e3949d45eaae311c17d9739934baeed978d2e13fc5393fce172cb362a78847d366136cb624a66693c9eb15d106e73426f5b662f314354aa48b3a0f74592c860ca8092ec6659cd01b71f01bf79d53392ee3afb42980db3b976ed5eef00ceb9298f20a508062b25c56097626629917436cd676efb1cc7943ace91e32684cc6b972ef6109d5d46a151d3284ce984d22cc694d93dcb8cf373ae2b7ac1b0fd24b36e927fbada66c585fd4936e4b31ba5e3760f2cfca5d980f0b51ae0c8635c393f1a7cfabca4b7f136cb3a78b7bf3a19722ce88683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x800201000000080000000000000000000, 0x20000000000000000000000009fe8a0ba8800000000000000000000) :=
  ⟨k 5 8 4 5 12 0x4b09749d341af4d3245c16e931a459abd33ad484755449164bf4e66b03274784bd74b85e966b5962f3a6a4b76f43598c41875ecb048e7f6a12a4ecbb7f879917f5a2aaf11ebb2fbdd5e8cfc34b11daa971e11e8b4309876bcc11fde0a030f05af7afaf9259b5a4fb3264b75f57ab90ec1990d2b757da7df84d3ed6a3658cb34332641d7a2f705829cfd3b1ca83198f5fd6a360fd4ca4ab09afb48bf613ef5479c4ec8cb06e911d01ba444dbce0332198d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0xa201000020080000000000000000000, 0x20000000000000000000008009fe8a0888800000000000000000000) :=
  ⟨k 5 6 2 5 13 0x25526a8f4f7911a8565058ed51f0dc6f1d4b9a95639648fb282ec6f369bd1e7691304d8c96b95d7a724ea164b755429341e9629717b990a8b565a4d24a92331c913567e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x408201000020080000000000000000000, 0x20000000000000000000008029fe8a0888800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x7b6ffe59638962b5afa39102b8cdd7e4e508dd4eb4ad2698d5a3e8fc7d917f83a3a9e24e9964b7bd4ce97ff9a6294260364ea4ef12c5215d8f86967b214d16e130eff7034e8566bbcd9cc7e04b15ace801f842777db389f037c6ab406a38cf2dbac88c99be06b334afb22ff94f53949d3018a68e84f1966c7a27e17533a58c2b0677fd1225a15b1cf6dffd95098ae90967b4c815f8c76ab04f24ab761f25281592d3ad2b27eaed2cb3109b970992596960391d6546e9d5ba2e84be26837d00382dcb04d9f39aabdd2bd512f1933e4bd20949c56c9eae4dd26c656980d069178e1309eaf83b19fbaa2d167aba7896bccc6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x8201010020080000000000000000000, 0x2000000000000000000000c029fe8a0888800000000000000000000) :=
  ⟨k 5 7 2 5 12 0x427f2d580de07ccb217ea89ee3b1c1f19b3ded3aea4adde6c57c335a096af6b99aacf22130becc813cf988db0596bcc64fdb2e2158458585695fe6d6d95bd9a12cb3470ae07ababa7fa81e929147e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x8201000020080000000000000000000, 0x2000000000000000000000c029fe8b0888800000000000000000000) :=
  ⟨k 5 8 3 5 15 0x6289eb96af14ef3e0ed53e1417816b9a4481565aba5e8d5691e8565078ed51f0d868b492d483f86b9dae6b55b1429b2e3e8f64e1d7967ab34bc54a624cb37791073a783d09f0eb2d5d92935c9e1759b1bcb05b56a5b2b5f35a116980c52295664a779ae9d084bf001bae9d082b3dba712c526a7b518a5896ace8b21b274a7e32573d06f1f13c772d49d9a6fb4422a4873c72e7f644bd1ad382e72adeca13e5f8e24c2c128cd29a56434b6b296fe324592d9685c5c16a9acf1fab42f018334a763c59c88d2ddb912d22d5869e3d6acbb1aa019da44942d74a68c868022e85b4d34d9e8425f1e94b1c16095aec70afcb56a80e0bd1a27850377029326493a3e005a7a37380dd5b91351e9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x180000201000020080000000000000000000, 0x20000000000000000000008089fe8a0888800000000000000000000) :=
  ⟨k 5 8 3 5 17 0x4b5aba0c2ecf2707625bcf93c79ae96a575da4ccc7c48349bf11660f4a318a46f5a83d019df3c50780c2990dcc98266c371e2273a821ccdfa31ca5701d260fe2d46493035a20f1491fe2f13d2f26783bcdde978081a97e56ca27b8b511a5e4ccb297ced66456e106e588d26eb56ffb20e60d48ad52ec7a2b6e37bceb7a47b1ca33367bb43915e3456a33adf897c3e488fedbe8369b1425c799a839ad86e0f6bb98d604ddc96b0688d19a90904b86df5779daa5c56f3412b4eb3f5d69595ef3cfe5bee1c1dd7334b94edb6f8e65ad19b8d93078bf4d8a561f3a3d39c88ca83998e56dbb0d05c1daaa0aa65515b26d823f9a5bf380911e071fcd40a4c0665836a1cdf2b5e65b20cc41d6872f04d5260e34caa3e9b919a689425fbd92b77bce1a882e99c5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x80000201200020080000000000000000000, 0x20000000000000000001008089fe8a0888800000000000000000000) :=
  ⟨k 5 8 3 5 14 0x91c88d529ac139cc4709d05354f1669fa1e9a4dce6235484744e1229b6d826cbe73dce87242f17246ea4237e759d0bc5ff896e3af135cf6fb12ae7b9b5ba5f72d19824cfcee2f94bd48d6c311a236898a6db78851164992fb91a71b0e9468478331a2fadfb5cc5bded2283d19c2d3035ab5cf218fa4cf20745c305cd72aabb564d4bb1eeadbec4a6b7947f061f17a92519dbccc14d64d5046e5b2d8649e9ff90bf2bc1aa8ae90dfd9d1c176fd464d5178972cadc6c9b7fa30cf8ed665aa9cd06e35a8ca8469cd9af73a176b97bcd0603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x80020201000020080000000000000000000, 0x20000000000000000001008089feaa0888800000000000000000000) :=
  ⟨k 5 8 3 5 16 0x21a4c0513ca4eb72ed24df0779faeb57926e945a15a8582687439bb6db2ad53332d968fe5db15f2428e5dc624158a4b58615634cbe4e0ec764366bb2e1ed4fe16912f076f9262a78b4fb6cc3446b4a3c4ebb9761c274f824025c24bb8b02b05920360495accb09a0df4facb8d62c99e0cc98cd3a05fc9e271d24a6e71152b5ac47a97db7c46743a32fb6952b388144df068ceeb2492c5e142494d968f0e7892cbf1cec32ce8e0506ee1f98564cc6685eca3342b327a5ce707ac099a5e2b4cc4cd68329acdd922c9ac06a924a0fe9a5b97c91563bd3019c42a5a1cc6935cf076bcc1365c73ac42ae564f86d2d93e9a6db61936d19b0d1241948464d86e73566b7caf31cea33118cd12e7c00c4816b32e76b9f0b1c26dced1c17b164cc938993d2c46b8d232f0743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x84000201000020080000000000000000000, 0x20000000000000000001008289feaa0888800000000000000000000) :=
  ⟨k 5 7 3 5 13 0x2dbbde0b0f79a8c33f96d6ff955864466f3a3c0dd22961745ed09375dc8cdadfcd39747a2ff3b5f0c86fd0480bb79ae24718359ffca93ddae30fbaea33de64b6ef9ac2b25b44c349b4749b75a8c6b5ce7763a8b525a74d8fa97e28d99a268f857ff39a65d6b38fc0adc69763d89b93b75c20adc69e6a537277099015b825b15b33de7ab8850d0b349b59be5bbc518256f0af8354775cd683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x80004201000020080000000000000000000, 0x20000000000000000001048289feaa0888800000000000000000000) :=
  ⟨k 5 8 4 5 15 0x94db02fc1eb1e6be3b2dedd561d6ef92a40bc49ca6b41c0d21a84ac127478cd33f87aaa5cb2e5871c1120c166bf8de3a0adfef04b050af568f40e3223e13314930b7f6cb25630d9e19f5bfc1ecd7c304d6e6009601535a0d79d0c1209bfdd6473530cf7212e549ba071c0de114c8682e06c2b051af725972f337fb9db3b5cbc025f268a76a0dc60a15c52878351a6e4cf6b565314de735c32cb9f3b5c683c46bbad198ad1f79bef97229b4d3489609cacd2a4d59a0dbfeb9289badbffb0d955bd979375bf419b939c88cd4b1263b58ae7ac78576cbdb7fd61ca6cbb056f65e4c12a5893bdb5b84f2dac3a664cda6ce42b24d30938cd863368982792c3653bc2a89d6ed06d67f572b75ac149ef3e1ead931c6ecdc96ab7a66c34190db2f441af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x80000201000020080000000000000000000, 0x200000000000000000010482c9feaa0888800000000000000000000) :=
  ⟨k 5 6 2 5 10 0x25666897acf8b28f514349bb78d5d6eb46fd0acc3d4b25a13982ec68934eacc1b54122254ace874596d2a83eefc6510d6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x2201000020080000000000000000000, 0x20000000000000000000808089fe8a0888800000000000000000000) :=
  ⟨k 5 7 3 5 12 0x72d94e90d415935a30fae6b72d513a48d2883c6d9af6dd14abb282ec72983e12a3fc8d72a1ccd69bdb6538d7972ac73e5ecb446a86c361ad481b6dca69ad221533261aacfc995629d26dd492eacf2e8b6cce9825921df8886b538acd2e7f12b36532c173dc6f1675d0cb6a5086af73ad59659ad81b6c3a7735c8ea866b6cb5ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x201400020080000000000000000000, 0x200000000000000000008080a9fe8a0888800000000000000000000) :=
  ⟨k 5 8 4 5 12 0x2354973478ada6ad7ba16e15e64a6870b8bc465d6b4b1404b5dae78d5b7c1227b0f869d04f5513eeb81a2dc9f59f6dd16e0a2dc4a999d34268cda6ddf0056f52d80957f9b2c4bb1e644f3396d36f89ec37cbe7e9c8e87a90419947649b291753c6a30ab72d69a56d35a69576dda6db7b2e06b5196d9cd75536d02404dd1b08ae876376f316350720e99a6c9269d342e934ebcd1968568cd26e3725ae5db0736c9a74316603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x400201000020080000000000000000000, 0x200000000000000000008080a9feca0888800000000000000000000) :=
  ⟨k 5 7 4 5 14 0x8dad5e06a17638a8972316ee9d5b9d3965b73bfe74ff444e8ecb209bab0e9c566ac34ab35d3c46d97d599d30ad124df46641b8a416a61454d69d4eb72d86c24dd58c7723a7e5e8456cb65d10e5a26069d3a0344cc39234a59256ab52be8a3aad1660942f14c304a905b85603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x4000201000020080000000000000000000, 0x2000000000000000000080c0a9feca0888800000000000000000000) :=
  ⟨k 5 6 3 4 10 0x81b936eb8f16eac4262a2df5354f29cb2da2dc2ba3c1d52ada96ddb2ca233a0e59509851562ceca0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x201000020080000000000000000000, 0x2000000000000000000084c0a9feca0888800000000000000000000) :=
  ⟨k 5 8 4 4 14 0x4258f35a7a2c5ab64d4fa2f5580d65b74e25d8137349a6ebc0ee1e40529187a5f64b374d4c5377ab30aa590e494cd2746aeadd682b4b519a8a445f6ec32b7fc9d65b42ba2fc70374e25d89f3a7e013d26dde15c528cc79347349cc3e57d970d12fce1d499330485656f9e1ac78bc5321598d0513319bd911a0df4213522aec929c0c138790ab758734c8d59c0d73cd3233ac545bdadd1b461f25a632ac33e5ed82c45b859d30ae8b4ae06db7edbe5f9bc9ea419a24a49a76b6dce8adcab61a255ba1297879ab571631c6bd525aacd6b0fa85fcbb53c4b968dc1e0d25c61a46a41663344689757df66a43a79965bf5c46565b6777a2b0aeb6f1452b32aec92bd48cd06f20ab0bf525425c518e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x80000201000200080000000000000000000, 0x20000000000000000000008009fe8a08a8800000000000000000000) :=
  ⟨k 5 8 3 5 12 0x976812949532c06b78a4cb928d08d72c3e3d931b716f0c0609e3a56b5c576b15dc97384eb493541dde2ed735bb54ed2e54704f66eb528cbbad7bd4ba508e158715f170a97b5da1a01ee7c8e333b5ecc8fb15a56b5a970346bf6507a5126e832e2147a9c1fb9f4b40973972d2b725344fb9d2e35677a7491ad2673719245247fb25ef8950c069b8fd9aa4cf09a6c82d2bb6d9c820db20a65b93d715ad60935b4fd336efd2c6418717a1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x201000200080000000000000000000, 0x20000000000000000000808009fe8a08a8800000000000000000000) :=
  ⟨k 5 8 4 5 14 0x13e5c2691ee2f04bad52e68e9d97258ee534d5e12031a226a9e1a23fbefa4d1acf915ce98cd52421139a65dda85caf4a7fb7b2e5d4b85638e44674fcbce60f50d5d8e85d4a8714e2be2f86c1fd983d050d445ee9fa83dcbb555a6cd002d8a524accbac9ed83ce9d952dc639366845e85c86a9674ec92b8a6b59abaf2f11d372e0f048b7b25a51d8d3e0951c8fb6599663c5a079af4773cf6e25d28514a5ca99f0535c8980f123e8b3f9b14244932cc6d9f38e3a198d6b874f5255f66952a591335aa5f429f3515929a894528dc8c7c5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x201002100080000000000000000000, 0x20000000000000000000008009fe8a0aa8800000000000000000000) :=
  ⟨k 5 8 4 5 13 0x14b9dcb101aa5abd56bdcf8a116fb5f699451c0f3c407135641d73b9716203c5ed92cfd0e78a0f341a344bc035674d331972c0e83478d495916a5aa5293305a6515ab4192669679adf650dd44fe1fe52f402785357ab48928799970a2dfd94a8296c7e95da4cbd201b4b649fb31c94dbac87536ac7217a4be89db67ea63cdc6630cd298f1406648b379841d1c26a11960f3250ab40e838a6150f874b48f05e181d29170f4bdf6a500d4be9a59aa62dd7da17d51d5352b1966c69c16484475dd7691bfa2973f63d6636ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x201002000080000000000000000000, 0x20000000000000000000008009fe8a0ba8800000000000000000000) :=
  ⟨k 5 8 4 5 14 0x2069053cafb274fde43c6ab7200068a5b574942e1447fb079924133c2a8b751cfb0abb282c722c2cd150c2f3af6549564d3a4ab22b82769e497106278bf4b81584db0ac79b61ebeb8adab8c8081bf4e5c88cea91c06658f331825fb80d11fb3e8835e4a3421f504f1768056f6e7717ae52e5325ea92768d12b56601abb1ae78914ddafa7ab337057595af4983ec714e0983cb47bb50d3e0f7a17b352df6f8d5a46649f5296399a5db7b448ebc2a3f0d1549abfac72e38af15afe1aad40c8a5a75c8819a8eeb05ce8a0cd4e3de92478378ae1c1709238f7826275a654fa580c94b2470bdc9ab4ae920de429eeba17851c6c598f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x400201000000080000000000000000000, 0x20000000000000000000008009fe8a2aa8800000000000000000000) :=
  ⟨k 5 3 3 3 4 0x19a8c42e3c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x4201000000080000000000000000000, 0x2000000000000000000000c009fe8a2aa8800000000000000000000) :=
  ⟨k 5 6 3 5 10 0x2d489ab051442b5227f5d670659ecf970bc4e2a679a12e8b5c908a7a3acf979a12c3b2d42e57de44644c999a55907f2e8d56ef0cc9d19e735e1c998f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x100201000000080000000000000000000, 0x2000000000000000000000c049fe8a2aa8800000000000000000000) :=
  ⟨k 5 7 4 5 12 0x93752fc75b179842e5588d383ab25e9704ed488c2d66a8bd3fe54f82fa58f3c5d261a21c4534e4cd5e66a4cee379a75c894fd53188f4b8269362a73a78afa4889099a969349935981e78314f27460d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x20201000000080000000000000000000, 0x2000000000000000000000d049fe8a2aa8800000000000000000000) :=
  ⟨k 5 8 4 4 13 0xacaa5080e50377282e5904d97a5326742cdab0af1ea128f089897880dd4d6efa9c4d9cdb6cd4ebd6ecc9965afe045a8f4b8ca9d7680ba6e4529dca0992c2456cbcd39d409300d5d17a31ceaa2448cb9104c183d4f2e35649421f7b1078f3d3a6633d4c880733e469f2b42d14cf3a16f8a2c3a7c9c8c4782449a69340f754ca1a4d0beb7aa58e5fbb8a51a118b3c64bbb8b2ea99433a60d9704c66c2de0a4a36511178963cf934a6403e99a6148a7e9db6f5400a4cb1a61f272813f5aa4d3623dce9dc9bbc28c23fee72be872ae6039b8e3648ae32b9979730ac8b11bf5fd6f12a817f060a7896db22dc6f1734da7e81526634c309bfc0ae4fd3d534d88ce9b5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x201000000080000000000000000000, 0x2000000000000000000000d249fe8a2aa8800000000000000000000) :=
  ⟨k 5 7 4 4 12 0x119fcc9ea14bacc97e629f35038cfde3df0a0f61d6f7ebbdee3b307e0c077b5814d93f87637b6c9725e09b2dd29c06d0f329a35ab05d8b8ced62375b2a270104d534b54fc00297343cc89e2f5f6b8620364a8c18d7cde45e96ca6982e6b47980c947bc5763808ad0be347f4d8a6d7da8f39ac19af5c82ea91e7add1ef15e2b84c17d3ce9a9785a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x80201120000000080000000000000000, 0x20000000000000000000000009fe880888880000000000000000000) :=
  ⟨k 5 7 2 4 14 0xab7dd0b0e884d2241787919ad2ee6982226f935b15bd66b48b1defd22f14d67c48e6c40d88899ed7acc823468a1dcc688d27df51733182d038a4e88f8a6274ec5032e6b4f2b44730762d1def6ce632b555af59e522c3d8d72c8f6bcb1973458ace09d1a6df3adaf07d1bd29644feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x4080201020000000080000000000000000, 0x20000000000000000000000009fe980888880000000000000000000) :=
  ⟨k 5 8 4 5 13 0x6934c69a2ef287fab130a40c4fadc23f4e7b74e1ccf6e0e4653418f431b2301bea64c89a8d2afd485e9f32245c8137c947c3339cb86304269939258fd50bc19965b44f3939cb865f143d19910f69d0a5ea8b3da6ccdb62a2ff23cc8f51923c5264e86d8e0ffbd68c0e65c91ae5cd847e9c4facb4d845d65eb0e6748c2262335a841cd71eb29a3bf29c8ce36997b3a30b9e26c1a113eae969152deaf948853b0366173442681762053226b4f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x280201020000000080000000000000000, 0x20000000000000000000040009fe980888880000000000000000000) :=
  ⟨k 5 6 2 4 10 0x2ad22fd7a1f2a45c4797b97abad13072f327e7a375f583f6beb8861a226237a9c783a4a1fd5d489c56560fdee0398e7af738730749ca8be954b054f42f4763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x80201020000000080000000000000000, 0x20000000000000000000042009fe980888880000000000000000000) :=
  ⟨k 5 8 3 5 14 0x4d2265eeb599a66185f13e55cac3988d7bc88b844c1fe70fc9fcbd60ebbae5b8cd6c2965e9b46983227d58e74f89d69dcaf3b3dee8e751aa342bb8c39f5df33258c26e26cfa342fc87397b9327ebca9263e522ba4505383b197369a4fa28ce1bd9aecc30c2f89f7de0b71b8e679e57630e623e4a129f5cb3a66cf83a1a09fbd1c114caec65cfab6ae5307a90939de8bf968e321cd56bd08d32fe97b9d2546b873ac8b0297df45de5cf067b7e948c34407372446ba168e9235f0708d0fff510974bcdcfea85c6844f078a117be1e26c64a36e75ef87266d9c3b97d7e5a96293db83d49107375e9dd25cc3870c7f5f8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x80201120010000800000000000000000, 0x20000000000000000000000009fe880888880080000000000000000) :=
  ⟨k 5 7 2 4 11 0x3ad2dcec53f120375bf4baff3725ea501996d75b7362bb5705807aee6b54645371983d8946a9321da3ccc8bb1cacd429d00f86ead349737389a8d51b73f6ac8ba5b38a80cb9c53464b5095c69a15c38d5dcf40ee5e8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x80201020010000800000000000000000, 0x20000000000000000000000009fe980888880080000000000000000) :=
  ⟨k 5 8 3 5 15 0xccb521e7b50fead46c51a8f82320eb5943c37aedd28e3149736ae16b57720297712bcf8a47992d2ef439ad86817a087323663983f960fe5419736ac464fd23feeddda23ae72796d36605f94411e9553eb71936add6b5e8b07c963cfab1543b152e9c15abbe62a2321d8e968a5fbdf04e477a4533d4957d7205782d058dab05af21433180dd3a31e8529442c96c1fa1e85cc76f2b57a23294ee9094a21e1bdd1bb0c99af173522cc23391af588f07a273a4cb9c4251b864d196729b63a6beacb28745e38aa0dabeaf502f4114b83cf47897cd0c086321a674e54ea22603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x80201020000400800000000000000000, 0x20000000000000000000000009fe880898880080000000000000000) :=
  ⟨k 5 8 2 5 17 0x2305993af4b4539f89f12d21dfb3c691ec96f244e4f94843bf61d3addd2f1e40b9813a5a74cca57addd2f1e5ce868edf2a4c818c15afcd0705a026bb72271d6549b5783d43c9e0b97a31487c43cec74b8b04b7a508b85362678ba2d19ad924489e5b5c652be862e890b5ca5772204cc8686d92d69a96bb68a537781305b3dd04d62a2e1931ab21b4315a4331ba78fa274f1fc99d7fcf9f63d83e8c8f0bd525f10f3fce9d162e2e87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x80201020000000800000000000000000, 0x20000000000000000000000009fe880898c80080000000000000000) :=
  ⟨k 5 8 2 5 15 0xb99afb48790de511d5f428035adcb16a13d9f948803d1c66b2135e80bd0b1a9186daf487b86ad6b15a8a2373aab92c710c39c65b69514b65a05e80e68e6cf12aed5d8d321c4cdcd02e9917db8d08a9e2f58bf4f6dc7e0ac0132e603d1996a98a028f7cd807a238d040705c5347598a69f72430e7235ce9c10e68c654bb1e782803307a259dd6f9de98f328da321933050fea1b649bd1dfea0733de9d6d9cc7520e090b5acd6ea6ce61ab5521d5c2e21c17a55ce8e30186da2c4a9694db3bd3564a598bba950ce823d1a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x80201020000000000000000000000000, 0x20000000000000000000000009fe880888880880000000000000000) :=
  ⟨k 5 7 4 4 12 0x31ea055a702260725a2a65d080fd5e8debc4763cbfd7135a742e75922603c72f9ad6b64d9de896e3d495c0761068589332192f5cea356ba1566c7e0b9e0eb269f5caece845cfd6ce94f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x80201000200000080000000000000000, 0x20000000000000000000000009fe8a0888880000000000000000000) :=
  ⟨k 5 8 4 5 13 0x196d9c011cd68022644eb477fe5da9d6bad27de4dd6af32278916a5d776d6930887f76dc8e7b74fa271c2e893c4d05ba7d11137189663556afbc4fc9d043c74b6270aa78274f21150348b85f22f752fc66b7401c26d9dabbdec66086bd2ce6c14534ee5c86c4dc6ed365aaf73133db74e0a3b2eb4df66258d115409229ed0a6a0f68966db45bfe9126985f48825b85e745e293fd1845c26c9c9fe4593f518c4d26bad17ec12fb6d9dea2b11da99e8ba5a299ee4c8663c19ad010373215eb3e514dcac60901c5799b38022dd69b15bc875af78d58f66eb72f14e9644d4b39b20b907b2dcaeafb198af2fb5566a309bec8a90936ef5189663857503e56cb72bf4a4782f590eef765f632db871afb6c5ebb4b9d908cbf46c4f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x80201100200000800000000000000000, 0x20000000000000000000000009fe8a0888880080000000000000000) :=
  ⟨k 5 7 2 4 12 0x195dae45b50b22105575b35dc90beda4391c165b44413f129e299ec426cec5e290584d02ed909a04c9f64bd8a0eef06bb7e90788f2b31a4420b69f70384d818862714d1c219c1e6746734d8a4e1c5b188d1acb5e6cb1a9457127222026ea479cba2d8fdab31ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x80201000200000800000000000000000, 0x20000000000000000000000009fe9a0888880080000000000000000) :=
  ⟨k 5 8 3 5 16 0x5cd4639ccf7202e235ce235eacb9ac888441dc167d0c97067b9013c572fa52d7ae6b11824b69b3dc88cdb62902e4ad599eac21ced6bc48c9d6930c86b04d17b4096a2af2a0904b572404e6846591a6221a92c78b5fb49433c07e5c0d85911472f2f078d15ceac2204d73ab343578bd365afb1b266b11e290d5344e9a2119012900b9685b2426b57b991b2d5024acdc84e430663b9af792d32b1adfcbe592ddcd650656c94a6b5f900ef2f7bacde37bb24ae37d2e65943d5304810fb24a68b67bafb101d0656a348f32d6b74b734698cae333505aac8f0773d0211ff56d9695e291901a371e588e96b248f7c932f3f7359c1e3e5b9321df2f4d6be6b4847915afb6763b34f95776491edc9fd321b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x80201000200000000000000000000000, 0x20000000000000000000000009fe8a0888880880000000000000000) :=
  ⟨k 5 8 3 5 14 0x17387f3fe46bd8e2e738721aa4a3c4abae7e9c7966591799c578a5d27cf01ba7e0fc6c9f1e40334e571644ef28563d6489c49e0cf689dcfc4536dbb8bbec60d4619d3e8bcf5a73ae7cfe291bcd711c49becde6913c18960a2b37d3e92cdc46e379bd4de352a50325ab11ad68a4a05c948bd2c8fb5df15efd25e623c19966315be4444b44bed49053d4c8888b7f900dd68095954a64c32c7f805e6e933c98bdce6d8e22f92e3d9be7a539af66e245d9f48b7e367c192dfbca7fecf2dab11aa6f71cd9ada84b98b1e91366a8df6623ea7873f97a5e3f6cfe5ab6c7629c668e0ca927b5c5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x80201102000000800000000000000000, 0x20000000000000000000000009fe8a0a88880000000000000000000) :=
  ⟨k 5 7 2 4 15 0x458ba9238922d6bc0642b8978afcfd9b0d6cc371f8af200bd904b819258be66c3798f463c8fb6567e014c482c4683494470c570274354453c7936cea723ed9de989916a4fef0daeb4c567ab99c9619f3e49ca60fe78ae5342b50a4ce6a97c562f560b11ab3fca9c77ad5c4a2bab2cf4505a8d52ff503a1aa48262c558b80f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x80201002000000800000000000000000, 0x20000000000000000000000009fe9a0a88880000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2971c7e9d79a6a52c6fb37d2b565cc46395ee29fa747325170342bb33d88b74f945cc074a83684df65d43b13562339a8713f5465005393de6bd09faa6b6262a3df27d64871511b65f521e4bf18287d4b6dead0f32c328451a7dd028d3ee194188e0829d2d45aec3a73451aec66639c4a13e9cd665b8f16bfd70ff8b576584da1a8c53ea8742f96cb0ae0d1dea6b626e90aec5ee689ca8a3cac063943f95cb7015d41b35add6b5f25b90a13ed744eb772c5b914cd6844188ca963d524854d68d17e32cf043c070b650e640b2b67c960ad5fd60b37e8c462b348e8c06c4fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x80201002000000000000000000000000, 0x20000000000000000000000009fe8a0a88880800000000000000000) :=
  ⟨k 5 8 3 5 15 0x3d40faa45c3766d8ee28e3f2f894f14cde998ae45f2b51b3c5d74db4726b84bcd23a11964580f66ca99727ecd32d0d5da777204d8fc58f1ae52e7127a59cd85bcda1109069348f6609d76b8e13959cd3ee15d988301b13855cb33eb5a54d89ae9768042d8c8b49b25b7e8f6478d76c8f3d89ac4b6da65f7e81382f3773e960a5c6293c866b448800619fbc166b01496af4a9853b456b91d6ab7b076ac0753627e5ca4812fd6934839e26e9f2312e520cd6c4c93bc04e40974f2a03324eead066646269371bf4df3cd3a9b8f12065ad7ab4e91962e64245ce15aa894b42cc641d36d5c3391524cea40cca6e519e6a46a731aa208d6cd11714d26c9057efd2527ca592ee45e566b4186411b13e2ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x80201100000000000000000000000000, 0x20000000000000000000000009fe8a2a88880000000000000000000) :=
  ⟨k 5 7 4 5 14 0x2b533f7c1456a90224d5398cab85f523c8909a1b23fafd7d6f749fecd13a6a791628918d46f54af881cac9e0362783d2d57154b1db3cbec69d2cd6e1d8995b178ac406e99c3defc1be56035aecb34a834e9fe4a79d36dbe002a5cf026559ad7e1a573e315ba14b62d06d574da55a17f394d52e078ae555e48a8070515ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x80201000100000000000000000000000, 0x20000000000000000000000009fe9a2a88880000000000000000000) :=
  ⟨k 5 8 3 5 15 0x4553dcfeb4c2263933c8fac7b5fb433e32ccc06cd198d7c9053f563e324ff9ee4992eaf4bc198f14cf41d7f2a0f2f593c42032e950656d5e25d6852fb609ed19d89756c79a4c816af170f2589385bcf984220fcb4b626ab5b6ebc58bc97a7f8fb2f36480cdc6c93175044c1b6d22661f7cbc15d8b8aa8e3237f9260f2bc553cebab36cb54667bf561cc719d3c8625af22e3274d4bf9abcb1edc692787626443da609b66580ecbd9a07ea14f5180ae072aee345038578a22b737ab2c36ee58bf9596eb58bf564a43fadb329f5a74fa9cfc0a006ace2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x80201000000000000000000000000000, 0x20000000000000000000000009fe9a2b88880000000000000000000) :=
  ⟨k 5 8 4 5 17 0x292bd12e3b235d3c06a74f2063222be1744569993b9c068375532d332321b9688a15e19ba0526fe24ba223808ac89a207b0604806c826e0bf582b560189927799436467b54fada6312bee81711e24313719ab17faf4bb2dd6810afb222eeb48f44e925a2ca8038ad59f966a45fcf2a2762f0817107354f068994c5ca76bb260347244ca1267b706a97d7b175b5468ed725b8dfe7d357198ce53463d0e6c9e69b664a578232200e1507b40ec9126c5c4a4b6618d57f2c54b558c7e5ec9b7eb58f80ab81b5489dc65ed79f8f4b85a89b9ed42096adc9fdd24f660d31313a531b6509e3d2c269d771ac442696ac01f9765d649bf536d62fe575c9d044dc10c1f3ab78201c5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x800201102000000800000000000000000, 0x20000000000000000000000809fe880888880000000000000000000) :=
  ⟨k 5 8 3 5 14 0x56a9ff7ad76cf07af96a832c7fafcb65e037f85270d9f7cfbeb3b3784d0e69780acecde13439a5e0349f93d61b549636ae93e04bd776b3ef91278913fdeb4e3235a561b517eb62c76e500f0bf4b82db2a75e57695265ee4f5ad256cf39b165f0c569fd7032552e01ef6552ec5c7a18677ba965752e02c785495a6a329ab792e5677ca4cee3c5dbc6d31ecdb3a9722feb31b4b7efba324ebbe325c2f351ac01864ec765f67ab912164a77c26cbcbd36910a60e2165b48f5afacc6b8deb64d9df37cd927445f67283885fa9d59ecb926364f588e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x800201006020000800000000000000000, 0x20000000000000000000000809fe980888880000000000000000000) :=
  ⟨k 5 6 2 5 11 0xbc8265a0d9194d53f0acf81fd0325c6887e2d8d6f37521de20b225953b3b2419cd6a89b25d9ff4cb59bc93658bf0eb76b11933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x800201002020000800000000000000000, 0x20000000000000000000000809fe984888880000000000000000000) :=
  ⟨k 5 8 3 5 15 0x43732dc1fa0db7dd7385bc726296296679fefc9aa43af2a93e79bc1325a1c460c8439900dd6ee4012746a354c0e66cde77e51329690ef1a5cc46833265b5894f00e6a0e96a1e02801af3a18a4b8a3707e07cbc4826a0e4bc1d62b48f93ca8395e74b48f7f5ca72b14331cdc6b529675867eb526543b68ed51921f98db2f79b9216f25c9a0d12e39cade7874b6cb75a5424eceb3f4c9fbc40fed96bcd4b29b19fa637dbe1932e623b18a6d32411956594dcab4ed011933648d6036cf661d0adfbf54eb2cdce4975a7d68466d906292a120ae3912e4ce16c0dab0448ab375a56856a1c6fa23cdde26821f4991604726ebf356b23c12a12767648706ebec5c092d93a09fe54cc41b674027cbdcb40531543e88180f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x800201006000000800000000000000000, 0x20000000000000000000000809fe9808a8880000000000000000000) :=
  ⟨k 5 7 4 5 14 0x426dffbe368172541aec25ddd09b6a356b1576e8781e3dda61f23c2799610d7f7c9749befff24856c975719fbcdb66cf73f7a3a741bf59b341ba726ead7d6d595375b397e357d94db49266d5b162b66fc2f192588487340be80a7ca643e7ca758bb7fac3925ddf53690edab4188d46e1e879d1f79489fa9060faa1e03b34708a9e8d14087b80e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x800201002000000800000000000000000, 0x20000000000000000000000809fe9848a8880000000000000000000) :=
  ⟨k 5 8 3 5 14 0x6543991ad92cd6b5627acd11efb06cde69b7679ca6b309d07a97bdab3201ad014c8b6bdeb49ac4f8f5ef93a605f7385d9c8dee7080988c074913e577683bfd09ca98cf53c911e530b6ae9349d266cd2b6c9b14353670bccbadc63578495ba5af01a55d408f46eb14f5e1fdee94bd0b32dd2caeb4ba4deb36705f6426e135196c360b43f409d46e1f0c162951b8eb2bcb3ca70b7ae02725b3e17579580e5384d51b50bb2548249bb83bde7892f166f925e6f945faf4b4e8bce4b94b576394a0d0c8e6d8a4b9480f0b04a1ff565247ac324d897eb253ae4fa4e826d35ad3119cdb38663927805a78993c0617d5a0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x800201200000000800000000000000000, 0x20000000000000000000000809fe882888880000000000000000000) :=
  ⟨k 5 8 3 4 15 0x46af2e0ad14c1f055785fa70778dabdcbc935327ea6d6cd2e0ec377558fecb73a597f6f533211323973c592b223b7346cf46cf23e0e4f24af314687836cb7671b47329ae6035d9dd31dac48a0d8764c0690ff37f4990459aaf384bd70fefd6ecdc9d57859337480d92c8e59e530d9d60efbd6b051e38d36c4af4d8ea41981f9eb581c9c911c89a247ecbb75e2d689e3f473b5d2e4e48413371c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x2800201010020000800000000000000000, 0x20000000000000000000000809fea82888880000000000000000000) :=
  ⟨k 5 7 3 4 13 0x265ebe0a2e7cd4d05da3c65a7cc192d96b671bb92698f2bb6f4d06cb652a36c9c948e16f1028d5dedf2a66a2f6b568c499a5369f04bcf2c9c9316d3428d6d2803b78cf13671cb973ce074a8d571231238dd0764c338712496c3b9a15ece95ab44d36b0c7224d469508126df3b7e27e36e6b90531e091e9d934c811322325e811d8f4d98e4e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x80800201010020000800000000000000000, 0x20000000000000000000020809fea82888880000000000000000000) :=
  ⟨k 5 7 2 5 13 0x1491ffb249bac149885e6c9105ce528c2da87b6d96d13a5693858f444ad2365fb82f472e24c3a24295e3321da2536d93498564364994afd7934af7399721a391acc79bccde88744b3765ac90a643b82eebba0cb6b1208eb21348fe8cdaf073933edbac3b8d4ee6cd04905aed76f6fd6aebcd06a4ec7eb58e6baa43b26620edbac762d86ed694cb03948d6d0ed6aec588fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x800201010020002800000000000000000, 0x20000000000000000000820809fea82888880000000000000000000) :=
  ⟨k 5 7 2 5 13 0x11af5cf6bd7a6641d2a9200d11997b9a639711a426b34de526d724d41771d06ee525642ded972cf95176b649f6c714de2b57b0de3226cbe042333db7dc3364e68c9ca8a78eec7268c97e5f0dc615e43ff5bf43cc8625924d3e37d7a78aaa0dd1864a1b270688f458c1fa15f410fc871b68fe5b93d523fd3d2c9cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x800201010020000800000000000000000, 0x20000000000000000000820809fea82888882000000000000000000) :=
  ⟨k 5 8 3 5 20 0x39a1c33d2d326ae43f25c74f07a67c6d639f31fd9375802f8ceba9496890f0c343712efeff35a874d571f683dce0fff905d93c52396dada43b1c291e4b839ea91c3363f252c132fe348619b389f1ceb2a5d939e65377364c369572a66e23487ee5c868944bd331a428e47adf5775276623fa51b4930de0d876fd6af0b6465d29ed327ae2461ef04b919ad65b6f9a9965c825d7731b1346b6232f461972fe7a2706cb7474cc53207992f5c94ccad3227acd50f91fea3361b93c8e99f25ed74b35c793b449ca8926b71a2746217c4b1c784372705c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x800201400020000800000000000000000, 0x20000000000000000000000809fea92888880000000000000000000) :=
  ⟨k 5 8 2 5 15 0x7c99cd24bd72f640e6e5a3bda014f8e03e37b6916430e6e5e53ccd6902dde437aa79967204598d0ee0356b01a23907524c17472a8964c763694d9cac9735c3926595da87f2d69d9e287714fc2ad7a312cb9966006d0db35bb304f922877f221956d5da76a164630a8d4b766b24e33242a11e598deee7c6a5263591f6cea422d12c7ea76e4709a758ad63f508e420c56c2a9795b3a05aca9c8b2c2695292a4e948ff455cb8b5e8e29e8d8203f103bb907f48f07765819102569d9a0df2b565dcd0efded6a9e61dc6b84bba0d2a6a03bb968f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x800201000020000800000000000000000, 0x20000000000000000000000809fee92888880000000000000000000) :=
  ⟨k 5 8 4 5 12 0x8951134e9b6028c1f15e447d79572e55e9c56496348eecdcba0fcbb2ee10de6b7b3a31ae2d1518291e6a4feb46ced7c6d1be338445f174b4f69568923ecb0b0efd9e2e4779d3ad427eb90e4691f8788c92830f72d546b8b2e705be5c849f2a4b38d18122ade690f506e22c6d592f6cf4cd823ecb8b8cd6779c31a52714e529427c525367463571929a5cdcbacc5176df2485cc39a0c1497b591ccf71ad0157a34d6a022e485cc39db7419f54962f8bc2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x800201010000000800000000000000000, 0x20000000000000000000000809fea828a8880000000000000000000) :=
  ⟨k 5 5 2 3 10 0x42a5e5961ab362be10939721d90f944feb61b4e3321d90dabf2fc6913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x802201000000000800000000000000000, 0x20000000000000000000000809fea928a8880000000000000000000) :=
  ⟨k 5 7 4 5 12 0x34a16e728569b7c4257b936c891211e0fc8d99a9b7c3695314d9c52b5a17908dabb499f9533429cb8ced3a71ab4997958bc36f31775ae0b727a7d0fd2340bb243f76fb4db1370f6c9c3c1fb6527de3315a1b74684e4dabfa799c3fb649fad5e3301a03747875a4272643b21e237a10287c8d1ace9712b9cc051e640be520bcaf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x800201000000000800000000000000000, 0x20000000000000000000000829fea928a8880000000000000000000) :=
  ⟨k 5 8 4 5 12 0x3491086b73e521f9130b8c803ae2922385bca991f5198ad4f5e1d4691fdebb2959842c47cae38b04c6e9327e896637a854e4f52f796616d0cedc6763b0644fa6432e6536151367872ac1ba43f36f8715b75d23ba447832e625ecd2a080382d64876734636e5e488785d678827c3b6d5bfc886d59968360faca06aeb2496ae2c88558ad13f110349962b507993389643437af7d8119006ceb7a0dab2e64349ff592a356434ab1fee92a847c7138cb49f6091fd1aaf63f4e116d5973c2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x800201002020008000000000000000000, 0x20000000000000000000000809fe880888880800000000000000000) :=
  ⟨k 5 8 3 5 14 0x7cde6e0a634f998d5ace8b990db3e1417d37cea3329a649f79ced1964cf16085ba4dc192f75f06714da206584d43d8127f16b27d94d19f8ef4cb909ac1d8b2bbc27cfdc9d411932e7394183b1373d8180e4b0bdcf9fcb433433265ddd5791cc7fa74b4f83a5ab2785897d921b74c2b98d206c8592c99ef3766997531aad27cecc3d5699346b3e3b4a9bb3cb1271903c1cf82a0751e25fb81e0b24c1ccbb1c6dc532f5cde6d770fd24da32c99a969921b34a5d465b4ea06eb61459970cb1c973269d63c69a05c7bdad52ec705b24ef1e256d90047c9a472e683d261b5b4bb8963995a5cc7903b1ecdf242797741f97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x800201006000008000000000000000000, 0x20000000000000000000000809fe8808a8880800000000000000000) :=
  ⟨k 5 8 3 5 12 0x17efc995bc30e4972bf79b7a593cd843d2101c12c94db865db91c3925c2ea7ebe2c33a58e4c6a170c070315a379af8fd5d9bdcd68914b01e16a3498f9e6e5de56c9149f5930b3cb58be4967c1835ed13ee14bbc1c99d4c4b9ce894ade64c5c4d86097d1b5f64fb9909701d8a5266a5b569344fe1b9d3c4fe02dbf9b8ddead209bfc5bc9f62b43927f5312d53c9327c32cdecd448fdde9827ead3a013e4cadde71ce4bc1bc007a92ee2783a4e6b76683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x800201102000008000000000000000000, 0x20000000000000000000000809fe8848a8880800000000000000000) :=
  ⟨k 5 7 3 5 12 0x5912ea798de1a5f0e96f92eff48b4c9a427de27a989ee95a5852dab45a25c768975270ac580518a91f4b52e7faf286691703c6dba0ccc83929fc30e947c63d70923cbc13f87de63628b5820ccae52b78052ec6a975a53f223afa8d68f7649d664dc10e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x800201002000008000000000000000000, 0x20000000000000000000000809fe9848a8880800000000000000000) :=
  ⟨k 5 8 4 5 17 0x27225d41c80f0f5a12a0056835d3ae6be5aeddb695392da8866cac991d08a8e8475422f35a46de0071ee4a7590cc799458a6396af0a72d7e8db2eb5ef6adf385a570a842729a20d9f2a9f2b4a54d40974afcdab45b4a16424b1e19639a3ba909ae0b1c890e5ab50b5cc31f834c30eb2ddc49f0a59cc96d58599696f9d4b373eeecf7bbe6ce334fb91fb90e624d4b14b260be180e9253f3a10ecf5619d3c814fe73f7ff0b24db2e070e993ecb2a77c973fe75313d544fde1677853b3a3b374a67a887c341ad64a076ad392937cebeb4cf5e4df04f9e9c1faf49aaaafdf2589f19362964a076ad399339addd880ed5a78cfd6f5d8c73432cb55d792e6ea4c5e388ef7a734b3f14e668374967d36bb343a512a900c79e2fd5264fe66a91e64a2ff11ead13c1fbc32cfa0ceb21c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x80020140002000a000000000000000000, 0x20000000000000000000000809fe882888880800000000000000000) :=
  ⟨k 5 7 2 4 11 0x4689e47df20da27b0c536236199a51bbb036df33264441b3346b44f1649e021994d9a9226669bbcc9437606434c90a69d68cc76c973ac2f43d329a24e6e4a0345d2e2905b48b71f31bc392ef4d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x2800201400020008000000000000000000, 0x20000000000000000000000809fe882888882800000000000000000) :=
  ⟨k 5 7 2 4 11 0x21568b5a2bb953649f7636c802487f7c91ffccd1ffa1e0ac9e2b1d687fea525897c930dc97a7a975bfc2a779aee542cd924cdabbda7505fad92fbcd19bad81e5a19345d291a5e270bd3b270ac792c99ad3b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x800201400020008000000000000000000, 0x20000000000000000000020809fe882888882800000000000000000) :=
  ⟨k 5 8 3 5 14 0x3e40fa5c729bb44fd62b380d4b45a4ffcaf591264bd0eeb4dae862e0fc66f9ed4dd748a09b87304335292ca6ed1371de997220733660bb4caa3d1a5896f90da3fb48a5a2d95aefec1ddd649bf1345a53b4665b592258ab00228d26da2d11912d2335e69351b80d5a7cb2b6305e9e5b24176846b4c813345b13726bd3f2d16ede82c60206f366b5a766d594d3db83b49becc590bb34ab5e12ef5c1c7b480b335a1cc7f66b0a4ccc6dbeca6937d2f670a2cdd9896f91649fa5c3dda53b26af314913215932e29a0b444c857331a4492f6fb52d95a863b07c91a71bb5624d269d739b0279ad4249fc3dad19c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x800201010020008000000000000000000, 0x20000000000000000000000809fec82888880800000000000000000) :=
  ⟨k 5 8 3 4 14 0x357af07829979043cb9532e619ebc8d1e94918d6acc89ea514d26e1623cac9a27c575262344fca439ad82fe6c904fa630e5227a1fcb09a4984a336ae061b406d93c2e156897bad13ecb08d76b0e95a8d96359a97f96036cbc96167ce3265fc8f6c93058bc2d3da76e1b64b8f36919b532a759921da6cc76d92799a51bb56234a6d66c9c944d91bb3c2f899ed76ea4cb15dd69736a9261b51ba96f236a372265765849fad05dbb53ca5a71982d2fbc0db8374964c192dd9da54bc2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x800201000020008000000000000000000, 0x20000000000000000000000809fec92888880800000000000000000) :=
  ⟨k 5 8 3 5 13 0x2c80bda27d8d768734493f58e27bb2c6438b157a3308f690e7c50b05c8e32a5cd6cd04909b390e2e14a9a949c163912c1a0799ac494d5a935a616534c693e31aa35c68cd46ded81bb3e0a4d6883cac9436ad1abd924e258395c13e627a8e36a300bbe59738da497c8fff86bb5d991384e92bbbc286035780df9884d19c5311bbb5abaedba03390ecc46970d5d9f96d582f0155ad265505a2d6ca2d06480193eef6b0f1e4b43fb05f01b5687fe8712496eb47fed5896080d718a83301b0437e0d6bc233c2f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x800201000200008000000000000000000, 0x20000000000000000000000809fe8828a8880800000000000000000) :=
  ⟨k 5 8 3 5 15 0x25448435eba18dec41e8036e0d2e56e6786a41b486edf34f66436198965590dd2e8df824dde667873cf724c9cf17b9f3f4b12cb98ade2d218d5e58d13a799796f35e694ef730cc7f76371bd883f48c89983749cb61bac966c86e37e4d8f2b127c96e1509f48a9c5b5a3339b1357bb70d999fa4a5b56f34dbe1fc889b2ea44919b592406dcdb0c3917374905c0927c913f6b3666b5481c3a336ae7237e97ab7d997aedb489391c3a5f1714c36f25af119a74b15b839779a3752018ad4ad9ad7f9fb929f886bd6b12e332449a070fd8ee52c49a4d32f3c938bd52f0734f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x800201020000008000000000000000000, 0x20000000000000000000000809fe882aa8880800000000000000000) :=
  ⟨k 5 8 3 5 13 0xcf70e6de7857d24932591fd6685b80cb9de56bc71bbc2bb36ae336709b8cb0edc26f537ac89192eeb5ee4af24a338f005cf0705e66d6bb713b56d92bc4f8309ad42fd34dd42cc5df07a0864ce952a012a8e08dbaa34ef63a510c413321a4086c164c2e6334dbf19e1d5fa98611d290ccbccf16e49f6a5c3ebe5a3c1c88ef2201eaf68d9dcdb041abe2d18e4069531cbd60344f52e161012bb148c36393afebe501a40cb822e6b5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x800201000000008000000000000000000, 0x20000000000000000000000809fe8a2aa8880800000000000000000) :=
  ⟨k 5 8 4 5 15 0x4a40f141575a2341c6d1cc57c211f647fe5c13e2b917570a55cb935badc039cad09ab34cd35e0332c14b2659663694ec8a29fd623612f4c88435f798a79449dba35f1410f348bfada6b9e52a7a31b9aac6d066dc2e6d7ecd9ac7ab9776e33312d56eadebca774922627c6698c0c94b8a6db42beadadc27c538570ccfc3530b5af96e2c01e6714ba48b04b8af2b9467f573027ef0b98ff6df29096e54f463732490dfa4665cdab1c897c1a379256b62d478c2c72135ab01e0f4b6ccd09e59ba63f4ccc06b9fea0613706d5df742bc909f4952f0b15a8cd22edd0e94019990db6edea58322197e5c30fd63985487f0ee12cb927cd62468162dab21c2a7d28962363225c4bd2c6fa67ede23c1a5133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x800201000000000008000000000000000, 0x20000000000000000000000809fe880888888800000000000000000) :=
  ⟨k 5 8 4 5 13 0x24d01c975a4cb1da4d8a133276c92624d00e4c8680b1da4d8a133277f4d968ad2664ec49f674f26576cc36ca834f100019fa89e1b70f14c89b6d858a7b931a2c75a026847c5d595b649305c509983c9a2dc0e0a0a03caf724cc190cb9f24a9c70cd26a943126e5e8795ae55d8821f07e90965cc86ef193c7b904d22e0b0500b5f4bc2e92a148c94182e5ff44582e5f59e3feb42e29d24fbc3148d6c1fb47de29e29031a0830c97ccfbd64a9897142e73b5102e1505e164ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x800201000000000000000000000000000, 0x20000000000000000000000809fe880888888808000000000000000) :=
  ⟨k 5 8 5 5 16 0x3adf224f536489f142263ddfee2ce6e54b4ea1ccf063b3d04c8a11fb3a7b8d16e538921cd1113e6543a65a7dd4806db64b21a28117e4960a0323f960a679d6a8b7b5acce0f4003922398d0b65a078a72d2d020023d8d948fa5c382c26910870a921a8f8b4a64b49fe2f818746b8129d5e294e2dd486857a0f5e5fa9b38120e2cd1a5701c3304a1ed30727e97741b2de251a53254393f47f3649ff25d090604efb82f1d48a9c5327ea902a5292f9950fbda60e3b49ff004f45bc341d932513f921e04964cd959596f98bf4a9a8c76931440c4f14882e253c2d2c9205c936b7867ccb6b2d7323f27b689efbd7129d8cfbe51c9acdb3a1e7df29c5c162933910ed8083868a9695c1cbd16e97058580eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0xa201000020000800000000000000000, 0x20000000000000000000008809fe880888880000000000000000000) :=
  ⟨k 5 7 3 5 11 0x18b8b0429809ce92c3c583c183c99c9293a384dd2cbb1c3345fbcf6e9c92c385d3fd6a4cd50f0ba7a6293267e384e5f07d9c8fb2ece8f8b34fad5212eeefa3d002f82a68893cfb4ace01941c8e332be7567f5c267363dbd01a6ef11b47aec24fc64cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x2008201000020000800000000000000000, 0x20000000000000000000008829fe880888880000000000000000000) :=
  ⟨k 5 6 2 5 9 0x94039e8b78b93aa5cfcae3247f1f4595f582e260b4beb205ec61c06e78b76cfabbddc815c0687f2d599a42be2508e5ce6cbef10815c0d4209697933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x8201000022000800000000000000000, 0x20000000000000000000028829fe880888880000000000000000000) :=
  ⟨k 5 7 3 5 12 0x36c156429ae6d9b2696c16a981d14e44379f59b39e3a015e27568b82c1a2d34b92d31f7c9def5cf92670055a8d1c5f5b018683a235aa5d4f82152b2660b0544e5b2a1e8bcb6aed21952ea3a5a6989ffe74a81824d59ba560911b5c34c6df26ca4266636cb66c86a69b6cc0eb765b5c8c7e34186d5212e0f92d46653009e0f47fb6182a39a97e7a2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x8201000020000800000000000000000, 0x20000000000000000000028829fe88088a880000000000000000000) :=
  ⟨k 5 8 3 5 13 0x8ad2578e0b02c6a5a926d9cae1a64398d5602564ced287a2caff68565e674a26e4ba3f9ab95eff5caaf791ad382d12a5e192b74707867efd3d1713476a0467eb6b875c194b4dbe5421da30875952193ba511332e6537133dcf6198320ce64c1554292b2192f964ce96f260b07645a290d212383d068248b83c73a456483caeb367acbf28869f05cacc63b6cf75dca5b61bc5cb450ad2b8496fe6814e3cb266bcd1656c2789c88ba5ba382e886fa8b34ecf3360992833182578090a467a921a712b2665cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0xa201000020000080000000000000000, 0x20000000000000000000008809fe880888880800000000000000000) :=
  ⟨k 5 7 3 4 11 0x651cd8c735cd9716c639b194da854e46b011b07d1273d4d9c4f4181369ba7a6ecc248575bd13d96a33349ed27f8fed1fd296acfc6299541b05813befcbcb05e82a7c59254bf3c482cea405ef99293276b33c680a9c654f1c8e70776d89ff4cf1d276b40e4acfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x800008201000020000080000000000000000, 0x20000000000000000000008829fe880888880800000000000000000) :=
  ⟨k 5 7 3 5 11 0x2b2437281401472b5ca56b940d47f3440e621bc25ca0f0af49a3e0c6aa8d57c792513312d52a7d55551e0d7284cc72f5540374a797d927d61c2bcf47fe666ddfe351896acc86a572601f38994cd689006695049466acdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x80000008201000020000080000000000000000, 0x20000000000000000008008829fe880888880800000000000000000) :=
  ⟨k 5 8 3 5 14 0x4bf93db64e568577eed5f264b41ed5e78f51f275265f4b53ed60d5618a5e03276bbcead0adc791b749bc086683e4f033850120bb1d6d339f795b07a0bbc164b026aaacd872a7dc2813058595aac31ca425325ca1ad33ed1f3d5a67e0cded815933ec937dcb01856695ccde3e8b5ca4d83d101349b7ffcbd945cc9c09953bdb2b49945e9056b9c7ec29d349a6351e28a40945e0f957204dcb567e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x8201000020000080000000000000000, 0x20000000000000000808008829fe880888880800000000000000000) :=
  ⟨k 5 8 5 4 13 0x2fd55c4b96eb7ffea28e69f65c63fd426948c937f2041ba53d20af920d9253866ab8282714eadeffa74a3a5359a05c2b86d819a81d4785c33181b857fb09b97a068ff70bbfd91ec86e1e04d19cad46cba673e6c983d574b01b572b638044a7892d039510b40a340ee7d3d69e17e3a9b9369b03458d5f0809a71cf84f72327456fd902614fb307b0f06b349684d3a62ce06a500992d23caa74da9d8c23e0569b42f61aa97b4db1e1684d26b091838a06f8d47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x8201000022000008000000000000000, 0x20000000000000000000008809fe880888880880000000000000000) :=
  ⟨k 5 7 3 5 15 0x51b95cc54a550cef25a61bcfa5f90e5b343528b4837957fbfe0cd6a25b05a4c36f332b7986de6655fec36ff30a6c26992d4bfcb484b59bbdeff0df4c3253f9cd769b8394b99c4b51db740ff44b52bf225ad5a58252680d953895c161583354e1fea97caf8c99aa7c516a0c72726aed0ad2c07aa95c1783154e6de811c5de4a4c9b4debb757e34b74a40989f1354b4a6b376bf1c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x8201000020000008000000000000000, 0x20000000000000000000008809fe88088a880880000000000000000) :=
  ⟨k 5 8 3 5 13 0x3105c21e09cbc7eb69b4c4af2266a90a11e89d09cb1fee971271d2692e7c04ceb9e1609c3ee7b0ddc9065b4d6830b2e5a91ab34cadc165aad9e1be042c4b82fe8a6e9619452b0795cbedb292a78b7cc19e012cd2694adab1dbbdf0bd22665cc14ce0a47980192cd35fa074a0db63fd1c63aca8b1f2d1501a520c8bb49330ad140fc7248ed01d9f6a0b35a3b6abf1ecb81b288eeea93e6a304cf67f24a266c92ee2b6cbb9ec95d53746f99d68a4b95dd0479c41c33755506f432bb5b42e991e7794d8ce5f7422fb29793311b9694c26e2a930ca0e57ef63f1fe41372b8f83fc836f1fe3ebb1b2c37f08322ef25c1cb2a970eb363e2ef3e3b2c576ba77b197eafdf07d1717e10b05b3f94a8578c99c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x8201000020000000000000000000000, 0x20000000000000000000008809fe880888880888000000000000000) :=
  ⟨k 5 8 5 5 15 0xfcf1fab54e0de46564c24af30b6491cc8d7e14670b8663656f16ade064d796321079334b084b2e639de625469f3a226357634494a07eb75693eba62786de1a0ec7a27a959ccbc17b36e371d152e32a792f4c14ff86c31543e1587f78abf9c25e640ef3e257c425c8c975693e32f293ee74008669b85321531deead6a2f3c2066d90648d4694fe6b26efb06712c83a6d8cfc35560a2ff4d78ca9797d9279d28c09783ecdfe9ae1b7fba96b9b0fe0f392db2ec2b7be34ac4b91ab329a87b38ad79a3fb79a440dee5e5ef242a6b5d4fc69372b6fb1c5bcd221083d431ec71eb5c3ac90c5e2d26e82ae7b559f8eb2b58678ac6a5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x8201002000000008000000000000000, 0x20000000000000000000008809fe8808a8880000000000000000000) :=
  ⟨k 5 8 3 5 11 0x129d58a52d1271f8d72d580353223ee48e23eb31aad1c91fabd4817520bc7314d599165369240e9e207c60b0ca8cc70b6cbd409917c5864ebc6614cfb2d46f871ab0c6bb4ce5dec81bca40e61488e65916b5bcd3a7a9deb5d651b3f001ae507ea07e24af2b556067a9cb6f8d06f883a569b4fba6d4527df55df7c965f0f16c603c5f04a97f88dac315b1c9745ebc0068321c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x8201002000000000000000000000000, 0x20000000000000000000008809fe8808a8880008000000000000000) :=
  ⟨k 5 8 3 5 16 0x236bdf7fb8f8ff04f9713933a7286526e3eea73c8f3b546407e5f11d304eaea528872732f2c8b52e14cfb491e4619d3c038f738c9647c48e4923a0dabd5abb42bc2b337263b48e67c8e180d0b8570a7e2cc6cb4ce39f5ea6e5c17676303a024a560b692a621172ea4030db45e8c06bd72bd32b54e8dc70cc92198c80e230c49c6a932fcf3551c5e2b9d0bc2d78bc7c5375bc755a65e7ad2964586d3ae27a1da9524941c8e17294be9005a51ca80549278356b5c650b32cc6aa27ce784ac541d847cf74f958c47de1989ac34393f50e612bb04392ca6aa91f727c5a27d94dea625da5011c568be11d57b4cf3e1f245729d4b6ad36f53529f45d2528d6c17c5fab529f1926f9f2c7a43488d363b44760860ab5f0c070cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0xa201020000000000000000000000000, 0x20000000000000000000008809fe8828a8880000000000000000000) :=
  ⟨k 5 8 3 4 13 0x5381cb8aee68fd1e022779a2107b78b95f02a640452f73c3c19251689ec36ca0fef325aecb95b3f920fbccb14abd2645a7586e993f961b50ba2d964e23c5aa04b9b75bbd130f8bd1c566dde271f67d6498645cd199ed2cb7735a5cd19d6572f45a109cc954fe2c14e02d7a8e0f816309b3789d0715e578be1b287325af938359bcba3ca14ad78ec7ac781a75a518ad63b67efcab1a0e2be4a2c5fe5ee72b46643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x80008201020000000000000000000000000, 0x20000000000000000000008829fe8828a8880000000000000000000) :=
  ⟨k 5 8 4 5 13 0x352692651753d5a74bff896bb5d986d53eb7aaa3bb1ee87ec49154bea7c9cbefaf5352caf93aa61bd1bb371a2d3a018794bde5dd6b83c73871cb73a492ad7a1d99966914bb32e133b2c368292af16bbcdd4dfc34665fe44b84db1e9dc85685335ba781c168b0799d022c1f63b7e81d396783e8a14004d8e352c6839ac537fd41dff60ac70309bc3cac1a2fa053b9801bf4474af569558f46e37f2e1d223ea257a7a10d2b5dbd5cd317751bc04759556aebcfabc521d8f2b152bc1566af321f964ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x8201020000000000000000000000000, 0x20000000000000000000808829fe8828a8880000000000000000000) :=
  ⟨k 5 8 3 5 15 0x183766dc63afc3549843fae2f5eb5e2e0ccb552668ccf6f5772e8c2af06f091b3407d54af2fdcc12d68b4c3ea4ebc860e8b574b81e0fe2fc233252cbb72cd7311965f8076145dc74469d6887c515a0d13ea8a408a5d16692efeb80cbd5a04f571c5656036481e0fe2cab9e6cb72f45a5bfd3f9411ad3087cad72b5d93e5c4c99c57c9c1a2cbe4e015a6927d853ab64e021b25c90fc26ba2c583f8bf1599bf5693769a87519590e8b8a2be523f16e48715160d6acb2e669dcdf76e61fab79aa293a3030e76fedd3e0fafc7459a72a0b8b2ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x8201000000000000000000000000000, 0x20000000000000000000008809fe8a28a8880000000000000000000) :=
  ⟨k 5 8 3 5 16 0x21be34f49ab5b5026aaa51967c64ed39e036a15026ad769b49967c8db845c0195192b5b5029986f53c784df1e9e39d3cc96b067a356fe1aa424dcc8689e5cf174ff249be38a644e3314e533d6f4e62b49ff95440089ab33da55c0571cf8a9c22ff584d2498f06f8f07a7829852006792646a90239feb4b24b77c1ab3cb09a0dc0ea73dba7ab1ce83c2c52e19ed2a5ca5db97309584401997145aecbabedcef3f89d88c73ab13b82d12d3dd6990174e797b94ac89ea74f21e788d42dcf8913c8998da855d27cf56f034d24cf72ac4bc155bf8fcb21b666bcf5513f0623bc867469b549d90740adccff2c07c9018a73a2e558fa78af59fbdc765c5e2d3559d2d038324415ba73c2ccfdcc535ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x201022000000000000000000000000, 0x20000000000000000000008889fe880888880000000000000000000) :=
  ⟨k 5 8 6 5 15 0x282a83ad76e5fc9bf1425cdcd699e496aa2f2c26f9e2b519a5724c928f9689de8cd1b184d6628d49a8df253ef37446623b7e810c84951b77b638af8c54068cd0755a2647ab8fd89aea5c26a0cd6d775211e8c7371d36126c756192a66b4c57751aa588fcb0ca9e5c7afeb51b14138b7707e9b4b9a0c32fdc151bd5d2bbe0e8f19925073717e88ec77b347f067a9c672716ed56af46769f1becd355b1554e7caedfa7277507f0dfe33938b768cb4de66fd6dd2af9ab1db64b6ff3fae66234463bd34d69b8d888cda7a9e0ec76ff1198edfe5de594a2cd973419d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x201020000000000000000000000000, 0x20000000000000000000008889fe882888880000000000000000000) :=
  ⟨k 5 8 4 5 13 0xe5bb9aae14a71b0cf1a62903de54b32e8c2008d77c9b36accf27ed77f6628df83b50e63fdb9da701a678d60c699336e7ca40abe0746fee94e7d7c906b35a7cc5275b2d824cd78b3dc4aebabc1554598d007f9f234a562340745aa9a6e9d590ccb0da428ffacb9c6688d9a74287066921cae83add518f587aa4bf9357b0d869b7926da65f6f6aec66b7af21997f94ee294af5387467694661cef219a5eb91b656fc1d7c8cce9e47f36c91720c3da35ad5eed5269f0717f5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x201002020000000000000000000000, 0x20000000000000000000008889fe8a0888880000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1581a8381b038246e6b7cfbca57858aede5368fda52c76c14f0b88c16101211a27ed66326e95742216a89406dadb77f88b01b25d08830c93935ab4104b5ae6f3758cd6ad0494d08d2b5db7ff8a19b410990019960a074a8516296118d34d82ab3b4e1e6cd86137084b9184d5e232ef1cd8c8690e41bc8e2fb293647e3518bf437f5916017466c72da1452f5691e16e2b70ff26234829695c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x201002000000000000000000000000, 0x20000000000000000000008889fe8a08a8880000000000000000000) :=
  ⟨k 5 8 4 4 12 0x395692f0067c6632c3b1c7c53dcf9ea58ad09a53fb6213cb33c54f9c7a8e6b656be56d253b56e0fd74921cac904fa488d6b17e972d253f239dea5a1665a283226c8c468a748811ec88dba278832f56bde8c066b5a8cc7996ac3cc5e60688e9469abac9970519ba7ef4232e3314d2bf1b901ad7eaaddb3f587256c001199f2be14be68add60361f968be40ba5feaa5c53e1b7792f4dad5c07ccd29416c32db94bb64ffac1cbd68ebda5180e2e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x2201000020000000000000000000000, 0x20000000000000000000008889fe8a2888880000000000000000000) :=
  ⟨k 5 7 3 4 12 0x42a97d251a748c20add137794d4678440cbca84a3083a89d8197b9f2f87a94564cc7fb2a6587335a4420b5a5663714598318ea979da55c16b952c5618371ce0f4bb4e26eb206491d6d4e58ac9512bcaf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x201400020000000000000000000000, 0x200000000000000000000088a9fe8a2888880000000000000000000) :=
  ⟨k 5 8 3 4 14 0xb480d2e8c7c86d26652335e63b64faa585db6c9542603450bbaa969586d31a81feda4a77346ac36d676b078b04fcec19f93e4958965588d454b35a214bf918c7fa2ddd9d4bfe957e7aaa9301c2c2a931c936adff9695ca8e7cf25dcd16bd1edde416b4946acde699f493903a522ef70250bfd34c3686d9a76ce79d5f459d6768dbf2254cbf966715a958965ce195b186da255b83fb6d75c4df3d48b57ce1ca955eeacbe7f927ddb34af0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x201000020000000000000000000000, 0x200000000000000000000088a9feca2888880000000000000000000) :=
  ⟨k 5 8 4 5 12 0x892e3cd4209696235a6b506d12cb9ab3a3e72adc6bcfa7e56172aa7a70a6d37c3fc6ea744ad5bc652ff035933e4dfec64d7e4cd73a61894177fdc64d7127251385a1305839a621ad4d5bc2d0e4af36ac17ce9585b0d1397d43f8cc71417274b0b449ba83a25cf13f3f88e92b12e47199afd557dd2e84fb225ab7b4bb7c3c46f97811a8382566c38cf27cf85c8e2b14a915b8ac8c0d5f4baca97d2319ac1e6991a5f16a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x1000201000000000000000000000000000, 0x20000000000000000000008889fe8a28a8880000000000000000000) :=
  ⟨k 5 5 3 4 10 0x15347c161cd62bd4924c689567d7960b40eb5996d4a126f1643488c9e3d39c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x201000000000000000000000000000, 0x20000000000000000000018889fe8a28a8880000000000000000000) :=
  ⟨k 5 8 5 4 16 0x4499ec7813f0ec956f87911583f7da4c60d52b5996a3155bc0d82d970ea34be2f5344212f59b1444e2e29c655be96561eb3c7c8e93b352f4498f076a23f25c6dc67371d984b59967b6892fb4e971714f1704534993c5c8c5c11426693278b9013b15a67a4dc1c850cbc7c532613ec5699ea006e0e41334b89b6a772271f14c5778a03707234b889914b67b9c3d1eb9019a44714d2b4c57427163dbc6d86600660126d2693ec4f6187b513e474955c1de56b32ed489c7c5350c9c39a78f91d2702d1964352f5a8a6a0db775bc66b9c3da78b0a47c956e9c228ac2699c17cb19ead665acd225a54457c7c5349a4344b93a881aaa03a3f071933aa56b05f2ccbbc98d919515b571f14e49893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x10000201002800000000000000000000000, 0x20000000000000000000000001fe880080000000000000000000000) :=
  (s 134 (s 74 c0.h (s 90 c1.h (s 66 c2.h c3.h))) (s 128 c4.h (s 140 c5.h (s 104 c6.h (s 131 c7.h c8.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x800201002800000000000000000000000, 0x20000000000000000000100001fe880080000000000000000000000) :=
  (s 118 (s 84 c9.h (s 94 c10.h (s 74 c11.h c12.h))) (s 130 (s 100 c13.h (s 127 c14.h (s 181 c15.h c16.h))) (s 142 (s 94 c17.h c18.h) (s 127 c19.h c20.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x201002800000000000000000000000, 0x20000000000000000000108001fe880080000000000000000000000) :=
  (s 101 (s 130 c21.h (s 118 c22.h c23.h)) (s 146 (s 118 c24.h (s 100 c25.h (s 130 c26.h (s 142 c27.h (s 124 c28.h c29.h))))) (s 151 (s 76 c30.h c31.h) (s 141 (s 134 (s 142 c32.h c33.h) (s 130 c34.h c35.h)) (s 134 c36.h c37.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x800201000c00000000000000000000000, 0x20000000000000000000000001fe882080000000000000000000000) :=
  (s 127 (s 81 c38.h c39.h) (s 133 (s 118 c40.h (s 100 c41.h (s 136 c42.h c43.h))) (s 79 c44.h c45.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x201000c00000000000000000000000, 0x20000000000000000000008001fe882080000000000000000000000) :=
  (s 86 (s 127 c46.h (s 133 c47.h (s 118 c48.h (s 136 c49.h c50.h)))) (s 136 (s 134 (s 127 c51.h (s 133 c52.h (s 85 c53.h c54.h))) (s 146 (s 85 c55.h c56.h) (s 128 (s 85 c57.h c58.h) (s 104 c59.h (s 92 c60.h c61.h))))) (s 76 (s 127 c62.h (s 151 c63.h (s 141 c64.h c65.h))) (s 81 (s 127 c66.h (s 133 c67.h c68.h)) c69.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x201010800000000000000000000000, 0x20000000000000000000000001fe882480000000000000000000000) :=
  (s 98 (s 131 c70.h (s 127 c71.h (s 133 c72.h c73.h))) (s 122 (s 85 c74.h (s 79 c75.h (s 133 c76.h c77.h))) (s 86 (s 85 c78.h (s 127 c79.h (s 133 c80.h (s 79 c81.h c82.h)))) (s 119 c83.h (s 146 c84.h (s 118 c85.h (s 138 c86.h (s 130 c87.h c88.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x601000800000000000000000000000, 0x20000000000000000000000001fe892480000000000000000000000) :=
  (s 85 (s 86 (s 140 c89.h c90.h) (s 136 c91.h (s 146 c92.h c93.h))) (s 79 (s 131 (s 133 c94.h (s 169 c95.h (s 127 c96.h c97.h))) (s 146 c98.h (s 101 c99.h (s 151 c100.h (s 136 c101.h c102.h))))) (s 76 (s 127 c103.h (s 133 (s 134 c104.h c105.h) (s 67 (s 145 c106.h c107.h) c108.h))) (s 86 c109.h (s 96 c110.h c111.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x201000802000000000000000000000, 0x20000000000000000000000005fe892480000000000000000000000) :=
  (s 130 (s 136 c112.h (s 146 c113.h (s 96 c114.h (s 81 c115.h c116.h)))) (s 127 (s 98 c117.h c118.h) (s 124 (s 86 (s 136 c119.h (s 145 c120.h c121.h)) (s 102 c122.h (s 98 c123.h c124.h))) c125.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x201000800000000000000000000000, 0x20000000000000000000000005fe892482000000000000000000000) :=
  (s 88 (s 130 (s 127 c126.h (s 79 c127.h (s 133 c128.h c129.h))) (s 127 (s 86 c130.h (s 78 c131.h c132.h)) (s 133 (s 86 c133.h (s 134 c134.h c135.h)) c136.h))) (s 86 c137.h (s 78 c138.h (s 102 c139.h (s 90 c140.h c141.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0xa01400002000000000000000000000, 0x20000000000000000000000001fe880880000000000000000000000) :=
  (s 87 c142.h (s 89 (s 83 c143.h c144.h) c145.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0xa01400000000000000000000000000, 0x20000000000000000000000001fe880882000000000000000000000) :=
  (s 89 (s 133 c146.h (s 139 (s 100 c147.h (s 135 c148.h (s 86 c149.h c150.h))) (s 79 c151.h (s 73 c152.h c153.h)))) (s 87 (s 73 c154.h (s 79 c155.h (s 67 c156.h (s 127 c157.h (s 61 c158.h c159.h))))) (s 101 (s 90 c160.h (s 92 c161.h (s 88 c162.h (s 86 c163.h c164.h)))) (s 83 c165.h (s 79 c166.h (s 75 c167.h c168.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0xa01010000000000000000000000000, 0x20000000000000000000000001fec80880000000000000000000000) :=
  (s 102 c169.h (s 122 (s 85 c170.h (s 93 c171.h (s 87 c172.h (s 89 c173.h c174.h)))) (s 98 (s 85 c175.h c176.h) (s 86 (s 146 c177.h (s 142 c178.h c179.h)) (s 94 c180.h (s 90 c181.h c182.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0xa01000000000000000000000000000, 0x20000000000000000000000001fec90880000000000000000000000) :=
  (s 94 (s 85 (s 86 c183.h (s 96 c184.h c185.h)) (s 89 (s 133 c186.h (s 139 c187.h c188.h)) (s 93 (s 127 c189.h c190.h) (s 87 (s 96 c191.h (s 81 c192.h c193.h)) (s 79 c194.h (s 75 c195.h c196.h)))))) (s 127 (s 85 c197.h (s 88 (s 83 c198.h (s 102 c199.h c200.h)) (s 82 c201.h c202.h))) (s 124 (s 85 (s 86 c203.h c204.h) (s 79 c205.h (s 82 c206.h c207.h))) c208.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x80201000000800000000000000000000, 0x20000000000000000000000009fe880880000000000000000000000) :=
  (s 98 (s 106 c209.h c210.h) (s 104 (s 134 c211.h c212.h) (s 101 (s 134 c213.h (s 128 c214.h (s 140 (s 86 c215.h c216.h) c217.h))) (s 93 c218.h (s 97 (s 128 c219.h c220.h) c221.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x2201000000800000000000000000000, 0x20000000000000000000000809fe880880000000000000000000000) :=
  (s 98 (s 135 c222.h (s 143 c223.h c224.h)) (s 94 c225.h (s 104 (s 118 c226.h c227.h) (s 122 (s 105 c228.h (s 84 c229.h (s 89 c230.h c231.h))) (s 128 c232.h (s 92 c233.h (s 131 c234.h c235.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x80000201000000800000000000000000000, 0x20000000000000000000000829fe880880000000000000000000000) :=
  (s 105 (s 86 c236.h (s 79 c237.h (s 106 c238.h c239.h))) (s 98 (s 106 c240.h (s 94 c241.h c242.h)) (s 140 (s 106 c243.h c244.h) (s 70 (s 101 c245.h (s 97 c246.h c247.h)) (s 84 c248.h (s 147 (s 63 c249.h c250.h) (s 154 (s 63 c251.h c252.h) c253.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x201000000800000000000000000000, 0x20000000000000000000800829fe880880000000000000000000000) :=
  (s 131 (s 97 (s 130 (s 79 c254.h c255.h) (s 136 c256.h (s 142 c257.h c258.h))) (s 79 c259.h c260.h)) (s 97 (s 143 (s 136 c261.h (s 106 c262.h c263.h)) (s 123 (s 79 c264.h c265.h) (s 135 (s 130 c266.h (s 136 c267.h (s 128 c268.h (s 101 c269.h (s 106 c270.h c271.h))))) c272.h))) (s 85 (s 93 c273.h (s 89 (s 123 c274.h c275.h) c276.h)) (s 79 (s 123 c277.h c278.h) (s 73 c279.h (s 145 (s 67 c280.h c281.h) c282.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x800201000008000000000000000000000, 0x20000000000000000000000009fe880880800000000000000000000) :=
  (s 94 (s 98 (s 127 c283.h (s 121 c284.h (s 133 c285.h c286.h))) (s 92 c287.h (s 104 c288.h (s 86 c289.h c290.h)))) (s 104 (s 118 c291.h c292.h) (s 134 (s 97 c293.h (s 88 c294.h c295.h)) (s 98 (s 100 c296.h (s 106 c297.h c298.h)) (s 118 (s 84 c299.h c300.h) (s 86 c301.h (s 92 c302.h (s 106 (s 89 c303.h c304.h) (s 74 c305.h c306.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x80000201000008000000000000000000000, 0x20000000000000000000008009fe880880800000000000000000000) :=
  (s 101 (s 105 c307.h (s 98 c308.h (s 84 c309.h (s 70 c310.h (s 140 c311.h c312.h))))) (s 125 (s 86 c313.h c314.h) (s 104 c315.h (s 98 (s 137 c316.h (s 143 (s 121 c317.h c318.h) (s 134 c319.h c320.h))) (s 92 c321.h (s 122 c322.h c323.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x201000008000000000000000000000, 0x20000000000000000000808009fe880880800000000000000000000) :=
  (s 123 (s 104 c324.h (s 101 (s 134 c325.h (s 127 c326.h (s 124 c327.h c328.h))) (s 89 c329.h (s 125 c330.h (s 98 c331.h c332.h))))) (s 127 (s 104 c333.h (s 101 (s 134 c334.h c335.h) (s 125 c336.h c337.h))) (s 143 (s 121 (s 98 c338.h c339.h) (s 106 c340.h (s 133 (s 86 c341.h c342.h) (s 97 c343.h (s 124 c344.h c345.h))))) (s 121 c346.h (s 101 c347.h (s 106 c348.h (s 86 c349.h (s 136 c350.h (s 71 c351.h c352.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x201020000080000000000000000000, 0x20000000000000000000000009fe880888800000000000000000000) :=
  (s 131 (s 130 c353.h (s 100 c354.h (s 118 c355.h (s 106 c356.h c357.h)))) (s 139 (s 105 c358.h (s 140 (s 130 c359.h c360.h) (s 130 c361.h (s 134 c362.h c363.h)))) (s 127 (s 130 c364.h (s 134 c365.h (s 140 c366.h c367.h))) (s 130 c368.h (s 121 c369.h c370.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x800201000000080000000000000000000, 0x20000000000000000000000009fe8a0888800000000000000000000) :=
  (s 93 (s 92 (s 130 c371.h c372.h) (s 104 c373.h (s 89 c374.h c375.h))) (s 89 (s 133 c376.h (s 140 (s 100 c377.h c378.h) (s 139 c379.h (s 130 (s 63 c380.h c381.h) (s 118 c382.h c383.h))))) (s 92 c384.h c385.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x201000000080000000000000000000, 0x20000000000000000000008009fe8a0888800000000000000000000) :=
  (s 89 (s 123 (s 121 c386.h (s 130 c387.h (s 100 c388.h c389.h))) (s 139 (s 140 c390.h (s 105 c391.h (s 125 c392.h (s 134 c393.h (s 122 c394.h c395.h))))) (s 121 c396.h (s 106 c397.h (s 130 c398.h (s 134 c399.h c400.h)))))) (s 93 (s 139 c401.h c402.h) (s 97 (s 92 c403.h c404.h) (s 130 c405.h (s 122 c406.h (s 128 c407.h (s 125 c408.h c409.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x80201000000000000000000000000000, 0x20000000000000000000000009fe880888880000000000000000000) :=
  (s 101 (s 67 (s 104 c410.h (s 134 c411.h (s 129 c412.h c413.h))) (s 71 (s 88 (s 104 c414.h c415.h) (s 82 c416.h c417.h)) c418.h)) (s 93 (s 67 c419.h (s 71 (s 104 c420.h c421.h) c422.h)) (s 97 (s 71 (s 104 c423.h c424.h) c425.h) (s 104 c426.h (s 92 c427.h c428.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x800201000000000800000000000000000, 0x20000000000000000000000809fe880888880000000000000000000) :=
  (s 97 (s 104 c429.h (s 89 (s 98 c430.h c431.h) (s 98 c432.h c433.h))) (s 105 c434.h (s 89 (s 100 (s 133 c435.h (s 139 c436.h (s 73 c437.h c438.h))) (s 106 c439.h c440.h)) (s 100 c441.h (s 121 c442.h c443.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x800201000000000000000000000000000, 0x20000000000000000000000809fe880888880800000000000000000) :=
  (s 75 (s 97 (s 89 c444.h (s 98 c445.h (s 104 c446.h c447.h))) (s 89 (s 106 (s 73 c448.h (s 133 c449.h c450.h)) (s 100 c451.h c452.h)) (s 93 c453.h (s 101 c454.h c455.h)))) (s 63 c456.h c457.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x201000000000000000000000000000, 0x20000000000000000000008809fe880888880000000000000000000) :=
  (s 123 (s 89 (s 71 (s 121 c458.h (s 133 c459.h (s 85 c460.h c461.h))) (s 67 (s 121 c462.h (s 143 c463.h (s 151 c464.h c465.h))) (s 63 (s 85 c466.h c467.h) c468.h))) (s 97 (s 63 c469.h c470.h) (s 101 (s 121 c471.h (s 139 c472.h c473.h)) c474.h))) (s 101 (s 97 c475.h c476.h) (s 97 (s 89 c477.h c478.h) (s 89 (s 121 c479.h (s 106 c480.h c481.h)) (s 132 c482.h c483.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 95 (s 97 (s 136 u0 (s 131 u1 u2)) (s 94 (s 131 u3 u4) (s 100 u5 (s 118 u6 (s 85 u7 u8))))) (s 119 (s 106 (s 85 u9 u10) (s 100 u11 u12)) (s 83 (s 127 u13 (s 121 u14 (s 139 u15 u16))) (s 87 (s 131 u17 (s 139 u18 u19)) (s 79 (s 101 u20 (s 131 u21 u22)) (s 127 u23 (s 131 (s 71 u24 u25) u26)))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
