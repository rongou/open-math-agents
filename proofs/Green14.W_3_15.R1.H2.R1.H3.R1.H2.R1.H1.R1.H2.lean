import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x21000400000000000000000000000
private def initB : Nat := 0x200000000000000000000000001e400000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
        i.val = 108 ∨ i.val = 113 ∨ i.val = 94 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 113 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 94 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 113) ∨ i.val = 106 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 106 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x34ab2a7994a4adaca6a82863b5732f27362e25af9e753ba3322d8b35608f4030a95c8ca2a75861499baa955f6b724ea1779d648539909c33a0576651a55a6883915586817c548299747b876941987d566293534f9f88599a7e3d89963e3c3f5d784348384c8d46473745924a42448a52974d8e80
private def palNc0 : Nat := 0xa82836a62e7932ad27a42f302d25b5af353b60a973aaac9e4ea240a3588b61399c95634964a1a78f33a09b9d72665f75a57799855c4169546b68743d3c3e8183629051565a383f9f57827e55789148424f7c7d9689597b9a5d884a988c8644874c53474643379345528d4d92978a8e80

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
private def c0 : Box (0xa0021001400800000000000000000000, 0x200000000000000000000000001e400000000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x5b48f19ea7908a2dcc86b3575b0b6df34c67918737da6c1aecf246fb6180931db6f12582f7431fd00cddaf97322adcd381a0b72467414cab456ae04d3d36a8e39b2a9d174b04d0dc9d5896535d204e289cc06b52c6f56a709a1cf3cb6e1e75eae041adb9430ab07ab91f6d01a75c90d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x100080021001400800000000000000000000, 0x200000000000000000000002001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x895eb5a7de40336bb5b57bd7ae705e6682f5ed20cce7b5b93351cfca68e032b20c2bec373518a678149608eccb76e75ceaef3b7d7315401f05c1152dc5e03385bb782b730e0f0870365b2e57f3057b8f673014a882173039fe4521fac9a27cfca7d55cceb69a0a95c0b5abb4cb4bd66ed4504f02e0b3cc2bcd1cae4645d0be16c7cae33ac18428b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x80021011400800000000000000000000, 0x200000000000000000010002001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xa6811680e590391151960340fcb9521c73411e07467f092bd9a62afee5f6986a6265d963e784c64b9db3dc53a15fc655b9a7e94a9da1c96757b5e27713ba595bdcb15b6ca6d97cafe4354f276a0a7467e21acf42db6632ad9ed3a55b05cea4734cab12c4bb67b513f8839daf564b09d3da9c0e59d9c5ca6a6092ce8928e465590d1b3aa48ba2da5308c29a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x800a1001400800000000000000000000, 0x200000000000000000010002001e410000000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x2c8108d7ee602692ed1562a31d91f407ed4d1958160742c92ac2243fd39dda98b755b05cc7b69b692fa2e01d7500c477923c088b606f161423aac66e52920be7714e5f62cb9d70b45c29121f037da752942ea96f75643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x40080021001402800000000000000000000, 0x200000000000000000010002009e410000000000000000000000000) :=
  ⟨k 4 4 2 3 7 0x30d050e66a1429f1ed55d978f120e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x4080021001402800000000000000000000, 0x200000000000000000014002009e410000000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x192afed21e07ccd1efeb76aba902f726933e7cb97e26192d8979a548c141a2342f27eeda9ad4e06e578991ae5685bd851817058af606d34dbf288c0f0668d9ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x80021001402800000000000000000000, 0x200000000000000000014402009e410000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x565c9132deabc585b3873548149417735ce47db1c0f8b65b99da6e2323f94d355788823ccb0ac26d5733b97edfa52d0a2ccb799553da42d5247d33ad6c598f56f0ce2cfd57d097fe6abb158c46035beae66885b2d4a364976dd6a0162759a27f2f944f240555c2d4efb4c59e4198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x80021001440800000000000000000000, 0x200000000000000000010002009e410002000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe509885b926569240914b2657b2ca26001663019240ee596d1c913f319b8491fedc7ab72328f3c4067cc11e49779bcfa519e39c981b4dbcfc51c98160412e52191e61b69b95e39eac068aa702ff3d4c8629c4e31abe474b3fd7bf394c29f2cf98a64b13e10e5bf4b3fd58e5398e74f21916bb4cea74bfa80623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x80021001400800000000000000000000, 0x200000000000000000010002009e410042000000000000000000000) :=
  ⟨k 4 5 4 5 9 0x4cdcbf414f5990c7a6774239329ef52df34d4ee0cd1243828198f64ea91242ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0xa0021001408004000000000000000000, 0x200000000000000000000000001e400000800000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2f265aae0060921b57ae982409c209b6f956c869d05304f14d38a91896bb70fe37577b90d020eeef967b14ed0e70774e462924ef7b260da99cdd5c4f8e7e59e4e530d75932643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x80021001408004000000000000000000, 0x200000000000000000000002001e400000800000000000000000000) :=
  ⟨k 4 7 2 4 12 0x65b00ebd6b104ad40e14c36c173ac02eba54371ac7355cdbc300bc1f0d70071c81dc98bfcb2d1aeab75a1c06877dc168d0532dba321d73e1a0771a378b700c592d5ee0206bf033aa7918def202c0825b8da610f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x80021001400204000000000000000000, 0x200000000000000000000000001e400008800000000000000000000) :=
  ⟨k 4 5 3 4 9 0x2152b6b924800e96d1f28258d451d5ab85cbceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x80021001400004000000000000000000, 0x200000000000000000000000001e400008a00000000000000000000) :=
  ⟨k 4 7 4 4 14 0xb482ed5778182ed5adcaed76f0e40f460a1b76b21b95c4e30b83a51e58817688639e28e7960584d067d378f8e55f09da21c0d36fc44dd1ef74a3b936b12d36e1c8b6de03651ac86d06ac998ff68f95b7b50f7866a320e864c762dd84ab78316e956c3d8e6689e4df145b4d72add90a783b396dc3e8e398c774922bbe5fb9b20d1370fee924573b1b8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0xa0021001404000000000000000000000, 0x200000000000000000000000001e400000804000000000000000000) :=
  ⟨k 4 5 2 4 9 0x29abdd4e3dc5596c69d64c01e8c068093993cf9da3bb4ab20362c37bd7ae64fe590c112eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x80021001406000000000000000000000, 0x200000000000000000000002001e400000804000000000000000000) :=
  ⟨k 4 7 2 5 15 0x326803a69ebba27c399487254d04817957bbdee740610b1966cf7b4c758a1e90d982d77bdbadcebb2b05e97c9ebf1707ccec70305ad5d1c27e5a9e0e41d046b52ce2348b7edd2695e56e903dd58bd1c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x80021001404000000000000000000000, 0x200000000000000000000002001e400002804000000000000000000) :=
  ⟨k 4 7 3 5 14 0x624680b59934c4f2f73543eaa0715673bd8694f62f3677590d36e34e553e83aed37582ba7467787302f9367f26e62b14ca29a1e8d94afee4c5a1b2d07268c7fbbde00d32b5189f68ee4d3f564cf94d879aef9b1ce636ab47033cfadb18662b3acf69b71491c29141bd21546cbae07d5d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0xa0021001400020000000000000000000, 0x200000000000000000000000001e400004804000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd379bd674b71b05b4c46c9cc8060d57076b70c5fa53988d2180d23c079ee58b4b5592006c5b8dda12fc6c9cc97c2db47c1d590eeb21a69fdbfcf8e0f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x80121001440020000000000000000000, 0x200000000000000000000002001e400004804000000000000000000) :=
  ⟨k 4 5 2 4 9 0xb2845b58bcaef6d03d8adb7a7ad097db7c8c7e2ad21635f67cfb4c9604c403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x80021001440020000000000000000000, 0x200000000000000000000002011e400004804000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2cef723aed5aea2cddf45bdc23a14fcf4e64596d11ab7bcab4eca75bda4799f362948f74a02db9a59376b3a5f6d72470e43429e97ac8e7b94af899d0f6a2b7b4a5ac4b69a8c77d2ed3c4ce839ebc8635877798b7dba0a68b56faccd583991a67a5ba8f75cc0bad6f6288c2b01b77adea5a03746b7b79ad70a39c38e768775ccdc3adefabacad21e39d1ad768d76576e8eba7846311a5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x80021011400020000000000000000000, 0x200000000000000000000002001e400044804000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1e9050a7e9c1b89f2b1c16c5cb43c402180e468516ff453c2ceaa64829e52399cd311b47f10086258246b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x80021001400020000000000000000000, 0x200000000000000000000002001e410044804000000000000000000) :=
  ⟨k 4 7 4 5 15 0x905be2668efc16ef33afb284ed52b3a2def06a55d70cc481c2b9df744319a3c1a34d86635da4dbdde05a244e2ba30fca95e301c522d36fcdc4f1a8e6eb60eb448397309241c829b8c9986dbae4370bd1978ff492ac5bdd2db19290dd1d8a1c30d9eac2dc085957f542886e3d834e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x80021001400200000000000000000000, 0x200000000000000000000000001e400004824000000000000000000) :=
  ⟨k 4 7 3 5 10 0x35b47fa40e4cfb200efa3c530ceae974793206192cc073af9ed2beda68bae69659dc5c180eeb266d66360328ce7258bace829e298d3201a70afb3b66995f76b12fb24dd1af89fb4f4fd57039def830190dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x80021001402000100000000000000000, 0x200000000000000000000000001e400004a24000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1895bfda72fa5b0714e57a3866e9cbc26dd3809344feccbf066beca5b1481b53534669b650e1d7c16c06a34d91759446ca64dc9da73be9ed6edf959d74fb8f7c85ed34db5b55d3c1dd60df7aae246749ab5a4d4ae2b3aededd3f4df660f99acd21e4dd25095ba66cff6a1f87e6f2a204b8a763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x80021001402000800000000000000000, 0x200000000000000000000000001e400004a24100000000000000000) :=
  ⟨k 4 7 3 5 14 0xada58996d57ccd96ed35472469a7e2853f07824e855b14ddfb5d8d2c538b052c8661903db859dbcd9a6ec73312eb3b4cb5c0d74b5790def3a69b62ec3ad628a6d42cc1439e5611fda25d51d5b6cf2406b6d31596e75dc1ed696293a634d97ebda408b3fecc9ba49b0df30d368ede1344e450cd269034d82db1e0c3229f34fd882cb3612a03545603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x80021001402000000000000000000000, 0x200000000000000000000000001e400004a24900000000000000000) :=
  ⟨k 4 5 2 4 9 0xacc8def676515b1b8dc8b7d93f684801f7deffb619624783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x80021001408000000000000000000000, 0x200000000000000000000000001e400006a24000000000000000000) :=
  ⟨k 4 7 3 5 11 0x35452e5f6f11e4d6a05cbed64309b74f96b9b4d45932f6903ad2def6f2c886966df8314ee1f49ab726b36694b4af60b596b9b510d39158562be1c8293c8d7e438c56abc75cc1207b930783458940f8cc68b74a5a727b5eab805da7aba5cedbee2c01b57a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x80021001400000000000000000000000, 0x200000000000000000000000001e40000ea24000000000000000000) :=
  ⟨k 4 7 4 5 14 0xb3bdf4fe19469c9e34f1cd36c1c2bc645be4d83ad7a3719645905f4fb7d242f0a48d0a0d722e85795c8d32137d182e4f693819427e31c98d05b7cc99a3b0e35bd82d0a1feeb39b9ad0a76305a4df470b1cc3363c38ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x400a0021000400200000000000000000000, 0x200000000000000000000000001e401000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xe36ef56e63642b179c2c537cd1f6345e1e0f456f1c982b466f286ef076a434dd96d14684fc18cd32783d7c8d14d32775bd604ec7b15e897315e8f7acb695f6cb781eaeb65f3e2869fb2fe0e1f5329b14fbc8866dc635a2fefd5a4ca27bf8b566a36a90d132af731401b24b9f032d927346bbbf8573⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x100a0021000400200000000000000000000, 0x200000000000000000004000001e401000000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x12b6a8c79cd6ceb304fd33636629f8d04eb3757a667d3f2c09d2541b049936df13c73c475fc5bf4e6754fb3cc0055b16e5e2bdee90f15a87a0d42c193147062d13c7db7c66bd1572bc39a684e173f72f4327497ad8f87e9cf42366e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0xa0021000400200000000000000000000, 0x200000000000000000005000001e401000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x38df2f1402e64a48cdfac0b99139c4d64a4dfa19de0fdc9e581729b09da31664dcb0572dca24592332603e9a05c922de29bcda4fd605fcbb2db2ab509db7645c774fb0fd2d8ae6bfd49de8e598f07a77ca7dc6e1769bf92a929b35aaf34da70922e46d994cc370bb3ee1191b27ccc66cf2c098964916f65db0facdfab2d82392395e1e5ae6282ce13ee67b2c09824cec7b8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x140080021000400200000000000000000000, 0x200000000000000000000002001e401000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x8aa3429a8dd52afb9a8d2eef58e4885469f6e69ea36598e40761d1cf85722d3e5802bb78b742df4d3e74dcd3c06b1c28f19ed7e34fb9d290d3e0b73d3d14837937034b339a63198e76fee576e16e9e45f0726cbf26bba93c23f72cf53318cee6c2d8275dbfa6b9f202f84b1b8cd6fb5dbd67c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x100080021000400200000000000000000000, 0x200000000000000000004002001e401000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x44c297229c2a3059b5bac9f09d384cf223e1993ea16c3240e2c63eaaeb3ccaf3269d95cdb2c7dceabb7c3bfe967f05e613c076406b3caed530bb54c3ddc7c4f85a44470b01b16caa0c90ddf871ad86dd66334eb16f0d45e6c6bb67d76fcbdac12a5e031f14c13f581324a2dd68b4583e92ad9267fd68e8e29a2071651e4cd3ed6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x80121000440200000000000000000000, 0x200000000000000000010002001e401000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x69a5901a4db2eb7db2dd774fbb1793f2ca6ca6d6fa64e1e1a7cad2afc78e627e1f64e2780d0998d249250b59f9645b8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x180021000440200000000000000000000, 0x200000000000000000010002011e401000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xda27f3d386781b07f813a7188cf8913f4bf67c6fcdcb25a64c44684c1294b2c3d8f5bc56a87553924c9a4d3ac299179714c5820489f74f0a775a3c5afb5681379b6618d4623026496aea48a6652be241ba665b74fe3e822f1446c378e7564e16e3adb4c6458851e289c3253acbc514804d9397953f3858487fc390b78c70937561f1a985321adf496b0de6136a2f46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x80021000440204000000000000000000, 0x200000000000000000010012011e401000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1fb59260299edb8fcb3a4a17964729ae447b0ef969fac04bd19109b93f3ccdd76cb034a6c3371f7ef2ce93c1996b487b64cd9f9604c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x4880021000440200000000000000000000, 0x200000000000000000010012011e401000004000000000000000000) :=
  ⟨k 4 7 2 5 15 0x75b6fa0dcaee4bac7275adf6e3ba71aee57bad6f42ade3af4f19a54edb6e91074d47fb703b29b21a2a6b7c991bbad0c8a1a383d2c86e9322c36957111cd95965372cdc86b4fbd97727966b48ff2961d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x4080021000440200000000000000000000, 0x200000000000000000010092011e401000004000000000000000000) :=
  ⟨k 4 7 3 5 15 0x6e5eb88e3a835ba7f1d1aa28fc9f0d8efc9e4f95d6c46334d3fe1f69a7f87a34f31bc259b665839f2fe9eb0879370bf34d211e498e6e5ca658cbc3bceb328ea342744fccf6eb1fbd875fbcb3f287839643d51a7419eb93867df59b911663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x80021000440200000000000000000000, 0x200000000000000000010412011e401000004000000000000000000) :=
  ⟨k 4 6 4 4 10 0x165d81a35b7ee4b447ab74f1392d31e5a7381a441aedc7c3fb65b86bb78596fa7ab49b5f7e99bf7ceeb27eb846e5308f4bc043⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x800a1000400a00000000000000000000, 0x200000000000000000010002001e401040000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x16b55e13a13894165583d63c4f4b67364fcb026b93bc4f21ef17896622c5e074d3e25eb56fe14f0bba818007eb70be2e5f747370b3610ec92b97ef84d0be991643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x80021010400a00000000000000000000, 0x200000000000000000010002009e401040000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x26453405969cfdbd921c6debb28cab71bfb43309e55a71cbc596e278d74ab69fc40305abcad62c291956b7d03e0c878bcc1491f99c5ee436e1ec44312c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x80021000400a00000000000000000000, 0x200000000000000000010002009e411040000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5ad0ffb0d1bd86d72f41ebc0c3daf246edbccf5c96c8c4f2bef6d7a48c19972aade1371dbcdc8c4684e56ab96d01290a69ccf22455b97a952f216fbf47229339cadca703010e1524ad52e6cce69930d83b3711ea7cb3e6b93ac72fcf3f9265f650ff28a649d4ade7e6f4c9688fb2230e33d0e6d4d09acd96e65e44b76855ce70500190ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x80080021000c00200000000000000000000, 0x200000000000000000010002001e401040800000000000000000000) :=
  ⟨k 4 5 3 5 9 0x248dfc96c16f336e736af72018caf46ef85d59297ee735e865b16e5e65937bba3fe6eb752643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x80480021000400200000000000000000000, 0x200000000000000000010002001e401840800000000000000000000) :=
  ⟨k 4 5 3 4 7 0x3256ff8b5c2128ba4bde5582d1fa301a0935a43bbc65bd3eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x80080021000400200000000000000000000, 0x200000000000000000010042001e401840800000000000000000000) :=
  ⟨k 4 7 4 5 13 0x2a1106d9ce9c5951ed29a45b54e93fae1369f54873c043c1b5df223cd33eaf78523b264a952684c969912d22c86e096ade72d8b85fbe13a12a8ba9b39f1e916f7b9eee31b55c3d7536c7f7952b37ce8d9ae467f528b22ee1f0fb15aded8b6e7e9026ad56312ed6a60a65d4d4a3a657c5a29dd6fa736c6432e67b492f5bf702157092a0cf1f69b01933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x80021000c00210000000000000000000, 0x200000000000000000018002001e401040800000000000000000000) :=
  ⟨k 4 7 3 4 11 0x86be719c8d521b30da2798daafef8ad66ab029e656fb55cf825aad01a2440b7b294df35bc500ebb7795be92daa625d900c6684e73f79576509dd0500453e6bb6e58239bddca42bbd64b50bab7ae2f739ae4b1d57b666336ffa43b3eea436643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x80021000400210000000000000000000, 0x200000000000000000018002001e401840800000000000000000000) :=
  ⟨k 4 7 3 5 14 0x8692d2664715422da55f99afdd289b6334cfccef986566e023d737da67b2c2980f36d77b215c6e2b87b73b25bddd09799167ab55be9ef7c2c96663359f67b843b23c204c3fa84de8b7ba5b674a31af593301b17aed31eaf908c55ebc4d76c3de961e8eb64933b2febc9b935ebfdaf54701a43075cbac66bd6d715a262a05c064ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x200000080021000400200200000000000000000, 0x200000000000000000018002001e401040810000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1a95895ede8afae782a5757b19e9c725dec7ab5f6f5009b8bac6ba477bf978b2af9abdc66b84af4745aed23a3319ac9a2f8f4600d2af123d2409b801d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x80021000400200200000000000000000, 0x200000000000000020018002001e401040810000000000000000000) :=
  ⟨k 4 7 4 5 14 0x89a2c7a19f6508b711da68f849513371b26af7cdb1aa7c909d26e9c645d26d347dd716e5a4d56f0a304e84c96b51cb01e3d423c1baebcb1dcc86fa4b9637ac8657db079bac09e2e555151ce3c1459eab9cab7da636eb02e2c01d73854a24ab38fb18ad7315c9a05c4b05cad055b274116035a8032e3cdb19339ced10bf2559f4d2a55ec87b5cd2919b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x200000080021000400200004000000000000000, 0x200000000000000000018002001e401040810200000000000000000) :=
  ⟨k 4 6 3 4 11 0x356adfc530dd70adec09fed0e5071bae5356af129f69d7ba38b1e514643dc2dee2af5a932663356f67292b79499d57399b33487ea421a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x200000080021000400200000080000000000000, 0x200000000000000000018002001e401040810204000000000000000) :=
  ⟨k 4 7 3 4 10 0xe9a3c99499392d64997f5d5990d930af5f4fc6ab74a62c01d1c6a97e326c2b762a2c14c1910d938964b406e9921564cdcb19a335cb04b278faacd6807e643ae70d9f4b4e965cf68cff185fa6e2c9a8c99813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x200000080021000400200000000000000000000, 0x200000000000000000018002001e401040810204080000000000000) :=
  ⟨k 4 7 4 5 14 0x2bed2bc4cf72579728bb4e1e29f6e0dba1520b2e60b67a8d6f6f956fb956f246a68b0574d2a8ff4fdedcf56e9479337ace86ae7e204b97ad2638cabae62badcb3b47b8e7374023248809acf52e5b8faf0fb7434c63068177165d2d70dcd4763f4a92570b5f7a2b1edd7d3ecbf28fce6b321a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x80021000400200000000000000000000, 0x200000000000000020018002001e401040810200000000000000000) :=
  ⟨k 4 7 5 5 10 0x1634a92be7bd3eb50434ebe87a05d64274deac6c377b9a84ff0b5bd93324c2d8221364d5fd26b16f3219676ebbf4544273942e43886bcd291982413e5adf5c6bf730748c21dd8f7098be990e168071d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x1880210004c0000000000000000000000, 0x200000000000000000000000001e401000200000000000000000000) :=
  ⟨k 4 5 2 3 6 0xa9ae5e66e9dcf45fe4496972f44bd4c47334570d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x1800210004c0000000000000000000000, 0x200000000000000000000000801e401000200000000000000000000) :=
  ⟨k 4 7 2 5 15 0x31afdc084dcb2fdcc1d659d2cbf38531d2483f6b94ce773526e97a6e932704cc6e0d5ac968f7a59775ba716e731deddf21e9caf1e15eb3ac669930a60919a74b5aadbbc97c1d765b8e5429a790d350a76596d5ac974ff1a63dde6b5dafd70ab2eebc58248d464ae2ef49be475a264f918cdb2fa13162ccc6c84678a1420cc342bec8820a34491744b3249ef4167dc46213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x801210004c0000000000000000000000, 0x200000000000000000000010001e401000200000000000000000000) :=
  ⟨k 4 7 2 4 13 0x126eb06a4866e53d7cae893261596dba7a657b5ce76b27ba32654dd305c974157badc9da673758f28b1de9570beef4a250678a4a54c09a8c06a9fc0cf4eba57b2da33f3eef5e8c57a4934f9538218f4a6b1e69b51f8d0159d60b5c78b2a25a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x800211004c0000000000000000000000, 0x200000000000000000000010011e401000200000000000000000000) :=
  ⟨k 4 6 2 5 11 0x63278134fc5e4b536c8130e6b427b0dc5a15e0873dcfcb25b779316bc4eca6c36676a07321ca8573bde8f7d130d7abafc6dd03147b35c765f65ef539312b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x1000800210004c0000000000000000000000, 0x200000000000000000000010011e501000200000000000000000000) :=
  ⟨k 4 6 3 4 9 0x9494d4a0ac5204c83be7cb3b334957a508c22f4b19a7df3bb8d04e9172c3278a4983bd9756b3ad40532192d82a4a5e0cd2ed6dd30057f2ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x1000000800210004c0000000000000000000000, 0x200000000000000000010010011e501000200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1b8c17f418c292c906cb370ad6f70c8cdd195039e96c3702ad352cd9cc54c9a4d25a433af474952e64423df2bc34678ab4a30a7bb483ec58b34b6fad6f716efd720c8ccd4399677b870eb12d66ab31a5b647efbcd6bc50e75351990c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x800210004c0000000000000000000000, 0x200000000000000010010010011e501000200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x93b61d2cdeedfe7836ebd9e8c7e77fd7a587d1f27f3a9a4bbcecf7e7a58cddee1c3efa798df2497cb74fe05b7069fbdd66a57e4f177bd93f30ac83bcb413493ef25c4eff697bccd439813f2c4f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x480021100480000000000000000000000, 0x200000000000000000000000001e401040200000000000000000000) :=
  ⟨k 4 7 2 4 14 0x2b04a4e2137fca564a0ced395c315023d32bdf1ebd5f139be689ce6297bca97df1ce67ce06c93d3bad12db7dd5363c398f477b63d063f1a21df9707c33caa47304f2f16f0218731cc560deb3aef6c51d49eb90af0e3bd3c8b019e4dbaca9a8e1c009ba0ee3372bf6056790638d33d708715d1733506c1399a4cd12a6336e6926218328b50e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x80021300480000000000000000000000, 0x200000000000000000000040001e401040200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x247bda15fed9c873e2ef6cb7c1a15ddf8dcdcae0b8b726c3794f395ead422af9d60e745e0e26bf7329af5412ec1e17a16334fbb137334d0847eb4efbef69bebc8d14fd5385b4ef1643d11d503990fc629c04bec79b459d6e0a2badb8b7cb4ac1be7c299e1cceb61b578a7cb3064debb49b394cbdf28877b7c2a6570932f7c82c86b346b2a2846e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x88021100480000000000000000000000, 0x200000000000000000000040001e601040200000000000000000000) :=
  ⟨k 4 4 2 5 8 0x7cc549e1b566bd7826a0284f257085d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x80021100480000001000000000000000, 0x200000000000000000000040801e601040200000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1c9abeeba47996e5aa43bc85e0413f102397236ef3043ae7d93bf0fab793ae8b92fd327aa061e4abd110c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x80021100480000000000000000000000, 0x200000000000000000000040801e601040200001000000000000000) :=
  ⟨k 4 7 3 5 11 0xdbcd5791daf978da7ca698bef54c8773779734a986d2382d5791df3cadd20c82e28142a120a15e5715eb41bb0d0be76d9dc7759d0355e2b5664ae22bcb54eb92e8b99a47d59183356ef02e89eefa43bbdc6f454d86a819ae3d9b675a8ae8b1ac1387dd75720332f2cb685fecc23be4f01a778d77cc86d5e77c9e3563aeb58c5983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x80221000480800000000000000000000, 0x200000000000000000000000001e501040200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2586aa4eb472f7a54c1372073b2c5235d1ae856e32f9e316089c84968d964b58f46cb12c972f9e09d1cbf062ce8ba5b057913b942d9ef04158f774f0e1a67ae09a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x80021000680800000000000000000000, 0x200000000000000000000000021e501040200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x95ebcfaefeb44f209c6e7ddc9740224dcc97d9453358f92f076354f8d32a3eb9c5e4d23a70299adb1f9ae3118cc84b0e6791ffe931f67950aec4479ce032c398d60ba016b9828d62cc86926c37fc96e2919ed1643d0eef5e032cd42b881af2d39f902428b048d980c1f20af0d768536663256e7902e378a7737e7b355b8b3c2ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x80021000480800000000000000000000, 0x200000000000000000000000021e501240200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1468a6d6a339e6a360bcdb05c55c8abb9339fa540a977c51aee6891b38a67395b9dd441382ef3614f3cc19ee4abe7779a885659d1ac59ca25d16eb70157050ee5362b832c745c8f2b95cee6a17b9328f5ef327b96738264bec139a7ec38cbc3355cb3f7b659a31282e8b2da5b418f505a8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x100080021000480000000000000000000000, 0x200000000000000000000000001e501040a00000000000000000000) :=
  ⟨k 4 5 3 5 9 0x5c932d6833053adc6fa419e565f27eb649d609572638c8b79991af9d075bd74971853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x80480021000480000000000000000000000, 0x200000000000000000010000001e501040a00000000000000000000) :=
  ⟨k 4 6 3 4 13 0x6ce7077e701b3cd4bd13d1096b237cf44659d77949a44c06cf352e2a1545bd1096a05cebc4d80db2dda69254e09f94bef9a977a3cd426398a0bf41d6f5de68f7a210969d6f423⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x80080021200480000000000000000000000, 0x200000000000000000010040001e501040a00000000000000000000) :=
  ⟨k 4 6 3 5 10 0xe6890214d1d4e0de8e6e1ee4dc0a62be2c56c3e447366ba5eb42590f7cf23aa70e8580c2b41a1dff6916f5749d1f694265cc52c4ac2af04ce233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x80080021000480000000000000000000000, 0x200000000000000000010040001e701040a00000000000000000000) :=
  ⟨k 4 7 3 5 10 0x12364e0a56ab45884ed7cff2e043ad16245bf7a737cb1e65d8d9ae25ca4ca8bc4d56fe590d7691c06dcf962f4a3a248a8ab1789ba9b2962db8237cb97a4f14544ac37ca85c184592df279769b2fea9deacdb80345a4416645ba2e542845893e992d2b06233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x80021000c80010000000000000000000, 0x200000000000000000018000001e501040a00000000000000000000) :=
  ⟨k 4 5 4 4 7 0x18dce1571554f166a47856636f8032664b2495c248bc10bf48bced82cd9d9efba13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x80021200480010000000000000000000, 0x200000000000000000018000001e501840a00000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2b891cc8ef0da55cc9a11a81de5339f2c8f54641966413be6946b48fd223e24cb5af8b29a259c1165499c77ab5d5eb379706147a219161594d321927759a4b8342cb3602f91ba321c28559603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x480021000480010000000000000000000, 0x200000000000000000018000001e701840a00000000000000000000) :=
  ⟨k 4 7 3 4 15 0xba750536ab26e3385c3cd99dea9700cff29582579a3614213faea6c9096b945c6573c165875bbe012c2bc499ea6b570208ebbb6fa0bfad0a5f73ae4690c890583b0ee81e36d51d7301ead7275b703e648c7b1364bc664b4d988cef350bc19953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x800a1000480010000000000000000000, 0x200000000000000000018040001e701840a00000000000000000000) :=
  ⟨k 4 7 2 5 11 0x5e71322fba0d02073049b240b311cedce09efbeadd211f2c1665b4a81ceabd9b5575df3cefc6625824a6983bf0bbabeeb4336aa14c61cc86b37cf35364811c24efc3eeafbad10c06ab4f97dd726b5db6628d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x80021000480010000000000000000000, 0x200000000000000000018040009e701840a00000000000000000000) :=
  ⟨k 4 7 3 5 15 0x192521ed931df9d7d90a213f622537484b29a43aa1e3e7cf4e689d4e1ece6169c9e00ef9b24abe9ce3c33f587345a07d242f2059c8d4244d3675d84f2356b4ac06f9ee34db89d3865eaed7e5da2b08b3292f25a0cf1763d5ee1590ca68331bf26eba759b312e46c1e2725b1faf7c22180ff3f982695b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x200000080021000480000004000000000000000, 0x200000000000000000018000001e501040a10000000000000000000) :=
  ⟨k 4 7 2 5 11 0x4cdb3e2d722a709ba2af15ccda4917b3db875e8c23b07c52173546e85e0990dd605f49d19d629ba22027077cca8f5b2740a4a9658ab911efb5c8cbb2266e3c1be7e3e79d7155365815236c41714dcc13bc18098ac1f26e8a9d96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x80021000480000004000000000000000, 0x200000000000000020018000001e501040a10000000000000000000) :=
  ⟨k 4 6 4 4 11 0xa6cf51b04ef8f796dca2266aa371b352682adfb233f3e724f5911b990dfa2a5e5475cceb35a4470a12b5c96ddee77e8e2877b8444f95c799f6e20a8f5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x80021000480000000000000000000000, 0x200000000000000000018000001e501040a10004000000000000000) :=
  ⟨k 4 7 4 4 14 0x4a4bbdef7f8b4a9d17e9f4d9d192b659539cc13ba4565b494eb19a440bef9972920c7a5f0a9bd7497bcb3a07fabbe8b7cc2d005cec6e39cca7887855f2262cd12072235c0db101086f73a6215820ad315d16f900b942e0c82e29b9be6725ccb355c66df301aa6ef16765da5c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x880021200440020000000000000000000, 0x200000000000000000000000001e401080200000000000000000000) :=
  ⟨k 4 6 2 3 12 0xc51a1fed0b5b75e8d3f79f9ee377815c8f1a5aea695780fdc41d09e9cd3e39fed1ef755c4db43d3e08ab95a12bbcc9241bb3ed56b2a3ac03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x880021200400030000000000000000000, 0x200000000000000000000000001e4010c0200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x66dd066d9709fa84fd513b5ab5a4de3c89e5d90cd2200f05f335b643971d8e380bb5ecffa2000ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x880021200400020000000000000000000, 0x200000000000000000000000001e4010c0210000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4dbc7ae75243424178374709704078d374fbdb05d8f41721304ea57879ba86ff16c9e8d160fd2b1d76e0639b5abdd978f71431e78b997ee394e723406fb44bd3f8a8775e6429008b9734f81a1482ec70971743a4cd22f637db0384d0f466cc86a4dbac125c19e8f622763a5b6782c66e9eebb4f46c37cfdee5577e8e2dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x880021200600000000000000000000000, 0x200000000000000000000000001e401080220000000000000000000) :=
  ⟨k 4 6 3 4 10 0x11357bdd15f4dbf1e63fca18f728bce0663d1fde7b9b152a55f17b4937cea9e2dc795a2f9cc7ef90a22639b3ec5201571cc03a63f81e771d8c37b8dc6706f71b8ce2272be36bb1a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x880021200400000000000000000000000, 0x200000000000000000000000001e401280220000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3a403922fcd3f884bc5fb997aaf1788a9c2e4cbe8c876509d17de66d8952a7c484cd9c2ed799bae1340fa3952381e46b9139856c378b8e04d29bc58023d5157e3e579b3b42b4e7397268fc22d1df6e0dc2dc9e8e2dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x8c0021000600080000000000000000000, 0x200000000000000000000000001e601080200000000000000000000) :=
  ⟨k 4 3 2 4 4 0x1a6f291f75d1a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x100880021000600080000000000000000000, 0x200000000000000000000004001e601080200000000000000000000) :=
  ⟨k 4 6 2 5 9 0x38d8a0045f413469b562c11f7c3c2b730db195ef63bddb85ed72b07d9e4039f972b54bb6477ba7dad23da3dacf9de70f06e9f36ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x880021000600080000000000000000000, 0x200000000000000000010004001e601080200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ccf971cf5a4b8594dfbd3985f7ef5144beed9f60558f4b23eb568cf6f2fd7a505c2fdf0a74f144fda0f6cab6e64b6df8513e8989f7b3c0704a3d5a35afbf9e095bfe6897b6c6e3428d7c9797a5fd6bb6b874d52acc5ae6bdf2bef3a15694c1b4dd3c4f29b642cf16f9f1c13e88558004a6ca6538e7476db2268c50e9ed6134544ab9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x880021000600000800000000000000000, 0x200000000000000000000000001e601080280000000000000000000) :=
  ⟨k 4 7 3 5 13 0x538370f7cc53c1a2912c3a78bc332ae4934c543afc71a4530635e382c057454e5adc2e29c36e72b44f34d0ae57f226d35460a3940a6a0e994d15a2f940af0c967a9c5f2317bb7cbc18d73372815d40e545a84ee7227bc2e4633d3e1d6f6b1521b058dcd9e7e1f02dbea395b672278c52568d6b0f8b0c98b861bb10863589f61bc8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x880021000600000080000000000000000, 0x200000000000000000000000001e601080280800000000000000000) :=
  ⟨k 4 7 3 5 13 0xcca77b1de7958bf53e5c70f8d5a35df4efc068d963ee8d99264ed586f7189dc17c4a8533672ae03fbc5b562fd63eea4f09caf8634bddfcd17fb1ed7ea7c767b31d82a836ed40b4971bdce62f24d5d9efe6e1db81c050a1b784b56c5ccdbaef77bccf234eb5ab3cc9e4993eafe1fdd3f7990efd983248d07381924d70f1c227a9fac9235c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x880021000600800000000000000000000, 0x200000000000000000000000001e601080280880000000000000000) :=
  ⟨k 4 7 5 4 15 0xf5b3b5b92cc4f0cd2bc5863b1c98fc7715e2c5e659d5108fe17c27f21a4342b71ec72ee0ffc5f18ef0b14ad1d3952bd14ca99cd3e657ae56db4c33f871bdcd13de6dc1c74f29e176b629bad3ee2b70f233a4270b31de5653732b441b2acfee1322164b2c595f6b965f31e58d6eb528434abc1eadee7291655703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x880021000600000000000000000000000, 0x200000000000000000000000001e601080a80880000000000000000) :=
  ⟨k 4 7 4 5 13 0x2e596eded445f15c0d703b6e917aa5ca97366a64b09bc4d5a8cc7a5788bf140d79ca9b2d6af76af26e4d0a63431fe2af219953878ad6f33ccc3a78d654dab178b061c81dd66a63faef243fd01fd7792c66ccf38ff6bbce6ef31ef9c53c59f792ae75db6640e283439b944553d73b50bd4151d3daf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x8a0061000408000000000000000000000, 0x200000000000000000000000001e601280200000000000000000000) :=
  ⟨k 4 5 2 4 8 0xfc91ee7be617ea14c998dfad267ce14abae546b972723f2cc6f9e4443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x8a0021000408000000000000000000000, 0x200000000000000000000000005e601280200000000000000000000) :=
  ⟨k 4 7 2 4 14 0x24af7c6ef97c3e068e96ea60f0c2a513b691c6b91a4791e97e3a6e46d3d538ad5363f63f33f4f936f85a4c33a67e67eb79bad1ed9f3223e7769f71ac861b74b91246bad2a643daa21558ef4b41a472278deb29aeb7cfb2f86a924fbb54835fd10ca6997d4c17768b3c4f9e65b1e734fb9118f4219f235449c89f41cf2c884bedbca65da845ba6570f327e590f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x880021000448000000000000000000000, 0x200000000000000000000002001e601280200000000000000000000) :=
  ⟨k 4 7 2 5 14 0x296e70cb86d85218de7b6c923457db94d499cd268b7b5ba3326842a63bd0daeb4e99cd499eddee2c69be3326847279b44ec43ef25f9f209ee35f965b245b8062d93a7e8218d70a556a7dc0664e06936cbb6897e7ad6f79521c8413d391cf4f3aeb9346d344ff1daf8d7ad2cab25b87fb8d0a9cd8bcf25b225362ce5387a1a792e8d17c675806a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x880221000408000000000000000000000, 0x200000000000000000000002001e6012c0200000000000000000000) :=
  ⟨k 4 4 4 5 7 0x2a65306d6c8736aff444d2c52d5c89e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0xc80021000408000000000000000000000, 0x200000000000000000000002021e6012c0200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x62f508f79aaee69136a24d6a62e2d56359104af772aeb4a992e9e8b83aeef0f3c6b9ce02270375bf444be67ced73bd77592008e34df2443677cf12342a6a4e56809ff418f4a6e331cd76d06e330bcdabcf86d370f6dda1f8df27dc81674f3ef6dffaa1e2d5153366a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x100880021000408000000000000000000000, 0x200000000000000000000042021e6012c0200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2f307445bb2dd2f0b1c8b3441ec77ab9bbeb9120ecb7cc66a439bc762c56b1796736477346bc9d52d3786c59f35cbf288ac527ed3efc432292cb79b4d3fc75da34fc6c33f26c994d90ca9f2de7f1716f362b739a932ae43547798662a94e10cd3e0783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x880021000408000000000000000000000, 0x200000000000000000010042021e6012c0200000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3e5969b04bb54e6536c1500d28891f29aab5c89df689497a965e1c318b91aa4abc02d1b3446b8adf19972232dfafcb655209769847b15f73a7237eb84c2740d321e8a6f9f8cc9daf0518021d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x880021002400000000000000000000000, 0x200000000000000000000000001e601288200000000000000000000) :=
  ⟨k 4 6 3 5 8 0xb1a545dabb7338fb2a6f5e64c6953d19e480af13ae799a5ac9bdd913fcd56d436683686b578ad7910c8f5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x880021000400800000000000000000000, 0x200000000000000000000000001e603288200000000000000000000) :=
  ⟨k 4 7 4 5 17 0x18f4f698e4af95d49de6f3a75ec6a309a436cbc9a37f5e10dbdd91321ad4ff355ccd0fd65dc8436168a95fa7c159634030da95debc1e6d3ee2731ed90fbbd75cc36980e7cb73698eb3c2690c6f95cc70a98ece7d9ba6359f32a7db78b59a7df1b2e639ebec90e2dabc2e067361d3c587ce1802c62d86c17835c3d598451f645844d95a994eb2ec6b2f9e64b96a78451f291390d5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x880021000400000000000000000000000, 0x200000000000000000000000001e603288a00000000000000000000) :=
  ⟨k 4 6 4 4 10 0x333b447fcda63ab986d2a7a91a6ac11a94cc7e6487197dafb4c7646c4b729bcb2bef1382ad47936f7352a90694d94d6df6a6d6a336707⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0xa2021000408000000000000000000000, 0x200000000000000000000080001e401080200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x15f60b98ccd974869c92f7b8ee95a2deea72a3135c9099a4792d72a70da94f2e45856415b825b3d394525b2dd5c3873f387a2caf6968bdcc5387f190eaf774c92937cb9248b0ae49c227f2d4c3681490d64443e182534af0e61f76e1f79caf0b501b2dc1a3bf4d9eee9acd41a5780f76ed7ddb54fcb22c2c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x82021000448000000000000000000000, 0x200000000000000000000082001e401080200000000000000000000) :=
  ⟨k 4 5 2 4 10 0x2f24b641b60ea38e4ae246431ae10ac3c974f92e15c68f8de8ab17c49cf6f0c8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x100082021000408000000000000000000000, 0x200000000000000000000082001e4010c0200000000000000000000) :=
  ⟨k 4 6 2 5 10 0x2295ea1578152b9242fcdcca5675df2c08eae3a74224615d2deefa3d9190e19a2d905e536cfaa92c12e3052af8b5583852cc57b17c983c678b3981a8aedc3087c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x82021000408000000000000000000000, 0x200000000000000000010082001e4010c0200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x74e9dcf1364e159015baf244a367f352a06a9e6ecb539fd2159623cb28d5193650b22c2b9cd2d9145b8e96f09145e96c8e0d40eeb44590c0b6c957a5b693664a27f19e4870feb06e9abc6de8b92e17ea96c37360570a43bd377b45b85dd771da8e60e0b45d5eeeb90f15170e1cc6fe30626d5ecd9c965340e4721a1c6af25f0ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x82021000600800000000000000000000, 0x200000000000000000000080001e401088200000000000000000000) :=
  ⟨k 4 7 2 5 13 0xa6c50f688c6aa9122dcf255f933ccb7749968ad00e3314c69c688d2203248d10bc828ac1ab2d668d7aae292594de229bb4c92d577d3e6434d9a2c8c0787d3ee0429918a4c63590ee68b28fc7bbb7344ff00f366217f891f3039d50e4d360c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x82021000600000000000000000000000, 0x200000000000000000000080001e401088a00000000000000000000) :=
  ⟨k 4 7 3 5 14 0x21dbe88696826957c5e9948d554972a1c0bda6c128f33f59a8d608514f2b678564a5592eb3ebccd57f346b5e7292bdab31aebad34d8512817a4dfac8695714deb21a2a4475ebba0713f9d0461723ace124d01e7a502b848774a51774df7c0bcb64956438a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x40082021000400800000000000000000000, 0x200000000000000000000080001e401288200000000000000000000) :=
  ⟨k 4 5 5 5 8 0x5df70f18adb2b68b996eb7cb0cd1f19ba392061dc8b02c32d41dc26e515723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x82021000400800200000000000000000, 0x200000000000000000004080001e401288200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1e9da09be5eef38e5426b10801ca9ad23db5725be414ecb59a47faae4b47d2278a38e5688cff917790a466cb8a4966cee6dc629d799c99fe4dc68345bd5497893e1ad23ee537a8276b68a0b22117fb72fb7fa2927e539523caf774e16a1f142da47eb329b67d5496e4c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x82021000400800000000000000000000, 0x200000000000000000004080001e401288200200000000000000000) :=
  ⟨k 4 7 3 4 11 0x2f23788aa8cb0d514445ba4d3ea24b35ac911fdd3199ad76da7927389a2538d5c1302d9314bc9528ef20b47873bbe95723cad56a882f0c0cd17e95197aad5e704f2619ca59ef5e0bd6608a3bcfb17bde72ba2e4b2daa296e5f45b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x82821000402000000000000000000000, 0x200000000000000000000080001e401288a00000000000000000000) :=
  ⟨k 4 2 2 4 2 0x5b14⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x8a021000402000000000000000000000, 0x200000000000000000000080081e401288a00000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1244f15a7e22e7d04d84fd3d79509fa7bdf395fb392d8689e186b4dbdd3c1b01eb359534da88acac195bc4e5681d6b0bd1c4d7a55615c25e86b74c960b8b2b09ba9039540f46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x82021000402000000000000000000000, 0x200000000000000000000080881e401288a00000000000000000000) :=
  ⟨k 4 7 3 4 10 0x10c124dd6ea22b2aa5b9581f2b48febc81824a358d36a56badd3bda8a34435e6cb62be5605d67f685f24eeba0dc3ecf2d45381e8f52e0a69166b4f86086495bd769b0162c461356f3043f2e9a47a27858f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x82021000400000000000000000000000, 0x200000000000000000000080001e40128aa00000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1341694d2165b561707e5a35e8ff9f39b2fbc0c1ed25719155618c2e0ec9e2c39a8b3f35ddb7c231a01ed695a8c55efd187c1d72e12b954bc6bb503e9376c1d2fd01594d16f85826de410f6b0cacd0daade5691ff324029d5edebd103ce0160b1c21af7816d5c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x10080121000400400000000000000000000, 0x200000000000000000000080201e401080200000000000000000000) :=
  ⟨k 4 6 2 4 12 0x44fd485da6c13d11b6d57b2e270e605e2f40dc08afa6cf098986f59423d654ea6ded7a86656341cecb05a07cedbe40a163ddb894205774c8f7252bc4470e2945a24ce6dc09ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x180121000400400000000000000000000, 0x200000000000000000001080201e401080200000000000000000000) :=
  ⟨k 4 6 3 5 13 0xccdb76cf36e8584daae9dc8bac99116ab30f3642447e765a5313679910b92d26c9f5b6c92805bd36495f40fcae29e4dbbccbdc691ba4d969365170d9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x80121000400400000000000000000000, 0x200000000000000000001090201e401080200000000000000000000) :=
  ⟨k 4 7 4 5 11 0xddb7df448d6eb6d308ebba87b8dce7910aab79a2931b85c500baca737ca83676411fd371bf4850bf545d08d37397a037d9b2980bb2e736453dd145ed00f25a6ce7323118d3ccdade611e64f39453badb67e8df98e60b459f29be48bf70b05089a32cec1635ced29fe1742914d189f92f903f698d59634ca7ba2af3ca12cbb0dcb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x80321000400800000000000000000000, 0x200000000000000000000080201e401080600000000000000000000) :=
  ⟨k 4 7 3 5 14 0xa68cde2510add3ff991307b36d6e1ec585ff983caecfb27a8e5416c57925da2bb14b97817bb19a47fc48aef07f9cad0bfc8128d468149353148e18cacd83cab07b523bfdaf3e4a530ecb457f7b866e245760deef079487af329dae509f967daed04b15a078718be4bde9c94daa646d36cfd3d9619958384cf216e1f2b4bc0ebba6cc3e0ba2e53db68fc1a4dcae407311b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x80321000c00000000000000000000000, 0x200000000000000000000080201e401080e00000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ca1b60928d574c66c111374c8d82357b53cf537c8481ec73b549349209ea936f5daafe85d9110884dffde9953f1f24dbe10a824c435aec2346f68adfe784c199279f2c77e211e335bae958dcc70ffc89c0f33c926ef132e6644696d4c26c1025c6260c5307c0d2d0b31ed5fec15e3385fed6eb8aec89acd86f25cc9951eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x80321000400080000000000000000000, 0x200000000000000000000080201e401880e00000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2e416b322855459d7604528f3a02e5690d81d1e2b4f947e0d8bb5ba9af140087a2d3e1d316d5c6598cb707198145e3431114b2fd38b75a9c8689e00abdae56953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x80321000400000000000000000000000, 0x200000000000000000000080201e401880e80000000000000000000) :=
  ⟨k 4 7 3 5 11 0x95b47c6715e4732202d4af2b72bb1a57f140d143237b9594f870877059a9133aa2ec72b3c13a2c4daef9d1b3aeec0d8b9c911f25434e57c605d6df3fe6def50b32d88d5d6d9a1b156c304bedbe702c16aea3e84765a0dd3fc1f785c8fcc4f55a03daeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x2000080121000600000000000000000000000, 0x200000000000000000000080221e401080600000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1a6ed29c57bb7f16568984e5649c2362f7ca5190d0ca1faccab1e6ca1787f34d227b3f485763b3e9f7cbf1385e644f89fa6cbecdd7ce43d0add7cfecc2f6e963d13206b0b1fd98effbcb4c7f00c6bcf877b45217be399f26f0cc88318592850aaaf6bcdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0xa000080121000400000000000000000000000, 0x200000000000000000000080221e401280600000000000000000000) :=
  ⟨k 4 5 2 4 8 0x326a9d869520b812338cf2d6a525fed109aa76a5e63f9a98ff426a8da8c7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x2000080121000400800000000000000000000, 0x200000000000000000800080221e401280600000000000000000000) :=
  ⟨k 4 7 4 5 12 0x83708942266df2d181a15a3eceab29ec50f3edc6bcdb07a108d2b3cc535207aa09e8903d978a1e23c240cd9d6d25ac599eb6d9f62945df96586608468ac5b53bda24496aeb585d56caa2cf65dac89e100b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x2000080121000400000000000000000000000, 0x200000000000000000800080221e401280e00000000000000000000) :=
  ⟨k 4 7 4 5 12 0x95ac5554784dae70ea5460c1dae1bb2d15a37801103722334468014d8a7b48b136a2815d1695ce6abc17674fdbfe998f76f0ac26b32e8f7c2e41e6435ef41b15c6963d669b48f1015d176b39ca6d360bc162b53aad5b1dc89c0e56c1e8b3223302f11eea713d8db147a300b25c5b4b4d3e43759d178384f8cc7bcca231ed9e25acca6897d32268df53adfe6d1763819b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x100400080121000400000100000000000000000, 0x200000000000000000200080221e401080600000000000000000000) :=
  ⟨k 4 6 2 5 11 0x3cb14ad31e94fe069a6e0747b28b767905f0c0b84c1e2bd4e55ea2066cdf2c7a70fba4dfa02c8ba9dca7b63eb366fcbadd6c26bbd10d7d769db2da1704e590eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x100000080121000400000100000000000000000, 0x200000000000000000240080221e401080600000000000000000000) :=
  ⟨k 4 7 4 5 11 0x74dc6aa6ed03e293cee3b54e6759876f03d89e4e69e5ba4fbd5266e1cc016b37c807ab28b32fe6bad0075e357aebf3ebbbab6bbf858de640ccc6c50c680ebbb779972342fe6acd02d6f6224df265942eabac86d34dfcdf3df2078d64b4d3765ba650d3ee051980046cccb2c9a6fdbe4e98e35ef32ceb54c8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x100000080121000400000000040000000000000, 0x200000000000000000200080221e401080600100000000000000000) :=
  ⟨k 4 7 3 5 12 0x12b40f3661cc6fd78e79312757bd75b04f99e260f850588ea9aa46b1355fd6cb60fc166dd6aa0db75c846634858cd3af3dab44c80f6a65661b00f6aaa61b6a83378016d5834e7596a855e7304e6554d53f5b17bb7cf74b2c2d5ebace819e5f246b42d8b6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x100000080121000600000000000000000000000, 0x200000000000000000200080221e401080600100040000000000000) :=
  ⟨k 4 6 2 4 8 0x1a99d79c709b4784de1f2913d1f298f4eb709aee54da82d462946b9b56d78cebb0356d77da82df214ec071eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x100000080121000400000000000000000000000, 0x200000000000000000200080221e401280600100040000000000000) :=
  ⟨k 4 7 3 5 14 0x634f887e4d1aaadc6b165b6739ced586a7799a2382ed6b9337277da8e70346fca35f8f0cef79e70194899276ba2f951ba2dc1d00c873aee99f2ad5c6a0ea046b36ab82c93b5f0c0b9522fb547af7860983c7f05b76b06d358f2268340f49b0423aad440cd9b2987a32653f55a27cb1a8a2370cb26c1a681c33ce8b353542f1aa4e7c3651a43f6b06739c5c990d724138723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x8000000080121000400000100000000000000000, 0x200000000000000010200080221e401080600000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcc89ef5e4024c8b4bb69bd9ed514d0b9a6655959916dfb2ea5301b172a0565f31b6d8d3f55d3996483e9442c125390adbe9462fb334fcbb8eb8dfa25a69ffda94e68d51442ee3797fb6f3e14b6fcb31ac52cb6efe2e0a0c95cd568d7b2d26a0d038d03f68b69bdd7f231a0329dacd0e5a64e5c6e8b87e8eb65b236c8d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x400000000080121000440000100000000000000000, 0x200000000000000810200080221e401080600000000000000000000) :=
  ⟨k 4 6 3 4 13 0x6dc2fa10d1fbbed1af34eb2a34d373413edbfc88944e1f7626e35ab7a3165766827b1053f2fb2c469f71a94b8c21fecdb7e6869bf2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x400000000080121000400000100000000000000000, 0x200000000000000810200080221e4010c0600000000000000000000) :=
  ⟨k 4 7 2 5 13 0x453b9174eb645d34fa504553e1b34b6ecd0d36144a2a400f622764cf00230a252d36794a553fa693645b6f3d281429a9dceb08f06e3429e933fc846c446cbf90ad7a605aa6aa4637dd114d8b95b0c45b82b80c027af15aa015f75b24afe1ea5b20ce8b8c9d7e33f5ce688ab3ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x80121000400000100000000000000000, 0x200000000000040810200080221e401080600000000000000000000) :=
  ⟨k 4 7 4 5 13 0x54d50f39912debe4d13e47c9b3daa298d4253d81dd19685da44faa7af71dc9a85c8c6b5354f5c6acb7e61352bd57b2c6565d34fa7359bb43545c900b43469b26ed536f75a559d67a4a685f971932428c9d031290f560d6fb4ef7a60991cd344d77d936df33c339a2edaae0582dac99689019b351a05e5bad42e6e9cc9a1c2a5c6ec5dfc0ea4689aacebb6571f96e347e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x80121000400000000000000000000000, 0x200000000000000010200080221e401080600100000000000000000) :=
  ⟨k 4 7 3 4 12 0x11307c9a37802a28e16a2d7a2a619d3f2685fcc767dba2f3518ff52903c74fdbcc7fa3baf26a314b2daa19c64ab8645704d43f17c59663ac8df81ddbcc6d45e6a3adb079abf06f00942e2172ba482b6fbad35d25b6c29d979929b1cc3c162381f0f3207e2b5e6788b4a7c60fa38653638f58d78d77b284a988ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x4c0021100400000000000000000000000, 0x200000000000000000000080211e401080200000000000000000000) :=
  ⟨k 4 6 3 5 10 0x36689d76e2edae275dabb76b8d08fd9e1609263df0c39a6cf0bb8dda82371ae3559996e355b981ac862bcb336f3585e754d66eb06f5c9b047fce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x1000c0021100400000000000000000000000, 0x2000000000000000000000c0211e401080200000000000000000000) :=
  ⟨k 4 6 4 4 10 0x3a48fe94fcfa952a41e895179ced82aaff5ecc56af7bbc86c13d7f4e4b4da6786d0ee75da4994171cea9967eb22ce6ce57bfb3e975a2bd70b786bb4fb98b2dba5588a0993c5745ce4bb933f2643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x20000c0021100400000000000000000000000, 0x2000000000000000000100c0211e401080200000000000000000000) :=
  ⟨k 4 6 2 5 12 0xe54482b72a127af1578f7b2f12f2c745c3193675a84957148dd744488152f3a2e5205dd75921bccbda1583b1a2bd675ae4ea0e434abacd23c39817b9f641d1601d783e19652b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x80c0021100400000000000000000000000, 0x2000000000000000002100c0211e401080200000000000000000000) :=
  ⟨k 4 6 3 4 11 0x7a5fb8845e98585e8bf759a27366d356e244321a17aad7ad937b5abf0cf98771590b344f4ce168f502ad5e9903ba3a31d8f1c0b5fa4eb70dc50b82fd91cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0xc0021100400000000000000000000000, 0x2000000000000000002108c0211e401080200000000000000000000) :=
  ⟨k 4 7 3 4 11 0x136bf3f9737c99edc2c968872fd9aa1dc869b6c1670b0641ce85395f17cafdc439f891609339510d79b8d73c12a2e976eb1eb9e1168b237b8678e116c4efba47985ac36adef95e0cdf1ab373df233799d5722c46c90efcb4b83dec7a0cb9ae4d5998ee3b71d1ed870ab5a21933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x1000000c0021000600800000000000000000000, 0x200000000000000000000080211e501080200000000000000000000) :=
  ⟨k 4 4 2 4 6 0x25688cfa2cf2a616b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x1000000c0021000400800200000000000000000, 0x200000000000000000000080211e501280200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x40d20d1cec8fee55a694e7ada996dc3c1df018e76a706ba4331ef371a338dec3253ab3871a31bd7a5a8d5c8fed129f81ed4c07b87fc3e817854b4a70ae03f0b19b30c705badb5a15f168d130504f5a69b46e6a079b35be2c1f870adece39af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x1000000c0021000400800000000000000000000, 0x200000000000000000000080211e501280200200000000000000000) :=
  ⟨k 4 7 3 5 13 0x2adae0d03749a400be5d06126deda3d4430c7a00b0503d3904ce6877c5b1cc77b448cd79c170abc86099121a2067c955aa209c8e798ef68f8259e1678698a90c0e795d6643a5cbc10b681f22bb66cce7947aea2eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0xc0021000400800000000000000000000, 0x200000000000000010000080211e501080200000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2d3a7b48f6a97ae3cd524b486d5cb367d7079d86da6b4d7e64a65ecd7ee2a65af3aa659653a1ee4795bb151fb946665acd23fe854d577a11ff440e39f162b61f85bfcf1416599562bc5ed3edb27b12ad7244a0dba7824bfe7a78aecd92e59a8d32f66b947312ff227ded1e7fb6f375da199b6f6c9799bcf857fcc9ba59f120586799b2c272e38b0cf35c5c6ebb72cd135f270ae332ef6c9f1cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0xc0021002400000000000000000000000, 0x200000000000000000000080211e501080a00000000000000000000) :=
  ⟨k 4 7 3 4 16 0x48d53a32085747a93a7292e670b935cb92d2e76fa6f9f4d99bacc811f2407fe62fbad19eaded31ddee039ccd1eeb582c93d75ab2d72b789257f5be71547d76759c96a3593f5e2f967d6437035c4d7a12798496a5168c73c8097ab61a15c70b1790f698a925c8e31acabfca4dfa22d46e501ff97095ae52acb0afc7bc0e0b15c68f03e768c636e8de390322d36d735b91f24f4d79973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0xc0021000400010000000000000000000, 0x200000000000000000000080211e503080a00000000000000000000) :=
  ⟨k 4 7 3 4 12 0x19b2df726782a4db8ded3e2e9229dbcc8ca6da6e73af124dec8cf7ae12444661cfac86d773bc79f97bff9990ab9e14058c9677fe519e33d9b279b312f964685fc51c266f90a26ef5d264afbd26af2f71ee933018ec78d77d6b8e683ac531371999d68b35cc015895d6636f9397be3865c99e72d6a275bb9451641b912c7c5b242b818ae30d82a15895d68cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x2000000c0021000400000200000000000000000, 0x200000000000000000000080211e503080a10000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2a5cb73836245f954f14c82f70834a70afb306c561b15927ef54cb9e29674ebc8ac540a2fe2d7217b85db618865cf69f2df238dcac59266e5d651843d9b57f92c4bf9a5387be4dabfbd653d4db7cd6fc7d33b1f2f1e934b9c7319b478fe69b47d5ed6b14ecf722737f9b3b4a778b7d8bcd1ae6d375bfb2c7c58964da6ebdc2b466437982ab49374f0e615f168c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x8000000000c0021000400000200000000000000000, 0x200000000000000020000080211e503080a10000000000000000000) :=
  ⟨k 4 7 3 4 12 0x7e4872a8de8551b99f55d469d28d3a1fd92579d86f8b648a7728de2be2e13a2af69a2f2827f357b6a2f3d5b8c635192f1150af3d7395ef17c7119990964a429265f8b2ad1bcdb3e8c479c24289bbd78b2b67e2c28eb4448872977e22b019fe526d5319ccdf6ed4f40168cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0xc0021000400004200000000000000000, 0x200000000000080020000080211e503080a10000000000000000000) :=
  ⟨k 4 4 2 5 7 0x1bb754c8864b25b8d11c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0xc0021000404000200000000000000000, 0x200000000000080020000080211e503080a14000000000000000000) :=
  ⟨k 4 7 3 5 12 0x35566d8672f570b5490dc73186e846e47dd6f8364c569f87d46e64c39def716e0f55a94c0e6d348f7592bdab369a836aff3b46bf7c5668cd79a20c56ed34c9d73c5b2a8dd9205dd07314f33b1917b9dcd86d76d72b36322e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0xc0021000400000200000000000000000, 0x200000000000080020000080211e503084a14000000000000000000) :=
  ⟨k 4 7 4 4 11 0x295a4613743ba6de67a5acd1ee4ddae7a35e2a666e8d92bcf96917ceb4a487f9b3e52431ade66db7a5cadd42d226e3998d78d8764fb2ff29cc43a47d866491057e3dc6b643d5239140d23c8dfe9fb28fac83289eb50bcc8690f6c7e922233bdae14705973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0xc0021000400000000001000000000000, 0x200000000000000000000080211e503080a10200000000000000000) :=
  ⟨k 4 6 4 5 10 0x2adba1507b90d1fd740658c868378490e5e25747a2aa60b458ae8f266f5fa69217e578ad15ef05b1f2d1759560f382d4708f7f4af7b192ca57992e0d2deb3acd5e99cd5ce24d0669545a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0xc0021000400000000000000000000000, 0x200000000000000000000080211e503080a10200001000000000000) :=
  ⟨k 4 7 3 5 14 0x1a6c8d7acb6c87af7590f4997f8a7f13448c68b546ead465feca77d931e978a5e0ce2e934c4668ff23cfc973b6cbcd8a8b21ba07bc5ebb4497b8febad4659b262925609758bad59e39a38bacd15d7e639bd09675caa2dd2e560be514cf34b64d158710594ec96388c5e78dd4683f49baf28b69a75e8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x10080021200404000000000000000000000, 0x200000000000000000000084211e401080200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1e6a1e49b54afcbc9a3f555d0939137923cdd234fe6e84eee99a66cf59da74dba7762420ac8bf4a1f4c4498ebbac5a0d7bee866a3a79d26bbd6bce498287bde95c842649adb7cd138911873e5b478f75afc8ca847be892b71d8d05a4dba2ed5c5cb923646af341a1dfb834ca7af78f3cf6ad36e376a1b3f223159dcd1a1b2464365721d517a75b8511e29218a57ba1370f5c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x100a0021000404000000000000000000000, 0x200000000000000000000084211e601080200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x41a472542dc4317913548904dd6df110d5ce4485b268f31a8ce178643818178af20ec95ee899ce0d458e8b652270d09c2bdc524390965e8b196a8444f3ef7ea179be4c763c50fc270ec7a1c238a8578751a33ae76cd0c6956c7ea6cff67e014c93381e45a17d9e23905ff598d71f6d0779c0c3b0d9cef3c3d9323ea25a8acdeb41aadcfba30c990eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x10080021000c04000000000000000000000, 0x200000000000000000000086211e601080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x18d238948da24e6952b53b837024a32457c9026291a959132bee502f7afc715bee6ceeb749f762d4c505336fe2724b04e0fbae1a13a9ac358f1ffd5ec9285c57b85fc397bb48f49a54c588d2da986df23154d9a644eb3290aed263aabb121342c36924926cf818ec9247b95d184f1284bdda29cba6235a1df035d3151389a3cb0db5324b57aa643aca131c3db37b3ec92cf5db32703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x10080021010404000000000000000000000, 0x200000000000000000000086211e601880200000000000000000000) :=
  ⟨k 4 5 2 3 7 0x393408f125476936f0b97d774c9c0e8b81ae7a3d465f899481694d5f0fa049584e07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x10080021000404000000000000000000000, 0x200000000000000000000086211e611880200000000000000000000) :=
  ⟨k 4 7 4 5 13 0xb4c1f8e8b75eedb2ef4ba8075b4de38f76ce55759539583a1255abc2bd10b83b2a13e18f1d24942ceb29b779930e73943f0f6367f227323d26bd318ee1e398f7315b1fe1e7ae89bf128332a475e6d3506c53dda6cd399edcdf91c86c8dcaec77894e61ceb20c367940c86c51b78095ab33da4a5350992d8d418e07eb8f2be3f2e1ca7b1ce06c57395efa32b8a60a410f69a0786d366d4e066462e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x20000000180021000404000000000000000000000, 0x200000000000000000001084211e401080200000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1aa2c1c88dcc730761a959560eb9ab545776565b0cc4472aff207a5783bad9297b24ab267ab07be6a95763d625ee25d35a438281d8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x20000040080021010404000000000000000000000, 0x200000000000000000001094211e401080200000000000000000000) :=
  ⟨k 4 4 3 5 6 0x75d8390f7872360e4c62fa663487ea20e41b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x20000040080021000404000000000000000000000, 0x200000000000000000001094211e411080200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x11935224174db818a06e44669b5f843d94d933dcca6b1e9b7c2838f37e516cbe1aa892b68a4833a4a3ee9d235fde23394dbf2c3715e28cd8387319b02f81ddab0cf1f86ca6d3ecf03a2cc6bed3514c0deba9b6431da6d269afd7f063b94da794f579bdc5284f598d7787836246773629234f51aacc99916cb6714f8f665b3da6e8fb0efa4987df69a240f22c398d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x20000000080021000404000000000000000000000, 0x200000000000000000005094211e401080200000000000000000000) :=
  ⟨k 4 7 2 4 13 0x32d1e298e70d1827d5323176982f5360619d0a3655ef5c65d1c679303b1e50d28bc4c53d3179d32db179568cf94a838955cd5bcde56f310ba9ba787782c8b2dbe90e69f038e75364869f0f1215758972a47c5732273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x1000000080021010404000000000000000000000, 0x200000000000002000001084211e401080200000000000000000000) :=
  ⟨k 4 5 2 4 8 0xd45bf34721512f972b9d68223e9647f66569373210fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x1000000080021200404000000000000000000000, 0x200000000000002000001084211e411080200000000000000000000) :=
  ⟨k 4 6 3 5 11 0x169655e6f7ba4dba33ba42e8936f140ae56a7395a44c79a8f7d8aa990f56df7d46a5732d37ab60ec580e5241386a179001eade6797a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x1000000080021000404000000000000000000000, 0x200000000000002000001084211e611080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1b2c9b3955d6d354eb35888e25759ed33a9d1303e1ced74ba54f44ef98314c7d52c71c3aeb9fadd2939d1d487a97a2579f0cf6c9eac8a705ba4e915927bba267b1d664e8514c7bb55f9834f2b3202d24e573b44f01a5d659ba4daed99381d176a5350b3a54d3af220ba9b3b609c2df3226334ebcadf1238aefbbccacb162a034f42e06436b30366fe0c9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x180021000404000000000000000000000, 0x200000000000002100001084211e401080200000000000000000000) :=
  ⟨k 4 6 4 4 14 0x93492a3f4fd7c5bf4848e77a11998d3b3a0d9e0fa6e9c498b42f269de843a609a21a3ed367236da64e550f623ae85e87896a3546dd664dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x40080021000404000000000000000000000, 0x200000000000002100001094211e401080200000000000000000000) :=
  ⟨k 4 7 3 5 10 0x12b441c99245c7e2b7c892d2cd6da25ab22b94de26f3bc36265f71313742567e598da9b8c662d524c884acfc793546ab3b5663edb4da16bb47864e0759bbeeb5e7c6bb8386f348f8645bcdbee53726c10f6fe954e26a6d74d5322dc8398d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x80021000404000000000000000000000, 0x200000000000002100005094211e401080200000000000000000000) :=
  ⟨k 4 7 3 5 13 0x153566856d7b6d6bde864e53e49df13e78d3ef3a48802331ac5925ab72d962f8e1074432c57f4df38790d91adb670edcf269b519c3e9f96e35c6906e2a92642bdaf71be38014e1e5856b3416fd6e592f1d690f03c183378f2322c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x50080021000400000800000000000000000, 0x200000000000000000000084211e401084200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1497bee86945daa93670e724fbd309b6f995af791029e9749fbfd234ed687df0b469e964da8998d257bdcb4b1aed5f13c8eeadb0c964f13a4e46e8982723ec4feba4d17221a654fe6b2d448d2cf51605def4eb41a59da2e85dd767d26789b1a85c5345098a460304ca9b7faa2c32e305ccf737e5d720c855ba7c1373a63370e1b40f05ab6242d97065077acb7321acb40fcae8b6a720e9c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x10080021000400400800000000000000000, 0x200000000000000000004084211e401084200000000000000000000) :=
  ⟨k 4 7 2 5 11 0x6c8ade4dd481ad9739659532db038edccd73bc2de38d32bacd90d7bac669b0aa07c9cbf8f8c0d2b225170bd781cf8fbf2fa459b385a15c5f96ef2a6741a64cf76d77ea96990fcca50d98cd03ea953e0551462dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x100010080021000400000800000000000000000, 0x200000000000000000004084211e401084600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1499cd15a8d099e285e8cc19b29668969a869f3266d40a33861b314837aafab43b8d7e0010b1ca7395b67fac36be508c76744a7039fb3c5b9bc30db5dfaa733aeecf34ee9341bacfb828cd0b0ac0b0da9df4fe5d676dfacd5701a6db0b5c71c6fd4533a5653bfa4dbcd3e1b16a34c6f10e934c16c510b35b144e6c433678178a7d9c3335a9dc162d0b8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x10080021000400000800000000000000000, 0x200000000000000010004084211e401084600000000000000000000) :=
  ⟨k 4 7 4 5 13 0x22d6ee09b099a71f202d20c1ac146604237c93256a5e35a17aa33f8428e362b7ac738386597d9f3c09ab35b6dfd3de86a4dd1825b2d1ad66a100c68897be8a09abe0d93ee74fc9e25387c04d53b519b0ce01f795aa68cc36da636fd93ee936a998df3e5b8d3609e02464ce92f46ad06826a9824f6dd6ea855d2518a6e55375823522f2ac077fde64d713cb69f70c9d655d1362dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x10080021000c00010000000000000000000, 0x200000000000000000000084211e401084200800000000000000000) :=
  ⟨k 4 6 2 5 12 0x38d29d07d91076f3733652af129cd4240342e398cced9a62583cdd0b22e32ca84dc84f3522def94890dfd6aeb0ad92d9225d05722f149b1500c86db4aba2d2a1374a7afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x10080021200400010000000000000000000, 0x200000000000000000000084211e401884200800000000000000000) :=
  ⟨k 4 6 3 4 13 0x55124b6eba841a603bd87ac86c9b2e723d94ee3e60d31cddf697ac78c95180c16cf74a100cb38b672191615f2b9c83ae751f2f7087b6721a2db3a5593502b7afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x100a0021000400010000000000000000000, 0x200000000000000000000084211e601884200800000000000000000) :=
  ⟨k 4 6 3 4 11 0x2a6d6479829ad1feb8e39637da2b4cecf977fb29a84b7d8cd7baed21aacb198deb3af0fb089f44fef8a16bdceb4543d2805f0e5229f842b4b25e18a4168989157292380e2aeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x10080021000400010000000000000000000, 0x200000000000000000000086211e601884200800000000000000000) :=
  ⟨k 4 7 2 5 10 0x154e0af90bc895b9f1eb3ae528a434ae18e5ef9e44db2f69a18e344c4d43da834c137403649dff590d15569b309c3502a600684ecb157a20d43f76a110c06ca3dc28578d11243a27c904668531ac4369a540e21645b2d3afac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x10080021000400800000000000000000000, 0x200000000000000000000084211e401084210800000000000000000) :=
  ⟨k 4 7 3 5 13 0xdf64254a81cab49bcd2ad2713255ee8368b0e3cda2e00860c14eed5eeba85e13c845816c360e7b48815a4d0bcab3ba0dc240c86ab5aba2dd3f00776ae0596d3af82a9a134676344f2e20dcbdc68348629dd209f5443f08ab5a9a13b2f36c8b1a958122f93ccea1f5422e734447d0ee05a323dda95b8c6be5ae5fa6b247b50bdc52079b1a9ee4c6e069ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x10080021000c00000000000000000000000, 0x200000000000000000000084211e401084a10800000000000000000) :=
  ⟨k 4 7 3 5 14 0xca87bd228d407b2bde0cd16aad7acd9c81cc32a889d208c5dc6a7357b81b54112688a4d5321a8a7319be6a98dec8689d3863bf26c95ee936780cd1693365b634d971b41a9dd0aaf703821161598f49bb5e3923c040defd5abdc184b03a2c87cb4b5e6953b13ce5628bb800aa2c736df1c91fa5c66000ca8f5ce4c7e879924610ab3a213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x10080021000402000000000000000000000, 0x200000000000000000000084211e401884a10800000000000000000) :=
  ⟨k 4 7 5 5 12 0x44912250c6a5182907543e57d843e4b8ec7945cf126b52ffafececa5ff5fd9c4c87396c9b043faf56e8eb6cf0e0295bd72361ba5f95856eae40921ce50b8a90ee96907c2b7adf24772b195653d6a1d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x10080021000400080000000000000000000, 0x200000000000000000000084211e401886a10800000000000000000) :=
  ⟨k 4 7 3 5 12 0x1d48f01c6a325b61884f324ded3a9421df3457ebcd661cc298d321b673bc78882d23c3dac60b65933154e0365f937351bada3e28026767f92263dcc933b6de2559e91d0398a61b8227e2d00859334ac2b0cf977708ef134f3a7b704eb3b1c295fd7536cf8e13786724990c29d953149507843d1ec1c3acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x10080021000400000000000000000000000, 0x200000000000000000000084211e401886a90800000000000000000) :=
  ⟨k 4 6 3 5 12 0xa0782c0c7bb2e0251eee32a3af948fa47d739d0d341a94246cecfcb959331cce5c63ce1809bdccc12b3b56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x180021000c00000000000000000000000, 0x200000000000000000001084211e401084200000000000000000000) :=
  ⟨k 4 5 2 4 11 0xa6ad21e4798d92c0f44d650f92cd9b29166445f34267461b67dbad09230db20e843⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x40180021000400000000000000000000000, 0x200000000000000000001084211e401884200000000000000000000) :=
  ⟨k 4 5 3 4 8 0x3a6bbb6412f7df304f1f86b510aeb2af0609cc907eebdad06b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x580021000400000000000000000000000, 0x200000000000000000005084211e401884200000000000000000000) :=
  ⟨k 4 7 3 4 12 0x117a3df1931fa3c4dc6bb6ef8cf0ed23cdb23c561d761d53c67868a35fb4fd3f61a6f03f1971a16d492c26b853ea4ab537ceeb20ea529f870acde279ffcd36a1675e172b779d225a855c66ef51a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x180021000400000000000000000000000, 0x2000000000000000000050c4211e401884200000000000000000000) :=
  ⟨k 4 6 4 4 12 0x166acd12d1225d9bef62a9f334794ab537569e1c96e92a03c49ab42c97821e9cf07b9aaf4b6ceb50555dc08eb99a82479675aaa6276e6fcb9a5464acab16b43c94af12c83a9788f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x4080021000400000000000000000000000, 0x200000000000000000001094211e401084200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a6af7dbf4ef495081e943cc95c94f29b0d97d7afebbae84d7e7590611685f263b96dd3ed7230db5c3a675825c809048178325239d76a57321ede7e4e7439b2504c8695ea36e7646a4781eb991b57c3749b326d922e0d157bed61584d72c9a1590eebaceadd7b92a0a81a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x80021000400000000000000000000000, 0x200000000000000000001494211e401084200000000000000000000) :=
  ⟨k 4 7 3 5 14 0x9db05f59b41369c650c1371fb1c9663ab982f306ba2dfac99be519ed09ff2f7913ef4e7b35c38d0bca681213a9bfddc7b4caf05bbf28984af7b0de1c171972404a60c6ce105e5364b3ac69fe48be2d0a93debfcc57f7b0ce7257acebfaecb71a77ab7f3e29effbf949bf54049d774816c3519ea4ef7a26614f569dea35bb9135cbd7f5916bb49bd9572efcc931ebc9bc31a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x80400221000580000000000000000000000, 0x200000000000000000000008001e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x8d713c3545ae079865e98739a4dae5c2a8bf59ef43c5a1cc5b95458e68715be5ebc560e0687f40889a2647b09d8750a4bd5a18af70bd170260deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x80400221004480000000000000000000000, 0x200000000000000000000008001e400100000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x30699ecfe073ab42b73825d6bb60bbc7958c76e947f3f57eb3cef22704f80a78395ebfc6b705cac46d0e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x80400221000480000000000000000000000, 0x200000000000000000000008001e404100000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x8eae07d4b454f0af96d764ceae5e3cd99da8f752c2ef3aab54b1e18f568f042326e9a98ed72b26e4aa5ee98bd0bf0f78bdb9dd0e86e9f7987bc96f585343b8de38507726c6a3cc92e4f4d938475a642b9242b8ad56a00208c7ba27ada2796761bd3c79accbd66b8268f95bd64b15bf312f12c4199e61ec43cde8c3486856fccb6e9286f1e6b11b0d52d4856c347b8565e440a7d4f58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x84000400221000480000000000000000000000, 0x200000000000000000008008001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x117bf1f06d9213ed7fe7abb5c142cd9f4d62c06ed1cb13ae529ac36036c300c6ba7df535db4f6e496b5fcec7a7dedb2d2d3c2cca92952587bd31db63d8bdb864eefaa5ec73cd23edd7c2b0e73c32c43e5b87dd1c3fd0d5377a8b44962b0a233fe7e96e2b30676b237eb49929977405b829d65b7eabfb77ac88bb41b9d614c11cc5cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x4000600221000480000000000000000000000, 0x200000000000000008008008001e400000000000000000000000000) :=
  ⟨k 4 3 2 4 3 0xcdaa34cbab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x8004000400221000480000000000000000000000, 0x200000000000000008008028001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x72d7ae3b78b813d9a41f5bf03b07bf1863cf5297e175ceb5c18bc4789f14c5f81f94ff92d14adb604f19a8d7ae39d13e85345b97b1e69903ad30fe3b6cbf243e604d49fa5f33ced42bd7751c0df6dd2f0414f4b359e63cd36b9eace4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x4000400221000480000000000000000000000, 0x200000000000000808008028001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2ada39074b807a1a2311bbc528ad198edf4c574344775aad60ab549c952a9389bd6ab72b45aa34836075ebb0e49eb79b493a0a74aa3baca689297c610773864e49998f3fcea71ba9248c88cd5992d8536ccd52ec364ab4f69b264bd0d327e5813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x80000400221000580000000000000000000000, 0x200000000000000000408008001e400000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x8b6e3b8b893617e025b84b6d55fea2b7cc5ef46a074e22d7ae2a866ced2fc9a3d755aa4f5e5da762f46e1cc059f55b84b9c265b6db7435a7aa45dc7262fba7acd9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x80000400221004480000000000000000000000, 0x200000000000000000408008001e400100000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x57ae4b56f4abcbf029ad3bc9df15c9c25bc0943d50a66cd56e5eab5798f073acfcd0ceb2ce1e3b5e996769c57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x80000400221000480000000000000000000000, 0x200000000000000000408008001e404100000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x193d2231d68835b7ed44659dd28ac93a336802c1f55e8166cd99ab936bc7e906b1cbccd2be7e326ee933351fa51940dba2e3c60a9b6dbe23daf00578926e8578d4b09af7baddeeaf5856a453496e16a329af4c2a3f8ca6d113343da82c8814c0ec95219b2de16cf351dadd720ead79afa4d6fe4bd0cb0af00804ed7e70f06057c9466590628c298b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0xc00221000480000000000000000000000, 0x200000000000000008408008001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4b6542b8a4b991c132d8b114b71fe8a97e0976b0ca9f74e1ed344ca530968b56bf0320ed7eec331b29be9b440383e307868b70b906c01c16e4b7eb5a73411e169966f854342ba901db6ab7d2fac12e78ce86ad1f3e3327e5f6648a4c3c138dd480919dd2707759b31dadb5fbf4d21993160c0d16f445aea4df82302eb3713e536635a925fcb39a6cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x408221000480000000000000000000000, 0x200000000000000008408088001e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x3e7fa44bcf19a2788df99240510cb6c9b7758bd99ed60748819526fc6201a651be379251361acd54df3a0b35a9c3da91be30c853100792ebbb27c2d12927e6a347bf3461bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x400221000480000000000000000000000, 0x200000000000000008408088801e400000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x3aed4f77cb1c598345bc02b09ac76a4166411a14d122cbcbf007e379a5b549876b44fce2badab903ed72a072e0be0a70df3e393d720cc66cae17c2d6f3240d3ee75258b3aeec9e0c5a2cedfe2c6e335a6176a224f19a64d59b31f983c44e61794a6857692d926a4a1ad3155381c2b6b1da41ffac9e897e30449ef66e99c2f876fd5aef4d86c9e3d2ad339a8364b666658f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x80001221000480000000000000000000000, 0x200000000000000000000048001e400000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x355e8148013065874840d83c47c5ccd72b1eb0ebf88099674174853ac37bb49375f43d53ae59846d86cc9b166350bfac92205988d161af5f3cfafd6d83bcb3792cde1711bd70ec3b6a67ad62ce2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x84000221000480000000000000000000000, 0x200000000000000000000048101e400000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x72b6d53dcb25e24afa6e9f6d94f0a257efc495d2813c264b52f049d3a3d86da42b1e6d6c5aa56fa21d24b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x80000321000480000000000000000000000, 0x200000000000000000000448101e400000000000000000000000000) :=
  ⟨k 4 4 2 4 7 0x55566d12d2251fb4b7a5604⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x800002210004c0000000000000000000000, 0x200000000000000000000448111e400000000000000000000000000) :=
  ⟨k 4 3 2 4 4 0x1290bdcfadbd443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x80000221004480000000000000000000000, 0x200000000000000000000448111e400040000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x20ef89e017060ed6202fe5e2aed82faf9e396bb6d68f6360beaf89c9c6f915b83321bae915bc0d43ad373c76b9fbb55b83321d164b7d28373e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x80000221000480000000000000000000000, 0x200000000000000000000448111e404040000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x35b6a190e7e472ccb85a911e9cfdc9052d32dcd0e14cf691f16aedc0dda8536e60768ba1a396e699a2ccb35a4341857b92cb9743924cb20dcd12cfc5e8f022c59d72d2b2bc1a7456f2505d166b4350eb495933e2c4691c5588cb4a54ab0e89545c9173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x20002210004c0000000000000000000000, 0x200000000000000000008048001e400000000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x12993d0f62038215e095bf57d9c408035ac150f038920166a73da9b6fbdd6b7aa905db7dc066324ea1e2407020b30af11e61cf689e2c34fee429f5639338f049a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x4002000221000480000000000000000000000, 0x200000000000000000008048001e400040000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6ae5f2bce44c56ff251eae507ff192deb7cee4cf2159f573cc1b740afe2ef2ce5fac66661c6877b07dd682b8f7e51c853d66372ca680c9992a203c419e1f6e6d5ef9541f37cad674c133a2d20ed9cf9ad751d329dd1619bee43db3c1ea586d3a6e5f9b00672646c515c2d06ef10e3e45705d5acd59a53b062b9253bc0dcf371a3cc8e8f2499af9f9214cc6f5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x2000221000480000000000000000000000, 0x200000000000000000408048001e400040000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x74d154222f15663bd5ace8197a4666a41d93d5949e2d487fb8399048cd0b4e00cf691dc88f59bcc70a3446030ac146f3433799b8f50208d382cc55bbb6d3aee44716233fac46a37923ae04bcc2a535b272919b3312f126e8c04d6a30474921d76cf6f6d11a8c11a8c918db3e08ec3ac5966f55b8a35a633498dc64e5683eef2373aef377ba901321ee6e8981b4eba3312d99853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x10001221000480000000000000000000000, 0x200000000000000000008248001e400000000000000000000000000) :=
  ⟨k 4 4 3 5 6 0x16689c1b813732701b219bf0dd26cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x10000221000c80010000000000000000000, 0x200000000000000000008248101e400000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xdb64e749243b25f9d7833cbe957d0f59b2483c4b1c98439db0580f137dfa84b2c957d0ffca0c492b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x10000221000c80000000000000000000000, 0x200000000000000000008248101e400000010000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4af5f45699e714e910401ba516752e59652b66614d93caf5820f8ad5d2603e52c98c199b33db44a3e91173c4b1139b0199ed524ae2b74a51d2484f693678982e0dcce194aca773cc73890a16da1c57037929414e0b7ad0689060c80d6683311bd906416c982f453cf3874e964a9477fbcb3de0d0a172c9bd257c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x10000221200480000000000000000000000, 0x200000000000000000008248101e400800000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x6a51a4d983e3a3e1785be7d900bdd6994e2a85efcb27f95a43b977fd6a21c08a7d912b31fe5cf29a848733a6428c7aa78a6ee71b34adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x10000221000482000000000000000000000, 0x200000000000000000008248101e600800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x24417ba54b2e14d3e725d295ad374ad3160acd4ae4b3db7ba4f0602178948de6a57d54324da4496b31ef11724b29da0cd6a4da5bacccff9a5a15dd7a4d32e95a018312a866cd36adf63716b33919b0b2192cb3391b17636cbbed4bf2bd65a6d907cf0e9c97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x10000221000480000000000000000000000, 0x200000000000000000008248101e600802000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe9e3924eba2de4755c7699ec10c06089d3895924121f66699d359a392cad7360333dab404c8b350af44f1354aeef9dd70b9b342d8876d8a210c07d4b368e990ac5aa1eb3e66706e493efd587da3c6d4e36d0a67ccc6db7171367dcd98132545a1cfa8ce3b7cb91b6d30b5bed339ed72e4b41b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x4010221000480000000000000000000000, 0x200000000000000000009248001e400000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3929ca785366851e7b5abb0c1c97db7f329a8ba593e8b06c5b8d20d6a8701ca50f15a336da6ca5fcf0c57c674e6b6cf5072d519a2b79664b3a66a074af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x40010221000480000000000000000000000, 0x200000000000000000009648001e400000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x10a8de3f8e1b61bc907a5a8d639308fb75b1382c9d35519e24c48d0615a8d6e0d768f4670fc7176b35ca82dd4151cd99ad4620c328dfc7f5d877545bed4d82aba4064cd57cf8ad543d0d1985359b7dda817c3a5c282981f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x10221000480000000000000000000000, 0x20000000000000000000d648001e400000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x29b55c76aed926a364b4184d264862fd355fd3c3f107ccd83ecfd4e9a2c98e9bbc8cd06e94aea71aed93d87540df127a56a745a978568cdac461b50eb350e8ce6b68792319027c499c79448b4ce8cd07e5833f5c2e75d58e35c6d76cd8eadde4aab852308b6b3184d09b8ccd8fcc4f095af0971be5a4f1343350a6dcf55b8670bc99daf54f316eba45b8ad19ca5bb9ad0a7b5a0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x221000480000000000000000000000, 0x200000000000000000009249001e400000000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x2d50f33adf49614dcd310c0eaa447dd684b56bfdf091e83026f90af3ed01721cd12768e4aa77a83ed91b7c8094cc1663a1c6dbacf5078533671b6fba91642bf5befd48cd2b88d429f8e76e961f409b033f57248f20675af0fa6c33b05bd282b5c99f15ad4e14f6b5c99c133360bb19aa9fd5ccd9ee53846f8d19a0c0623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x400021000588000000000000000000000, 0x200000000000000000000008021e400000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xc478c75a6219092c936634f1a14f04d36dd4df750f5fa993c1f4c53553901df795a2c86d1ca8f7a8cc815c97792ae0b5cb8e4a9f28a5c9ca9533e79cc73b41a09762f72601ad8530cf385e449c3fc6f9614d019329ac41651d4604d52fc89b5403486cc9486b922babfd264031a64ac754d2ad3367530a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x400021000580080000000000000000000, 0x200000000000000000000008021e400008000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x2968503bc0d81a14fd62b9b248f387d8f58624d19fa96d12e642dac34a1a62b95cb6dd0c98530e771dc9aecd7825e09438aed315d051c2bbc03982d0ef422b1ce91c9e57ab713f178d6fa91b5dee3a03cad8e19225f74acf21dd180cc2bf5ba79a6fbf8dd27d788d2cee97be75e55b82071d98274564be9b8cac29dadeeec70aca9e2dba1e753258a4877cdd6e9979537505bf5e4b8278381a5b52ba3c5ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x400021000580020000000000000000000, 0x200000000000000000000008021e400008080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x31623a99d16b135e78b12ebbaa973365bc4d8ae8f85f561b42fa3ae5d409e2cf24b8afd3837bc17d4a495da496e1e435446b331b1019aabb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x400021000580040000000000000000000, 0x200000000000000000000008021e4000080a0000000000000000000) :=
  ⟨k 4 7 2 4 11 0x652faad5be19cc824101cd18990a925cef7f5d6624fd43be004cbbd099a324bd6484994ee2986432a4290ae4a09f50a72f127838619c031f2cecd619dcac1a5fd133936c5d2f990d33e0a09d50562362bd5a2f97993759748af4a945fe6a6ce6b12743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x400021000580400000000000000000000, 0x200000000000000000000008021e4000080e0000000000000000000) :=
  ⟨k 4 6 2 4 11 0x21ee772a6262847dd6774d26190a62996517042971ba19ade4b363913d86148b75a72dd39de479fa80e66953b1866087bc2d2a75469cbe8ec701f5114ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x400021000580200000000000000000000, 0x200000000000000000000008021e4000084e0000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1c995ba5a356bb302bc50c9c567962f1495a64fca0b5ca301066b0f317fd331a0d03c53ea232b7d37bb758267966715e8daa4e58d8990f26e14ad3139c2f59fad882cafd6ead80a62ca1d2cad3263434eb7a5b438aec313027690ae8d2dea69cf5100382f26da7598e4721df59b138ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x400021000580000000000000000000000, 0x200000000000000000000008021e4000086e0000000000000000000) :=
  ⟨k 4 7 3 4 13 0x18b726c0dcae82a66f34e505556c4c9be4d41a25c2b0b2035e280cd3295c576922f8642a4869e0e2694f5068358914f46d7706097ca0a739d2edb56b0a29b93353222ff8d33c5814f0644cd2696180d3095c1f3951b55d45ef0463e295c1739aaae31c86a579585769b4c162912ec74acaf07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x600021800480000000000000000000000, 0x200000000000000000000008021e400100000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x2ffa25e94a99d28120cdb67aeb584cb21fb96b9cc6b97a32dbbc7ae49a4d0afc3686fbbe8b3fa05c265e34d5984d43c5bc53c9a2c55b5dd58e5b261d1e12bbce43bcf159b8d060b6888b5060b6ab4e0b18994f67b897ce4b745b9dd16893d2e28b3aa9df00d6b4d569d30f3d2b8c6980742bf9c76bd70ae3b4ee4dd27448ae788385857a16673779a8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x400021800680000000000000000000000, 0x200000000000000000000028021e400100000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x79abf99e96bd249ade2ae176b9c857331edb771bd9ecce03618235d004d71aaa8f1c4c77e3e531ef8fcb027f36f7faa79bddc38fbba64bb5de9b13a5f3e0d51f0ce02473485762ec763b58f9b58f5c018b1599a72bec71ae83cbc2c158939e5aab96385e6b83e1fe58e8f97e31560e301c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x40400021800488000000000000000000000, 0x200000000000000000000028021e400300000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1b7efda7cb37dcad30a76b7bbf6dd2d8faa04cb2e5a31415558d361b7df29f9d3f0f7a519668bd525bb4f098603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x400021800488000000000000000000000, 0x200000000000000000004028021e400300000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x935577892871232eaaf7bd3caa989be56b72f26a9ebbfe4735f993155efb3cc7c8daefd4f2cf9813d9ae78063c1f2e4b41a837cf3e68a063d49817c5f263e4bc55631fe5a5d89de5568b63d6bc2c06b805ae7d4b57bf45f751d43e6537dbd110f5de73bc25717cc06fcf03a07826c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x280400021800480000000000000000000000, 0x200000000000000000000028021e400308000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x1ca17e0358a54e57f952826f592d85a180d5e41083e6505f8eb6eabf3858273ce723f9a8e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x4200400021800480000000000000000000000, 0x200000000000000000008028021e400308000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x67c68052e4916d7722e80e26af3b5ca4cd0a795e17937570fcef935e9e56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x200400021800480000000000000000000000, 0x200000000000000000408028021e400308000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2e432f5b803f8d0bfa680c170a029ad305fbf66d73aac61c2c060bf7d57e7f2047ac96e1603666037ef00b4fc6eb6e3a5b74fc6627d7335f39acf20994f592b8c07b5e0d03d54e5735dc0093cae86ecd93c0f54ccc56b95463827c315aee6a037bdc1a4c741ea7c7c6bccd5eb86d9a6a4ea191ef31a69be152b9a203719af8f2b357bf857700475224bde0792e098d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x400021800480000000000000000000000, 0x200000000000000000020028021e400308000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1036c30d7a202cf1070401be582bd10f26d1ff265cf9a0d1ae434e792d3970b145b7c6f435f57cf4435d0755fe5933c62c72fdc96997827e594f44bc577bc8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x400021000488000104000000000000000, 0x200000000000000000000008021ec00100000000000000000000000) :=
  ⟨k 4 5 3 4 7 0xa5be782f8b45342f9bd7159341ea570a760b04cebc9af435da3c5779a38fe5e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x40000000400021000488000100000000000000000, 0x200000000000000000000008021ec00100000004000000000000000) :=
  ⟨k 4 5 2 4 8 0xedc3de86dea8268d7aa7dc0ba5e259375ef3c8b046e22b54a98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x400021000488000100000000000000000, 0x200000000000004000000008021ec00100000004000000000000000) :=
  ⟨k 4 7 3 4 13 0xbb5e96955ac4ca969ba5a531f8d627859376a83b62ba610c16f3246b9039ed48da195009f8d62254978313e920fd33a5afdc89d4a5a65673ae16812b854dc6f9d15df15c8d0b5db12dc57816bbce927c5835f6af2e55cc9a633671340835e2aab05b71f0258da3da9d67c31b0f135dfd9ab43e69584d85a07f1d510c16da4d9e9e19153181c4bc7e5aafde342cda127e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x400021000488000004000000000000000, 0x200000000000000000000008021ec00100000100000000000000000) :=
  ⟨k 4 7 3 4 13 0xd57ef2375bb811c8d01ac3362d61b6bbb5ddb0d9f05bec4d273982634f06c13464b62f1399fb334dcf09a27f2cfb32cfd392e576b7be3a4c09a8cb2671af8b4b3902634e1beea93d55ac6bae65989a35f53d552f47d1ab5460321c4d85c3c6917c3e3c004e7262b80721c9383ae7277913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x400021100488000000000000000000000, 0x200000000000000000000008021ec00100000104000000000000000) :=
  ⟨k 4 6 2 5 11 0x139074e19ba7e39c8256b21b2513486c340988e59c2d07c6e37553f673b8176262cd35aba6792affb014abf69f66a4f1669e8ed6d13b9aaa227e802654e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x400021000488000000000000000000000, 0x200000000000000000000008021ed00100000104000000000000000) :=
  ⟨k 4 7 2 4 10 0xc989bd42a6036e9ce47bba7c508f556b9cde4472356bd266cff34ddc843606e9654527f98bc4683045979a1a4ef2270cda5e1df3a5ca9a203482d3bda837c8b349e4d303dff1cb32ce1e2547fbfb3a5c56a3d52bd5c52e20b6913a6ad017167aae425e4d02ee007234abf834f21f8ed45b8afad85a23027a5ed7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x8000020400021000480000000000000000000000, 0x200000000000000000000008021ec00108000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x258295aacdf33ccc8ec31ba3052a23226895ffd16dd30ac135535f5a2d71479c9d78f47159ad51ac77665ee42665332067ce44be6091726e24c54062a93ea19353a799000b049f56690bf46314e3e80182dead1d4ceb0a74b35c1849d6fa009aab77b1c633be06eb7d0ecc06b1346d3362d53489ec9d80c3fa09a38fe2ade255f62c29e4f5f9f56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x20400021000c80000000000000000000000, 0x200000000000000800000008021ec00108000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x149ca85045f60672ed58ec443928ac55558ee5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x820400021000480000000000000000000000, 0x200000000000000800000008021ec00908000000000000000000000) :=
  ⟨k 4 6 2 5 10 0xe49e41bd5ef52801bd568d33a0366aa345630fc6ff70a6e5d2dabd88ef81aa7767258edfbc1267349dec31a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x80020400021000480000000000000000000000, 0x200000000000000800080008021ec00908000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x2115eafd439f962ceb8729d6cff75de9143afd589d9d8ecd2a7a3d15d7e5a3a8ba59fdd77bf17024533add86cf66ed04eb47e39f67d7a60709bb4421add6b984b6ce789639fadb3d4bb4eb1a6c3551259a87120ac7234c998e47235d00e7eb72eb6c5edc21833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x20400021000480000000000000000000000, 0x200000000000000808080008021ec00908000000000000000000000) :=
  ⟨k 4 7 4 4 10 0x2937bfdefd7f246f61ff93bce29de6923b7498614fc6c560b6f7f4b67b026ab629e572b49499daa9dd9e1f726c5379c8d76743a4d9e8a00df3cf2f8ecf2b666ab57ff1b63a1d2c162a79e131576ecce86ed7cdaa476eccc09aa5cee4034efcac26cc8a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x400600021000480020000000000000000000, 0x200000000000000000002008021ec00108000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x56d3ef67883f5dc968edc3d069582dfaa2fdb6efaa7a0dc2ff9a0cc78a54b1a6441b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x400408021000480020000000000000000000, 0x200000000000000000002028021ec00108000000000000000000000) :=
  ⟨k 4 6 4 5 12 0xd90a41fd4392cfa725991746bfbdf06bf364c13a3aae0def0414e2bd57ca05a7a4d93a790613fcbd55ee3bb8bee78735b2703f07d7673c08e355ef7649744b36bbeb3706853d105e16a403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x400400021000480020000000000000000000, 0x200000000000000000002028821ec00108000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x7f779937d6f53156201890b0a98581705af57436e6b6e30d616c4c26e1ef7d8d826bc09a4183ff89e1bcc960f9e6f7d520fd8a1af364c2e16073acc663d7bf401361caed6ae96b3c3cd20a93a181723ee1f74ec80a186d02663a5aa535f0f627d5be67680c59ec55360b2d4d803d274ae42c9c80c29bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x400400021000480400000000000000000000, 0x200000000000000000002008021ec00108020000000000000000000) :=
  ⟨k 4 7 3 4 16 0x797e7de3dd0bfe907399cfde35558b01895d44cb540358b6dd3fbe9685693429ff3857eff78508d16771b9663bd1deed7f18a72963415287a48a3ad4015c5735137af36e4226e35ce68198131ebfcf936288361b10d3e5a631f3e56c71cf9d4bab23ed9de976bad8c2b3ac26e9228b3e1507c0deaf1a566976603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x400400021000480001100000000000000000, 0x200000000000000000002008021ec00108420000000000000000000) :=
  ⟨k 4 6 3 4 11 0x14a1de56af763e2d1db8fdd2bb8e833126e421e8c60e370ebb5b05e8f3ce069de79066ea59dde70372b4ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x400400021100480001000000000000000000, 0x200000000000000000002008021ec00108420100000000000000000) :=
  ⟨k 4 7 2 4 13 0x16b4c81ddefa289ae796d9a0ef9c52e7357813c716a6975443a2eac63b578cfec657394139aaceb0cf8dd1aadc76b9810c3d76b43be07be8756c3b7ee26d3d062f2a0ef6e8ca945e2c4f1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x400400021000480001000000000000000000, 0x200000000000000000002008021ed00108420100000000000000000) :=
  ⟨k 4 7 3 5 13 0x16b6ba313ca7b936d48bf04db70b924aff9a0f4fb4e8776e4f7eafcad053b69a7ba0e864b48013a6ad3c54ffe7e38a7d78a53df1a3557a9e117e2be2f8d4b01da6b9f43b46b16ed3725b75969ff106740083ba5b9d380fc76946628026fa97d5853e9b395a7697ab8de93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x400400021000480000000000000000000000, 0x200000000000000000002008021ec00108421000000000000000000) :=
  ⟨k 4 7 3 4 15 0x5ab9e249992ea4bd392cf49b37b22360ff0a5f4d92ffbf92569cd2f1a23ae3a31cfb5b07f8d3d4b9ad322ce56f1d16e8c46a96c745bd467d9b6b07f54138a66ce56c2a96959d3ab1d2b49bb0076b6d334618338fe2d6bb41703cb2798a4cf14e382c70caf3f19d615e374e8d915ed7af0276a778265983ab6278b10198d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x500021000480000000000000000000000, 0x200000000000000000042008021ec00108000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x3e685283bd92a0293205fa9d59b364b332fc7ee5f14c13b5e8f336fbd9ff6bb4fdde31b0c130ccd52fabc2e962984f5258c5792a2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x400021000480000000000000000000000, 0x200000000000000000042018021ec00108000000000000000000000) :=
  ⟨k 4 7 3 5 17 0x74df1a63b3664de9b159d5aa07a6095affcfaec58592d1deb550666358854feb2cefdeb941ad764a56a9ea614f535b65992d1e2bfc8ed4189c2dd0f8557abb5de9d4c6b0ced1c98f7c53c58bcad56735a71d6c518823728e988b5e59b26efa6306e65c2a979f6a29358b311b4a351358e64fa9da60b967c28190adebf5d6fe3408834615daefd40ae2bb1ea2deb6f557364f5e04ca98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x80008021000580000000000000000000000, 0x200000000000000000000048021e400000000000000000000000000) :=
  ⟨k 4 5 2 4 11 0x12d9754bb013cdee3522c8092d38192cfa9f25179174b223718215fd12e0faa8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x8021000580000000000000000000000, 0x200000000000000000008048021e400000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xed5a13acd93c0e0413d560f5532270188d5ae8b466f1da83d253dc3dd97ceab8502b35fce560c357a6e3f49314b1380d46fd785c614b5e26aba1f0f7a2a9b244d06b6155d732c89c16cf15cb146cf850c06ea646d0cd90f0c6925e0d8682e7149f1099aaf1249199674b3a4aa589e0bc495ea1a0a2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x4000080210004c0020000000000000000000, 0x200000000000000000000048021e400100000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1289fc9d6e3342f3180c16d90a140ac0fd4ff6db04fe9b79d2cfd53250a727b100dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x400008021000480020000000000000000000, 0x200000000000000000000048021e400140000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1b4d9c3a989e1bdc1023d6b984d76cd9c1cb1cad7367032e4bbc8309739cc6ce0c4baa3c890d649ce4cd31da2da185bd4eda13344b7d487300cd48075cc92a95aae46d5a683c1a071a552bc07ddee24ccb24b97435caa77be7266db3a19674e9f0e8bdcaa5ca866de567b9676abde744b82f86e35c4178e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x4000080210004c0000000000000000000000, 0x200000000000000000000048021e400100020000000000000000000) :=
  ⟨k 4 5 2 5 8 0x18bcc81a070ae16a1e16966f4e0735f0070adc623779c7ba850a71853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x400008021000480000004000000000000000, 0x200000000000000000000048021e400140020000000000000000000) :=
  ⟨k 4 7 3 5 12 0x146fdfa7ff7fcadfe58a6d98cd409cd66f1e592ca3319ab5e4bface69f01b9ed8bd19a0ccb71addcd699ee7e15b16bdce70ab4d73ad0515dd0965356faee8c1678aa373b9f732cd6d72d9f2d7a755d456359ad33c46d573add25079362ac417f9ce731c603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x400008021000c80000000000000000000000, 0x200000000000000000000048021e400140020004000000000000000) :=
  ⟨k 4 6 3 4 10 0x1c933d68b983d897b687c929d8a6830f72539f9c5384aa68bea92a386d524914ed066b5829186a9fecce7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x400008021000480800000000000000000000, 0x200000000000000000000048021e400940020004000000000000000) :=
  ⟨k 4 7 3 5 12 0xcee4d8c4076104d4af3cc0c96760b0ad720ef31665f05a3a2dd6fa407359ad57e3fd2dc7239a47b35d1a900c4699e2cc3221f33c0737dc9a54b9ac4bc4d1e7c33f76dbf719f128f8a635aa5c90763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x400008021000480010000000000000000000, 0x200000000000000000000048021e400940820004000000000000000) :=
  ⟨k 4 5 2 4 9 0x4cd8db8305699f22a36a1c17188d8aeb9f2b77c125829330505cfa3e552e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x4400008021000480000000000000000000000, 0x200000000000000000000048021e400940830004000000000000000) :=
  ⟨k 4 7 2 4 12 0x21609d50bc407b608dd26e321a1fff612c13ea11b95ed6873ce14ecd39cd27159ed0bf424d5aeeab5e48cbc5e99e01cbb191f42fc9a53a28a5e4d62643d29da3128af069d02f25d1dd7d545e2808bdc714262f71aa53bd1933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x400008021000480000000000000000000000, 0x200000000000000000400048021e400940830004000000000000000) :=
  ⟨k 4 7 3 5 12 0x64d73c57a700ef6dfebc1ae76a13801857cbe933c2bd5d1fd659fbcb3c5aa459aa7ef548b312d9658bd55e78b7967bdf3259ef15e99a71e8c178b01f542556fde2c0aedbbf78b04b64b17af3a562e56fb94e0bcebb17d852c07a4cd9cae8857c8573cfa8d78b26e94ed229e15eb07f17f515a4d49a3b48b635b142cd64c71c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x20008021000480020000000000000000000, 0x200000000000000000040048021e400100000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x60d076ba211b7bfc7cc7cd635791bc93f525e1dd745d51665f8dba5af47cd6d39771df63af1771eaf510ee5c9573⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x20008021000480001000000000000000000, 0x200000000000000000040048021e400100020000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3e41b9d20bb91f699f14ae68526eb94e4c9ba37a603772c3dcc9387a63bb0533cd6bf7020095b2b549b032d8b8db15eb96584baa54e6d72d52e48cdd3d4e7d734189395ac789129e72fba626a912f420faa8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x20008021000480000000000000000000000, 0x200000000000000000040048021e400100021000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5282e7995f32ced1c2fbda53f31dc5f6fd1d17d585d9aeaa04c1b663b46adbc53849f21264dc1274525be4ab09fd99bdf325f1601cbb19e794eb61355217e8a2fa9f2f164b5b3a4a2fc6ed687aa58b01c2cd7d4e3edac783d5ef28312daf728762267db6d459a1d55cf12d8ab9aa41406c7f2a0e4b5496d22097f4dcc29ee7f265a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x8021000488000000000000000000000, 0x200000000000000000042048021e400100000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x54d52a42b8d64a871273f6b31ea1ce867895178b48709f5cfb3359e586cd46d2bfe0a2ccb09be5c4fae6a4c1682e7ed63b76a68c86b11aa21b8f85627ee44f61d7354fab9747eced745d280d03a9cc762fd31d67bb249723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x8000008021000480020000000000000000000, 0x200000000000000000042048021e400108000000000000000000000) :=
  ⟨k 4 6 3 3 10 0xd57a83b5c93964b6a827badc1ccd73e8fa28b32cf38b7896ddda29eccdd42955df883da12cd67887dad0cc13d56a86b01d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x8000008021000480000000000000000000000, 0x200000000000000000042048021e400108020000000000000000000) :=
  ⟨k 4 7 4 5 12 0x4cd3ca937a04dae713d6fe9e1c25cff1b479968399ba78572127d5b7fa9a7d0f4115e46e8d27032e8bf4d7301a4d7275a04aae268ed1accbe5b35cdb9ab973346bd73f51a467ab14977a596cd2a5f5c5312e56b90a9dd1980fb2e5142dba7caecb0d3f5673c717e1fff6093ae7934caf6aa48b69c72d19a0d523b54699e83a1a8d1dda485a1c53a2e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x8021000480000000000000000000000, 0x200000000000000000842048021e400108000000000000000000000) :=
  ⟨k 4 5 3 4 11 0xe5c6b5362324c037aa72443d0d43b128b33fd355aa40bb1f35fa80dea75c3cb14919603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x10021000cc0000000000000000000000, 0x200000000000000000000048821e400000000000000000000000000) :=
  ⟨k 4 1 2 3 1 0x1a9⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x10021800c80000000000000000000000, 0x200000000000000000000048821e400040000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x9240cb9a56b852af3cb0ea1fc7aba154ab91355a13cfd6df7f1e572b58917ccd226eb3ce09c8e15eb0be310ef5c86b2439cf10e40c9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x10021000c80000000000000000000000, 0x200000000000000000000048821ec00040000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x256c9fd20cc97c39186a5978874cf9a013ce97a88e9c3c917c729cd07d344f0047f4e571e0c530a2730dbd9a1d2ad0c989bab1029a0e471590f78ff5066c2c6e571dc4998f04cd24cc33e723e2a0e2b25b6ab9a1a0cb3a64e9224d86ded43e0f70b90f29eaf5e24d8614d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x2200021000c80000000000000000000000, 0x200000000000000000000049821e400000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x44d1daa5ecf67c3dac4b19cd03ded64b914b4390567796263ccf3edc29481c1fa1c4a2bb3e88e472929ffa88c845761a8b4737602bd8479041973da⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x80200021000c80000000000000000000000, 0x200000000000000000000249821e400000000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2240f294e734088c80a4d30f749a00479cef690e1cad7261731047448e3b44ea580d19ad86937382745680f3515de56bcd69722c5ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x200021000c80000000000000000000000, 0x200000000000000000008249821e400000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x24d33b1279e982ece8b53bcd4563cea2523e57bdac764cf209a90f31aec874a971188da3ba44eb483ca64b04ea61c56395e6719304fa8b9b662a8bae62b17972922790671c9771e10c72a5e4e3c8bd4bce699abcaaacce6c8f29ba89dd62b2e516734862a5b0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x21000c80000004000000000000000, 0x200000000000000000000069821e400000000000000000000000000) :=
  ⟨k 4 4 2 3 6 0x1ac5f618e27d5138aad7d7993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x21000cc0000000000000000000000, 0x200000000000000000000069821e400000000004000000000000000) :=
  ⟨k 4 4 3 4 6 0x9c892d48995fe58e248275c34993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x2000021000c80000000000000000000000, 0x200000000000000000000069821e400040000004000000000000000) :=
  ⟨k 4 6 3 5 9 0x11744e59dd248e2fd526e53f22c5ccd44f4929de900674eda47eaad3d2f77dbada5ca700ce88374c532f262d5ed63c27d84cc46ad62ddebfef9a01238aef69332919393760031e7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x40021000c80000000000000000000000, 0x200000000000000000000269821e400040000004000000000000000) :=
  ⟨k 4 6 3 4 8 0x52fa56ba52ce90d9ba56bc7159a48f5bc67a249230c79bed2cbd19bb1f865ce06f863d2f540df0c71e74b25238add696d94c17ea366d941b0cb9d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x21000c80000000000000000000000, 0x20000000000000000000026d821e400040000004000000000000000) :=
  ⟨k 4 7 3 5 15 0x3544e8f566913f4da0216a2bf88ae6b75b87e839a99ce0914b933820f374c9e6a45e271be5e11b85bd216b92ae8311b8790cb9ba4cfe42541d27cb90c475c95a74d12236b996d12ef431924d865ad68b6ce27e5e3f866e7b5e8b4ccbf5c0fe864f8125ae579b743df04c79da750eb9219735db60eba45f8ac768936cc170acd2236870b0590c4714d8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x20010021200480000000000000000000000, 0x200000000000000000000048821e400800000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1e9a3e16aed5d7ab742ae319a3cca982da6ff423cd6cadbacac2f84e9aa31917a9aa68305c04345a6b158961592eafd701ab404f3a183e3da71a39525b3d2a1c868dc70a4b47b8520f1d01443f18cd8ad1c487d5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x20000021200480000000000000000000000, 0x200000000000000000000049821e400800000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3d3a723cad9aee2a84111af091114cc9cad0666b17f1fa04b9ad5314ae0edaa46daee64dad8b24c258664238db6348b8566613f342c9428cddfbd772180f181a6cf13c403c7f99af05e7ea1a7137af8a81a34c2cc483b9b0984e16fe99a80fc664eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x200000210004c8000000000000000000000, 0x200000000000000000000048821e600800000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xbc81755b457ddd2f5efbd105723429a801eb75fbbd113a5fb854c8e75e6a1fca1624200664fd5d68b268c998d9390f4ef3167500fa9a241d53e80aee083a1c0af01531cf5374982380dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x20001021000488000000000000000000000, 0x200000000000000000000048821e600840000000000000000000000) :=
  ⟨k 4 6 4 3 10 0x91a55f567bf928fef2e14d53f16b9023b2b80384565b83159d765bc538cc9eab872c69ced31a459942f370e39c466348f91ba5f1e00873b59b897e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x200000a1000488000000000000000000000, 0x200000000000000000000048921e600840000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xb6d91e8ab566b333a62c0db7fb12ccfa84916604cb6ba433a0f9df3d5cad21870b45f56ad23e2f577c5188dc1911cb21ea1c5381cb12d128959b5db22316b358f4291a26fb9b3c4a97bef44a08603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x20000021000488000000000000000000000, 0x200000000000000000000048929e600840000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x36a9e13a04c17d63330a7bdec00d01a2355ea6534f68f029993151015cd9831ac16d5f1b4eb6221c75401d8f7aa526474d3680c6b99304ca4ec429ed5e6441f5355b1a6dd59eafd0aea4f874830ac02d372cf3d5dcb47828b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x200100210004c0000000000000000000000, 0x200000000000000000000048821e600808000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xb4121a0955ca1c8056237669d625c6d6ef2467ae02d2196d33bf04b01a8e36873b31b5072335b27ba21c40930e0bd2f1e9489e562ac37070c11cfa274d47d5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x200000210004c0000000000000000000000, 0x200000000000000000000049821e600808000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xe56b88eaedb7cf1673563d85b67635875dd138a1eb98b39a0660923ed815e96795dc19fe6b9358972b69be24eb26a8f1367abbf51c685aad33a1372bbc926deaf8590c76c9c796364e6cae724c5e24eff4833538f1bba6d8a7d4c9a0dcd6c50eb026234dbd46180c56cfee70a62079a826c3609c639348f3474d47d5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x20000021000482200000000000000000000, 0x200000000000000000000048821e600848000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x2d9c546ff89a2b2afcbf598d0ef05aa24c8173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x20000021000482000008000000000000000, 0x200000000000000000000048821e600848200000000000000000000) :=
  ⟨k 4 6 2 5 12 0x256cadb1c0d73fc6b138a4575b5cfea3edb3bcd239d68af55c634c16c70de6829d763a29f8d1dae5a0f448f54536373f132fd7d4c647eae1714f4033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x20000021000482000000000000000000000, 0x200000000000000000000048821e600848200008000000000000000) :=
  ⟨k 4 7 4 5 11 0x29b619ea99a3f745a1599dcb5da47db0cf8514cf95cd029222d773c06e64e6a79e6e402be19a4773131d1e0ec7c9720629c0d18fee439856e395a6b43c5b6381badf784929e873a1e2db18571b6c071cf1485e3c32c18a654e1287149674af7eb4499ad72e87a38aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x200000a1000480200000000000000000000, 0x200000000000000000000048821e60084a000000000000000000000) :=
  ⟨k 4 6 3 4 9 0xab132832c054586cc098e78289a16033051afaa433dac753a0dcb751afc04ba83380db283e699d002d61870868b54e4b74f6385372c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x200000a1000480000000000000000000000, 0x200000000000000000000048821e60084a200000000000000000000) :=
  ⟨k 4 7 3 5 14 0xdb5cf7aedb58864df3a90a70b15b9ec391a15c146998d238978c769873d078a2b4c2e60298e62b73c08c3cac16782922f85ee712fc0d394d2d1f96e679c13d4e571dd8dcab8930bea5ceab1589731e560cc73a2bbce65f4e393a31ca9c2952f9bb3a5a582e7841f166cd602c2485381a83766a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x20000021010480200000000000000000000, 0x200000000000000000000048829e60084a000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x6e6d689387ebd912df41dce5b655bee68667d1a27ea1930b01a8d532b66bfbe2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x20200021010480000000000000000000000, 0x200000000000000000000048829e60084a200000000000000000000) :=
  ⟨k 4 6 2 4 10 0xf9b1a4a145a6ea478c683ec8107875878347aaf894047b0998d882301a0350e74f12b401a75d066332d1277c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x20000021010480000000000000000000000, 0x200000000000000000000068829e60084a200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x52bae92f9d9f720029daef2728236a1c29f882e78a3249d79ae501e27c9cb21cb37e0d53d843d88800c6fa27fd6834d0c55ebe2d20ca3c26634c6e5c8d54d68eccc7699eab44eb4c2ee59d305b22441cb318f18704db2e9519ed33e680992628235544d625aad37fa51d4e4b6386e5c2f9f46a2749c128cd42980ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x2020000021000480000000000000000000000, 0x200000000000000000000048829e61084a000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x7b7c6df71c99395acdcc41385d9aa57335c4ff28da4372f73a9be757b18dbbcf0b01e255fb63155675e0f131b95bb256be4ab7ab6281cf1abf8bfecf3172b70b3ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x20001021000480000000000000000000000, 0x200000000000000000200048829e61084a000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3b64ec4010ad79201325a47cd71040d60bc2bf361a23d1b54d5a44627a087c5d282d36456b9518970b8fae78e594d63f13c5f4e5ee789c3446c4e332c172f89ac7f565b7b2ecfabc664f46f50655bf29533ac0b88d326635db98dc2c13ac4729c4897324e5f99945625c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x20000021000480000000000000000000000, 0x200000000000000000200048929e61084a000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x71a390ac72348271b64e04c2e793a7d4f558feae88b30114cc984d9eae432db27162cd4201e1701a378f357b761d31db271e617d1b6cbbc67810e9f53f1be34082cc04530db79c2cc9953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x80200121000480000000000000000000000, 0x200000000000000000002048821e400800000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x1b35009076cd58e49b63a2d55f28286c91bd5885a935532eb5f6f9a91f2a9712157255da54ccbe27688b4127b58f36ce93d476cd11745973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x200121000480000000000000000000000, 0x20000000000000000000a048821e400800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa68d71fc1a5ebada25d5569cf3e25525af443ad38542c6f7184d93f902d1ac16ba44b64f968351ca54bcf2e76fdd38e5eb45a35c2bd5a953126d70af4aa4584d91a8dd6804e6de1464a2db6e1cdac6907458db71a6e364d121cb99932550035c783b3449ae88cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x2000121000480000000000000000000000, 0x200000000000000000002068821e400800000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1697141f779b858384ab5dc76b1309a9ddf387bd08c09fcdaae03f2ea81446b9fc7b535dd63b776a022fceab5582786efea9e20fa9a2e7f38e5060384dde0bd582a67b899826b4d32ccfc7398a735f2b302997c96034079fe36524ae301a17ea004b1da0741ed723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x40121000480000000000000000000000, 0x200000000000000000002268821e400800000000000000000000000) :=
  ⟨k 4 5 3 3 7 0x76e109c4b4681c4eab55680c08e39c9df3c51c962340bf9d0313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x121000480000000000000000000000, 0x20000000000000000000226c821e400800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x11b249c958b45cf358cdd622140ae4a6b06fb4dbf94507945c2e0ef366264793412ec92c154ad934a992e47d4c4e237d64a46ec8a60374a9ebbc9ee9aef27a9eea6b12df3779d29c6f4ee3341dbe6aef3a51b16d91a1571bc470b83eeb344e34c7a262fb8af606b5330a3f2eeb19ac78e44e3cc3d4f75e59d60963cd9d73c491f6a9f5831bfb335997a3629813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x8000100021000480200000000000000000000, 0x200000000000000000002048831e400800000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x35bab0098ac3363fb3f967f544b2a61ddb6fa034ef1d9ccc692a69bafbce671b469d536a2cdb9ed0ae18cb37934cf4419aeb5c318becd84598d12d479350e0b14f95ce40698e7406966f26c508ba19737533967f9225a9cb9c35c9571dae79914fb5aa4c6dde34c99c25ceae64ae614dd6bbb732698f294b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x80100021000480200000000000000000000, 0x200000000000000000802048831e400800000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x1546b9ed52ecfcb63f2a0504ea4e3c4b0d5a77dd9ce2799da6eb6ad326699103582d260b43f0ba4d88735973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x400100021000480200000000000000000000, 0x20000000000000000080a048831e400800000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x21b3eee4c9b5f246bd16db6cf4d674f46b1f67bc972ec200ceb9e4d7daadd72a4c867370f067caddd86391a55784e982b3f2d6684dd66b976692bb640e8554b8cea3bb2cf75dd3af2d8b026b952f0833aee2aa45340b83146dce689308d0195ce95b9ed74463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x100021000480200000000000000000000, 0x20000000000000000084a048831e400800000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x354c6853c9a67f2c3d4767d02e2a14f26a8cf281d44be43aeea5b8fd6d76f73d57cb6f3276b150487f1a43ae664a3f1b5dccb8645f24c5771ca1ebb81331a64cccc693731a87ae645973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x100021000488000080000000000000000, 0x200000000000000000002048831e400800200000000000000000000) :=
  ⟨k 4 3 2 3 4 0xa5a4d13978993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x100021200480000080000000000000000, 0x200000000000000000002048831e400808200000000000000000000) :=
  ⟨k 4 6 2 4 8 0x62d8ae6b59995a3c73b42f9dba39e72b40839b5c2795ea4bbb33f489f4744c4fa5c75f3cf046cdfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x100021000482000080000000000000000, 0x200000000000000000002048831e600808200000000000000000000) :=
  ⟨k 4 6 4 4 9 0x6ae7a3b67460970344e49e2be576356689ce6ad395b3598f12b5e68cf5b709c8cc698dce674e532159833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x100021000480000080000000000000000, 0x200000000000000000002048831e60080a200000000000000000000) :=
  ⟨k 4 7 2 5 16 0x2bba7b629d17fcc518f6a6718c17cf7259efc595f370cf9cabe4345b059290f42b478ceb11a2d76e74c702626ab99fc84fd932c19a8db9ee673e7e1a1b275850478f903751cad4499f1431f90d69b72f3245cbb3fb1ec6eae5714f544e5c821d3d64978374837156189e72a461a270c90d860a758a89fcbdda25c809cb93b44e84e331c539ac33a006f9e6f31993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x1000100021000480000000000400000000000, 0x200000000000000000002048831e400800200080000000000000000) :=
  ⟨k 4 5 3 5 10 0xfc931337fabb83352edb643ad06664d5589876ba0eb2be9d516ab0b6e329742c6f05b35b1173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x1000100021000480000000000008000000000, 0x200000000000000000002048831e400800200080000400000000000) :=
  ⟨k 4 7 4 5 13 0x116b64980c52649b0fa11370619381ba9266c36c9d70a7545d2da1a49da870a73360b1ce20492c6b066366be4ed7a0d6ab0cf45a8c566ff51ae2bd2688c9a2d32e0c025732e72a6dff327026d7f9025731543ed3970342f1ae5b54f1b79bd510bdad135790664eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x1000100021000480000000000000000000000, 0x200000000000000000002048831e400800200080000408000000000) :=
  ⟨k 4 7 3 5 13 0x4ed2afa36f31b5cc33a099f9ce6c2a930e79ba9d5174af590df3b324faef93648099deebb784d7be818c08c31cbb351d275ba8f1b479e73b50f21839ce07acb996d504af59524ffc8e61afeb5cf192d21c5b546c942f6b4064fd28720390bf6b72eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x80000100021000480000000020000000000000, 0x200000000000000000102048831e400800200080000000000000000) :=
  ⟨k 4 7 3 4 13 0x2168ff077c2c175e30e14d2b5d5914cc89993c095ccc6e9c6935cad6af6c3aa2dc78919ee8f7987bd0173a1dea98235ae56bb425baddbf69c134caed139d3476f7ad79b0cd6857766a3a59be2be1eb9445cd19004dbe1556a892eb99cd225cc8f6f09b87d1664ccaeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x100021000480000000020000000000000, 0x200000000000000008102048831e400800200080000000000000000) :=
  ⟨k 4 7 4 5 12 0x9b712a4e52a411aa4069b73ac99093bd45773a6169c92f26825c6734ebdd6f4d36f647b88c14b8b91e6ecea69b5d865b0e66b57a5b5dca8b9c1bd28a72a36b24b9f47d4fc6c34525b972349b97eb3cee49e04da25ae35a31db0463bd74923e1e9345973851a65f448b46b71c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x100021000480000000000000000000000, 0x200000000000000000102048831e400800200080020000000000000) :=
  ⟨k 4 6 3 4 12 0x2dbcb7b20dce8a4c49bd1d247123af268934e3473cad2e7358ed9a8af5c255af3515ceb04d116bcd457ae39cb80ce8bd4f8d3daab06ab8641e7b596d63b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x40021000480200000000000000000000, 0x200000000000000000002058831e400800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7af9d4e6aa954e9336f35fd64354fe37eb12a38d70b7052689cf321374cb90821aa291c57abebe3bae54694634fb2355c53f0fd414f835aad42351a7c0cbd5825da1b4c133419932dac7c46b3563833498e751d26539068b72854ea70eb9973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x40021000480000080000000000000000, 0x200000000000000000002058831e400800200000000000000000000) :=
  ⟨k 4 7 2 4 10 0x2d04be58735f258b9d28b05a05dd84ce1621d2920cdb69b26f2630cc7499561a6d0660b66fa2626743e78963d2c9e47fa5599d3c48d18982970ebc8049b71a3133e789639d069d6894d6bb6681be0d3a745bab02666332f168a6e3e6f2652507c9b526634e93c9ba1a74b5320c2668331993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x80000040021000480000001000000000000000, 0x200000000000000000002058831e400800200080000000000000000) :=
  ⟨k 4 6 2 5 10 0x54b1390c68d79180d26e8d74064c9bb66bb991863cdf34c0cd7732fa7eb44c5b8d93c0d8abc2b9ceda3dea92833265cfd6937d8e04a5ae6640b493e64eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x80000040021000480000000000000000000000, 0x200000000000000000002058831e400800200081000000000000000) :=
  ⟨k 4 7 3 5 12 0x42cde097a05e354a3cee9d74817c57c1578173ae749d5a2c6bba703e15b4853a06a7099a0cc9f4dae191ede9a2b4cd8ab9992d3a3aed22c4cc1d35cb2b717ea25c3f5f8e536c23fe68e358940da2dd68f7ba2668386e8cba6a032634cc68d7eda4dccba0cb9df3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x40021000480000000000000000000000, 0x200000000000000008002058831e400800200080000000000000000) :=
  ⟨k 4 6 3 4 12 0xeaeb04e4e5b72a7304a60a8d74065fe9ce5c99331aa21e61dd94f17f509faa67e9c9a6547d205619aee64fafe9eac9e08ec62dc72af5e34ca9982d43fd354aaf091c11d8c5b65c9973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x210021800480000000000000000000000, 0x20000000000000000000205c831e400800000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x1a89c813186e70c87cec6937b1cad43c2f7d73bfebde4cfcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x10021800480000000000000000000000, 0x20000000000000000000207c831e400800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x95a3922c64dbbd703692f96ddeb995c9c77b7dd401712c9b44c9a49d3e7440e6637cba2fd383baf54a692c52d305cef476231714db2c4c492f9fcb0260344bae61b74fe1f91dde933e96f92a77cc932b64bb1e0cebc688c7a70726dc6825e26fbd899b44fb2cc0a2918d0605dd2c435c2945dd2140a31c534ca1c3bba436b166332789338e689cad7319a67326430db619d7ce14d0e15e5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x100210004c8000000000000000000000, 0x20000000000000000000205c831ec00800000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x2143bb0dd1fb5028c29ce7a81594d0e11f81d0be1d014d069c32621d90b36dbbf0478c84190d57680b7abc74e141cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x4010021000488000000000000000000000, 0x20000000000000000000205c831ec00840000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x278b8d7367e7c0d7c48d08734c16fd645d904417e87c98eaae60b6851683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x10021000488000000000000000000000, 0x20000000000000000000245c831ec00840000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x10cac9f35936d66b9191d39c5ca48056bb64e47022a4084aa9c1e93367094d025730a7f5f2b9d8f02f29326234c31fd2c4df99355bc97e5e9cd355b446248c8634e73aa55c0bd53c1a77b8dc0d2342999374b0c2b49a8b8c0ba4d0ae64f4625df3c5487dbd40bf534c4013ae7f991e4c5ce98c821eed0bd40d0c9d1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x80000100210004c0000000000000000000000, 0x20000000000000000000205c831ec00808000000000000000000000) :=
  ⟨k 4 5 2 3 9 0x24cfd54a6b3920dc36e367425c0dbe053eae4685743f96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0xc000010021000480000000000000000000000, 0x20000000000000000000205c831ec00848000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1e9bdfb17ca46c92453c5028318945a2d13bac564cec7aa2355b9d14253bda916e2f7563c995c71873f4e54385f6608c4fab3e639b0d6dc9234ed7d2e335b15ad3a27aaa012178d2802d32fa38bc12232666b61a2b8328bae18f06f55728bcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x8000010021000480000000000000000000000, 0x20000000000000000040205c831ec00848000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x585f9e462c06c1fb4b2fc347a73f5ae39d8b5db79fd204a9ec370ad7f1c36990f8bc76b86d73916158e4b361e6b98e3d4fb92d32eacc511cec5fa58b9f7fcd1330431a7f9049adeae79e2b8a3ada428f9a71fd68b7d20461ccfebd60b1ce9fd7cefc1a6237b965a0b8db15f268d3e2e09e2e35cd80bb14f515321c576dd35b1f528c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x1400010021000480000000000000000000000, 0x20000000000000000080205c831ec00808000000000000000000000) :=
  ⟨k 4 4 3 4 7 0x367a9bbd14d13046817200c9ae4ed6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x400010021000480000080000000000000000, 0x20000000000000000090205c831ec00808000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x24dbcd7a9b712ed7133434c284362fe9559a623ae2981093e98a64cf13daac3e7af2d13c88cb2063667ea4c8a70ad9bafdb1b9a0d8647d3399e4487c628349ac72541af8e8c99833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x400010021000480000000000000000000000, 0x20000000000000000090205c831ec00808000080000000000000000) :=
  ⟨k 4 7 3 4 11 0x2af10d26a76d138dbb459d0be8b9a26427ce153c9a3e71b6bbd15130e639f38d7faeac15389350640168af17ea258e6d48b6e1067cf12426a920ce89aa50fa7853b249d2e57ab9cd2ada2f00d3eae2b1562e043bd874dc3bb2899ad9506e6434c77b9435b3424d8e0412e06f0e4e97dac29fd756a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x10021000480000000000000000000000, 0x20000000000000000084205c831ec00808000000000000000000000) :=
  ⟨k 4 6 4 4 12 0xcda64b9f484d9a593b1dbf019e4dda61a1e129cf97d36dfb015aa429f1317cbc7cd60932512dbb6f98e828863befa34d68173aec61342b8e50193dda0b4c6c794c25997578f5f610e9c066a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x4001021000480000000000000000000000, 0x20000000000000000000205d831e400800000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd68678fe125cad54eed8a7c312663629758990961a97f9849931af89e2e4782f1f2c24c714c52eb6782ceb08e2bd1b8df3dbb41fef575cf16e19331a64a9ebf89ed39267f0d16c5723fcb6468637cbf5f7cdae2849eaf9c68a588d470c9ec36a17c70b6dd23dd24404dd244431a60376b327f932eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x400001021000480000000000000000000000, 0x20000000000000000000245d831e400800000000000000000000000) :=
  ⟨k 4 6 4 4 13 0x40d8a701dc154bab6e3cd4497722c6a298cd1af1346bd8ed5f847967582b324eb130cb9d498f22cf7134f98d71aeae56f9664f1a593ab711ac4fa9990cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x10001021000480000000000000000000000, 0x20000000000000000004245d831e400800000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x2d58bbad91c5388d9a23ad172e70941a5cd8b29a6c24b9d4bc53fac09ba50f06664⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x201021000480000000000000000000000, 0x20000000000000000004345d831e400800000000000000000000000) :=
  ⟨k 4 2 2 4 3 0x29a5dd0f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x2001021000480000000000000000000000, 0x20000000000000000004347d831e400800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x96f5e35d72f348bf2de682c1f9ddf241e458d3c5cfecdac6b5dab3646f95af65a2fedb54c8b1af291ae35aed93910a5c69118fcbc714e2f54a955f8a1314cb990f1d217790036ef85bd7b8c46ab18923ddb7362fc1d5f911634d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x1021000480000000000000000000000, 0x20000000000000000004367d831e400800000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2354bb9f1b1e9d116eb549dd6d98497169dad103bf5293ea7e37a6a93b1ef50b9c53239ed52e19ebcb98a62fd035eeb515de1baea78f52970ce37e2097a1ac32e714d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x2021000480000000000000000000000, 0x20000000000000000000205d931e400800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1ad7ef3923d486cfaf1bf06a9f8aef2e79708f012a5440efd5e55cd576b19b33541d7102b852d3bfeb13afb2fb45263588d2ae5cc86eb7af09a05ed977973cb4db05dd6dd65b6ea466b6cf3cd3e7d5c246aef2e79643326f35b255c6b6c9d28b6e7a54b1a06da5ca92f0e9b5b9d11264f2a3701345fa6eb0e744e149ae7649f301ac4c28995786eb063582da2fab7da3dd36d1619c3b724bf2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x2000a1000480000000000000000000000, 0x20000000000000000000205db31e400800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x236b69d74223eb69823c6839f538c76910ed22a26ab4d8ac027963cf158f2abcc8f10a3d5a14a5a266901b95dbfce6ca692011ebf2e54c75481e4567b47f024c51c269d322e428c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x200021000480000000000000000000000, 0x20000000000000000000205db39e400800000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x4adc6c137a232c53d429a4d8f56c077ea0a68329e870fba8fac472b588236c6dbe32d883c3e60bd539a2b1d131ad19488a2fd345c6b8ae5cc469565ae478d7553ee358a48f23a8dac768d036f5153e5ea55a35bcd56745996b371b189db99d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x21000480000000000000000000000, 0x20000000000000000000207db31e400800000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x2b6c215fab5ae608f115dc8e0b4a8dc9263c8196135b8c7d1af360bb1e525c16c15c8f7587375b87a2b19f347b6d577a0d7520da35eebd57e28c8f9caf30f1aff5e9bad88cb84305a55e88cbeacc9b26e3efc63bb0c6d96a5aee4331d8a1a65ccbab250efd4134fb99332bad66eadd573b7ec14966b4d988c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x80001000a1000408400000000000000000000, 0x200000000000000000000008001e400080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1ca836fb92f572a7ab63e2f1bef234aa09a66c7e375b17c53c0bb7de84b7ca2acc6e1e742a7b47b429f568af5ce6dad2bcf4f39f291dab99b628bc1a55faa3a5f3448b75a327a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x80001000a1000400600000000000000000000, 0x200000000000000000000008001e400088000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x36a29d74499de709df73608a5d0ccf5b4e81259f52e8fbcc2ef7bc413ae4870d162fdb6fa629ed0d38998e5299bdfca5a957b89906c8944f127cce999246c6686490a78bd2afd56705546d47952e2faff643d75ce6d4d48218ce814322960b76a8bd18c74ab40d81b81b1aa2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x80001000a1000400400800000000000000000, 0x200000000000000000000008001e400088200000000000000000000) :=
  ⟨k 4 6 2 4 12 0xbcdcd15ef8c287b4ce24c736751badf3de3b39dbf5c87e13b2f821cd2bc5988beec771b6d3a63beeb53ce19a2c39dc19a2da8b3826a598dcbe8b1c89e29a96aa2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x80001000a1000400400000000000000000000, 0x200000000000000000000008001e400088200800000000000000000) :=
  ⟨k 4 7 3 5 14 0x2485e49e6370ab45abc54d16901a39a7c1a20635abef6a5598dcbcea182cd29476b2b7f855fbce95f6ce32c59d76309b3352f99a750431ef00ae9a2957d4097a1bad8d4b3cdb2ebc678fb658e137ded235996d37a209cc914be781b47abdb06bcae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x201000a1000400400000000000000000000, 0x200000000000000000800008001e400080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x46536cc6f0992d8bb488d0660475d9dbc5f540d1a48de2fd3d5bf31659ed0b8dbd4e3bb3aa36dd78e12e8088f633409d56ccac6bf1b47bb2168feae145975913acde419f1e13e372ba2e12ecfa94689bbdd8c7993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x4001080a1000400400000000000000000000, 0x200000000000000000802008001e400080000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3d4f8c567dbeeca67b3da3fe6b9621da4db9855bfce131656358ed91b6b04f487de09e986d82c2eab34c26e3ee7bae166339a67066a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x4001000a1000400400000000000000000000, 0x200000000000000000802008801e400080000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x44a254f01eb4033360ff54f24e1edb64f021f33ac3227f3ef84ecfd2a50019bcdabce86cdd6c9f7598cf69f0c91476e0362875d6d8da4301aa5e06970c67cc19f262875cd9d8c54082a6cf1a0b2ed76f6602d3e06dbacf2758138dac7d51938a22507e9d1a65d49098ff990c2ca067e906f5796d06e5b4c674cd9f563370f6dbe4eabac3eab360b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x401000a1000400400000000000000000000, 0x200000000000000000842008001e400080000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x22db388d23df948b521cd0670942d46cb7a90f8ef721113f1b6c04957ee80ba0d0e967fe9956cd498d7c3509484a4aa4ec7c79cd5af343455d57895afc7c250b863345ae46faa52c06f517355a15d6a4fabf5a31b0fb65d311d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x1001000a1000400400000000000000000000, 0x200000000000000000846008001e400080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x49b04b48fb63ee18ec8f267b3d958ecf27905ad4c5f567b6af62b2fdc624a0bed925b998d5416b1744c6692d22765a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x400001000a1000400400000000000000000000, 0x200000000000000000856008001e400080000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x4389dea5ce99cd1e193ada334e9499e59981792ee699ecac76a4b9a91e6ccc880b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x1000a1000400400000000000000000000, 0x200000000000000004856008001e400080000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x196ced5af75f16e84459cdc72b3226d5265e4406e6c4a11a7372b326160419325b342e29eed23cf6992530529b67c405a1725ecd048f35245739b15d2bddbcafb5a8854cc79de4d6c6458177bdc20374cf905bbed81634a85f24f32a02d47598a290e9f24e6e46e9bf3725ab4f934dcce8588f7225a6f402eab55afb50a16663dc880b4cd17a4abd3633e6cbd583332683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x1000400a1000400c00000000000000000000, 0x200000000000000000000018001e400080000000000000000000000) :=
  ⟨k 4 5 2 3 8 0x22870b93794f6fff3b6e99704f4b67e576a5272ce76955b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x1000400a1000400400000000000000000000, 0x200000000000000000000018001e400080800000000000000000000) :=
  ⟨k 4 7 3 5 14 0x34f71544bdd3d5b0782e5812ce294bb4ef2a9394a05a50fa69cd41b57295a40c2b251da2356fd611d5aff5e58158b385b6595365ad52de68960b51fcd1618faec43b6870a1c2f1eea02a7336ac936496454331ae91188a88207a38565539edd1f33eaf960f8cf572dcb98a61bb55c758b844bf54179241ab5e472ce68abe51dbcdf4639dc4fa0d5a655db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x1000000400a1000500400000000000000000000, 0x200000000000000000010018001e400080000000000000000000000) :=
  ⟨k 4 4 2 5 9 0x7ed22633372bbd08612f6335caeaf4992fd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x1000000400a1000400c00000000000000000000, 0x200000000000000000010018001e400180000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x4643bd9f7c8a276d9ffc8a21367ff2657a4c2ba5e3c6b05756b9292dbec39906e969a7c39358b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x1000000400a1000400400100000000000000000, 0x200000000000000000010018001e400180800000000000000000000) :=
  ⟨k 4 6 3 4 11 0x8d7760767fb4fc2f891b9deefd4c56aa25f8b498f6e46a505ba2cfe9ad3a5c21dc4412fa5f99c6747153762d769520fcbf7930d9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x1000000400a1000400400000000000000000000, 0x200000000000000000010018001e400180800100000000000000000) :=
  ⟨k 4 7 4 5 13 0x4edf3c2ea607dce1606ad7e678ec6cb6a7ccd3630e71b6c78fdb0720df4fac469a7df69de3cf1a8d94b6bf39bfd153d5a83d1fed7aeb2a5ced0ae953fa0e62cd19275e1cd5b1e0debec15711b60abad3acb1e3ba4694ffd9f4de9074355e5bbe88a9b56c92a18d56152cf739d61b30ef8b62b81a8fdb2441ffa0efd06c9f599532bc7f9c4980e6191dff57a4f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x40000400a1001400400000000000000000000, 0x200000000000000010010018001e400080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x41b677da6314d3322e89fabbce91fe46d495a44db6ffacad76a6034fb927d6bb1641dda7370ed43478043db248778ae9995609ea2bf56e8f93c3860b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x100040000400a1000400400000000000000000000, 0x200000000000000010010018001e401080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xb5e4c2d4e982cdd207bd0e87855c2d7cba78b62da915f2409a94c16fc5f4d0689711a55ba4ce09eaf8bd268b536b04ad2709fa73b6e6c5633da292d268c06095a5c7770a17f17d3a674a53dcef456fbb5be76fdcef447de2b84fd3e5b090acb331d2b49b53c0dc2da47bec41594f4394455c2f80bf8be9b29de1fd1ef9561926093652bf8bd2649b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x40000400a1000400400000000000000000000, 0x200000000000001010010018001e401080000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xd5b67d2d4c9276f85c6a6c424c5685e55a3ea827c94f618d4cb3a541565b8d62e2bfe799dae2fd7e6c7c5e2b58bab46d77cda74b9bf396761b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x400a1000500400000000000000000000, 0x200000000000000010410018001e400080000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x6ac953e870c4ca284d5c082cf873792d16fb4fe12d62b0dcb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x401a1000400400000000000000000000, 0x200000000000000010410018001e400180000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x39a6dd8eca57e6d5aeacecf20d366c7e9b71ad934c4e964b8cb1f8685b2d7ce17799cd7eab4810ce12cdf9d777c2ad6ae89a3ab7b7fb53e9ad365b4ddabb130f7a4d63b7f6d33b6623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x400a1000400404000000000000000000, 0x200000000000000010410018011e400180000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1c36c3e4755a74bcee8d8b44f0d219938b65b67b2d62e368f72db0ce3285eed1eec7a12d361c4d89af48669402e36b178dac5c7769b4568afdab36feac4e9990cc6d29f0c31719a6e4391ed3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x400a1000400400000000000000000000, 0x200000000000000010410018011e400180004000000000000000000) :=
  ⟨k 4 7 4 4 12 0x46493bb5d8beb365a54e9633acce863656ab1a5097254ce916b90762bbcd8a9ed11ad7fe32d8af69f8fa6b17b5af5ecf2a674d192e468be6854c979bd1af5c2943b98db302dbb2c57631db4781d5ed355a84236984332586f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x84001a1000400400000000000000000000, 0x20000000000000000000001c001e400080000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x85ba3c2d171068cd6ae235acacd234fa21d15a319a5f9a8c66b37b1c3dc41932c913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x4001a1000400400000000000000000000, 0x20000000000000000000081c001e400080000000000000000000000) :=
  ⟨k 4 7 2 5 16 0x296ab7ce0f21e1b1f2bab7f51f223367076cc23cd32f4de888601992d539a6ef28d10cd9608adc1692e1f0dd48ace799cec18e1b1e184a8f5c3a206795e266f0651fd5f25f284add8689b739a5b6c6c39668960a5c44d67582416cb3eb75a44c93a14cbfe8c84499afdf4f2cd96ef11b4d04c69b0ce6885a9aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x10000040004000a1000400400000000000000000000, 0x20000000000000000000001c011e400080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2c8d724ae5a98937cc5ff5da9abf5eeff8fd33f13aedead42cb364d9681e94c229c3addd89b6d36a40cf46998632d454bfac28a8a9ab7868b2dd068d351a2cb73afc78e27a9b2dd1b01af05ddf44eb435cabab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x40004000a1000400400000000000000000000, 0x20000000000010000000001c011e400080000000000000000000000) :=
  ⟨k 4 7 3 5 16 0xb2597e634c77cbf762c736dbebce3ddd1afcc19a304f56941c9277b92c13257e77b42b85033d1b27abfa6f904e27fc689eaf49ad3b0eed7aeebf324b5049fedc0fd86d1fde0917fad18f2ae2be526ed4514de96d3699327d76a6ada6606cb375bb4dca64fa62d069918659261b3da62352ba0dd0e8f7d8b24dae756e9fa8f9e2d82781b5a7691ac76f0dc0e8be5a635a3ea0674b4b69f526b513610edb97058d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x1004000a1000400400000000000000000000, 0x20000000000000000040001c011e400080000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x55b0a04fa80680d9aeb469f2da59be9e76cc6e6d362b363da4c789b1af2c82db2412895a9148aec363953a908dceeb0f46cb2b409da408d961e8fd697029d5c14b301b4a04d3fd715bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x10000004000a1000400400000000000000000000, 0x20000000000000000041001c011e400080000000000000000000000) :=
  ⟨k 4 5 2 5 10 0xada597dab7d1347dcea72b56f56013e9ab4b0d2dfa6d868afc7f788de9bd7c14d62360a59973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x4000a1000400400040000000000000000, 0x20000000000000010041001c011e400080000000000000000000000) :=
  ⟨k 4 4 2 4 8 0x366c388d6caffbd132035e958bbd04173⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x4000a1000400410000000000000000000, 0x20000000000000010041001c011e400080000040000000000000000) :=
  ⟨k 4 7 4 5 11 0x6ff25b8a957c556a0bcb3da69b4ce3961907673d5dd047c9a27398a219b0698ed1cb1c094b44640698573b6bb02d11d2ed772d27ab69f33b2d61c139cad72dac7da643d9a0ce33c9bec207863020a55bee6c6ec619d7f5da56b908640d5aeb5913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x1000000000004000a1000400400000000000000000000, 0x20000000000000010041001c011e400080010040000000000000000) :=
  ⟨k 4 7 2 5 10 0x31ac1687337ed18fa2013d53231f47abb9a2fb41cad655b24b9f568b58e416b1a4b1604e92f79d757b37ab8f25bcd68c936cb7eff1a5ce9426e81ef240264932fb90acafa98d3e5814ab435fa998d26757a4fc680d17de061af15f73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x4000a1000400400000000000000000000, 0x20000000001000010041001c011e400080010040000000000000000) :=
  ⟨k 4 6 3 5 10 0x64cdffceaeca14600496fa34488eae39eaf40d305bd4f1bd597305b44bce8d75afb4ada07e8c09ea9d58ffab81b036f3e49bb3c037ef79bb5f49d2985afe342bf60d310d93762bbadf73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x4000001a1000400400000000000000000000, 0x20000000000000000000005c001e400080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x52dea43c66bd379b147cfa54785fd725bb49674b689478d3b642db661e95d2daed0c2d4f0bb2e8df2229cd605e2f68fba03e408d83d67aa8b65f057d0a639fb175cd664d33f7e6d1228de6a9f698d0526370f8a2d361813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x1a1000400400000000000000000000, 0x20000000000000000004005c001e400080000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1ab468b5ff68d7b8f82d5a7c9c2e4953e2eacfae898cd9bff3d5de895d7747f65e99d1825eb2a83e24ef1e50c326951f0fd6db30660b6582b6bb60b669b5685f8d7a3cd5ae1bc354bc845cb3a981629faf6c1bdabf4bada2ea01ef1e7345fd3e1a2368969cb3cae534ab4fc34816b4d08d20798d460cc323bd21fdf7d46f9faf2c52cd3979cdd1d163358597d088f967536a32683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x40000100a1000400400000000000000000000, 0x20000000000000000000005c011e400080000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x2d20b5162b0668a39adb5b775c0e856334ab8afd38ffe4d331a723454cbb3c6eaa78136054ba7a150a29f435b855f562ac01bd6d026b5a32674bc77650d9af275bdf6e2621dd61dd2ae28bd4b34a31461f5629ea2649d6bc690e8bbcee215ba62b902aceb3a74a0dd686b80d600de956b22d47c96a5307b5572ce80dc0dad31af7b6abb7196c781207320facd1eedf7c39e9322feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x400100a1000400400000000000000000000, 0x20000000000000000040005c011e400080000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xb2ee3662c0ee56a24e4cc64e4cb6f44caf2cfadc4c146ab6f152351c5fa71be863ae99cb2c326689d309ac0c48c69c244b4502835fa6f57e29afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x100a1000400400000000000000000000, 0x20000000000000000040405c011e400080000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xb3201841fe4e93359bed6a9d960ae47fa91f15c5da91e41ffaf93236fff745ac06d8e15bfd254cb2043a7b491d5d1069866dbb541a76cc474905a74a53123e2fd64131f9e2d1cd17919d11499db3225288bbd13aceb8cdfc9f3adafdcb364ce06a8c8804d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x400200a1000400400000000000000000000, 0x20000000000000000000005d011e400080000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x161d7cc565b58e34cc6e1016daa8c89f50f17c1861b5f6a8e1faaa6835a62fd5229e400d4a1f0c9a17022ce69cd2ac46a53948d2898d75b436ad32beb68d639d3ef678c9db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x402000a1000400400000000000000000000, 0x20000000000000000000005f011e400080000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x46d31b7d869e276a835ce6c5029c7c234e898ad15a2b729c6deaea99cd1e3f325a6f89b41ad36da046b6ce63d18873eb8da442ac390a3bde863ccef9c4674fd2ecebcc9c2613c0e981b42c8b01a735e8c741a3650afd588d2ab7f9ed0a76cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x400000a1000400400000000000000000000, 0x20000000000000000000007f011e400080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1f247f1faa4b65bdc7d16d9ed39a15b1486465e31c250b22d13e41afa9dc75d6c56fb5f6a9c1244f098d1176c65a597dbc785308459332222bed5ad59f5f0b5aa5c6b9afc6a377f061a64499291e20ebb2224dcd4eb6dbb5d5a8ce981375b778cd61fae06b66d77e1ad1cf56b49422c6ba9964475e392aebd56e8f8a46f8eeb443bd129623528ecce9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x4000000a1000400400000000000000000000, 0x20000000000000000000405d011e400080000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x5375f4823419fedf1a732763d22c89a3fa9b011a0ccb3600b1a7c37e903483f91bbcc4b74bd662b1a7236468e6ed316419d5917c58e78e4c357629deb8bea4e42b9974c833eacb99640f326cd5bdfb98eac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0xa1000400400000000000000000000, 0x20000000000000000004405d011e400080000000000000000000000) :=
  ⟨k 4 7 5 4 14 0x9265272b5025f4164b3a5f2b63356fbfdf1783d26e593a67b54644eaf18a137ebcb9d2f8d92d2b4cf77eaf4ab4c46a481ae3b42980dea156dceacf6f5eb50b4abd1967368e68bf4834ebbb91baf8a702471664c16bf7c4da1d7ef71b15be4ec3ab7f90c9a531fc90242c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x4000400000a1001408000000000000000000000, 0x200000000000000000000008001e400080400000000000000000000) :=
  ⟨k 4 5 3 4 6 0x2685f0b4181f567901a3851e60c10699cd0ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x420000a1001408000000000000000000000, 0x200000000000000040000008001e400080400000000000000000000) :=
  ⟨k 4 4 2 4 7 0x3769e72f9c956d6986d1cf516b8bc44b392⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x1400000a1001408000000000000000000000, 0x200000000000000040000208001e400080400000000000000000000) :=
  ⟨k 4 5 2 4 9 0x63179514deaed5bb473729a3239be98ce870a479af0aeb5ecbb17ca6e59eab5e024b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x400000a1001408000000000000000000000, 0x200000000000000040010208001e400080400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x4640a5859614dcb325c2776ed71a2d7aa157c37c929a4b4b458a2af4587bd306d58178d02a3d374cd5fcc4960391ee41dbe4645292afe965afe4dcca66929809d33ee7eb653017967c356a439e024b3a61dd22f85fc5abc05325f7259a0c62923fd1e9bf1eea03eaf56cfe605317ea877c161ba67dc2aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x400a1001408000000000000000000000, 0x200000000000000000004008001e400080400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5209e2e1784b3f5bc79174eb00e2b85c1a382e6c5603add64779003504c2b55e6e17f8ee6c95a89ff6ba26a8951c20fa0e09f6d42d541c948d8feb628ef02e16f88064dd3799a6099af22536e9aafeb669ad31acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0xa1001408000000000000000000000, 0x20000000000000000000400c001e400080400000000000000000000) :=
  ⟨k 4 6 3 5 10 0x106a28d719418884a5e85eaeedb8d94e822c96ebbb69925a0d66bad50936b346907e9f1b588cebac7cedda84e57d18578bb7e9f06e9f21be8174dcab42c06aab5436bbb345a92d0e04dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x400a1003400000000000000000000000, 0x200000000000000000000008001e400088400000000000000000000) :=
  ⟨k 4 6 2 5 12 0x3146301ed5a769a94a7d14f32db3df873b7c7eb7831eb25b5298e05c33ada6096381386906d06a91d456839dac403b6ec7769aa529b5a0d780ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0xa1003400000000000000000000000, 0x20000000000000000000000c001e400088400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1b30a15e962c6f6ad1409966e3fe4fcbadf2619caff902c094cd072b50f69a2f1b588c97461d97429f3ced2045b4d3e45cdc2be18e7713f2b4ccabe55a1603558ae0256b57cafc6a664bb94de29ad48dcb2daa7c2da2e4e0f1e886b459501a1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0xa1801400800000000000000000000, 0x200000000000000000000008001e402088400000000000000000000) :=
  ⟨k 4 7 2 5 11 0x92200ee40934c0e068d603c0d21833ea2e4582a5403ea18ed0b257582f922ceb6b510c6bd9a5364914ef3e017595a8180fa995d0db7fe9f0adfac46363a2ad0384306d35a76ff033c294a16f402c6aab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0xa1801400000000000000000000000, 0x200000000000000000000008001e402088c00000000000000000000) :=
  ⟨k 4 7 3 4 15 0x3945857baf72cf79c01c83de72b2af8bc4af26ec7d250789370260c01a2cf192fcc8eb6f11370665790f544bc0f159f5b3df7824d13032ac060810c9f51d6cf3b69bc0caf8a45f1d56bb45b801ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x200000a1001400000000000000000000000, 0x200000000000000000000008001ec02088400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2f235f36d5e1ffe57c1e8a3d96f369bc8e6d0bee517c7e6d43e8fab06f24b7d26301a16aa357903a17959241f11ce9f0ce6d37cbf2bcb213a7e5a1b79967a3b5a55f56ecff287e1a4591d116ff95ae431af8614fd2874565e2e16d16432480e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0xa1001400001000000000000000000, 0x200000000000000000002008001ec02088400000000000000000000) :=
  ⟨k 4 7 3 5 12 0xaf1f237ce090d19adb1a97cb4b4abf07582dd3ce8878af558fd96edc3efb9f9a74a4d5d3321d0dd5a47a6603eac16b5537965174980a429c68f633ac1f1cf0548bfa7956b3c925995e8b2a1add3d0fc555091a10f33ba73af9001f5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0xa1001400000000000000000000000, 0x200000000000000000002008001ec02088401000000000000000000) :=
  ⟨k 4 6 4 4 12 0x2726952e168570af1baa9e7475d96609c1f8ca7596053eae79795ae1dd2afc2c174ccf20c96745cad9203b9638dd8fb5d0aab44d5e05cad7245a87956e092b44e6da3cb2ab1a067c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x4000400000a1000408200000000000000000000, 0x200000000000000000000008001e401080400000000000000000000) :=
  ⟨k 4 6 3 4 11 0xf1a67bceb377e6d01c486a598d770fc582352df7681f078b80117e91f34ceb635b8bfa70b5af3a4a6bbf27ea6fccc98d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x400000a1000408200000000000000000000, 0x200000000000000040000008001e401080400000000000000000000) :=
  ⟨k 4 7 3 5 15 0x7377229d2e3fe9b0fb3b7c8f32d4c9f1f5d48c9d518f1a87b5da0a67b78bf1baa27b7ad5cee69ff0a5810ab814cfb9b6487f19ea29783d60b51916ca5ecff879300bee72fe6cd72618755fade3ca8e6e0ec2ec8a523a678d5f2a35e33a19ed43d51e54808279e7c297a55aec7715aaa671835f53d5b99527cb4475ec96b7e679262973cf0d526624603cdb49a4e97540311cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x400000a1040400200000000000000000000, 0x200000000000000000000008001e401088400000000000000000000) :=
  ⟨k 4 6 2 5 12 0x6bb17da9dfa0d68bef3f0c06b5fc06b6c91762b9620f4b3dad5e3413dce9bead06e04914322dd317d3709b2cd077dd8be8e35d9053f5bd92a669a5b9add2d9579158972ad5780d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x4400000a1000400200000000000000000000, 0x200000000000000000000008001e441088400000000000000000000) :=
  ⟨k 4 6 2 5 10 0x34ebd37b1bc723d68a73c91f5b66bb19e48fefc01b43a6f15f178d851034d32833a17cb4f84cf570fbadd402557e36c78d23fe1f4de2b9180c96937d525b8ce5982858d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x600000a1000400200000000000000000000, 0x200000000000000000040008001e441088400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3da25d9729a92d68932fa1093a7c365f0ecd9433c305a4ccd6f1c49d8e46a863c0b5410018644666972a2e2b5534cb7a4e3394d332aefcdd5d4488ce2b756ca31cf02533e2e9203656da7c61c3ea70b4c9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x400000a1000400200000000000000000000, 0x200000000000000000042008001e441088400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x44d1da14e26e9efc060bf11481b9da9d58abc1fab494d74f3e03a635154335bc96ae2fa8b4f1b7ddc0d80f690b35a34834f1dbc59a7154b2af7349a67470a71923ed572ccc8aa43db2e634cf534cd1dab01fadfaf958d2fba99d059d418d6970f6d13e99cb029c2fad127eb5d439b96558e63225dcf06956175d99d50f8b04a97a69be3e5e78d37c2c1347befb16031a45723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x200100a1000400200000000000000000000, 0x200000000000000000004008001e401080400000000000000000000) :=
  ⟨k 4 7 2 4 14 0x168009bb349803bce9170cdb758d36cc1f5ddaa7c588e19be6bb65d8d9f014e2b1b8d1879b4687b6869166286b0d2a4312860b76b29b71f98961bd5269cd26dce9d2e2b092fc47ce4657dd1b0b24f29b2f0baa1a8db2a76e683a2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x100a1000408200000000000000000000, 0x200000000000000000006008001e401080400000000000000000000) :=
  ⟨k 4 6 2 4 9 0xa5a4a1fca99ae44f15ec7926737a805d0e7b64ba1c4b9a789aa43f9017e1a27d530c8b01ba7f100da5ca724e13d5f0faa5e499e719d0c47436551dbe49e53b4d0c4f0123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x100a1000400220000000000000000000, 0x200000000000000000006008001e401088400000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2dba0dc0ba1d57cbfdb632fd109e39d50f113c18dcd86c404d7874a04e39d04f01b5e64d6b1c1845f2406839daa41ce33f1f27a9c7260d311a649867a3f654f7668f14027b0a38e63a6c41ca9f472af56e5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x100a1000400200000000000000000000, 0x200000000000000000006008001e401088420000000000000000000) :=
  ⟨k 4 7 4 5 10 0x75d352a1d04faa9a7d92ad1609174b85356873b9d776874cc1926dc41c2469a36128ccf6c12468cd78f551a743a66cbeb702972bd9a7469d293a182da4a0ce994e49b731bbc5d809785a2f2bc24ea029ed9126dcec623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x8000a1010400200000000000000000000, 0x200000000000000000004009001e401080400000000000000000000) :=
  ⟨k 4 4 2 4 5 0x2b4af15b37e0de383312d1e4b109d4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x4008000a1000400200000000000000000000, 0x200000000000000000004009001e411080400000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1e6bb6974a1d31f7bd539d0cd327e582586d9066337861fcb4681160d35a113163b5869934fcd0cbe2d4fcb39a0753ef7a07e1833926396ce1f49de6599e7c73b669cad5ae2dc76f91736cb1c6980b2f93e4c20b0da7b5860c41d33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x208000a1000400200000000000000000000, 0x200000000000000000044009001e411080400000000000000000000) :=
  ⟨k 4 5 3 5 9 0x1d744b99001a729b5e2965eaa0c1ea434df1f316944074e1b2cb7f1b25c6f2650eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x8000a1000408200000000000000000000, 0x200000000000000000046009001e411080400000000000000000000) :=
  ⟨k 4 7 3 4 10 0x24a5096e3e523260b69ba972224cdfd36cbfa6c3e1b2c94933069bc91a990d8034657ae4b993f2de6faa964905a3df52dfbcb385b0fd72afc34ccd72281c2c1494345362d203d724c6b6daa4b3f1384fdeab94a900683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x8000a1000400200000000000000000000, 0x200000000000000000046009001e411088400000000000000000000) :=
  ⟨k 4 6 4 5 10 0xd3736498364be5775a74a1953e1bad050f55a976a85a64c96d9f546348b756664ccf6e5783e7363e1973b5b473a0cb6616a97432e619d124caeabe47ded6d317324f87eab5cc133a1916a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x80000000a1000420200000000000000000000, 0x200000000000000000004089001e401080400000000000000000000) :=
  ⟨k 4 7 2 5 12 0x393352b712871ad16d974eb76b059cd33a0ed3a6753ed6233e00e33ebe4d4b9ad95a55c11cdaa7b42cb4bf394df2d3e1a649f702682599c5259c2b736a6258eda3f803badd2ea29a92984b620ed40a72e51c6baac26e9d469f78acb696d2bda172dc0c88b717dcb3bacb6dd0b9ced96e14c531350bb1993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0xa1000428200000000000000000000, 0x200000000000000000804089001e401080400000000000000000000) :=
  ⟨k 4 5 2 5 11 0x313d91a6add6f530da271a75b43446c5dc74fba97d5b34dc6973c9b8dc2de6917d3447e5d5193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0xa1000420200000000000000000000, 0x200000000000000000804089001e401088400000000000000000000) :=
  ⟨k 4 7 4 5 13 0x3abd21e4c2491e2601e694b910d674f1b475ca97c6637d57434a9ef9db633274b656d0e0f3512ef7e82ce9a7cafe4352b4e8cca724c728ded3a3966dc8ac12004bb2c4ef7b140ccd2959d2d686d42cc9d8c46ebd955f21a067d485326c422f93e34181fb3da37b049cd300cd79f268f85e3a74ac46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x1000000000a1000400200000000000000000000, 0x200000000000000000004089001e4010a0400000000000000000000) :=
  ⟨k 4 7 4 4 12 0xb8ed06bd12348019d26c1d1d669ab476e08e142c19cd6d91a25751092c95119a895b03870b1d0b9acb3c7a8856a8e89d657c30676b6805744eb86eaa33a62596426c8f5649099c59436e08e3365f3afed3163b70f26316d40c4932041fe3f984dd2d06592e1af1c98a342c060904e06cd8a344f3566a3b4e99d50c56c0d106e3b4cf84c3e1eaf8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x80000000000a1000400200000000000000000000, 0x200000000000000010004089001e4010a0400000000000000000000) :=
  ⟨k 4 7 4 5 10 0x233273c9d329a37e489f865344faa2adb96b4a8696b51b9e4051f8b11bad3223784817f17e7412cf680e4715d2c83daeccd6d2d4bc1823e1a8f937910635998dfdd4324cd1519f0ca6d951d961fdfe28d6bf85c6db274eab31b8bdb8ca4e56831884689624154352301973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0xa1000400200000000000000000000, 0x200000000000000810004089001e4010a0400000000000000000000) :=
  ⟨k 4 6 4 4 10 0x12b41b9905bf6d1bcc955a2e8d51c4df9b7191989f5515c8fd62f13eaa18a9267378ea73cc57436e08cc6d775af365565ce92cc756e41e7584603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x20008400a1000408000000000000000000000, 0x200000000000000000000008001e401080600000000000000000000) :=
  ⟨k 4 6 2 4 9 0x171db0ecd37c90ec3215ca6b364e922598ed6dfa6c02b2708509694fd6a9f4f2e4730489fadc6b55cb9af55a65580⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x20008000a1000408000000000000000000000, 0x20000000000000000000000c001e401080600000000000000000000) :=
  ⟨k 4 7 3 5 19 0x4b6cf95a78674ffa225eefb6a1c36a1cd9aae9fc4c59d3edadb76bf1f35d06f1fd42ad8bedb80b9a7ea748cb74bea513fae6b3dbb5fcae3ae535fe88ba04c1171ddae16fdedb4ab04cde74a56ae69ed586eb337f93ac9d76a41ca6a1a3c9ae44e5334c99bdc869f1723598d5cc937b906d6074e078c4bb5ea04d65bafb9855e9e8bc5b168aa5c41d73220c07bb44fd3c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x1008000a1000408000000080000000000000, 0x200000000000000000200008001e401080600000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1aba7c1d574f518ae3258d58ed94cc3ecd8eb1e98ee3af7bf056b8d23a534b1663399b8b67b92785a9325a23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x8400a1000408000000080000000000000, 0x200000000000000000210008001e401080600000000000000000000) :=
  ⟨k 4 6 3 5 9 0x16a2becf161235bc5e2c1c0d57897bac9d0dcef7bb86d97238958ed49ae54b98fc9997d52f0106046cf12476ac94afb2edb29da62494d96cd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x8000a1000408000000080000000000000, 0x20000000000000000021000c001e401080600000000000000000000) :=
  ⟨k 4 7 5 4 11 0x33b74be2618ac59245bde5a84b4a7c36483d928fcc7bb1559c5c1347360d13d2fb6e0fd79f14d6490db678178ae483f5d3c4be5b65e9bf1f89bef034becd37e3fb6e9789b21ae44988808e86cb196c15f197af4bf2febe53ee497e65953ae6492998765d0d1af35e6407aaa0473950880f8bcc834cf196096cf9a00b4a3f1933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x4008000a1000408000010000000000000000, 0x200000000000000000200008001e401080600000080000000000000) :=
  ⟨k 4 5 2 5 8 0xf33dd96f1c7fb0766fc147a5b2dad8ac0fa1451e8db367bf056fb8d6ca690a27e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x40008000a1000408000010000000000000000, 0x200000000000000000240008001e401080600000080000000000000) :=
  ⟨k 4 6 2 4 10 0x78d1db2996f3a699fbc968d78ba1467565c298dfacafa5a6d6ace8258edb58074ccd969a7cb98cb5926a4eabaeebcd666b952603b0ec56d769ad36c764eaf85fbfd68aa5d68e9d33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x408000a1000408000010000000000000000, 0x200000000000000000640008001e401080600000080000000000000) :=
  ⟨k 4 6 2 4 11 0x4af05199b9be16985312eaf27237930e8640a781b4a26d65acce956bc7deae9fc6f73aaadba5ea853c78ce9274d3b2dd3d5749f19e4e9f5a5d33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x8000a1000408000010000000000000000, 0x200000000000000000644008001e401080600000080000000000000) :=
  ⟨k 4 7 2 5 13 0x3d7ef84e80f324a7c56e2601cde1ed6d31a30e069d0f74a7964b54b9b7f21aecb05ac0c92356f4a6d70da34ecb1da2dfcb39a0331a0b5498d60ed6c5b2d5ee0b78431ab462b6194aa4c16ca6f4b14f9fe36ce9fe36b12e18586799aa70d96a5207e2ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x100000000008000a1000408000000000400000000000, 0x200000000000000000200008001e401080600010080000000000000) :=
  ⟨k 4 6 2 4 12 0x4b6cfb0e9f18b05afc12f56d1363ad5656bb20443b5294d86499d9227f4547e7964599c4b0ac89674f1fb2973cd9fd6094a587e3955f920c94aa17e81cfafd499c8d5be972f22d6bca63a643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x8000a1000408000000000400000000000, 0x200000000001000000200008001e401080600010080000000000000) :=
  ⟨k 4 7 3 5 14 0x3c6cdf4a8772e96b69b73043dcb17b9d5c0c4341de5888955ad35da65eefa4343961baaf33cc227b4df379b6dc8d239d3bc993dcd5645b50c6f53cbd6d23ad3b22af63d1e29759ea40ef835c67ab8a76a0ef5e6568437c99d65cf1a4cf1a64ca9ced2a5febe7e5824c6a9f0cd1bedb3d16cf9a1af3244e13cc0e7d761d21fc72abda81a2b1f378b1d69904b15a439b2872a8e755f8db2ca9c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x800000008000a1000408000000000000000000000, 0x200000000000000000200008001e401080600010080400000000000) :=
  ⟨k 4 7 3 5 12 0xaf4c7ea50cd38e57beb1e99b90d0af5db51ccd1afb66c9d1196e1e39b544d2fc1e43bf16999ae941ff98e2ae07fb5986c31ee09afccceb3cd842bc0c1e246863bb2e146bee45595304e2854528c8fb93d1bde9e43de2ca98a5291c69ac7802af8a06d35f894d1c2e24c92ba0b330ca98b74afe0d374be281ef314be60faa87c628f4b6ca9c599ed3228b7e997fa81e8cf9e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x8000a1000408000000000000000000000, 0x200000000000008000200008001e401080600010080400000000000) :=
  ⟨k 4 7 3 4 12 0xc1a1931dbd4e54ac71c8bf146bc3279e2d8cee53dd054cab31e9534fb13dcab99a2d29e95345f245a4f97e4d937cb0ef50a99b334dd2799630af1367b931e5376d7ca9321a0d23c47992380e928b7ebd3fcbc58e783dcc50274f25202dbb0da2dd3ce6d278b0bd9ed16d9f331ef538e26d6381290d9d441873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x1a1000428000000000000000000000, 0x200000000000000000000088001e401080600000000000000000000) :=
  ⟨k 4 7 4 5 12 0x8951a07e293bd04b1a85a82cba982515e9bd0ded5e2af14f478205e2bd31f82d74a0d11f8d47c259ba416cb751bd3472911639488818176ba7b9a15c97f57bc2b45842fd68a6db65cccf9c47852cd132c81993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x1000000001a1000408000000000000000000000, 0x200000000000000000000088001e4010a0600000000000000000000) :=
  ⟨k 4 7 2 4 10 0x112b7a345df283a98002d56ab6a1ce9e72839dee724c53810b3261370f95c26fd5ae332c81eaa49d0d576bb9b6d6dbccd07d6d217ecc1689cf324cb2200ed4f9aaf8a871943f73b3e8d6d7d2042c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x1a1000408000000000000000000000, 0x200000000000000010000088001e4010a0600000000000000000000) :=
  ⟨k 4 7 4 4 14 0x74b2b55b761bdfc8c88c3aad6689fa9badc563a93860ed1a08ecbc44fd5da8078be25bf7026c042cc9aad20e9910b04c8831da6461559cd912df486b84a1ec952755c36e37ed42c0625da4c6bd731a85ad31a5b74d8c40305b2311b2db3e9ba918fe54a25c652be061ae40e64e07f1b5405bad9f54c3118ad9045db8c2332785ba5f3e7a1f9b50664d96a5e0425e295ff435baa1c47e4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x1000000400a1000408000000000000000000000, 0x200000000000000000000088011e401080600000000000000000000) :=
  ⟨k 4 7 4 5 13 0x214cec9b1b2546a52c697ab60ef475b227fb4568710bc4dd76988ccebb6129e53855e0a58a9bb9697e97afa7dce66e9fd450f5430acf69a6853ad90fcb315f58ed54371bdde49e6c0a1baa8cc6eb7348ee443f0aa678dda063b1c560c535f0c44f6487a5b28a8215d8c39c5b6746caa3c1aae9eaa5ce3992f1022455bee11f13478489eee116d06fb546d8aa734e67e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x1400a1000408000000000000000000000, 0x200000000000000010000088011e401080600000000000000000000) :=
  ⟨k 4 7 2 5 11 0x1952fb1e4c20bf122c75b152f3a0901216a5f2a301227bafd334bd5befaaa58109717d9e6f55fc725a0d0a7593a96491efcd70df2056e992c4b748d655a649be4348b70aa455b3dae992d19f0d8bcab55a279127f50c64344993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x400a1000508000000000000000000000, 0x200000000000000010000098011e401080600000000000000000000) :=
  ⟨k 4 6 3 5 11 0xad2231d46e90d70934c3561fe5b81f8ad7361a5985761d4affdd8e2b57be90d725ba65bc50de04a59174531939a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x1000400a1000408000000000000000000000, 0x200000000000000010000098011e401180600000000000000000000) :=
  ⟨k 4 6 2 5 11 0x169b3cc2f2d3d4c957bc5e990ad2e7317cd2f75cfd3d486a5a5e33a18edc2f205f24f1b6d992abeead340a4f974a8e6791aae9fa0472ce3988ad44c6bccebaf5d292935d7223d2e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x40400a1000408000000000000000000000, 0x200000000000000010010098011e401180600000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1eb6993d37312ce16c56a34c28d3043be1a614b21aad4bdcb41b4dfd4a7352af15f4dcb695fc35bc73527b366ac23316c739a61fd31cd5fde536b74a78b5c8c6cb5aa47258a8d6b4e9246b68361ee5f82b7f9ecd966298ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x400a1000418000000000000000000000, 0x200000000000000010010498011e401180600000000000000000000) :=
  ⟨k 4 3 2 4 5 0xeba35a4f722a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x40000400a1000408000000000000000000000, 0x200000000000000010010498011e401190600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x19913cd14fc244b1c0a4b65a9b529ced1ac23629670a274a5a4c25303617f14275d1ef90de6675d24d856992ae59ad3a520e8b60ee43b21eeb1ec82f20a52cec364b67d87ee742b5dda6e75dfedc6a8dbbf98e5a799b0dd9329e82456ff781b360d6f8691dab2cc949917c6396b98db0dc8e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x400a1000408000000000000000000000, 0x200000000000000010410498011e401190600000000000000000000) :=
  ⟨k 4 7 3 4 12 0x294c99931aa5b90ad4610de9e6d8bc8fb3586d5b2e9f59b2910b6f8f5a7b8dee703c491e86f4ce90b48ebdfb6c2ddae43d2dabfad14251a624f42219915bd65194cc792761d2381496636c3fa7a16f4edbbaab5c86646af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x400000a100040c000000000000000000000, 0x20000000000000000000008c011e401080600000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1a973d368ed5acc9b54659389b2650dd34afc7ac5269ba57e58f7225837c9d247a897ea058a589abee78f51849e874ce15a9a1d714ad46586b36ce595198e46993af3464e0497ab488c9d5fb68a7a9b572990b5e1706677e00d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0xa100040c000000000000000000000, 0x20000000000000000000408c011e401080600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7c81ff91064cb220b25592d93ad70489d6883153170b8342e76ad2d2059ed3ee64d06d40305bc26f55f531c96b37f34c0a702d20069ba402520f16ac19aa1a967b62ffee49d9b85a46b40324d51f9aab5e45880ac4b8cfe4eb654291ece93a3168313e17b2a344eb65523603e68724835adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x400000a1000408010000000000000000000, 0x20000000000000000000008c011e401084600000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf6c67bbcb31365973da806965953f70b24cf940e1b53275f100f25ad48cc64346ba0b1b65e8d93b5624c3d5aa796eab290ae14071985aa5e82ae47c351659ad7925593dcb0074fa99edb2949d741a2cb3a9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0xa1000408010000000000000000000, 0x20000000000000000000408c011e401084600000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1964bc34392fda57a542d326034a04da3b9ff92ced75dd96f2741f5006239481c0ff5e5bb781e4725fe70f93b560a57b98af86f3709a152ceb3273394ea1c920dd5469892c6b4ab9ec993dab3a1902b618970b648071a40d31a3fb19db372f26193b9e27fb9328615ea71bca930b325edbbfcc66a3a1b96cb51659d0b4ecb71007b518e13275352ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x2000000a1000408000800000000000000000, 0x20000000000000000000008c011e401084610000000000000000000) :=
  ⟨k 4 6 2 5 10 0xf69edf26442785e4b74acf59ad592db3c16b57f4dd68d2cf1255ad5856437ca1ce6e27cf6dbff89e4c4b45daabd2086cb6d394c16c8da8afba7f91a7e397ffc67dcee6adee94389724dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x40000000a1000408000800000000000000000, 0x20000000000000000002008c011e401084610000000000000000000) :=
  ⟨k 4 7 3 4 11 0x72f926698fd4b0da45e43a64a44d5da6c791145091a6794d145749c26ccd3e6fc1edcb352f572b91603acb3292a4c4597aa1b649e7780b7d95a64927064823f2ca6e598d6a14937f145be5584d7e45773a67c34c8b5f154357080fb69d396643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0xa1000408000800000000000000000, 0x20000000000000000042008c011e401084610000000000000000000) :=
  ⟨k 4 7 3 4 10 0x99f4a5fe4454b2201fad979910e5ead15b61f65d2df869bd498ec2685e541cc5aedb439bb0ed9e942a0e65342ff6c668b25da2a42f573b871f345ca4c774cfb990f76f09b94c968f0a673f4e9ed5a82c98fbf0680c6a061c96643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0xa1000408000000000400000000000, 0x20000000000000000000008c011e401084610800000000000000000) :=
  ⟨k 4 7 4 5 10 0x1f9524cfd7a46bd522ca6a5076f9156d5c2d09a69bca2d7c6e8b07da42cc990d56a00bdf344c6c3e3590eb2f7b2d9a1a7e840d4bb2d164e8774a1fd4af7afac93a5e89f910d54af9e7de44b2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0xa1000408000000100000000000000, 0x20000000000000000000008c011e401084610800000400000000000) :=
  ⟨k 4 7 4 5 12 0x31ab4abb465f13be411f9f5b56bd48d252d106fd640deb45580d556f72e16fad42c56cb7acd33acd9eca7a6cc2b4db24caef9a1b9783669f8a5d977dd9a52f3486296b39a2268d9f9ac206b5a24c481be8883cbde6137d7136896bdc8c961bb5a830e6aaa7a24a69931f98f746c13ca938d497191eee502b6552d0b7db1942c694ef91a81d0df2ebacd4a5995643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0xa1000408000000000000000000000, 0x20000000000000000000008c011e401084610800100400000000000) :=
  ⟨k 4 6 3 4 10 0x46776e0c9bb67c5655f3255e2f0a62a948e28d4936871288b493f61f55afcf10a1b30f41d96740acc6f9216a0c8e35d04b30e88323d9057aaeaf5a96eb4de4a4e7423b072cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x8000a1000500000000000000000000000, 0x200000000000000000000008001e401088600000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2d55e3b0cf9993dbc75282f89463bdb3c3775bdca5af303f957be714f1aec902bbbe77e183334ca8b76396788c90e08f6c6c3e1b2c06624d55803147c3cacc9336ebf2e3712e55a2f152d2cd9e02868351933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0xa1000520000000000000000000000, 0x200000000000000000000088001e401088600000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd2ead99e6a20baca012f0cf2e99ada60f2aed2a3b192f0e0681e9517bd64367b9541e0790d824f791d0eabc40e8b6cbbaef50953660f2a9e71405f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x4000a1000500000000000000000000000, 0x200000000000000000000088001e4010a8600000000000000000000) :=
  ⟨k 4 6 3 4 10 0x233a464abfa947a2bb745ca166ab55bd7e35969332992d96741472a079ae979657c3b481757aa8536f53d51beabc2c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x400a1000500800000000000000000000, 0x2000000000000000000000c8001e4010a8600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x64897948560c1fcc43eeb0225e79a2df6ea3c523c05370ae123ee3b4b4c687bd24b826059250f55e2653d3e6cb64b14bd38618668276c16374024c52870ad8795ce540a72f1272aa08b85a1583375b87bd12b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x400a1000500000000000000000000000, 0x2000000000000000000000c8001e4010a8e00000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1a58e9b49609b1c186cd16a0cd2d7e264f2241a264f9ee550cec6e9039172e57266b9a1f6dc3d8927910de3bd4576605fe70f7593ecb729509342d870ce26bb76ad46494394f5798300f4529c872664a95da61be5745d2d10f146d0f9225f0f222daede4b6ac327342b51a24e972f8207278ede4b1ae92c52508b645a0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0xa1000500000000000000000000000, 0x2000000000000000000000cc001e4010a8600000000000000000000) :=
  ⟨k 4 7 3 4 11 0x862a73c70619049c4d43c6966ca50b1181e64ea74932fe93afc30588f8bf4f0864f4adb35413cd607b250f55a836ad4699345a2443b650ff3e1419160cc59f2d17021a8f1e8a0b519522e5e447acc6c9e8795a239e68b2a1597c0d3aff3089c12170f26ced4d126311c25517a2e570483e2d96a04bdb6bb3ea603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x400a1800404000000000000000000000, 0x200000000000000000000008001e401188600000000000000000000) :=
  ⟨k 4 7 3 5 13 0xe37ea26b0a6f8184bb5b8483ca0cda7653592064cdceaf50f29b4589cb198ab0023591d33a1aeda2e07dc581dd1924d5797872b2bf4e06044c42c8b24b278073c1a78a58b532b63dcc1ff41cf4b956246f790e7a4c8bb0d92c1c88a34974bfd10be50e15533ca6caca4c46e37793af49de519070e7d3a1ad304c1cd22db441ce9450e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0xa1800404000000000000000000000, 0x20000000000000000000000c001e401188600000000000000000000) :=
  ⟨k 4 7 2 4 13 0x5ac702e0940690a22e5322e1fb342bc552dc6eb71221c8b75924571c0672906e04c4b31aa35162be1e6cde634839d3566348f6ef2b48f455a6fc42c1990e1838178a1de49024ad5a819b335a6b70b839d10e52346a28439094b779208c19c2ea25e88eb51b95c8dcb2ca1e168edc4221933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x200000a1000406000000000000000000000, 0x200000000000000000000008001ec01188600000000000000000000) :=
  ⟨k 4 4 2 5 7 0xbdb071541d41da2b4cfb9c922b5520e4a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x200000a1000404800000000000000000000, 0x200000000000000000000008001ec0118a600000000000000000000) :=
  ⟨k 4 6 2 4 7 0x5adcbe084be2d31e89313da68b3818ac1ec689e40899077484874c298660e7b72f61e307ca06694a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x200000a1000404000000000000000000000, 0x200000000000000000000008001ec0118ae00000000000000000000) :=
  ⟨k 4 7 2 4 11 0x15cee15e5395f3b85739b632a7cb7cda6dadd9b64cc6e93f1a630715ea9558e074b070cf8c560093474b2ae7b1f2b7506655e544bd081c567b58eedc49d904874ae5c940ec68cd120a56531be325c1e872352b2bd9a9527b70d6ad76605331a89e2e6701a53e5cb2a818ad2b9683766a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x4000000a1000404001000000000000000000, 0x200000000000000000002008001ec01188600000000000000000000) :=
  ⟨k 4 6 2 5 12 0xc7aa795819deeca382549327cc39fad1f41a607e546eced6a9695fe42fac28677ba64f52ec6547512eeb04c72a6eb25635234e579223cd19206193a0334666be34874de8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0xa1000404001000000000000000000, 0x200000000000000000042008001ec01188600000000000000000000) :=
  ⟨k 4 7 2 4 17 0xa4d1d563998f44f53dcb288bdcf4e697630467b9d3a3155cf05a0b4324c9af68d4c86ae549c571a30d66c1ec48312e3355aa89e03ca6492a9a773a674a7557c4d72c13a141504b008ae7e38394c27d29d557ea05ab2544f01d33ec813b7d3a8927438c95ff54b55c2a48cca12e4b21ad78504bbd421a63edac3ee6434abd846e7543ecb51dea499466ac92c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x4000000a1000404020000000000000000000, 0x200000000000000000002008001ec01188601000000000000000000) :=
  ⟨k 4 7 3 4 11 0x4b48e2b23600c04ae54b83d1f92aa75d1657035bbbb3319e48fc535be39af4698d9180c1834d1b45f9bb6729cdf069703b180d13d27827850e7395a5cd31d6db214f07ac1765d018b3dcf641935aae8d34d864d3fa4fc00d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x80000000a1000404020000000000000000000, 0x200000000000000000042008001ec01188601000000000000000000) :=
  ⟨k 4 6 3 4 13 0x3f3404fb4248c63b5a868095e7d96ae6012bce3243bfe77b5aaf6eb0eba25262f46b0ec6192afb2396a766a42ced689ec20f222578b0a3c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0xa1000404020000000000000000000, 0x200000000000000000842008001ec01188601000000000000000000) :=
  ⟨k 4 7 4 5 12 0x265bb866861992d819c87b27b10c81993c932781320035899d649a2f81f335bad5605e2ddf16db76eb7ec2a2160cd13edff355c0a33a5bb3aca27d989386c3b1cabaeb3b5e53ae88a9d678757801677b69588bce8e090498d2743419e881c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0xa1000404000000000000000000000, 0x200000000000000000002008001ec01188621000000000000000000) :=
  ⟨k 4 6 3 4 10 0x8ba24e4f0c532366bb5ca01bb3fdaf7897be417c9d3dd9a348e0cf1fad8dbcc47f044b0a697c381fa90ff0e152a0acd33b092df38ce87e33ac76a6438154ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x1a1000420020000000000000000000, 0x200000000000000000000008001e40118c600000000000000000000) :=
  ⟨k 4 7 2 5 12 0x8bc9a3da64f0cd18564372bc81e037c5a43f7485f64be53925e763d82605c2c31544695c17f9a38d00fa5a0b69995f464341bc2c13a1c8e66c12680fa388e79b2606dd3b5b1926599d7486a3a58572ca19d7c9a3a6d9666746d691605d648fb5b6abca190de6f6311c9703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x1a1000420000000000000000000000, 0x200000000000000000000008001e40118c620000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf4df12f90c93aed607c931a0798d8270780dabcf3233afc669a0eb07cb339b660981f7b68825c19cf3b1a0dcc6d5016137c1e579d0919568b29a6eeb2cc0f02557236080c96f59e18d7593270345b7343bc137ac79a2a2c1e959e7ceab70928ab81c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x20000001a1008400020000000000000000000, 0x200000000000000000000008001e4011ac600000000000000000000) :=
  ⟨k 4 5 2 5 7 0x316da72b0201ab70034a54f011769d2a6011bd73c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x20000001a1000400020000000000000000000, 0x200000000000000000000008001e4091ac600000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2e52fa5abdf6f03c0e041e66a44ac84dce695ba98fe16dd303d9904f87ea04fe59f586fb44f666c4d9a63dba3160589f5d374f0b5c88ceb25b1dc89298eeebb59d6b9d6e8eb702e7305f0e0669249d63c6c8cfd16eb72aee9827f6f0e06d9da19f9552f1c4f62b60785e5619f1cb05d648b55b5bf5f04162375fa1afd7d9a85b59166bf5c46758f1eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x8001a1000400020000000000000000000, 0x200000000000000000200008001e4011ac600000000000000000000) :=
  ⟨k 4 6 3 5 10 0x192136394396490462d03f93a7f8a3cb32b45823596703e1ea70f83c3369b9ce64a7c99217e2af33f67cca724db32cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x1000000001a1000400020000000000000000000, 0x200000000000000000200088001e4011ac600000000000000000000) :=
  ⟨k 4 7 2 4 10 0x1cd110782a5fa8202b0c89364bb73a3c83305a81875db52a783598e6e49c646f04f002d68f2d4c3c5a7784de1833faa1d2f025e9ba7d87aeab3246569c4a5e192d5741833f533f2688c9880198d5ad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x1a1000400020100000000000000000, 0x200000000000000010200088001e4011ac600000000000000000000) :=
  ⟨k 4 7 3 5 12 0xaac571db3ec80ca6669d6fa2f6e572cd96b1764c7d90630e86d94bdd8b78edb0db7e2c170de868c342c56f1d95d8f59d4108f9295b7c8c336b50f9658ed12ccd2bc2d15a858f33c84d42ee348e94f2c4dd2c5d33cca171db275c108f0b048311a675912e1a0cc050f926465b20d3613483685f93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x1a1000400020000000000000000000, 0x200000000000000010200088001e4011ac600100000000000000000) :=
  ⟨k 4 7 3 5 10 0xc902113358fd499ac7ea416cb579e5365b8a94db22342f16e569ed9f1cb39da77f9e87e92ac159000cd1b24db255810bca639cae3c3286cb7d2bcf16813d3b36cd13b136bd795a6d900ccc985893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x1a1000402000000000000000000000, 0x200000000000000000000008001e4011ac620000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7cc1de8eb1170e3e648d94ae0dd0bc1a6d9ee55ddd1b1cccd6e8a37b350ff94e3aee6199670b70f4b4ab867cb5965b816743cf0b04c3078296582fb991624c1f2aab9b2c02cf3d436707d481e75b6517440f29b23ff65cad2b86653d0ce9e5390b0c864896b1e77321ea54f259d8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x1a1800400080000000000000000000, 0x200000000000000000000008001e4011ae620000000000000000000) :=
  ⟨k 4 7 3 4 9 0x18dcae89be75b43bcf02824d16a97cae036f9a2893cac5247c1335c59e6ab669a906e9a6c2854db224f2b21e8c6124911f04d879931accd58bb5e99e60b6bb94df931442f0bb4ee1f2a8791feced3b8791056ea04d8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x1a1000400080000000000000000000, 0x200000000000000000000008001ec011ae620000000000000000000) :=
  ⟨k 4 7 3 4 13 0x12bc36f6827598e6fa6e5392c73b2507fd2160b7f3359a7a93405ca653edd1224f876a47e8cd42b2a75a87e31060ccd257ba81ec16b96dbaf818e45e935526c5982be9d561983ca8f2758139ca1e0dcc9a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x1a1000600800000000000000000000, 0x200000000000000000000008001e4011ae6a0000000000000000000) :=
  ⟨k 4 6 4 5 10 0x53469d685fdb48b02e5399c2d87d992c334a35678560343855c3394f9e340dd96c9f37897f913d85567902ce6e5550d0134a78a348554179e7c623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x1a1000400800200000000000000000, 0x200000000000000000000008001e4013ae6a0000000000000000000) :=
  ⟨k 4 6 3 4 8 0x1d6e0d4e02a65943e4a54a9a5306b38374b88d29834658d13c372ba16b722f06e5f95d150f31dcb02bc5a8e7fd0fcac498f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x1a1000400800000000000000000000, 0x200000000000000000000008001e4013ae6a0200000000000000000) :=
  ⟨k 4 7 4 5 11 0x11ea12f813f512bd4ae70f05b50d44eea3dc19cad83e56c1fc4c0bce62b6c09fa9cbd495a3cd866b40d4d719a53b5b6302ee68f7b00cf2b127f983d8e2bd6a14f77ce60cc9648f211f8661463e5654e72a5f3bb572456a936a1264a8de94c6eb4dd2b8f1680b663549639f6e243ca1cf30584d63a16158675305cd3c645c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x1a1000400000000000000000000000, 0x200000000000000000000008001e4011aeea0000000000000000000) :=
  ⟨k 4 7 4 5 12 0x195d90dc78553cb5865ac37d1ed65925b897e1d6e0f6197c5ed7a0332a68944f9624cbe2ab31a55e000c79a33070e08e47349f83b1da5d6b0fa1e556f90a026036cb9485e6dc070386644ff21597b2d02e57c73ecfd12ce4283ce0644ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x1000000400a1000400800000000000000000000, 0x200000000000000000000008011e40118c600000000000000000000) :=
  ⟨k 4 7 2 4 13 0x31717459d198b4ab4d298562a3dd41f33c70348877e52511983c3ed1fb80dcd8057370bb1ed9fb8243455bb9b6119c3716c7dc466110efb255b61c178a1495d440de6f07d8e078b1cc32d5d886b4f35f059dd2e3cc4b4da15873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x400a1000400800000000000000000000, 0x200000000000000010000008011e40118c600000000000000000000) :=
  ⟨k 4 7 3 5 12 0x156aadcad8e946a44fda8299817ec022a86d2a30258d1d689218b1c41dcd6ae44d3e3835d672f81db409856cd3bd930392c809694e944f07fd3775b1912d8ba51ab0de9e8a4b6c3ffb7f9896734c0d72cc79a279367b534669e69d2eb4f66e9fca97e57c12cc6b11d65299bfe4821fb4a66492bf86db66aea18c79c2d06f6744d8fcc1ea34ac4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x400a1002400004000000000000000000, 0x200000000000000000000008011e40118ce00000000000000000000) :=
  ⟨k 4 5 2 3 8 0x5cd9609772a3fb234aae581239acd7a0f0b681694d37174841b858ae06a5ccd8be029e7403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x1400a1002400000000000000000000000, 0x200000000000000000000008011e40118ce04000000000000000000) :=
  ⟨k 4 4 3 4 5 0xad1f095089a8db481f15fafd113a5c0d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x400a1002400000000000000000000000, 0x200000000000000000000018011e40118ce04000000000000000000) :=
  ⟨k 4 7 3 5 15 0x72ca7bba541f9bfd34b2a117c534b94f3a2fef9daf9d2e0f6b5098fd992ca9c4d4aa2ff237e9f1cd198647995d732cf33ab79961284bb4c9f2c1ac899d224ebe348b507a7c7351d672fc581b8d63d921dcf15b07027a7c73d1c2a85ef0a5704e1a07a54f345b0b2cc0999b481f84258d733b5a24db95c0f41f281e9425c2db26579eeeaa31af4b81f2d8507f7d2d51a87a6fdce4b4b8ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x400a1000410020000000000000000000, 0x200000000000000000000008011e40318ce00000000000000000000) :=
  ⟨k 4 3 2 5 5 0x5b64e87d3dd4ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x400a1000400024000000000000000000, 0x200000000000000000000008011e40319ce00000000000000000000) :=
  ⟨k 4 4 2 4 8 0x20ec1e8ea7dc768ef590d3ac7b9ac529e7523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x400a1000400020000000000000000000, 0x200000000000000000000008011e40319ce04000000000000000000) :=
  ⟨k 4 7 3 4 14 0x14b4d34353e8995aa92447af1c2d7522d5447f9a191b4c910837a58a76868ed4893cbdb0093a3bf5ee15a9f43b6ed6479a2d11cb331ba852f77aca9e5a913f54ccf399a6d6bf4b82f16ba99c8f1e29703a676364ff22916fd6eb241ad76ae7fbad107e360e3588ecb65b1a0125766a4f5d14289e34a7c8d2bb59cb5eecd9754eb7605ef5d1253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x400a1040400000000000000000000000, 0x200000000000000000000008011e40318ce20000000000000000000) :=
  ⟨k 4 6 3 5 12 0x9db8b071ad12478968df4691fa9ca1d775991eacdd60f1ac47e93048f0eb41456178262f2adeb75b191be1507a5b244855d171c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x4000400a1000400000000000000000000000, 0x200000000000000000000008011e44318ce20000000000000000000) :=
  ⟨k 4 7 3 5 11 0x3a8347f1a9e8983e9e79458ed35c6fa04907c561a33550a0e6f5d2de4b91df0287244b6b4e8ec92c10a42deb9e4ac1d5602172ca2ec675dcae4dddaff7a8dfbc0497e353e145327a97ca75c8da3dd2d2828f0b7fa0794d19e07ae06cac0c1bfd820fa49272ca2e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x400a1800400080000000000000000000, 0x200000000000000000040008011e44318ce20000000000000000000) :=
  ⟨k 4 7 2 4 13 0x3b6b1ec5adb2cc6d8656ab2eefb8ca3d2c9301bc961d334241e646bd2f86ee7ef4661c12d46e6649c4dd4b0e99c644bb5da0794f328ca1ca50b0ac54681ba3701baff7d3c7ba876aeee49a1c5600ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x400a1800400000000000000000000000, 0x200000000000000000040008011e44318cea0000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1ca54c5a41bbb8e69dba1b6e9794ec40e73673ac8bea60e54d4eb7838577360e25c13a5cdb8a75bc0c2b2ae326dd19dad94a172cea564c9c1dab46e5459ab13a94de59ddf14632dc7449d0e79f0d44956e2a0feb60e24a19571343ffa4b3dd29bfad1ffd2dd672cc95c691ffc12cd25580a1f8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x400a1000400000000000000000000000, 0x200000000000000000040008011ec4318ce20000000000000000000) :=
  ⟨k 4 5 4 4 8 0x467c473f2a374156d7c2d92f1a968a75d0d4390d1aedb812b3a6ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x8000a1002400000000000000000000000, 0x20000000000000000000000c011e40118c600000000000000000000) :=
  ⟨k 4 7 3 5 11 0x10beb1dc897bdfbdb69133676b47fa45ef7773bae99daa1e1703ccf1e169175251b4da3c92494ebcf96cbc93e46af76a7c70890302f168fe53e64ab8ee2a55f32a385a15913c56af7348fccb22277374bd99cd2ad87b082f3237873e1eadfaceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x8000a1000400820000000000000000000, 0x20000000000000000000000c011e40318c600000000000000000000) :=
  ⟨k 4 7 2 4 12 0x1cda3cf089d99ee05ea6ce5475baa575af5b608bcacb2942a9db637a818add2fec3bc76c2dc2d936761e57e3c5a5b9cc8376709d2b534564e0ca724d158f25f2ad4b382f338422304506624c56c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x8000a1000400800000000000000000000, 0x20000000000000000000000c011e40318c620000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3f3978975295d26ae3475c099a0595eaddcd46bb002f17aea0cf2b127ebe5c96a13f4b25f0408f9a3a7eb658335b24359d7436486f2240d29cae5ec705bc5c0f94d9f2b12663da2e37e9f282b8237e53ea40d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x208000a1000400000000000000000000000, 0x20000000000000000000000c011e40318ce00000000000000000000) :=
  ⟨k 4 5 3 5 8 0xf9b3d9057f0aae7d91277c9caeb83007b5e2c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x8000a1200400020000000000000000000, 0x20000000000000000000200c011e40318ce00000000000000000000) :=
  ⟨k 4 6 4 5 13 0x9daeb5f990d3e06d1e59e382d02a0cf16a396b9b3d03ab1603927529a636bfcc1e1444b1f0d13f4f8e645ba9d2c819641f6353fb3e7d96d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x8000a1000400020000000000000000000, 0x20000000000000000000200c011e60318ce00000000000000000000) :=
  ⟨k 4 7 4 5 11 0x9cd9f9324920687b5f2e8fc1bf2d37caf4206f5ee639a6db3f3fb63f15d7b979c8d52f47458a9e2f3066eaea20880b0640d4bd4e1f94f49b536c0f963847a51ab15a549b649a0d92f6bd57afdbb5c7259e483d2d1686c909642d6c5597f901a6659c168af7a2a64ab30b18ad2a19efd77ac8995b73964978ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x8000a1000400000000000000000000000, 0x20000000000000000000200c011e40318ce20000000000000000000) :=
  ⟨k 4 7 6 5 13 0xd234d4c5451268b4a9e560dc96b1ecf0125f1837911d7eb3240f32f7bad9bfc9ef2ada6cab2e97b913fc644c7986d8bec7d3de233ad92634484df5607e7b198d12e13da3bae371acc903cc8026e64f1d668097c1a04cb43b193732156f43cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x20a1000420000000000000000000000, 0x20000000000000000000008c011e40118c600000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1e903f3242801e950381b75e870d13d9e5405c8d45737ccaa87a2079983e782790ca27d1bd256a369b3caca578f5bef1148f6407ba52bd1bd4563c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x20a1000400800000000000000000000, 0x20000000000000000000008c011e4011ac600000000000000000000) :=
  ⟨k 4 6 3 4 9 0x2291c880ee45920e78e5cf2165b0c536417e08c8d772b66156a0ebdda84392a86e8ab7a8c876405eedd4b970dd133b60fca80238628d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x20a1000400080000000000000000000, 0x20000000000000000000008c011e4011ace00000000000000000000) :=
  ⟨k 4 5 3 4 7 0x1325e93218d9aec929ca52944a315011350fc2e0f7370f31a43618f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x20a1000402000000000000000000000, 0x20000000000000000000008c011e4011ace80000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5a468158715b3c01568a94d466717e88fb27c95672010c0b254af4759b2b480f76e9c280f004334cde35d2992e642feef4ce59159282d4a720d233fbe61e95a8f2bc5038e76eba265987d67858f385ca1e26d36ff7c1e1629465625d1afd2d0ad2bda34db2cf7d0a07915f4dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x20a1000400000000000000000000000, 0x20000000000000000000008c011e4011aee80000000000000000000) :=
  ⟨k 4 7 3 5 11 0x32c7c3c052c0218344d3ee74fe35cd9e410e69f3f48ab00a3866191e3e77bdd71cfedba7ddd2995c0e1bce42bade9476644e1d3c05bdcfb28e675d25d243c8d01d0d4e4bddc1b2c89c31cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x2000100a1000400000800000000000000000, 0x20000000000000000000008c211e40118c600000000000000000000) :=
  ⟨k 4 5 2 5 8 0xd951b1584d3da4476639c1c35ada6bb791d0ddbdeb52ecd476b27511df8433⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x2000000a1000400000800000000000000000, 0x20000000000000000000008d211e40118c600000000000000000000) :=
  ⟨k 4 7 4 5 14 0x136f2f0f9295b591313ae99c5285b567422f97fb8d25971d29d03e3da5470cb49d04f2219e4dd261b2ec3a6a350f35af431b5645856137e99684de1a278e8906664f6645cd73372b8ef439e3c0c98a1b30cecb748f78629cc6cd593516641577666b5db8f14644d13848a4d226283dc4596d454747af36d5fcc097520372543ec6981aecbb7e91f7fdabf8f36ac330cf8643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x2400000a1000400010000000000000000000, 0x20000000000000000000008c211e40118c600800000000000000000) :=
  ⟨k 4 5 2 5 6 0x4b7346ca546f92246644c16e6529baf708b7aee6e1704bd391644b3a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x2000000a1000400010000000000000000000, 0x20000000000000000000408c211e40118c600800000000000000000) :=
  ⟨k 4 7 3 5 14 0x76d10c9464d6cd9a3a69b593b4a315a45f69198d0f6b72ce8c1aec11564a695c3048d764f4ae3ce1bd156d9a3ad624e18c9d7b78ad43fed2aee6c17c34db694a6f585625824328c9670d0d468f7514216e9e34f66cb241eef7f00ccb3868615e176582d12410dcb32249eaa1eca1c66e99274351b404ecb48b04c8c4f92dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x2000000a1000400800000000000000000000, 0x20000000000000000000008c211e40118c610800000000000000000) :=
  ⟨k 4 7 3 5 12 0x18aa5c40646ff3c49aa8d05787c0d9659fe782df27bb4f6e160dd2af43ee0572425eed12fd91125cd60b536880667b44b6a21a8d6beb6d01cd8be4b074f11eea1ab12c5685734d67e9258960c9ac8be5cbf78b5ea2788dd6484f190afa48322dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x2000000a1000400000000000000000000000, 0x20000000000000000000008c211e40118ce10800000000000000000) :=
  ⟨k 4 7 3 5 11 0x72c5ea342a1b8f206555b79453645a393ccf6a52e6cb9a2da8dfb294df36311a248f1a23fe48356692015658f37ac123ca5af5993ac798cd172fba0ad5cb959694f5cf106592a0e48b63385b95ba5bb5e6dcac45a79c334db95de8698bf58bbd356a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x40000080a1000400010000000000000000000, 0x20000000000000000002008c211e40118c600000000000000000000) :=
  ⟨k 4 6 3 5 10 0xd57ef9902c2680d7367a534cad026d0927f385a3984b72a4f2649460311ad63178ed01b929f23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0xc0000000a1000400010000000000000000000, 0x20000000000000000002008ca11e40118c600000000000000000000) :=
  ⟨k 4 6 2 4 9 0x4cc720b9d0e54f94bf36b8e033d9a74c81add55e67b60a28998270b94e1424cf6b7553e7980da68f75114eb24dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x40000000a1000400010000000000000000000, 0x20000000000000000082008ca11e40118c600000000000000000000) :=
  ⟨k 4 7 3 4 13 0x220dc127c7600c8681f65b949566cf0609d4f651eef5fd69b5ef049ad06604d4e56c9430401d7365ff3caf32c43bdd8d7ad58d21b24a9d648a78385d9605ca5abe1206d900640d6ff7a1cb019a8f9452bc5c811012d29825d8bdd46d9da9e2d674e16a200837306e99b3c801664c17204917eb3e57db7503fcb0acbcda0de2bc93963cc1d1b8ddb80cdd7080b11ad133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x400000a1000400010000000000000000000, 0x20000000000000000042008c211e40118c600000000000000000000) :=
  ⟨k 4 6 3 5 9 0xd5aa705b9f7118632d227f5b641bba837539d674c12a3579e102519b596d03b958ff094b91bb3732990a3226d133⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0xa1000400010000000000000000000, 0x20000000000000000042408c211e40118c600000000000000000000) :=
  ⟨k 4 7 3 5 14 0x112cf2719c951c4ee5fe618ca9e19a307844d957bc371e6d719461646958314bb1b07d51b6a5013731e70d06fd486c833b1eb968b359d6b95a94c0dd168719b8254fb5c8ce98970ad41e992ae52743c53ca69bc33dae29d659c75283d96196dd51ed62301be65ba9e99c6f635ccb7a0a7f051df754fcdb2df0b03c79928d30f4a67371bead0dcf5ad730cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x400000a1000400000000000000000000000, 0x20000000000000000002008c211e40118c610000000000000000000) :=
  ⟨k 4 5 3 4 8 0x2ebb070e037e1a013274c0b4553e898f91bb1369ad51933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x100a1000400000000000000000000000, 0x20000000000000000002408c211e40118c610000000000000000000) :=
  ⟨k 4 6 2 5 12 0x292747be2f4628f7c701b8f35a863534dc53a477da9e7230cc9d28b347a6e0cdd8a329ea5f028b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0xa1000400000000000000000000000, 0x20000000000000000002408d211e40118c610000000000000000000) :=
  ⟨k 4 7 4 5 12 0xf9a0c6a4643a42bf26137a6c576b69bc20c3a7f31a08d4b41a07c8ac992d3f64911c067c96ac8b862347bd525efa286080af27081f0c2d85ab4e9915c8f9614ac46a5b2d5169d1e280666c9053499917089dd980ed2040c504c23ee1643d12a29981f493eefca4c900b366aa80662352ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x408000022021000408000000000000000000000, 0x200000000000000000000008009e400080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x113516c7e6c02cc957ca992c3229726bdaef9fae5c5a61b4bb916435c9974ee8b45c8887e5ae515062cecbb71fa295c4fa90b855f91e653e36b0b5232603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0xa000022021000408000000000000000000000, 0x200000000000000040000008009e400080000000000000000000000) :=
  ⟨k 4 6 2 5 13 0x4503ee409ae467fea69b721dbe4b3deeda2657e281ed70fb4d2990d1457698d69c59b65fbfee12d31fed876ff50f06e4474e7971c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x8000022021000408400000000000000000000, 0x200000000000000040200008009e400080000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xc7ed96d0ed97d5699c33f5a4472f86e876cb68b0cfc9fa6eba95b6daf84e5d36cbf9598e039dbb59dd4adbfb99e77db55a66630dbe9da31d8d2aea30e5e877c9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x10000008000022021000408000000000000000000000, 0x200000000000000040200008009e400080400000000000000000000) :=
  ⟨k 4 6 3 5 12 0x69b1b569d9f4c653412e7a0c09aaed761ee5f30ccafbab6cf272dd48305219a93b3edd269d36d9a6703edb6cf7b5c28ab2e0addaf45e12d321ee4c6e6188b44b4c8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x8000022021000408002000000000000000000, 0x200000000001000040200008009e400080400000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2cdf3d3baa8b331a348007837c8b41dbe4c1ae653dde8bcb3264339ab4c3d5439b9755d35c926887cc6edfccd1e355a9621db3d94d24a50c9dedb8d4421d56177db1c854114ba6666e16630da6373be1e63b2dd9f6cfa45bb3e886d1855515835cc73f2613653e941d10ab47b3439b978fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x8000022021000408000000000000000000000, 0x200000000001000040200008009e400080402000000000000000000) :=
  ⟨k 4 7 3 5 12 0x792be78b5cabe295e14e13a5ce6e97835cf963795a771b3a0ad33545581aa2ac33b15c1ad701b3c31f8cf27515ae4e9cb2485ffb48f04d4b94d31aa8b74e5516dcdc136ef7878610fc996dda52e534c6991bd26f960126f910ef7a150441ad324d106f49b05c288693507ebb5f93bedcb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x100822021000408000000000000000000000, 0x200000000000000000800008009e400080000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x3d72bb2d7209ef123fbbfeb11ebc4c950e6b8ed4ee408bb1eb2da3dfef1f597c491e6b69a934da63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x822021000408000000000000000000000, 0x200000000000000000810008009e400080000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x71a9463c8a480b3365e4b72c59969b47fe6cbbcf460523ff7a3a64c337230d9ae458385a9b47fecb64bbde537a7228da9e377a6ba5088c9ced9a31f6444d52c7d927287e594d79a45a9152b9a2797d358b29a45b531da6dd26a9786317f590ef6ef2bbe943abdec2dbdf953226a90e7d6734c193d4c9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x22021800408000000000000000000000, 0x200000000000000000800088009e400080000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1e5c22bd344ed0af0e19333f78e579c45cca9e990f132596dcce66f777bd80f4a3da6c3ccf9f5599f3cf99b09235b5d0aafb26198d5776a57aaedfa55d431f1926aea3cbb2ff3877a7cb968364f6003c4c92d31da45ca586bd777ff2ff28590f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x800022021000408000000000000000000000, 0x200000000000000000800088009ec00080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x14d5cde699a53b1e9b30a7254e30a4d3f4984caad8276b608a32bdb8dfbdf2158d266db64bf595fa6e0fc4f6e37ef8dbb40af099530522ef9773bde900ae4a6ba50abba757b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x22021000408000000000000000000000, 0x200000000000000000880088009ec00080000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x376a57abff3e5659e7a6e0caff2222af79d0db6789b72c81aa9b255e9f5643658621f2cf3cc9ea496eb8cfcb6bb3d1be7d9eef283516e9d5ec15d9d334a62ac4edd99a6453445782f0a5d31da6432429a31ba0b8437672b072bf8ae13c3caa63e19164aa575fe6f7743f87798e3b31ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x800000202100040a000000000000000000000, 0x20000000000000000000000a009e400080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x339ba4968a5c2399016f921a59b1fcb921a59b6a61eda6b9333b4f775a78abc02d06295afbf48a680f4e29d3c5bbf5e2a79dcc52b5a30aee6dd72a1570ce1c551f5ea9f5cf771592ef15db013a7eadfe136ee6159377bbb2dd2d784343b855bffc9cb2ae86936697894aa64dca1c50aca9123b968c974f6c7180f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0xa02100040a000000000000000000000, 0x20000000000000000080000a009e400080000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x312879f71386696a738501ad754db40b65a800a14d9996a9004b48835ed79389b67c4d62f4f61a65a372c96dfa55f7799a6708d07d1b8d534c69ab5a26dcb23df1626830ced665e5a5c96c3515a51db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x202180040a000000000000000000000, 0x20000000000000000080000a809e400080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xac5ecf44c982b5ae50ec48ad3aac7685ee445e59b026be76b47dcc4166767ed6960ad7da4184d55acccc990db6e258bad3b232cb3735ce458b50f7a10cc739eefa54369898d60ae4820d11a03991b3d3f12135141e16bce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x202100040a000000000000000000000, 0x20000000000000000080000a809ec00080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x196d9eb587aa46acb08165977b92366f36bbea972322d383ca493e4402b05eefa455c33abddd7ccc6d2bdc1f6a536c55ba6bcb1dde6c96b0b9277b48f5cf770e0576c5054ca6c5ae937538bfe21f3308323ebbb076522e835ae530ca477779a671b569d0c16bbf2ab4c8f05c02381d9ee5357bba6cb596c6db3d89ff0f1dd24ee8bcc0b09a59d25d3439d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x8000102021000448000000000000000000000, 0x20000000000000000000000a009e400082000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1434c4302bcab97248deb524fa698ecb70b4ebdf7d3324d69aa86db0ead321ad5330da87850aec5b9783dd2b630d9620cc988d53ef7f6ba19c9dcf54fb65efdca9988edba65c46e1e2355b4dc8685c2dd3db214fbf8fe69f78dac5993719cd1afbf2f3b7bf15fc114ec2d9a3a58af8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x102021000448000000000000000000000, 0x20000000000000000080000a009e400082000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2560eeaa387fb8d30d970f5ac56e1e278608637a15e957cca51478392e94cecc3274af453dc227ded9cab97089c976b8650b538e5a903d2d06f8e4b4afd71bd1e488a30751e5e227c2da98a88f21af156b0f729aa1be599302639a63258f2005d29a3d59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x100002021000448000000000000000000000, 0x20000000000000000000001a009e400082000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x3682ed3b20173a6658bf4db60aef7b1c8377b903e7e5c726809aad925734cc6e0d0561e0d827976580d30431e6634ce3dca6c72cbeb40278352b9a5aed307b4a8c0b2cef74bc96d9734233db0b668f99cff2a302e0523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x2121000448000000000000000000000, 0x20000000000000000001001a009e400082000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x172290ac25ce935a71ce5b84e93e69443568c6c8c0bf2e6ab3590ad49c5961b642d56d4a659b2f32c5813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x2021000448000000000000000000000, 0x20000000000000000001001a019e400082000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1654a26c96834c804ecf71b4c63dcb31e9f7b6f6ae441b4a6e40a9990dd27402e4785a3dc8e8992d068136165d132bc732dd6bf4dfe64b6ef62fdb4dce6069ea43df0b7169dfef1c92ca699702689d3d134c0af1638b411a7301ae93201626cc6f97618868a4a390ad276db85ee490578e6b9c3f80d3261b647e5b9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x3021000408800000000000000000000, 0x20000000000000000000000a009e4000c2000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x1162429a38db21ac598284489b2fa725baa89cc0c0f17ee519bbd79190e96001eea3bd61c8d4b55b272bc89cbcc9015f2dc9d64ac8828d06db6fcb16420604e53e714f1689166e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x3021002408000000000000000000000, 0x20000000000000000000000a009e4000c2800000000000000000000) :=
  ⟨k 4 6 3 4 10 0x164ecb87b9013057a74a9781033237a2972b71d05826439ebee58794e4f436401629c00454027a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x100003021000408000000000000000000000, 0x20000000000000000000000a009e4020c2800000000000000000000) :=
  ⟨k 4 4 3 3 6 0x3686817925aff22322⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x3021000408010000000000000000000, 0x20000000000000000001000a009e4020c2800000000000000000000) :=
  ⟨k 4 6 3 5 10 0xb2474a2ad6667773a845094b166e901b9ddd21cc8755c5ba44e42a914bdb6c8d0b01a0d1600adbe7a5341b228b80218355e28b1d20342cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x3021000408000200000000000000000, 0x20000000000000000001000a009e4020c2810000000000000000000) :=
  ⟨k 4 7 3 5 14 0x199006340bd8ec174690e2682458a0c604de695187ad3f8a4b729a6035f699086e5b98e496634c6b588de3c1746edc15ca492b11aad5bc8011876e2b97cd0c01322ff3b93196746c908b02d3257f92ec4c32a14f924adf371d326499a64922c09ad34cb17755bed6c97f92202f727dcc6eccb2c7c91118212932604f1725254b8e54468495b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x3021000408000000000000000000000, 0x20000000000000000001000a009e4020c2810200000000000000000) :=
  ⟨k 4 7 3 4 12 0x6668b95fc4095e7149709ee1949c87337c9c7a860458b186e7799bf95e769ead4604c532c0293c2d0277452dd58bc4d7a600a6d9e4b5eb0ff262c09925cbbcde5c9927b9917a349267bd62356f2a823abd7dcc87b350695ec0ebb9e8de2e4b79a54f5d568de21a55e021aa795f15432da57bce6e90215e7a32674e99c817a3c9616d364e94e5a8d99853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x402021000608000000080000000000000, 0x20000000000000000000000a109e4000c2000000000000000000000) :=
  ⟨k 4 2 2 4 2 0x5e486b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x402021000408000000080000000000000, 0x20000000000000000000000a109e4002c2000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3f34af5e49998e58fe4e7be74f61a14f1c9695badfe057fa75bf7d512b29ae7b8dd3c8733584963ccc78bf7c9eb3594fbd13218175dd73d974ff097aa528979b392ebbb4dc283c21f93131642c93e7f9618ab06264378016a5d0d45b9b07fadd9966bb25056c9362785e6d2a01697954a7791511a7cef2831361b54adb6b4c36e5fef73f39289a65fd78964f7715d2e07895192d52635813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x402021000408000020000000000000000, 0x20000000000000000000000a109e4000c2000000080000000000000) :=
  ⟨k 4 7 3 5 11 0x1ce82ac59e7d62c46869a62aca41d0de1745ac0b6529b0de68b557b922f189ee648c6d9f638c36660b0760c4c76c1d92c729a63b29a14e385c5a20f0b1e7035290a7de0f8a2cbdd9131c9b7624d75a1536efc526206b89b434f986dc2cc9813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x402021000408000400000000000000000, 0x20000000000000000000000a109e4000c2000020080000000000000) :=
  ⟨k 4 7 2 4 10 0x9b72bd8774f967597275932c042d1cb9307d9c2d7205785dad14b37d3c2bf0726e594d5a3ee0525cc6e308fba42014f839324f91f70232c098278e63d7a0a647d54fd707c4d875998534daca14f87a58385f2bbd78e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x402021000408000000000000000000000, 0x20000000000000000000000a109e4000c2000420080000000000000) :=
  ⟨k 4 7 3 5 15 0x18d24eef128a7e0d4cf33d1e978aa7bed7645ee0298d75953c282ce1486e578be59a49241ad690e5c9fd6ca7dc080bb264b4da3d881d32d02f6a3cd2a595dbbbc04a598daa72d5314e32ae06f777a81a64e4c2b659632c940d21eb36552c28723b712bdbd296390adc9e8dd2ee1932e68b48fa042bbacc97e4af18e10de291fc79c0f46a6dc2647f927a675c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x8002021000408000400000000000000000, 0x20000000000000000000004a109e4000c2000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x21691ff14069d66491dadd365e1af08f5b48f1b75ba1665a2539551b599ad256a94e4733da4791c2ba5385b6bc5275af2c736cc8ef364e2966f45d2999655c0d90274a40d825ef54e6491ad36d74d7651ea60645a7361a2785b2197f5950b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x8002021000408000020000000000000000, 0x20000000000000000000004a109e4000c2000400000000000000000) :=
  ⟨k 4 7 4 4 14 0x10b71f694022ec06065917601f723d13a5b8c611b5478fd7c9f383a821885acf2c7c551a5379a148e6cb08a6064379a9466f20cb2add30a7321e59e43bc71268ed21ad6936f7ea791b4d118d68b56bea6791cc06bd6e08fc5ec975aec692bb7fae11ac4659bdfa9e462ccc7b7493993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x8002021000408000000000000000000000, 0x20000000000000000000004a109e4000c2000420000000000000000) :=
  ⟨k 4 7 3 5 15 0xa1a99c2225a68785b4ae4c47d348fb638c1412c594d3bd0694c2eddeb2fe477c8dd20b69bb622d22d0b32ff6c0aaf548fe0434fc2a9f64dd3c3d68e6f3e80a6fb68bed10156148ba5e2c9c09f5a2db7d21ade8eb7cbadd361bc38190df699e7923d9924eaf30dc5c87c3ee2e439708b91993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x100002021000408000020000000000000000, 0x20000000000000000000084a109e4000c2000000000000000000000) :=
  ⟨k 4 7 2 5 10 0xe5a68833c070cc6d50f3fcd0d62d57cb548cf45bf927354a0cd99271f67e52e4302603478e3569ca619b2dabd75c7867ea4831013366a9aac25ce61b13bce1e134d8a446e2388aab7c87f6e48409d2a82cd29f3b3c63b69ae4ccb0a70f5fdc11a5467d57939511a5f950c1c5abc179960486723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x100002021000408000000000000000000000, 0x20000000000000000000084a109e4000c2000020000000000000000) :=
  ⟨k 4 7 4 5 11 0x6cd5191d267ced3155eb365aa12f3a030df87934da2dc3867d511615aa68e14538512508ab3a5b361a67bcde5399cee76534d989d1120633de19f3651ec7de149aa4e47430278944f0c283979a6c81f0d2c7685116076ce4b2bee12fbf04450af183f07278b11d20365d3c76db302743423db57c9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x2021000408000000000000000000000, 0x20000000000000000001084a109e4000c2000000000000000000000) :=
  ⟨k 4 7 5 5 12 0xe963d68a691273d5e3c88eba437c733aae23454a69c32e52f348f5ad85562b596a875b2cd502bb1f545596752f4dab5a16036c9d779a57a500e8a9403d1304a85ae474b81f2e251680e643ce06e4c98990e66a507053d34abd2feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0xa021800402000000000000000000000, 0x200000000000000000000008009e400088000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2250627164b82e135c1ed78c0dc02edf0347099fcf658a9582d9749059b5160fa4e085f71caeda5189a334feff525d976368f13779ae476b71cb81ad64ac952dc1ad77eefb24637ab2f76e2f5127ccc68bd6035a0629cfa31ac87b0312ccd33bc7dbe5e5c76b9743dca92f3626db4dbad68f72a46a179b37ad931444f292ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x2021800402000000000000000000000, 0x200000000000000000000008809e400088000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x2a417b8786ff579984a67b1322ef264e3ada6795fe4e5dbf4f3c34caab79b138cb3326eb9f8bd0198c872b77ba293743bca956435a72e323b6cf1f75aeab95a608e20a6d9ec0cb580f368b389a59119fd10b42fb62ec7b87074b21a2d5fcbb2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x2021800440080000000000000000000, 0x200000000000000000000008009e40008a000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x1f364f2179b9b24e2cbb9ae0680795b1c16b9c81b31489dde7367cad01a1785c0c7304e2e6e92d35110709560a35e0160af6154624d490eeffa695125b0cae000d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x22021800400080000000000000000000, 0x200000000000000000000008009e4000ca000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x181d2210b6ee0a1ecc5224cc7b7c6da04127eb60980da61170d56e04de704c7fae5769f352654f32558355aeeb1e65d94a6ab0e6ece9406e178ff12eb1f06c118f8fb7250d86d9fa7f8bef83ccb03619ee470640e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x2021800400080400000000000000000, 0x20000000000000000000000a009e4000ca000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x62d0a23df204c52436ca55e606e5c94cbb2cb6e244f343ef7cde897bb2d473f4032ec0ac57e9b0e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x2021800400080000000000000000000, 0x20000000000000000000000a009e4000ca000400000000000000000) :=
  ⟨k 4 7 3 5 13 0xdbf902f14766792db77a4959b0e96af6ca52e52a06e4dc2ed639964ad439a206b92e14fb8921606677a06d92e1c2f0e3fd08c60354bc0626f48223f78d16d51a149695e8db49a6e76892cde570208191a4292d87431515ef7792321a7ed56f3c71e57f9826c7056380dc2e0654ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x2021800460000000000000000000000, 0x200000000000000000000008009e40008a080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x294cba34733c2674acd38789e4f454f8fda3e70f99930bcadc2e468e130f2b95b87b08180f06f912f09e06508abf057dcbd46958660f25a1fbb4f8307d1361d960b81d52e57a801990c68395b0e1c3e0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x2021800420000000000000000000000, 0x200000000000000000000008009e4000ca080000000000000000000) :=
  ⟨k 4 6 3 4 11 0x39e0095e15caf7b902e640287141a80b9cbc0e64c329ab901c4d72d2b65e1e12f89a8761dad2ddeea9aaf11af29c895865861ccd2a3a6b3745a59be1958a89681d0ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0xa021800400020000000000000000000, 0x200000000000000000000008009e4000aa080000000000000000000) :=
  ⟨k 4 6 3 5 11 0x215ced9e2c1c2e133bdee31fc0470b5cc960734e9e095693c5038e50694dd6d2da8a6f2b657dbddc920bb2f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x2021800400020000000000000000000, 0x200000000000000000000008809e4000aa080000000000000000000) :=
  ⟨k 4 7 3 4 11 0x56b5f4212678d6d31331635ab4f4317a1368725fe4d6dd375c260ddac6ac9e572309b79b6fc5d1ee889f26bf46d34884bb65b3bcc2b6ced721d9f6e86792d79ea4aff0c6203c58950b1c743bda27817412ef68e06db6efb03ba656c303eb5e3f989b7c70afa636fba6f7a59da07d2bfed6d5e8e076b7bfda8177d73d9f54c3caf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x2021800400800200000000000000000, 0x200000000000000000000008009e4000aa0a0000000000000000000) :=
  ⟨k 4 5 2 4 9 0x2cdcff4f69eefbccae3267ca31d89294af663dcbf06e4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x2021800400800000000000000000000, 0x200000000000000000000008009e4000aa0a0200000000000000000) :=
  ⟨k 4 7 2 5 12 0x7572f0a55de994e73a76ac5681893d5e20ec14f30bd1c577cb6c7624d56c2b5763dd391daf858da4423b73da7a723826a993d52ada3e668eecc4bc6426cd04f4528704cc64ae00fad5e237a0824f46c3d4aa50bfcb93add2a105cf2cb34b0da3eb0cfa179ef307b495bac31ebd8dd097bedc2f635e9c8c499a5dbd1de8cdd874b14f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x2021802400000000000000000000000, 0x200000000000000000000008009e4000aa8a0000000000000000000) :=
  ⟨k 4 6 3 5 8 0x23364037cfb5ced6be7395b8e56c4d61bb0abc0d5c953c52f614373d960b6780d36ec007a921ed703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x2021800400000000000000000000000, 0x200000000000000000000008009e4020aa8a0000000000000000000) :=
  ⟨k 4 7 4 5 11 0x6b50f1405cacd28aaa14b2dc74355a532c8427c05089baba94fef9891c6aa540a501aed4ca28d686e7b2d5473a55fed9da54bef04f2c89e6d43a2b1e9432eca39bab9193d689371b57a37581a074532c8228704bb91f55a25dcabb743b2c06e8c4e86650dab71c0d40c46790155495e1c667a28ed5f1703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x202100a400000800000000000000000, 0x200000000000000000000008009ec00088000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2536b4d3359a68731ab01a2de3983f5aea43f3be7224f4b0e7b9b2f87591bea8b6df34fc50a1930e65491b47f5a65e0deb1ee897ccb57236069e01ebcc8d4739e739c2cce9e64c004f55ef219565b4b265c5f01c6a6b45b2f5a69f8a9ae86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x202100a400000000000000000000000, 0x200000000000000000000008009ec00088000800000000000000000) :=
  ⟨k 4 7 3 4 12 0x959c8ae1ca943b4e1cc635d9f4b3f2a14c596590f58914cfb20e677e668e23f61816eb43b8a956ac0206da3ced82654152be99d6d9c9f30efc353b90f2c8b02dabe3a2c77759befb8520f2a0a71c0c0695f67e285e3554d586754b9b8d1a31f8105643d2ac3990d2ee5489d282a18ae91770a2a32f0653d2ef659943d5b8131fea93eea4dab94c0618ffb9c058217a1f1902e658d654deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x22021008500000000000000000000000, 0x200000000000000000000008009ec02088000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x96564e0582d8e05666d348f02d1456cf36da44e3a1c0ee3a39873acce8e692ae1cfda39fa1e17d5a2fae1e6386a2baee816b781a2c08265b71ff8b70f52654c974f43f338d8c9fe7080aabac8d654c039ead2dabcf33a5e0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x402021008500000000000000000000000, 0x20000000000000000000000a009ec02088000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x1d6f3a15c5804f568f34431488d0a6034768979e743727234f207b9301b890fab91b3ce063fd72f0316e2893f2c1c9f890f86b98bd76c5e3414e09ab035da37916eb38215355920207321ec9e04d5ba5e0deb54dcdce221ce6b11beae4e5988de63a0b34c140e86e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x8002021008500000000000000000000000, 0x20000000000000000000004a009ec02088000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x4ab01c95ea04ae18629c14b6eff6385599f13126aa64dc9d2ded0ee64deb958ef7bdba41e47f0e62c05fac5fb420bfedd67940ee29c11cc8bfdbf9ca1568b9cdc8ccf178aaf42c51ad6b2103⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x2021008500000000000000000000000, 0x20000000000000000000084a009ec02088000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1cf5e54081228f580d4a21bf7956294a8add62bb93b4d8e34e9eccf5b8ff60f2a353517d9d671f150e06c35ebc0e1a24b6f036f141aea8c6812aa48399e40854deb9ad9406897e1b2af791b00c9a5bd6035c6b8d11fd1965923ec0eab20852580d6489d08cb20cb558d783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x22021008400400000000000000000000, 0x200000000000000000000008009ec02188000000000000000000000) :=
  ⟨k 4 6 3 4 11 0xdb5f2db6cb157432515a1791703cc8170c1939a7e875f65fb52998dd593956cab7534c15e8c06e17a873848507722deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x3021008400400000000000000000000, 0x20000000000000000000000a009ec02188000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x197af121660f2c0a77475b53645399eaadf07fad18ae35ba7f6cb3eb11a45e272bbd0d614f47295c815014e56b5c1cc6f57aba314bd7c5daa9795a14aa5adb6c524604ca64de9d2a41acabb4ef16f23ef1e140e76455c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x2021008400400000000000000000000, 0x20000000000000000000000a109ec02188000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xeb506ead0bc688bfaaadb6c86a0ad2cd91196aa9c20c4785fc55943b15cd6dab5a5056192ac559962dd23d521598d2ac878f55f7252acbc8894d68b695fc734b9393ea55b2b587a3918e58f3260391a67858aeb5ba4cf2055c2f569435b73852a5bd2869d5d1dd3ef19ee87446a41aeb6c92972ac2905431cf02c9561cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x2021048400000000000000000000000, 0x200000000000000000000008009ec02188400000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6a44bdac73cca1c29ced22ed7aa9173a02c59fad939d3af1cb7774b5644de806634b3686da1bf8211c08d5cd75e6366f15c1bd655c674e45e540f7ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x2021008400001000000000000000000, 0x200000000000000000000008009ec42188400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x45a145aed34c4536a63e898ce76874eac87199ae934fb8d66b4c68301ea5b48edcfaf11b47d19566b55307ea227de23788ab9ac3257fd0d6eb48fd7cf3efb2c1205d660f73f521adc7dc922863b73d7f150f46b582eb7af957afeb0a71b37e3f60f25f1623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x2021008400000000000000000000000, 0x200000000000000000000008009ec42188401000000000000000000) :=
  ⟨k 4 6 3 5 11 0xc1a1de6f6e69d103e94c637aad919d01254c581e0f8779bdac7cd7651cc56dfe035998a98e57c7def94064ecb3db1b6fbe631afab5573fd995caf113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x100008002021000410800000000000000000000, 0x200000000000000000000008009ec08088000000000000000000000) :=
  ⟨k 4 4 2 4 6 0x9586f07910b307c13554e1775103⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x100008002121000400800000000000000000000, 0x200000000000000000000008009ec08098000000000000000000000) :=
  ⟨k 4 6 4 5 9 0x44bb94d21b94698abd120cafa6de4157a221b834e6a38640642ad837a73aee8d22837faa8c46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x100008002021000400800000000000000000000, 0x200000000000000000000008019ec08098000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x13b6af052e516dcadaa78621e6b214e5b619a7386184315ee7e59ad9c966c8f050e86ba4a47b438c290349a404f0c159ad968bc5b9c6d5a7ea778e4b903c1ef334bcda2db9dcd6b159ab9b79f8241ff9c1ae4e065ce36e54113bd29f16aab210ccd443ad21e2b535c654a0f55b8c39a2e1130ce12f7b9d129c8667cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x28002021000400800000000000000000000, 0x200000000000000010000008009ec08088000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x10a4d9a85c53059e881fa9d63404a9cb9834e8535396414cb8159e46fb2aefbf103138f89acd2cfd2d16705e01ad71de60e5cc287492dd237f1222ceaad9c3eae3adaeb48b58eb23af96b4df814c73072e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x8002021002400800000000000000000000, 0x200000000000000010002008009ec08088000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x16a1dcaac952872a8222a702b4545a1951c7e4fd3e96a82d7b86dd62f067eaa3443ba3dd689761e56a5d6d1aed344e3599eeb6abb660984eacb9a026198246d3bf2b6995e4abdc885cf111fad774f9683c5d5698d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x8002021000500800000000000000000000, 0x200000000000000010002008009ec0a088000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x528f64a4c8b30f5c634fc0e5695eabdcacac0c88e4e1255041b32852b34a8826296ae0aacaacb6877b1f8d6a2c7accb1b14ca6a3070341aa7bce0ce8353cc471961b4582b5e7c82723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x8002021000400800000000000000000000, 0x200000000000000010002008009ec0a188000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x21a2bf8246d2490757b9d5b321cd3edc065957e982473b5a34649dd00b3b4c71a6a0c2acfb45ce927db069ced8ee35d8d75cae00df60b35b66742cc46aa5b46b4be12148db63f1ac398a5968ac7e35b27d6e9430cd16a316674f49f2327c82779b6ffcbcdb720dde6cb85fe03bb70cb3ae46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x2821000400800000000000000000000, 0x200000000000000000000808009ec08088000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x748de4294abaa9dedce48cb09b24e59a778b7c242ff01cca8d2c304c9bbed4131485e1b4ab6ee292aa2ceb71fa40f5467938256b8e4aed757391beaf11a65d9ecb2436d8b4d5200abe01add4b6ad6dcdd2b457c724b0a609def1c5bc7383ab22d465c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x80002021000400800000000000000000000, 0x200000000000000000000808089ec08088000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xca244bcd385e47ea67803ad588920ab5069119ebb40675864c257458347a5ea93ac6b8666b40e648352f74c31692bb9c27d4298732af5a216795fe52f806a75c2984bce88f6593a45b479d48f2b1adc60a1e426fb4e0e88b9d287733bd3a60be3fc7f16d63a4d9a3acc63bd63bd70cf12afc1793b8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0xa021000402800000000000000000000, 0x200000000000000000008808089ec08088000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xa9cbeabf2a364bad31c3375805cff3835d4b3755d4846072cee519723bce5eb5d8f5d646b5a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0xa021000400800000000000000000000, 0x200000000000000000008808089ec0808a000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x15b44f7942d56b9e8e2701811e6a2d63ee50ee33c9730e6234d259baae14a1d96eb2789c19291a9d948749e5cf06192ac2703d93a4c7a59f0382e7f9053b3c2351ed6c9959ac2f0cc178b897e9aa3057a62304443b5c383918d6991240d1fe7f2e42334c0b1ba966614cc7aa3dae1243bab2b0be28579a667835ad958f0c9a72f63d0a46db56b71b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x2021000400800000000000000000000, 0x200000000000000000008808889ec08088000000000000000000000) :=
  ⟨k 4 6 4 4 11 0x19652e1f3a5be57964d8e22c428c924053b49cdc9c675e3072eecae3366eb64def7453e2f6cb9668fbdee97bb539f32b85b6b56d38ceb91e643baedc1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0xa021000400080000000000000000000, 0x200000000000000000000008009ec08088800000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1bd92b3c0b5bc0d53e4f40e34a74a08f6b91b02180bceb34dd0b4b8201acae3829ac83b4de6863f2dba554343bbc1ba7af268f97cc94b9030e63bdbe3ab851c255ed60df665506581745a6785783867ab8a2c82d4f7c99ee5b8deef0597c00acaa1bbcd36f4c3511ba9a4cbd4defd136725af3aeed37c1b7bac708d2995a8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x802021000400080000000000000000000, 0x200000000000000000000008809ec08088800000000000000000000) :=
  ⟨k 4 6 2 5 9 0x84e6f57f94aee0e6e2eb30e62b456c97833ac5319c1d8d5660dc7eaf3a389f77bdefca99b3bded1f0b81b6d51fb46af7f8c81ca9d605c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x80002021000400080000000000000000000, 0x200000000000000000000088809ec08088800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x31ad563dcad73d5aed3da1df6999b0c1c3e5205eb783d6dc3fab2eeca39fc3eb74a74596d9af4e032e572a0b80d2b8df608e33ac1f502e9412d5a4d2005808c8a816006bb9a1773652c5ab0efb7eb06aca6a50abe80b9a1a161974b55bb1c5bdf0ab92a94107371c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x2021000400080000000000000000000, 0x200000000000000000008088809ec08088800000000000000000000) :=
  ⟨k 4 7 4 5 12 0x5da9956fb79d7442bb7aa54e3792bea91635e05172a1c23c6a1992c029e85f29f240f16c13866ebadc8f3ac52eb019bbe6094675eed83929d7ddd33a5c3323dae55245d2b50efdc81dcc6a5711b5a96a92eea0f29c23fd9f2d83c7ff63f52e8b5e6ace17581dcef855529e51d51774c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x2821000402000000000000000000000, 0x200000000000000000000008009ec08088880000000000000000000) :=
  ⟨k 4 7 3 5 12 0xcea093c51d3d58151d73271a7bb64ee35029a3c5069d7a2c175e5cc56494774eb3271bf92877d271b636916c9749c53042b6bdc9949c0869cad81a0967c2fa1e0746869e891bad175a02e2bcdedf793a8f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x2821000400000000000000000000000, 0x200000000000000000000008009ec0808a880000000000000000000) :=
  ⟨k 4 7 4 5 15 0x4cd03c17abbbe95e4381cca292711a3fd6a01dc60a5726ed1cab93f528f6b454a01795aa64ec10eeb429c51ce44054e2291764f475192b8c06e5b58adc1a264f140ef0b7068a6581755096489b7715b2dd3833deac3ec9d460374ad397b584dd532ea80bd1c2b7c2e36eed370774ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0xa021000400000800000000000000000, 0x200000000000000000000008089ec08088880000000000000000000) :=
  ⟨k 4 7 4 4 10 0x16b50b66e5663ab3b7a8ea836cdfbb65bf873a8dac462b73b8570429e26bdce771239d46d72329ed6689f90a7aa5d9f4d987f900fecc8fb7b90ee91aa19660715cad2affd624b77fcac8807dad15a81b8f1deea5b7a8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0xa021000402000000000000000000000, 0x200000000000000000000008089ec08088880800000000000000000) :=
  ⟨k 4 7 3 5 15 0x7ed2ada785166c6620353cd48963fc568f9df39ee4b83b9b050b607d7c50b554cb91aa42c01acd1601eef74b40b0adc777d0243ddf4b300c76a000159e642d71715eed163a40694ff3a7a1fe95769290c02cd2578afb0ce81977bdc3cb3b6c31c8139900d26a9e27b1ef1246d8fee9dee867406bc7ee1eb59674bf16a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0xa021000400000000000000000000000, 0x200000000000000000000008089ec0808a880800000000000000000) :=
  ⟨k 4 7 3 5 12 0x9b35ddc26f8dce4a47f2260c150e639e6fb1ab78162c0c4fa37ac926defc0bc2f6b51fac235f0e21ecb86c700c16d90d6f178024ccbaa45b0902db6a80a4526b9dae76da23f62097c1ae4d47b588c76b302bc5186a101d4e6931ce3dacd2e78a6e723c5c1502950160a1ee31967b5be468056547aa248271cd70cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x2021002400000000000000000000000, 0x200000000000000000000008889ec08088880000000000000000000) :=
  ⟨k 4 4 4 4 7 0x219cd8dfa2a6179b540170314daa8daceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x2021000400000000000000000000000, 0x200000000000000000000008889ec0a088880000000000000000000) :=
  ⟨k 4 7 4 4 11 0x852bbaede238ca9cc8eae74a1f3ead52270ca9d298170d8f6c6c5e7cd467335a6b4f991ec2f9dcd68a7c68d7ed15ecafa212bee5468b4ab38054659ba1f56c373b82ed634cae473376b06a5b9d2db1b14f299adc045e56c732bd94d93c672927eac26f8d298e4a72def923d74cefa41cc46b738ac8fb9dc27a2797985b4dba7008685799b746af6a015ec26c01fda8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x80000021000d00200000000000000000000, 0x200000000000000000000008209e400080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x23a34731d26f326ca2dd0ed5a27138cc6ff89c2c06497bcc196290064f9ad7a24df01f93c5b1901d130b1278b53baada12c439a5e98664d59d1931926d8edc2c0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0xa0000021000c00200000000000000000000, 0x200000000000000000000008209e400180000000000000000000000) :=
  ⟨k 4 6 2 3 10 0x8908f04c86344991e8b81f4e39715b0d1211f2a8966e92fdf2baabf32ba93a18ed09afdcc4d7649cada23126e5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x80000021000c00200000000000000000000, 0x200000000000000000002008209e400180000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x19912e97a0d7eee59ad94d7b92206709fa21f24831e1283019ed3da24cf6d114beccd72db6584f2aeefb5b6868372d5688496e0974a43838d590d5447ad2180f172e64e46ebf368824ef24932c8b553221f935f1916e24a91ad4f445bbf35b8908b9afd58e643a619ada7491c07a321377c989a261624cafbebe4366b3121170a74904301a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x480000121000c00000000000000000000000, 0x200000000000000000000008209e400080200000000000000000000) :=
  ⟨k 4 5 2 4 9 0x3d7d40b65b87855963b50f01a2616d9cb805a65873780327eb23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x80000121004c00000000000000000000000, 0x200000000000000000040008209e400080200000000000000000000) :=
  ⟨k 4 3 2 4 3 0x194d4c92b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x8080000121000c00000000000000000000000, 0x200000000000000000040008209e404080200000000000000000000) :=
  ⟨k 4 6 3 4 10 0xddb2984f626cc721b825cd39f2d34d954a958f128c34b9a16cb4d3e4e3245a256985a2df0a5a0c328789193⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x82000121000c00000000000000000000000, 0x200000000000000000840008209e404080200000000000000000000) :=
  ⟨k 4 5 3 4 8 0x3cd43c8f0c8f752d12a444c3eda478541f1c43816ca94a1b1cf221e5cf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x80000121002c00000000000000000000000, 0x200000000000000000840208209e404080200000000000000000000) :=
  ⟨k 4 6 3 4 10 0x195b2fe6d921f80892b678081ea72b61a6db3e7269ca64b50b92b3e078594db522e8324a7732c4a971381b26f80c692b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x80000121000c00000000000000000000000, 0x200000000000000000840208209e406080200000000000000000000) :=
  ⟨k 4 7 3 5 11 0x35297bb3b2f4df875f2ce8b622e3405d644b070d22e3b50bb1f8339a7ac26ced76fb475889f0d5a6df830192fb08bb2e0ff285a258eec64d161765a27cbc8bb40906eb3bda159161952f36c1f0b0663ccd245fc93b8e6d3a6a1cf29a98df5970b2268329b2961b2e178901ce797d991e0cd0bc544b335249f65973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0xa0000021000c04000000000000000000000, 0x200000000000000000000008219e400080200000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3e4784b4c6803135a4d06645a337804e76754069c31a0c2c96d1711f7eacde558ed41a71cbb4c8266e403f3dc8920e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x80000021800c04000000000000000000000, 0x200000000000000000002008219e400080200000000000000000000) :=
  ⟨k 4 6 2 5 9 0x30d2532d56bba25e48cb4e00744bfb0a69112ef75a6d4e528912eb4d870a4dd0ae9224ccb21b562ac42ba9b1d8a897c2dd9b0d6ae64ea1de160683c2067a35d5cbe56c3609c8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x480000021000c04000000000000000000000, 0x200000000000000000002008219ec00080200000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1eab923c064973cc691e2535fa71be801d8dd568559e6c872e7b68737e082fe81c3dcb90e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x80000021000c04000000000000000000000, 0x200000000000000000042008219ec00080200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x20a7772e8f29c2f9edfe627f2b5e2580870b4772396b9d003a66ab85ffe09eaae5c280e498a4a8eba312e45d14d0ec70b47a2dc865a2b9e954ad58092c2ba17a1ec494744e30d0deb1cd334e4587fd215a9385f2bdfb08b6ace843c71e272a4da7691e37bc66bb716ad133b5399b08bc2c077b514c9a53ae2e4cc88735973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x80100021000c00010000000000000000000, 0x200000000000000000000008219e400084200000000000000000000) :=
  ⟨k 4 6 2 5 13 0x62bdea427d4a1f649906e0483312a6bb5911180a5b0f52c7c2e4326d6b031b5893720f3aee8159f82c3a43888f44db8afd6a1e42d36991a0cc6b501f20c7c364a1487f61b61c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x80000021000c00010000000000000000000, 0x200000000000000000000018219e400084200000000000000000000) :=
  ⟨k 4 7 2 5 13 0x65af4ea0df53231e7a922f8578ad0f435a6857b4dab046c91ee210e0dd83275619eaa5046874ad541bb6529c31abb2d9314979a94d43b963cf7294b5da50f23554bd29996cac76502dafac9d38c810ad61e64cb4ac4b65a2026a5786357493a643d4b0b49815618572a12e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x90000021000c00000800000000000000000, 0x200000000000000000000008219e400084210000000000000000000) :=
  ⟨k 4 6 2 4 11 0xc74fca0c95ef40a0f264424c121fa48707f593630ac482a0c72c79fa42ff4c71cb5ad33e9b18ad12e546b1cc29c8ee6f334f53fd395d2cd1a5cb81c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x4080000021000c00000800000000000000000, 0x200000000000000000001008219e400084210000000000000000000) :=
  ⟨k 4 7 3 5 13 0x94822d8becf20937dbb2488431e693516888723863562ba9c2d6843b74587195a0f7100cf46d0fd2448e6d48dcb94e0d43e19a500f608b8a3dc40d68585bacf7c1b849ca2f6a464114a3b365ac8d7b3209415beddaf9191301fa5e84eeb238bf162f9659eeb6f6c8c0694d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x80000021000c00000800000000000000000, 0x200000000000000000401008219e400084210000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6e5a6a1f824357444db44fac2b95e889aae79534da942ac4b49baae5ea5cf063263814f93f5e9645eaba4ab53f9369c1bd66347bc822603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x90000021000c00000000000000000000000, 0x200000000000000000000008219e400084210800000000000000000) :=
  ⟨k 4 7 4 5 12 0x56bde59e1da68b648083da5abc40f3353b83379a04d5c308bd660b10f6f1333c33f30c7ac2b956bc3b90e6b17a4af1964a570cc78a5eaa5f34192bf8136c9234808839d2dd740bedbe5d92a5a56999ae37cd72926c034a7e952e57f081a5517e06fd2c2537e97245e1ce474af494816d79d09ba032e74990caec63bdf44d5fa5924db018f399b7ba0927dcbe64b4af948f266b5893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x80000021000c00000000000000000000000, 0x200000000000000000001008219e400084210800000000000000000) :=
  ⟨k 4 7 3 5 11 0x4ae4e6bfcfd4ca6b0fb648b6bc87ababfcdb245d6648e9eed4ac4b1bee6d1bfb2dc2dab4e596642cea642989ecb7eb2a152e7359ed22ef97b21e65c10c92e264cbe331bd9cd79b2334967c9be07bc79e1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x80000321000400080000000000000000000, 0x200000000000000000000008209e400880000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x7a668938e9e6483a25968b5df6bec7a9c06629c2b2e53c783ff6957359a88d113e6f35f571f8b2f2b42d26e5f01978bd2c5b07a187f1d12a705f50ad63caf4e597f36c9522d3334f912505697345eac4217838cb647983c5c1194a0ac7945f252b8e87dadc2266b25c5e1d9644d36c313384ce6d9e8b67ed4332a7eb64878e6a2fd205993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x80000221000404080000000000000000000, 0x200000000000000000000008219e400880000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1d90ef8348bb566ae5ff2cad599604c1ae48ba2e0c38d7c664b1e79b72f8233c8565a839a97d96bd28c87454e0ceba64c1031beaafad1e1961cf0a0b31a47b49969cfc89795d17b36db0a42b9a67143609a0c46f94d743b02a654293a6497efd9fcc170a384199695933d9be983fab54d320f8e789d69aec5e237f01a34d52603990dc6865866047c34b81962c534dc4b2af36b10871df26b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x80800221000400080000000000000000000, 0x200000000000000000000008219e400884000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x34892716875d63ec7a433daa7ea7070c4b049d73215735a64e9b9925e6e1765a54cc9912cb04e9fd5854bbdde6e12f761644dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x4080000221000400080000000000000000000, 0x200000000000000000000088219e400884000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x11b47fa5b9d7b17e96e4976933db267a70e895e302c46a6df1a29738688d8234d972af69685d2f883cc9bcd22765d64c611ad34997e3a889b576b05a79a99e5b7c614d168a857f1a22bbaf32d3d72e029c16a59af84a11b4473d2ae988da239e54c69b8d15fdd7ca82b0599e39b1e30ad86c50d07241b86c538da637d2a7d5e67c655933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x90000221000400080000000000000000000, 0x200000000000000000400088219e400884000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x66626db6edba1de3345f56db5e6e0c9887b135e9434cd58896a56d4234b99edc2ea7d1410644995744cd217a77ada87b135689066459ed71a9587426ac56d1f19ead8b15bc7cdafde572a698ad42cab9ae545381956e57810b22596890bc96a170db1fcd3b282c16f564cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x80000221000400090000000000000000000, 0x200000000000000000401088219e400884000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x3bd9a0d72a26f19f9af5da8698e4839116296ccd68bc75202ec6b574347925896c344b559e57fa901a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x80000221000400080000000000000000000, 0x200000000000000000401088219e400884010000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1b3cba7e11a439f1cb6e9ea58962b48f0af7243c869b2d1afa945666398d1b3d354b9afc8ab4672d7891567b72a4821e8dc52e3375c137d8298d755b61fb6ddb70bd13f5c0eb773ab2f69957e92e6631c89e6ae356e9df76484dce829d24a98d3dca531e21d3a13e6b2acb95b586967e085789765911b8fcfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x80000021a00400080000000000000000000, 0x200000000000000000000008229e400880000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xaae76bd96d7fe70f20fd9f60064a2b8a71285ff09b11ab8fedc98c1b7c6187d9bff9852eaa44d4c9243c9ab4494df6f44bfdaa856130666b6780c49997c9f2305350e65b9ecbf5cb6c0127ec650adab29ab9b3c83e44619900fc65b4a6e969344b9070832a6bf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x80000021800402080000000000000000000, 0x200000000000000000000008229e600880000000000000000000000) :=
  ⟨k 4 3 2 3 4 0x53c780848b30b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x80020021800400080000000000000000000, 0x200000000000000000000008229e600882000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x7cf21a9b7ed0c39e796d22316f9a3b2e15bec190cd48f153766fb5c8248387052cbe3948720612734fd1a0df3e7c738b149a7efde75b6c40c09833358a41b73d06333c9ee7e9c90c8985bb3e4e9e25e0607d83fc5ffc832d6a0ae0ffcf08be0f6624826c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x80000021800400080000000000000000000, 0x20000000000000000000000a229e600882000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3468df2403532049225b97b8d86ca4b7fba130f0bb2f969075aecee7b472a41cd9ae4c9410698d3ad0c226560b03daf5397c2c133581b7335bdb04c9bb03c1b0c061bde3f441d486476e73606170aedecb9272c101b8bb0ffcad1339a2dc1586acc56f901db9ee5338bdcc2d0699ee31676584da2fe5994e7290cb8c0855da6d77fcb6bc07370b16635f1033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x80000121002400080000000000000000000, 0x200000000000000000000008229ec00880000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x139b1ffdfa26ff9ba00849b5b2585e0c92d781039bb34cd374225b25fe4cb226a55bd37101cda71d9e0a036da99a6767a644b4ca16233220ab871c7358ef70f07913538209bb1ab6192d2834ce4bc3f0d53f6b454fe1a202ba2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x80800021002400080000000000000000000, 0x200000000000000000000008239ec00880000000000000000000000) :=
  ⟨k 4 5 2 5 10 0x35264f5b1f877d4fa8d654dd98e76c68d653d4cd6030fb47592972066a77e674f829afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x80000021002400080800000000000000000, 0x200000000000000000000088239ec00880000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xf4ed62b2953a225c1907600ed681fcb00a9b1dd6997359cd43f4f1a44a27f9831a32c126349a1dcb6ed1510b25c1b0dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x80000021002400080000000000000000000, 0x200000000000000000000088239ec00880000800000000000000000) :=
  ⟨k 4 7 3 5 13 0x48248e29ee11e05b578a1df02573429c139b3dcb25420efb5a7fd606ae546b84d12fea6b6184df9a8a778d0cf21eb0f07b403c5b5ac24fc2c1ed25739d1ad5c47a3da68bcf0e5432d32cc2221b0785294d3952ac7ff7461caded0e6636ae7235d48c194d7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x80000021040402080000000000000000000, 0x200000000000000000000008229ec02880000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x4a4c8d43225fab11ba301a64cf4ac52a992c1c0d0e29fa20b2a1672a43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x80000021040400080000000000000000000, 0x200000000000000000000008229ec02882000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ad14ed31c0b09a4375a7b58e259a72f2219695bad01a993230e940977f521d72268d174756dccd6df75bb967d86e9352e1406e563475ed6038513d330782686034398d3ecb11d73276d02f35c6b75a658532e52a9e7475cd699fe0099595735faf0cc817f64dea9d3c100cebc18666f850a8183a509bcb66bcbc8824e080ede35d0a60e07c361bb79244bdf039e5fd9f502073326a58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x80000021000502080000000000000000000, 0x200000000000000000000008229ec42880000000000000000000000) :=
  ⟨k 4 6 2 4 8 0xaca6404d033f54ad3cc98bedc2b2be2ed32b958a4492503167aa0dc003e4c2a11923ccb127193da033210fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x80000021000520080000000000000000000, 0x200000000000000000000008229ec42882000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x340af397fd0d596d47b5d6d265cde47db3b57d590db1c2009c0dcbf4859873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x80000021000500080000000000000000000, 0x200000000000000000000008229ec428a2000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x15fbc6a1387c25c73581f6b687fe494988fbed235d962a0dd48d7a22df2fb341bf99735ae6cb0276d1aca99a48fe0373285c65a9e968d91532bf506193601ce333559d6e47ce66f1eec1392c59925166fb2b1d8802783f5b481e499af8bf53a69f3912604d12ae1ccce0c59aa9071ca0bc5bad220939a72a0dd2949b57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x480000021000400480000000000000000000, 0x200000000000000000000008229ec42980000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x6ce8850af76fd7c449d26ee78d311bc5091a63535c8dc2fb509fee859780d1ae87995553fab6cb77e2d599500619e38b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x100080000021000400480000000000000000000, 0x200000000000000000040008229ec42980000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x96cbed121d6a9e226609be663857c99c7b63dd33c99952c6096a3503b733553f6b750aee78e5ab267192a7d580d4399c6faa5c20f0a6898ccd133f533993e2c39a27ebd4cb2fe18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x80000021000400480000000000000000000, 0x200000000000000010040008229ec42980000000000000000000000) :=
  ⟨k 4 7 3 4 18 0x1ae80bd0e53dd219157390a1575e644df80d311a3435a65fd7c4e7e25cf3a7f9e18b44b85e679a78b26695e24dd524df08869ca4fd033e1b49e065a56d5ddf7af26f39025e7757237992177b01afcaedf57a3eb25b67a16d381a1c63f8b9ac953bf25ab9a1ae324783274a1c0ddad4f351cc1f1543da3ac071906ef961e676b2fe18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x80000021000400080000000000000000000, 0x200000000000000000000008229ec42980400000000000000000000) :=
  ⟨k 4 7 3 5 12 0x98c7ab35ae4618e6b277d1696ea03d1e668bafcc937f18d3b4dad61e9c2bdce0f6692d969c4bfeb255219ee57561d604ef3ac72a4a960484d2759fa90d490b23ea9e7409c195396ad7a2f72818133848b28fa516017799ac13f78d09981299828761c42c9a42f2988dcdac353cd4868f16b9e95f583758e937c615b8d9521957e0beb8b048136e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x88000021002400000800000000000000000, 0x200000000000000000000008209e400880080000000000000000000) :=
  ⟨k 4 6 4 4 10 0x5b4e9268978ee3f9d9badc09c2029d3f027085cecb6b93e1fa4b6ede743fb724e4a6e0c4739386ec01b0d639971e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x80020021002400000800000000000000000, 0x200000000000000000000808209e400880080000000000000000000) :=
  ⟨k 4 7 4 5 11 0x44f9d26c73b5b1b799dcd0e7c30becae53b1e953fda248275dd2bef3239af24e47370ece726929d1cdc34d074fabff0e0996d7271d4979b0d5203729df096d80dfec230d4e86e13c1fa47bf0d96156c1c391c2d321af148f71f682f42ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x80000021002400000800000000000000000, 0x20000000000000000000080a209e400880080000000000000000000) :=
  ⟨k 4 6 3 5 11 0x6abb76cc17f53af733782e5e74c7b2fd5d98240991ef09be76816cf1676a0acccdd4a6cc276580d1ac07cb66869cdddcee3bad027359530669536c03cd1d609de3ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x80000021800402000800000000000000000, 0x200000000000000000000008209e402880080000000000000000000) :=
  ⟨k 4 6 2 5 11 0xbdb7b60f038b1c9ca9920f5491303e738cee633a58edfad078b800f89916fd62da9cb32cebac906a7234b91962cd3c1eee9415a0772418b089aa56bd97d779e232703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x80000821000402000800000000000000000, 0x200000000000000000000008209ec02880080000000000000000000) :=
  ⟨k 4 6 2 4 12 0x11a9788d11a28c7e122355359afb941950edb3c434e48f16aa4636b5d0eb3b9918d38ae46c9dd3d59a4d4d7aba183b5a56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x80008021000402000800000000000000000, 0x200000000000000000000008289ec02880080000000000000000000) :=
  ⟨k 4 7 3 5 14 0xd3c2848357583fd9c71bc0ad988ef37b77bf73865981e5eaa0732ca2adea072ad94234717b85956ca5ac6b0cef91b8d50089952307fadc7eb4781437096b452af96774bf5ba4d5c8ca7b0089e5456891a85a24dc22e2e52963b44b9a78b98dc665bad91a7b672bb9a37dba4b36552c26f9312699f201d3265fb30c83178d6e341a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x80000021000402000800000000000000000, 0x200000000000000000000008a89ec02880080000000000000000000) :=
  ⟨k 4 6 3 4 8 0x3d419ea77c241988c574fbdb0780fb3352ba780ccb8c8df94a7a224c59a53acbf7ee4823d99e9a07ee69416656e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x80000021800600000800000000000000000, 0x200000000000000000000008209e402882080000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1b2dcb4d667c976f84cc3562a24000bc599aa4fa61f860772126a91a85ba5f2dad0bd9865e0c63b2ad7d970f6bc7c543⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x80000021800400000800000000000000000, 0x200000000000000000000008209e402a82080000000000000000000) :=
  ⟨k 4 7 4 5 13 0x61a000b922dd3835f25c5968a5482477700bc55b78b07a424d178a7244dc58dab2caf2c1cd848a760b0e5b33bdef7b8159dc19b56e4e3329e6e1c03e7687246d7b938cb01aa1c13d1b3340b2dbecec728e7dbd86a65b68bfb1af91f64590b4cb1acab68b6f6810bf572a4fe80cf39e0c49a2da2fecc5becc1ee439e57334397b74f6ae07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x80000021000600000800000000000000000, 0x200000000000000000000008209ec02882080000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb1acac7cde04ce9093a2df3991c576ad9f055dcd02e380da69d34a637d02907364eecc26a9eec07ec66c775903b548e08a4e1c666b8fb5e34a77b419a0afc33a2d743d4ded15a034e053dcf147286d56fd2aee96ee026b09ca99feb65586039a4a689def200847c36db85c141a34d5a53b1a2302763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x80000021000420000800000000000000000, 0x200000000000000000000008209ec02a82080000000000000000000) :=
  ⟨k 4 7 4 5 14 0x7ad8d01baf5f94a5c6f02773d4ace6af7a3e7763890e9bad3a51dc9156046c3709ea25f39e5f718378173a50dc6eb60e6e72e7e23709cd73370857f51ed61b87f4adc7b5c8cf6993e5a25d81a5c8e3b08344bb939788234acd2e463990e98175934c977a72e9655ac7ea41aeb2c3579f548dd6b8d868d4cd21dca5586f71c548d2b35ae0c804dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x80000021000400800a00000000000000000, 0x200000000000000000000008209ec02aa2080000000000000000000) :=
  ⟨k 4 3 2 4 5 0x232041bdce0a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x80020021000400800800000000000000000, 0x200000000000000000000008209ec02aa2080200000000000000000) :=
  ⟨k 4 6 3 5 9 0xf9b602fb4c9f3bfb33521d58a92fb1c9d082763d99b23b7fa289ef51edf9607faed6001893020242dfa25ca9fb609c6d2ad8d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x80000021000400800800000000000000000, 0x20000000000000000000000a209ec02aa2080200000000000000000) :=
  ⟨k 4 7 2 5 11 0x5cf6d6d0ec6b91e9ccd06e9424e970be672973f11b0461d0c5380b3f63406f412694ed225e66b1ec680d29e64f6d94d30f32c7ce62411d8cd33780d523d2d247b1ae95d6400ee7a959d3ca71e57728e1cbe8db7fdadf2c54b3f7358adf7e5c4ed5e9a57d1bc5de8e31271b496e6d8fd999dfc849a532bee57b1f9d771b0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x80000021000400000800000000000000000, 0x200000000000000000000008209ec02aa2880000000000000000000) :=
  ⟨k 4 7 4 5 10 0x91a29ff0d7b4d6bc3824df3fb7d6b97d5c7286ea636dbb37b738ba5327576311b4d31b7ccef63b5af40aed378a2ba1ad635d1bc0b90a3b918682f4c024c89faaaf932212e048e694ce691efa05cac506e68b09cee24c46a933bd8f73f7a235d0e6bb48de55a940e44f9bd2dcd23c6986ba198db1b56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x80000821000402200000000000000000000, 0x200000000000000000000008209e400880080800000000000000000) :=
  ⟨k 4 6 2 5 9 0x125f38782e2ca86ae3052a08b9a2a2d82fbceba55a13b4802e774fb34b48e4b7ef24f16e5c244b427bb6f75ef7373f3b3eb1fc789709cdf80e47092e25763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x80000821000402000000000000000000000, 0x200000000000000000000008209e400880280800000000000000000) :=
  ⟨k 4 7 3 4 11 0xa4fadacd8d099d752f720074e39c95296285fa4d3395c565c4512b3a17e58aed217b8fead25ce0b053bfb3b93209733873ecad6d9a9a17bb9a1c8bf0093abc95e57d918fe533885d3295ccda9b536c76636a657591be94fc8b21382ec7c5caa2dece0d09da6b6ed7d0c57b2a49d6b722485cd3406923b1c560b506f176771db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x80000821000600000000000000000000000, 0x200000000000000000000008209e400882080800000000000000000) :=
  ⟨k 4 6 3 4 10 0x35ce4dc56816592af74e7247d043f6549afd40be18ed0bc00139eb3c5f67abba039bd12c0b8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x80000821000400800000000000000000000, 0x200000000000000000000008209e400a82080800000000000000000) :=
  ⟨k 4 7 2 5 13 0x3958e2b456dced4bb7779ac79aed636f85266b35d8e0984d2ae231cd6ed41763e13b482b0e4b726ab46806a572e3a871c724456b9ac49d2d9e0baf0a9ce7886a27804a17186f415bb5aad54e0ca825c6beae36b91682b297e1939709c2e5412e6b8489eab5860f6a4b4266a9425f1c469b15a25e950825d4ac795aa6cb104e7139542e558640e299a4adc7b4341344f42f6cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x80000821000420000000000000000000000, 0x200000000000000000000008209e400a82880800000000000000000) :=
  ⟨k 4 7 3 5 12 0x1499a9ef0972e0368685cab758481049c8d82dc7b49421a210bd2449f576b6b7cd8e8a6484c9285c0bd4d32c3294a6e6b1cdd4ab61d2a5735d29926fa5322503981759c447151b4d6ca7e0b2e45157ea1483dc64cd119eaf7e67536863fdcae6158e3686dcfc0f10ec675931211f44bb0c99f5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x80000821000400000000000000000000000, 0x200000000000000000000008209e400aa2880800000000000000000) :=
  ⟨k 4 7 4 4 11 0xbbee577da8afcc1688d3884fb2c3c4bb82d0a6891af63fd6685f72e37268a69b594a00b9ee5c624f550bd9791b8ccb2c2e6cb286ad6c109893eda3972d28490bd4d8adc9dd379ac344ee0d200b9b0ecba15e7215dcb4adc8909ec7bcccaee79538a3ac2a9cfeb42763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x88000121000400800000000000000000000, 0x200000000000000000000008289e400880080800000000000000000) :=
  ⟨k 4 7 3 4 13 0xd5d825f0f5512e0ccd6382912f01a995fe7076586488874cb37b2cb98a768d44be5763d221ac881358b073494dd44bd97f92875a77fdc609761c9fe78369b0444d09d6d83d3899c2b3da9da46b118ad2e4d1aa1e69098ad6ae4669554e51d699809b07b53f5ca2ad07d8fc7835fad6be46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x88000021001400800000000000000000000, 0x200000000000000000000008299e400880080800000000000000000) :=
  ⟨k 4 5 2 5 9 0xe52ae69dafd32771864a90cc0f291bcd2e461b0cdc48dabe54e09d2bfda27e521e97b5213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x188000021000400800000000000000000000, 0x200000000000000000000008299e401880080800000000000000000) :=
  ⟨k 4 5 3 5 10 0x276d1e5494c170a6ad380a87a57348ad7cd58fd0f4e510e92a0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x88000021000404800000000000000000000, 0x200000000000000000010008299e401880080800000000000000000) :=
  ⟨k 4 6 3 5 12 0x55a219e85f538138248933c86894e102e6ab2a65a136ac96a711265a1710959af64821305a5ce6b05a033541a3cf52e11e3ca1c1656e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x88000021000400810000000000000000000, 0x200000000000000000010008299e401884080800000000000000000) :=
  ⟨k 4 7 2 4 14 0x2d3390ab4c97851921a953304c8f86c893f080e43d12e14d58f3ecf65ab9a4a739038f70a65ee3c44b89e9c2513d031d2b11cae2910cf1c4af0c12c80a89e1433cd7882c32c60322d73978f10f7e09e44642b4e90fcce564441a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x88000021000400800000000000000000000, 0x200000000000000000010008299e401884090800000000000000000) :=
  ⟨k 4 7 3 5 13 0x153633878723b8d04b4e664bba1ecb52825ae4385c11cd689c0444e0ad15a142e08c568d0b885cd645ea47bca97301f2b8f185a2bf867e96a7b35a995912446688fc33c308b064f4ac1cd36d1e22d4a69343bb5329b534b98d01203c1da5082bb0bfb32b9cf3089b890e94e4e7000f52d59173424ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x80000021000402800008000000000000000, 0x200000000000000000000808289e400880080800000000000000000) :=
  ⟨k 4 7 2 5 11 0x18b4cffcb4da457784f148f522cdece69d20772fca56849a82d16b82591677003a9b5342b7095db325f5e570e5e4f6ce23db3970c6bc01917ea276a64350b897c5a2516ed79a2c88d52e34ad12bdd09fa950198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x80000021002400800008000000000000000, 0x200000000000000000000808289e400882080800000000000000000) :=
  ⟨k 4 5 2 5 9 0x2a6f9c59a353b8816f67da9de3401e0ea6dad28562cecf722a773d3561bad32cb227002ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x8000002100040080000a000000000000000, 0x200000000000000000000808289e402882080800000000000000000) :=
  ⟨k 4 7 3 5 11 0x5a70bbcda1c245be2b6c93c01a502409c97f903a50264f1a038f314cf714856e3daed2074ae9971972968fb407721e74a25d9fe76bfdc39e0427fb47bfadfef803884e54b9de76d6ff31aa3871c62059d96a94ae5ca9a5c7a2f3a593e81d7d94af2bcc2e68920e301ca45809ebc12cc2cf09ced03dcec465911672e0ab8c5ffca8e0e8793e2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x80000021000400800008080000000000000, 0x200000000000000000000808289e402882080802000000000000000) :=
  ⟨k 4 7 2 4 14 0xb9ebf37a6782f9cd32136cf49c8b322cd4af254dc7fb66fc05cf32dc74b331e6c374a53d349aeb66bd426a16591ad598ef4cec30990d612580c1478e5d28283fb857f1f55962b44b3ac469d14dc0b442ed65459ff3b3c86951fb9d5288c5935a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x80000021000400800008000000000000000, 0x200000000000000000000808289e402882080802080000000000000) :=
  ⟨k 4 6 3 4 10 0x234e814158f04ed2271e5b3a53af18ad3bc09838423fab04fd5b7325e282cef00ef548d373abc1e2e7cdb95c46c711b04c2fc7a13ccd87cb321666c3e5990959c264b3ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x180000021000400800000080000000000000, 0x200000000000000000000808289e400880080808000000000000000) :=
  ⟨k 4 6 2 4 10 0xf5bfd8cb60b04bda7ab0202ede332323eb9cb9271095c6db4fb54d1d663f58cbb38ca578c8e7ca7173eac73aa5d28e059a4d23d6cf0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x80000021000400800400080000000000000, 0x200000000000000000010808289e400880080808000000000000000) :=
  ⟨k 4 7 3 5 12 0x664d7a90847bf5b2bddfac948d2688d824a65cc2cd44f2242e6a94cb984c12398b36315ccf8e092984d3bdc83ccb863a5a5127d447f5dbea47b42c933525230481f7190982cb824cd6a572e30cb3a9c42e94eaf099ad1ee942e18ccbbcee10abc9721a25d9b98b3c79804aeca541e4a85dd96588d76a17b3da9398b311a8a7109813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x80000021000400800000080000000000000, 0x200000000000000000010808289e400880080c08000000000000000) :=
  ⟨k 4 7 3 5 10 0x10d4af63afbc8f734a537669b419fe52ba577dd08d998e624ccef12b09a4d7e089a2ac2d09f2fa8ad6afc7190aceb2573d2ad347b9ec59a456f560904a532e617791e170c6d58ad2e62fd8f5360fda1cd86758f639ac86826ff6b914cd7b4c392ca6c931510aad703a71b9ae7b202ffe24c134c9333c261da44b98e6b151200c7160ad63def459e160db13874636acab723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x80080000021000400800000000008000000000, 0x200000000000000000000808289e400880080808080000000000000) :=
  ⟨k 4 6 3 4 10 0x52ca8d67304b0c2609f561ab301b7b4b98f1ab056ef2b35b1e57398ce01a5ddab7271b408d7c3384db2126ce33ca278609695b2b28558c19c6d3ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x80080000021000400800000000000000000000, 0x200000000000000000000808289e400880080808080008000000000) :=
  ⟨k 4 7 4 5 13 0x468973aa572e9b583d04991eed30026b0de80b60ebe5adcf39b2db0c7062b349a021b8f0d36dda64d13bc3399b634aeb6b1ec03374d9cebea23ed5fe06d59a5496952f9cc936544b025f18f4c26ac04d6804a71b53bc33703c4da0a236db6e4de6d8e46d5faa1f1ce2b66674f1a3678bcb8306745eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x8000080000021000400800000000000000000000, 0x200000000000000008000808289e400880080808080000000000000) :=
  ⟨k 4 7 4 5 13 0x194a7abc8394f6a6af32a62ced8399590c3a9ab5c5d4deaed8e4e1c99aa70eb0e6a85ceb0e54ca6b1ed8e4e19caf1e6b6d9b2a1009cab537339d5d4db5c5d84dc144eb6e7323ed9e8343f603700de0e9ea565d13abd84e36971c0ad70038da3cdab052bc0e3c16febc5c9624f07b19b210fc4af329ddf884e19b2d9515ee2a38342e3903060b39583f1745eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x80000021000400800000000000000000000, 0x200000000000000808000808289e400880080808080000000000000) :=
  ⟨k 4 6 3 5 12 0xa99bd336589741a4441b8390b59cf06d9f35d7b5396a5e6991a1339926d38b84bd89aec867784f46ab354e1f8f764892dc4a90d067228b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x80000021008400200020000000000000000, 0x200000000000000000000008289e400880880800000000000000000) :=
  ⟨k 4 6 2 4 9 0x163d14f6dabdd1199e1177d6feb5b4abfa938ad10a761e5b5af94d97339b87ad7438ca3f5f6d66fadf16b132e763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x80000021008500200000000000000000000, 0x200000000000000000000008289e400880880820000000000000000) :=
  ⟨k 4 6 3 4 10 0x396c7e25c831729e9379be92c4f79ae486d5fdaf8c80267f35afd207312629a4b33b1eb35ca55a4596580d4a39accf94c7359a75b91ebcfde8523f8246662aa5c73f85b5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x80000021008400200000000000000000000, 0x200000000000000000000008289e400980880820000000000000000) :=
  ⟨k 4 7 4 5 11 0x6dbadd76c668b8e6d67438bd56b6dc686e45aca6d9e34232cc56bc0a71901b8782a380d8aec2d7a5fa8a68875473248e324dd26f433238fd5b9475ace6b8d066b729d35b558f8bc1a3f857badc191b9d73adcc253126e42cbe498e306898e615b8439ad780a271b4737acca750cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x80000021008404000000000000000000000, 0x200000000000000000000008289e400880a80800000000000000000) :=
  ⟨k 4 6 3 4 12 0x5368f37aa70f2790da3b11ab466bb186442d153c4c6d8e46e5e63d48b8ccd31cee1e3334cab349373238cb9fafac57ea0014adc6237db476bc583cff2538c5240bd0fd73960c9ad703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x80000021008400400000000000000000000, 0x200000000000000000000008289e400884a80800000000000000000) :=
  ⟨k 4 6 3 5 10 0x46432039a2be92d415fa95fca17fa973e51bf2be8ab32f7365348a1419cfd864c7033a02624dd40f8b60ec1d60432fb9965cf525933c6fdc93381e505705ee60f623255db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x80000021008400000000000000000000000, 0x200000000000000000000008289e400884e80800000000000000000) :=
  ⟨k 4 7 3 5 11 0xbccad925301bfb459964cb1cd05c1f9225ef20c026e4d5458e5cd34772e54e330749a25d268137265ced3ead495258270b12f19b66ca7404cab8e659c3da953c1a55ec0f70a3afd44bde40997729ecdee5f5ae778078fe0adc9913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x80000021800402000000000000000000000, 0x200000000000000000000008289e408880880800000000000000000) :=
  ⟨k 4 7 3 5 11 0xc5b8742e9973ccec42671995018177b68f0c0123a9b8b3323097dd699d995dba1aedde5073d8992d2672758de70038ca1302e0b158381eb9025e609a1ba60a26d9e81d649deec5ed6ef75e761ddeeb921eb3a10372f8bc492a962a1d3975e0fa10365c0f937f5385af302c9699d86b832ff9c181689c38d617658b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x80000021800420000000000000000000000, 0x200000000000000000000008289e408882880800000000000000000) :=
  ⟨k 4 7 3 4 12 0x3b6997438b70c99742f7dd03ccbe50b3051679d345bff3cae8765e6409899057b872c7255843b05813d6b8dd3e301b73c51a59e3b50f8b6583316f5912fa7d64c9e2957c068938658da39577971e5603dac1732042cc6b45a648a4335e543f8ecb34d6d55a6712d050cafe4b10972bd97b2d0c09990f75f887a3f8dcb01b6c35a1d29900ff1b2e5fac12f5926fd0cab01933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x80000021800400000000000000000000000, 0x200000000000000000000008289e4088a2880800000000000000000) :=
  ⟨k 4 7 3 5 14 0x467298e8b48f20d78165b414cbb635e07b93b0ed650b03b940d1526810c0572ba547022af19b39571ce73b96aa1c32a6893fbc23a9df2f65a24fac2b8dad78d6ca55f1be739580f969254cacab71ee673e7b1913acd1eb3432b8cccd80d781763e2ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x80000021000400000080000000000000000, 0x200000000000000000000008289ec08880880800000000000000000) :=
  ⟨k 4 7 3 5 15 0x114b91dc894372fb9b4cf95acd99a5dd3ef2e7568a1902c5c055d0dfac49d2dd23542ee0ab99a84225cd22fe904be561597059bcdeaf547b3f790c7bcd6ae558bc97f90181164439f2535c8dcbfe9c7c5fe40986893ab130aed9d174b59e26aec7b8b48fe239a6a0c9afd63405873ccc889a234a3a4ce0403748d6dce1317b289771e5f45e5f4ce5c11be04721a84cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x80000021000400000000000000000000000, 0x200000000000000000000008289ec08880880880000000000000000) :=
  ⟨k 4 7 4 5 12 0x1e6ea7ce13459c0c14caf2e711ae48bfb523c3e897f561a12199a95451ab8cb8c7fcbd335a84dc9a966b45c3f217715b6a6d97be71b4a77430fea2e31264dfab95d2f038f25e252b234dc6d9ee4b838677935b03eb35348afe4f16615c8daee8119e002be2dc64b8bd1205f6cf66e019e8a6ea6e4fc8f68c85e7ea63e2e2b3533d2982d095166cbc5e65c7565ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x200002100a400000000000000000000000, 0x200000000000000000008008209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x154f59b1da9547771a30222f28ff7c8a9eb69aa901be5bd7a36ade69555e3972ecb0e62a67db3320360b2ee5555e0c06ea60bac91770091771ccc725cc1a8f15ef8e5640e4d8cf64e78e7330e68e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x8002020021008400000000000000000000000, 0x200000000000000000008008209e402080000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x3588042bdb157fbad185b6685487b39f7beec2dcd0bcbd1a8db3ee6edda7decf3171b6ef0195ec66f2d41d8fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x2020021048400000000000000000000000, 0x200000000000000000808008209e402080000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x3cd0a23c044d0e23053e3ea41c4d29b05d4e8c02d58659ad1e013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x100002020021008400000000000000000000000, 0x200000000000000000808008209e442080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1b35f0aaf54b17ca2ff0a10c6695fc14c7becee33d70a5c7bfabf562e3c19b05e0017633e649d38f7249ad565ce39ea40f34c02bea1fb4b1f5173e5bad19aaa9d0a4bcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x2020021008400000000000000000000000, 0x200000000000000010808008209e442080000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xa358f55426512ef4f94f98160455b63863e36b802c36b95b159812db649022b193f9627eb57e16c90265cfd4170b54e1f06aa75981770e4141cdeb5db63bae69c2b1f71d13d7dec75ebc7bd59aa6ffe7ddef0dae2eb0279901a7cdcf57b13467976d73dd50d2ee2ae3aaed985a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x4002000021008c00000000000000000000000, 0x20000000000000000000800a209e402080000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x31edaee40f9cec77c41b77a53ce2a01cac7034da4b99e605028abc775ead2e6e4cd59649b908f92c523c7b80e12e5bd62ac36006d0618d88e58cd23c400f46e34bb88948f3c49bbf492e3cc0674d57bf89cb1278b6c7f74b4a4eac57cf290188d1fead7b4de326e9a43770bd4379c9b7029b9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x4002000021018400000000000000000000000, 0x20000000000000000000800a209e402880000000000000000000000) :=
  ⟨k 4 6 3 5 11 0xc7b9df4e15dcf29a47a50075914db7edb9105772d16d5474b033499f460371c25971c1dcf01c5e67c87b916e4fb87fc884423c23c411ec069c7ad9748c901a73ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x4002000021008400000000000000000000000, 0x20000000000000000000800a209e412880000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1648b3a772df36713dd20d83b925320c764e3654dba5fd17381a53929d5e7402d92c98e58cd7ebb171f1b4ab2c8576ba371bed23f18e707ea2e62b75d5ec374f9b4c2b1eb8e50d69a3bb574b7272415eebc6c82bdff4ce15b8c06985ac4686e11a6311a399c8e02be8e46e580db6f88d22f9223853ef2301933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x10000002000021008400010000000000000000000, 0x20000000000000000040800a209e402080000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x57a3a397ab905394b4d23eafb6ddcdbbc78299191c5660b57ed33a281c9e71f6797e4939491cc6caa0af6a36c6b5f1799a5ba03bd2db08ceab053a7f5b24e87b72305586e2f6855ca653cdeaba33262e64acfa8df9b8511685a279bb81180d5be6f02b2d3803⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x2000021008400010000000000000000000, 0x20000000000000100040800a209e402080000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x8dbea6789dc88794a67491d3961bdcd56d3e2f57cbeb057ab5bcdeab8ae0f8bfcb8face94946397ca8c15a14e6b22e533b44755d46907db935cdd0b59a9cec8a807090505b6dc6d9a75783079fa9d3687b7ebf512c4749fca33abce81b44f9ad6b11b37a53a4f1e149b6abe46e3d86d8fac2919a8abfb2e440e988d0aebb6cfc5cd645db7466a37ea22cafa4ddb9ea8cd6b11a79467642301e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x10000002000021008400000200000000000000000, 0x20000000000000000040800a209e402080010000000000000000000) :=
  ⟨k 4 7 4 4 14 0x65756fe3c8846ad166c3fc5a2438f99af5c49973da620422e6b61bd7e873cf3d5cfa5e14b2e3b1a4e5b6fc130e71ce2d86b9c9ba302b2cacde2f6855a52ab05e2d0034470abc1ef095aedb7ea4c466802b1d9e66f4a72f573c22c069346b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x2000021008400000200000000000000000, 0x20000000000000100040800a209e402080010000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1092da45c269d182d9620b788e2c969257204d4cc716c34099165922b5a44c5a17d765cac356b4a15735a355fd5cfb4fd6e37d7d37ea6b8a798e32ac6ba67ea6aebc854671c05fad4685645a52abbdb3791f519ade79b661e3c0208f9576e12339a6e4511603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x2000021008400000000000000000000000, 0x20000000000000000040800a209e402080010200000000000000000) :=
  ⟨k 4 6 4 5 12 0x185eae68d52406451c0e68c09a4deee2a67024de9c2e635334069330191756e35c087231eadf2790d380a9c01f176c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x2020021800408000000000000000000000, 0x200000000000000000008008209e408080000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2b5a8cb643e65b5eb811f19986db25665b48f8543e0e7ccc61b4cf75de92301b8c8dbbfab0c55ec7fa8c3005c87a73b42fe043380d62c83cd23f8de3385fc0957b0281b9394905e666b32106c340f22e40cbd1d16735cb8a78bf07ddeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x2000021800448000000000000000000000, 0x20000000000000000000800a209e408080000000000000000000000) :=
  ⟨k 4 6 4 4 12 0x1a6ad0c7a9c02b5a4b50bee213702cc73a85a083aa7915e487e8906d08598ee12a7afc675d43d14c776cc67b20c7fa731ef8dc694018255e04975592f4f45f1813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x2000021800408010000000000000000000, 0x20000000000000000000800a209e4080c0000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x41d43d9fab47b21ec9cb2c9647b70b4ceb504eab4498fde9c80381aa79e4330109b2d9e000b0cc8cc76ca07b274a1f55b93466d35188773e92c5eabbca12aacb0e65b6050da9b25e578548159174be5332cc768a1567bd783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x2000021800408000200000000000000000, 0x20000000000000000000800a209e4080c0010000000000000000000) :=
  ⟨k 4 6 3 4 10 0x85a4b9b4098b34bd167e2e8b3c09e8a98205d9967e0c57a6794a10c768cc55c905762522b2cce962ccebb578ce05578e75ce440372f668e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x2000021800408000000000000000000000, 0x20000000000000000000800a209e4080c0010200000000000000000) :=
  ⟨k 4 7 3 5 13 0x14b50800c7fab1cb2c596ce2bce263faad3ea6f16ab7c8f9a38e133a498feaf02f133dcf648de448aea5a43de68ec5529ad5562ca2fa691c55798b1937972604c0690d1b892b2c69e64042612a61c84c24580a03d1b05a7098bd16c3ee79378268d420cc779974e330f5914809c22c01a372799c199167c4f5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x2020021800400080000000000000000000, 0x200000000000000000008008209e408088000000000000000000000) :=
  ⟨k 4 4 2 5 8 0x13efa732aa29eab3edaccc9279f23e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x2000021a00400080000000000000000000, 0x20000000000000000000800a209e408088000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x41df3a1f1466370da4db9499f1d1a64cf059968b35d0e85e53e5f8dcb7cb903322e86d63ce6f9725f4613483e446da8aacc16ed382f430e95586580f8a86fcdd0e4c3b9a497c6c378a86e9683467b9abfef093ddd868731a7737c78b8dfbbc2b93424198f7287625970940e3151ae29f1956995546e4580eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x2200021800400080000000000000000000, 0x20000000000000000000800a209e608088000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xa973c56f900e73805b8643fe7dc3b8295366efb559a0ecb948b74e0516b9aa0c6b1da34dc42352aea487def7935bbcf888421dbb50b01036663941a6b587035668cca691000535be30544b73c6ab746ccc145bab341ca5c0b70501b0f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x2000021800400080000000000000000000, 0x20000000000000000000802a209e608088000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x3282e0759bc9f04e05961b5a98016b849b7dbd4ed366edb76b8d159e576aab05fd766f27b6d30458920980c1508977be1e46755b2e5411a8d146c0f8b51be351ac762eca376e31d99d2b118c0653768072004c102e2c5a62b0d1675dd82e07390e6066eb4f1fe483e27a4b8136ba131f66f96c54483b2d57f2248059c162f88263b100f158fbca73dee492af03027b5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x202000021800c00000000000000000000000, 0x200000000000000000008008209e408088080000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2bec1f6a2cd326b217ba9e44f18aa0eaba9b67d2afb5a922dba59ff46df59baf23ce54a5ed3d4aaa97b4c5e580d32992a0aa0c296306679950183a5cab894f216309be7e212703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x2200021800c00000000000000000000000, 0x200000000000000000028008209e408088080000000000000000000) :=
  ⟨k 4 7 2 5 11 0x1795a10dd4d8fd88b5c853bbc85341ea506d8d521dd4b7278d57080f81fa87f055c5dff41fb77fd62b7026a6e4d3244d4a1fce53bd4994b179b576dad5ea6b13c67638195f59bc82572167171cd195f76b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x2000021800c00000000000000000000000, 0x200000000000000000028028209e408088080000000000000000000) :=
  ⟨k 4 7 4 5 14 0xdb617c396493201b6d34c0ef691e6921b9354f9ca94b9e556cad5f8f6da4465ea5954f9e16773fb05bd325b26e4eebbc7d8f489cf08f42de6dc623f52ccd09f364ccbaad12a4873eeabe792c3691f6390fda18c07db555e9d91cbd5e9992b2c59817334cf0ae780266aa25f2b918e6071e8b48b98f54b43f8d96b30732cafaca44e73036bf180d16b2a9473c765a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x2000021800402000800000000000000000, 0x200000000000000000008008209e408888080000000000000000000) :=
  ⟨k 4 6 4 5 9 0x555505a80c755aa64b80f536da12e74192d3e1178c1dab94b843e26580d95e8e7e9a7cbed990b302e9323⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x2000021800402000000000000000000000, 0x200000000000000000008008209e408888080800000000000000000) :=
  ⟨k 4 7 3 4 13 0xab706d8c54522ccc90f74cd4cf008b7bf53d86f77b1f8821e245d560d921c59af384c0d16e0335b2d0e84c96d6439c2d8aeaf32dcf299eabe241933c5abc81a435bef2af31b3087b05c402c909f29a579acc5f6ed96ee2db6209699c8bd3e853f0cfe4658a6c55fc59a75bd896f0b5c66a87f201cacb705c7658b302e0759ac80f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x2000021800420000000000000000000000, 0x200000000000000000008008209e40888a080000000000000000000) :=
  ⟨k 4 7 4 5 11 0x16a19e9ac4d866962f79cac19da89086b9345bec2b4cbd5b07d5b632b7186578e4eabd5739a8b772725658178897c6ca0b739e75bcf3e514c0c2855dd39696ce2fb45a3fb34dd189d66ce63f1933e4de744f21ecbd0e8133384c2ba1cd30372d170baa5ce8702f36a1cc6036e729f38900e07b1293f9260fec6faa7124300e05b117980d03dcdfda1c718b3caf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x2000021800400020000000000000000000, 0x200000000000000000008008209e4088aa080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x18360f64a589b27a13806306a98e135c15edc82402ef3b5f7b8fefc8935da57b31ee6d124331ffbccf2d479c7dfe6ef767b1ff926950bdbf88af60580d8eedc24ea15d2001c09b5c240f6acc6bce136a45c0f2a7396aec7837f68d76a57f63b8c1a503d96692adcfc4dce96c005ce57f120b3a512033daf2b2beedf80fb83b7b548e66d9e21b64cafb0c81817334c70936f067a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x2000021800400000000000000000000000, 0x200000000000000000008008209e4088aa0a0000000000000000000) :=
  ⟨k 4 5 5 4 7 0xe5a0c13dbf4fcb67c280ea9878b745805dab646d71a301b0d2aed4e7aac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x8002000021000c40000000000000000000000, 0x200000000000000000008008209ec08080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x44e882c1ea50498cd726c723eaf2ef4221e07f39a7ab31e374bbd6b4ec216ef4a01dcbd9ee614c76e41cda0e3203d6dbe0704a9f9fa90b25bbdc9c90b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0xc002000021000c00000000000000000000000, 0x200000000000000000008008209ec080c0000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x73b944b7b8cf42c1fc4d42e94f2c59630ca298ed16294fb1f2f95177fb25d5a07aaed479aed86d43f6805a97637e8cf4206663a5ac34198ffd87a3d31fced217788b1f9e46fb7a55e6881dcb2b86633584977239e14c19b9c649cb22bd18ad92e63d247f5e7b34cc0dee609971942ec624d33b972e39b6e66ad42ae4e4fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x8002020021000c00000000000000000000000, 0x200000000000000000408008209ec080c0000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x50fbbc99c4c344f5d14bab21ac34cf75d0dc5c9f5755f2a1ee4bbcd3d58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x8002000021000c00000000000000000000000, 0x20000000000000000040800a209ec080c0000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1b912ec569423fa662fa9abcc49d2d90568333cbe62b10a5d8c46dde47be62babc55cb454488d11d536e00ebb68f10cd19a2cc2bebaaab72d5066f92ac668cd16f87a9a3fb2ada1e54035a74b7bf7cb1e21f9c2e2bcd3363666a9e3d86896c4e58ad1206614e1614cbf0ab455484b2a2e5576abddf267e8dcbd55ef3b4abc7b9bbceba54a5e8c0643673378679803f1b9059c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x2200021000c00000080000000000000000, 0x200000000000000000808008209ec08080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xd977cfec43a13552e667cce650e2b50fe342e58c4e526215698aa50cf42e23c6835e698d8903b3dce50f2be91ea465ded23c81739543d09ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x2000221000c00000080000000000000000, 0x200000000000000000808028209ec08080000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1c6f8795b82add8924cf6913ef4c80cc67b71b89e00cbf3b2756e9e034c31867b44f015dbcf0c32e0b45135db155a7e71554cd66a0381f16ca6158045350f1201a2db2212b7edbb5cc7658b329a07e233b10921b40bbce90c8c6c406ca0b9260d0de272c54578b165934256683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0xa000021000c00000080000000000000000, 0x200000000000000000808028229ec08080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x95554f926543d01e7cb85743476d9ee4b2e699f23a21352536666acb4f894edb242482eab99b079d3bc8d29f3588d86dc756924eaf01351c458bcb25bdb07973221e4020de688e2fe90bb3ee0e83c4f7467cd1d322e1648c4a44f192e767b25ad5cc11ecc56643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x2000021000c00000080000000000000000, 0x200000000000000000808828229ec08080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x14f4fbe1e1398c772adce83ffe3f41f3c4e87b649d8eeeb4cc376da5cc86f9ce9bcd6268f9e0877b0dc964f526676ab4f69b2d65ab4d0216e35490c72d59f646914284ddee5ab3dcb13926c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x800002000021000c00000000008000000000000, 0x200000000000000000808008209ec08080000080000000000000000) :=
  ⟨k 4 7 3 4 13 0x4696759bbd7456b44688ebce07c931a610f5d1333b57be8982934a76a39baf3cca40bc231dd15d7092ae8a990678f574f2bd07d5aa92d1190f3de67998ec96a3c5fe70e2cc73bd78b10745a13a9a8961e15acdf05aadf3bd4de0059c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x800002000021000c00000000800000000000000, 0x200000000000000000808008209ec08080000080008000000000000) :=
  ⟨k 4 7 3 4 11 0x3d295cb959c6ed4ca675db8f9d30fa23719916237ce141198ea2bae52e780cc80638b3828675ddebc9984b58ff71bb50c7ac97cda54522bdb0fce3b5728454c45a9126bf560fc018b31da0f777e20c96de76b44a0caf7d5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x800002000021000c00000000000000000000000, 0x200000000000000000808008209ec08080000080808000000000000) :=
  ⟨k 4 6 3 5 10 0xdb666f24a765694e92872e759866b57929f9a917e261957427e94cb533dac3f50039dca0f8bf5b216754e4eeba9ae4414af22b6a6e931cdd2e9fb91bde1ff28a7683dcddfeb4aba13dafab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x80000002000021000c00000000008000000000000, 0x200000000000000080808008209ec08080000080000000000000000) :=
  ⟨k 4 7 3 5 14 0x1ea079d0f6dad81daeb7ca016c12988d8553f5695331dd15d63b58f10e4891003b533d976ac7e29bce825a6626896db44f220a60c0ccbc7a6b131672912016545ee6686a63d83c0605a2cd323183a6c46241a13acb56b971ac30509d2a1e22a8f287ed10605c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x80000002000021000c00000000800000000000000, 0x200000000000000080808008209ec08080000080008000000000000) :=
  ⟨k 4 7 3 5 15 0x25a4479c2eb274b1db2e3d5eb311a60e8b588d7bd4ab22b4cec4eac988b4995db07e969f8e94594ac5ed647d625c7f36b100889ed40e89c6b114dc7ef9ec587b0ff98cd697cf4201aa4e9816c441a13c4f2993ac6381c33bce9f7940c3566bfa91663d51c91605e8c1ac9d329c578ca96a818857feaeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x80000002000021000c00000000000000000000000, 0x200000000000000080808008209ec08080000080808000000000000) :=
  ⟨k 4 6 4 4 12 0xf4f12677824649d00f09e8579bd8be179cd4d16f32a684e12c30f0fd3942e059826753426ef752127a026e1e63eadb6d8e5aaa7da059d037a63fca755c756bd48b318168eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x2000021000c00000000000000000000000, 0x200000000000008080808008209ec08080000080000000000000000) :=
  ⟨k 4 5 3 5 9 0x179625aa1f346232206342f536c7a47cd18e0a1331c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x2000821000402000000000000000000000, 0x200000000000000000008008209ec08880000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2be81e67cd2a4095247fb6da910b8a4cfb675e45ad3171b7af2bc236136c2cf5767b24f5f6c56763ba10da6d2d5619e597e7d588c5636a13020642652b4c790ba7c92163eacd30db3e28daade86b17d5e931dbd7eaf6df0dfc92acde76342e0453b418cd92f6cdccf77250dd1955d7eaf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x2000821000408000000000000000000000, 0x200000000000000000008008209ec08882000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x19b3b919205d5337b1f24cf9dff7080bc916b8e252368a666f5f4bc5d8c3695ee6b026661b4cf63cb243450e4cd7264b6c7d786dd1f29f16b8b9afd614867de38058d361b79f02ea7e53efa30aed35282a1cc0b418ac244b948ea942f398287897339ac568ad827d583f19650fe7ea11abcd930ac9ead076c9262b50e8ae4eaed8ace73824bd0d92d2c36c73c70be16f72604f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x2000821000400000000000000000000000, 0x200000000000000000008008209ec0888a000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x21b256766f0a8d9c67f24ccc398a7c62966e2b4f88335f180d3ee9443e57a1b99ad61acdece2b5068be30e60580d63c1fe073d582e57a36b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x800a000021000408000000000000000000000, 0x200000000000000000008008289ec08880000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x2d653251cc7fa0cd68cf9a6485b1af15a03f2c131fdadd7c7d9e402966325aa94e6201680ddad5a0e737d9afd39871ed0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0xa000121000408000000000000000000000, 0x200000000000000000808008289ec08880000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x5353bb4d94fbed41d97db66b42e0acc43a5361aade49d34688322e73820bbf1564bb4d42f0b70b56765b0d9258b28571cd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0xa000021000408000000000000000000000, 0x200000000000000000808008299ec08880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x34d69a2325a1accc425365a948e1168a95f18e116db488c35699866bce96a9a908a05285da9061b4ce8799f0e96215d5708526b22c83a85d336301fa8280d0ba50abf1d2df50eea591e091f24c86d5ef461913b50004192757bcba1b1943f458c8f31f160d55b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0xa000021000400000000000000000000000, 0x200000000000000000008008289ec08888000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x15a392e0e48fae33497322f9399f014b3db6d566230e62b48f11b5d9f55967dcbecfb63fb3c0ef307b3b332e61357bf2c0f960fb567b3cab311de57baed5ef57a0f6929d16d36af13933ccb1cc97691ed5f2c936b953e90557f9708992eac22c06552b672e70cfd30c261501e6933e7b2c26c4ddbc69458b3a481e9207b5b2d0629cccd5162cc855ec548f54a1ec403b2b3da13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x8002020021000408000000000000000000000, 0x200000000000000000008808289ec08880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x8d400306c73ddb1b6afe1fac4edd3e5353ec6b12e9a0d868133e7bb532e5e1804d56b97050b41f97db4afeab7db2be9f753f1faf4dc9f6d40e3451fd77f054fb5c045aae9c2b1deb8cf369b2bdb8d7aea4e4d3374b1a162cd86b0d09b7db04fba1657f14a1f2563bfd8287c92f359b7dfe2492cd123ee57fbfdddf513c4e4979e172aaa9ccafb459b97803ba663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x8002000021000448000000000000000000000, 0x20000000000000000000880a289ec08880000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x997004f9a7df4fd487628dbd447f5e15355127e60b247a69c72fe6ef73efe79521d32aae3eac098a1571d23f95e72e14f569f7d3b8caad9a2a29f35a454e5cf6fb952f331f8c063b483a444ae342c0ec34098b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x8002000121000408000000000000000000000, 0x20000000000000000000880a289ec088c0000000000000000000000) :=
  ⟨k 4 5 3 4 6 0x2a5c805e130c47c6887352ff6e9d11a60f8c28e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x8002001021000408000000000000000000000, 0x20000000000000000000880a299ec088c0000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1a0351c3db93a2b059312ce86c919e2b444f9ce1ed3324d86c5497c580d824a60dfe8e63c82115787d94d04d1c4e311a0b95bfc8adbbd8a966f477235461eee6aa437653437f67eaf720356b3023f243e2d69c2bed52b1b330a6f952d3eafe9ab42a7a74b5a4c80f470cd5691dc4ed263f77a2f3ec88e86c92a5c586668ad3e2c148e2583d5e655a3cc73a901007e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x8002000021000408000000000000000000000, 0x20000000000000000000880a399ec088c0000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xc30f203c69375264e037ecc438d3460b496c558dc9d5aaa73c7a3d6dbd58e4ab8495e13ee77b1ad7f96dbcceabe0f2c064cc16e9c37a35fabc56924aafdde81bfc3d1de73d7ad6b9318d3aac46e07446e1ef424d86ed72ccc6baad5a69e1980e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x2820021000408000000000000000000000, 0x200000000000000000808808289ec08880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x9cd57a499ca87374fac7d52290ee36999a08d22ea9f178cd74ca934e6e4e92cdc86b176a58ee2f14a9e1b55bb1207c5b8d52273316354b176a4e446b9384b8f0b14b8d2a6b378a53e78d5c6fd8e4c537db59d7ce78b71dad718dc59134a992706659f37af966bc9694⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x2800021000448000000000000000000000, 0x20000000000000000080880a289ec08880000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x11685f1b401560a55f46cacac5f9272d509f6484d76ba214b260b373992f8c3e785dac0c0739124e0b3726292ae8b5c6e41650d2af95a5fe5c81452e572bc93914739922adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x2800021200408000000000000000000000, 0x20000000000000000080880a289ec088c0000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x45a5b1795681a647d9a85a39807a70a68a1c3ef25eebc25781bfbe68fc6bb44e1b64bab2c9d0d79b0a4589ef790bbdcc761f56bb308f614fc616e4d174f0de9f78e5ad926b5d7a2b934bd034c16972c974527daa57bdba673d198f54b4b0a68b64cdb6ffba7534fba2f96a5f8f57ce85ea8c763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x2002801021000408000000000000000000000, 0x20000000000000000080880a289ee088c0000000000000000000000) :=
  ⟨k 4 4 3 4 6 0x5acd76612d71ac7f17e0f9b0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x2801021000408010000000000000000000, 0x200000000000000000a0880a289ee088c0000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x63f46ba8cef822f2caa439808625c5aa686990737acf203⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x2801021002408000000000000000000000, 0x200000000000000000a0880a289ee088c0010000000000000000000) :=
  ⟨k 4 4 2 4 9 0x52caaf716659ce5cfd59f7a9697a354abc73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x2801021000408000000000000000000000, 0x200000000000000000a0880a289ee0a8c0010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x64fcde3f0f7262c46bde437db8a55deb6679fd2cc55c46dcdc672481ae33163bcc91c1577ae16d8f58b124ce8ec3ca4d72b5bcd5a2cf9f073f608b72634f9580ed33f0698e7a0e7cbcccf9be74fbcf178bc4c985b633aedc6cf991745bf1c5661cdc6b1e25c786d21c03e6647b878fd20db77ae3ee4c36f5e43d63c48fbddee2ec79cee3bc7d761a426bbe341cfde6e36f59532c9572c91ef4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x2800021000408000000000000000000000, 0x20000000000000000080880a389ee088c0000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x3b6190d5113efa32a639d0b5d3b957167534f22ce26af33ca122bb9e8ff43f773a1a45db8de2e23fb9370f5b2dae539632c247f0a6e4f06c9059bd28b75a614e06c285341b4d867796667e7a21f9e6398d32a765f6566b1e9c01d56e4f38389a247c61a7953b2c6a4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x2000021000408000080000000000000000, 0x200000000000000000808888289ec08880000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x3f34790dabfd1f55a6686a97863962cb2c4fa8a84c52e354f314b7ca9ee0a6a9f6ae3e67838b2e36d2a735fe5cea535d2957f5da7cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x800002000021000408000000000000000000000, 0x200000000000000000808888289ec08880000080000000000000000) :=
  ⟨k 4 6 4 4 11 0x109bcf115efe6f5e2ce27ac96cf72c3d39ee506989bd39c5b16c925a34c46bdf6fff1a4dda4d7abda0d5e55ef615fc144e44f5e17559e6d9fab9fb459b7188b9a30c26c919d6914508af735a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x2000021000408000000000000000000000, 0x200000000000000080808888289ec08880000080000000000000000) :=
  ⟨k 4 7 3 4 12 0x5cc64cf53ef36df25b77fc2da681c76b25cd3fce12d6499bd0992db1debb44cdb0cb3cb549734c96a25ef529ad09af38556f5f8dcec26cdeb9b2cf991ed335484266cb0cabc166ba2c94ab15eb0cc8e66fb2ee62cf52676a0afd878d9698e23f932894b29a3d53ee47f264e5eb0522aab2a2fabba679b226e9933c97393cef39498cc77992bdfaca6aba2d79c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x2000021000400000000000000000000000, 0x200000000000000000008808289ec08888000000000000000000000) :=
  ⟨k 4 7 6 4 14 0x3a45bbbc0c8e7eaf40dc6391cfef7726fb59b98c5b9cdab7bdd2c74a088d526e305dbea8582321b63afca9182885e49c99a9769db1b8595783c33454fb78702687179ca454b98805dac8fad4cc6e7d5aab7709a47b42743615c655e7327b8538568b1f45c23ee6d538ad538560c5687392d79b0f17069534270cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x2000800021000600080000000000000000000, 0x200000000000000000008208209e400080000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xd5bb5d38c762b5dae52c70265ba5c160f72d46b74f0e609141e2c53e96d7b9c58201e0e52e14f749cda9dad9fc88fccb96d6a70a2260a8e9f0583fae954b8b252d5cd5d0d6cb6caab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x2000800021000400080200000000000000000, 0x200000000000000000008208209e400280000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x3cbadd3eeb7659e335abbcd9ed4d9b5867842260b4b8e2cfaaef335ef365881aca9b2db3f4f6cd9f0caad26b66a89c32e6b881ac3983bdf4f0a29d968d319ae5c5b2d16769be65cb5b3d29e0db2e7a30cf6bdccdecb6eacb3586f8b75e0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x2000800021000408080000000000000000000, 0x200000000000000000008208209e400280000200000000000000000) :=
  ⟨k 4 7 2 4 10 0x272e465b99d4c33d2f899695329b0c924909b7fbabddeff33b57bf3a1b375cce97c47ced6aacf61df3bdecdfb48be47dd28549a32c11bda9a7d2d1eabb2d4693749a791352d4bdf8d196f972dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x2000800021008400080000000000000000000, 0x200000000000000000008208209e400288000200000000000000000) :=
  ⟨k 4 7 4 5 11 0x14b95f5288d719c2e65999afaeaa874a6c0e624cd367ea6f2358f3f5b3cc929953ecd9ee4c79caf1ab866d9dafe4076a638e58b4e62e2fb3c4af715b946e6b382f0608b049cbcbd6fb3298bccf92732a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x2000800021000400080000000000000000000, 0x200000000000000000008208209e408288000200000000000000000) :=
  ⟨k 4 7 3 5 12 0x353c42cbee241efc356d1ec69eeae482e1998f60fa1b911b5a8e1878629f3e66f7e3bfca31d44170cc8774a95c73a42cdbf138782d46e4cca2dcd8ea59e4897ff31a9bfe9e599d967911b0cf367ea54605c335e62bd53a50a70ba537779a87dab2d870a652b050572de6b8b2d87c30dafc34a8bfdaaed613603cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c786 : Box (0x2000800021002408000000000000000000000, 0x200000000000000000008208209e400080080000000000000000000) :=
  ⟨k 4 6 2 4 11 0x22e4881e686f05f967886a7b991b56960d9e2296e0c52279182489f8eb381c816d9755ccd16fc5f07be290e9abeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c787 : Box (0x2000c00021000408000000000000000000000, 0x200000000000000000008208209e402080080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1f63961e0ed57c2a625101cd02dc480e6af765903b50d649fa5effeba1b6df500d4d4e546b726599adcd173600e06cd0e66ac77bb8cc647b735699ae22c6d4c89e38c92d8be7695644d2fc44d02361cdd3df73e8c5eafc5e7e2874a4b74bf0e4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c788 : Box (0x2000810021000408000080000000000000000, 0x200000000000000000008248209e402080080000000000000000000) :=
  ⟨k 4 6 3 4 9 0x22d571ef873ce3dd721531e1cd2db3a9749138b62dc6b82aaaf17eb9aed53bf1f4963ea8abe1f58371a45d33c7c8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c789 : Box (0x2000810021000408000000000000000000000, 0x200000000000000000008248209e402080080080000000000000000) :=
  ⟨k 4 7 3 4 12 0x3e4a924d1ef024f9538b551c927c69e9e4a55e32663b7849c9815f074a49adbed6d503d6f72a894d75a109c2ca9ef77a5e35dfa224de3d8b9511cacd72afd2447c425d26cb7146d7e69f2b85f0fdc5b1655cad86e461993c8d93b972ad2feb25b80b3c78ed7e735d5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c790 : Box (0x2000800021000408000000000000000000000, 0x200000000000000000008249209e402080080000000000000000000) :=
  ⟨k 4 6 3 4 9 0x4aa54e54ea43a6f99ac11a81b55edc3a64680339b7c3a749d3fc10fdc4d6f96a0d357639574e1c072b7bde2fc4d6d543⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c791 : Box (0x2000800021002400000000000000000000000, 0x200000000000000000008208209e400088080000000000000000000) :=
  ⟨k 4 7 4 4 13 0x333b5dc94e75d2ad16a82e62952c890d8def81d54b9576e0b90447e25f5961e375ef71d63cf36a86a33a5fc3444364d480bccdd73af861fdd609785ba7ee739cdef34eb06a3c5c9c4dcda05953549e69bad5977bb6da8817addd69773a5e703ccb0c958f8897dca530dab864b03a1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c792 : Box (0x2000800021000600000000000000000000000, 0x200000000000000000008208209e402088080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x18b7cf00a93909b958f3459563d800d17b22cc019777d5ab2d2bfaddce56e3e1c65326dccf9589c1b539719b56a71a95974be54ae5b6d63e04d7b90e66b40fcac1951ab8763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c793 : Box (0x2000800021000400800200000000000000000, 0x200000000000000000008208209e402288080000000000000000000) :=
  ⟨k 4 6 3 4 9 0x7a966cb2eee0b3870e564d9c4da8b395c26d8770603b2dc849d2e1f3207f66cf03f06d594eb2d5f12e5f1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c794 : Box (0x2000800021000400800000000000000000000, 0x200000000000000000008208209e402288080200000000000000000) :=
  ⟨k 4 7 3 5 14 0xfb415d9b97dcc9f322b44373bdd94db3cc80f46f2b5a57b984972bbecc32e479ccd6a57706cef7a6cc6624cf6ce70be2599bb33da0addceb8934ad499ed3dbac36e24f9636e7734af332d1690f579d9605a2d24cf246dddd34309a24f2b1ce7713a530e39076b9a72c568576a59695a8ef69d74aee04be1754ac6499ad19a12c26bb30ba9199b5fcacb35b7fbf241129e5347bded8f2f71b96c3c5ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c795 : Box (0x2000800021008400000000000000000000000, 0x200000000000000000008208209e402288880000000000000000000) :=
  ⟨k 4 7 4 4 12 0xd48add26d4dc7279ae2cbacf963fdc6ef34d998f52ddfcf95cf306d9ee51dd54898e5542824c97c76c35a9b439956e320eda7c66b6682bf87197146e4d06dee6a45ae0bba52cb72b1badd6999192eff565be5cee5d0da6977a48863eee564e372703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c796 : Box (0x2000800021000420000000000000000000000, 0x200000000000000000008208209e40a288880000000000000000000) :=
  ⟨k 4 7 3 5 11 0x5260231991ef34589d25b82702d17888fb67da13a5147b9dbe4795e3135798367c2e5d0eb2e4009bd8dc849c2ee7a37db0b80c9b8d21c112f67ed7958f313ee97869265d0ce6b0727ab1b79ba9c7f63e2676a27b10ad41a70a7a87f0236e76aa726ef347f29d487cccbb19d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c797 : Box (0x2000800021000400000000000000000000000, 0x200000000000000000008208209e40a2a8880000000000000000000) :=
  ⟨k 4 7 3 4 9 0x1a44fa9f2da58e369136b2b53630cdaa2d71d8db9c261343f049024199674f06af7b4ef7626a6c9b805d8dc843629d2e09bb960a534d713ce2acba1ee4140f64e134734b9f8ac7bcee9958f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c798 : Box (0x2010000821000408800000000000000000000, 0x200000000000000000008288209e400080000000000000000000000) :=
  ⟨k 4 5 3 4 6 0xaaf146f8d156918bce2f0bac79ce738495742763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c799 : Box (0x2010000a21000400800000000000000000000, 0x200000000000000000008288209e400088000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xf5e3e79b9b664ae79a4f166de6aed0588c93b90e643b4a37d9a59f6a11516838e59f51639e9cbff9b2728399174393cd99de640c56c12d14b8a04b95116ebe1c4a2e416ebea24fc4f3b62f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c800 : Box (0x2010000821000400800000000000000000000, 0x200000000000000000008288229e400088000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xdaf3612b5eaf4cf9de1826234afd23f8112c9c5b5ce5c6a624c9222ab909a0d08848c6d354ebce46799aada80460b579160cd48ca80b34e5e8b70fb05b335a0652a38272251f2fae56ec460b150669998d2cf68c1f71b2e62a6b5998d057d5998d2cf649f511e16dc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c801 : Box (0x2010000821008400000000000000000000000, 0x200000000000000000008288209e400080800000000000000000000) :=
  ⟨k 4 5 2 4 8 0x25425f4f9a5c60976351b6951893aca5e415694edf29790f1a0f97d5ce5c72743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c802 : Box (0x2010000821000408000000000000000000000, 0x200000000000000000008288209e408080800000000000000000000) :=
  ⟨k 4 6 3 4 12 0xb78f86cf4975efea95f8d46bf7403429eb5339a97b53ef7cf3694ff9855f8f51b7dfc684e123b45bf1cf1b0ec6ab548a1dd1707e37ada68148d3e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c803 : Box (0x2010000821000402000000000000000000000, 0x200000000000000000008288209e408088800000000000000000000) :=
  ⟨k 4 5 3 3 9 0x5a6e9c56cac8949724cd04b98c4d449d0d9227bdb1594ed2b41a2d5da79d27b70e58ed98d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c804 : Box (0x2010000821000400000000000000000000000, 0x200000000000000000008288209e40808a800000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1c8971a59c10a1252fe2e138b74f220937205684e12871a11e34d8dc675d8bed9090a7cb3de086982ced11a724690fc76344bd4d3190d3167926ac41a8cd22469e2a3ad31ce91ef2221741f2f1471933963d8c46b4aa004909a578d19b251f3b3032c706680bbbdd6649d8c15aecc63ab3aeef9d009d2b35a278146d51b97db286b4d182f67f1c8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c805 : Box (0x2200010821000400000000000000000000000, 0x200000000000000000009288209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x5b3d9f6ce2aacdeb5dae78ab4bd66b44e3b6476352ff6e1f6a55b689f232251fab72ce2335ae3e1a2c911238b15101b56923f1a334415c9f005b3a8dd9a2ddfc7f79f8ad3e7e27ad578f4541e3b658eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c806 : Box (0x2000010821000400000000000000000000000, 0x200000000000000000029288209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x28d7cd51f884904394896b49459b490467d90ef9136b41fa7025230d489c75621714b579190ea6e31d263a9a8312c55fb9ad41ad775c5e8de00a1725b234aa2d4aead982d13c834a1e8f05a81423099c8762e71975ca786b5ba486dffeeb12eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c807 : Box (0x2000000821000400000000000000000000000, 0x200000000000000000009289209e400080000000000000000000000) :=
  ⟨k 4 6 4 5 13 0x2129c03e978f63d46c26f3e44a3649dd3c66784e8d46416c311ca6f7b84c31aa511a0d554f7625301966eba4781e8709b273618f56a57e3a31b244766c3f1a2db3a9e4f8ad76cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c808 : Box (0x2000048121000400000000000000000000000, 0x200000000000000000008288289e400080000000000000000000000) :=
  ⟨k 4 4 3 4 5 0x3ad01a34b9c306eb40233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c809 : Box (0x2020048021000400000000000000000000000, 0x200000000000000000008288299e400080000000000000000000000) :=
  ⟨k 4 6 4 4 8 0x6591b45f2e3ebfc53b6ce301727624fe6be61bf84e6cb5694791f6abb1119d931a197e9aa7a589acd41f5b668fc1c58d1cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c810 : Box (0xa000048021000400000000000000000000000, 0x20000000000000000000a288299e400080000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x28d4480c3375478cd4678f17c5d479f2c98d0cb72⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c811 : Box (0x2400048021000400000000000000000000000, 0x20000000000000000080a288299e400080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2a6125c566f4aae3b5f682a71d95db5a40f85c7788ace5aac5dbc4a19b359b67945d70ecb4ce2d9376717b9ea8d82d785cd73c386635de76e73f16807e175183592dfe61ef4b2dc906bb6cf65de682e046216ec86603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c812 : Box (0x2000048021000400000000000000000000000, 0x20000000000000000084a288299e400080000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2ad9eb340ec433c96a1ecb8674370132c3aecfe6c906f79b7554ec9b2d4e6e467d877570ba8d367ab758d6b35ef7a0d3b2e69e8d05a0305aacf4695e5c62667aa6a8b35aac3e4b5ca39a0cd361f32fad92f41a765a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c813 : Box (0x2000408021004400010000000000000000000, 0x20000000000000000000828c289e400080000000000000000000000) :=
  ⟨k 4 4 2 4 6 0xb5ef1eea91eef7a9305426c9fee23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c814 : Box (0x2000408021000400010000000000000000000, 0x20000000000000000000828c289e404080000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x7db45c323c52d4a33d4bd6c355b81896b6a8f2bfb88cc607adb7dd9afb4d36b2d6a6d371bb5d0998cc8aba4a9ccf598662b5aaf3628537aef3b61ffe4315ddefa68e47bddec4ba6dfeea340687ed219d7774f0a053d74cf138fac68f776769d7ade8d49b72b0b6229389bb376946a354137429b2768064cc4664834da87b1e92830da67e9be4c31ef497a734f12874daf7b0d498d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c815 : Box (0x2000408021000400000000000000000000000, 0x20000000000000000000828c289e400080010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x15b5f88ca1800ee354855d8d6a173d9bb5da6a16839586ef78f268c952634e76bf2c36d7421af16829076a9d86b27e45df46bde62c6a17b2f44c075b7c94bacdaeff93df34c69a0c4d971ac83a85ecbe0769965dd80365b6347bcd3b1ac452634fe936c306b39aedd0624ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c816 : Box (0x6010008021000400000000000000000000000, 0x2000000000000000000082cc289e400080000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xdbbb60b649ac5644d1ba3079128b84a3775a27a2d46e1e620f74a52669b249ba0d466a4d6843b34c99cb3a623841f7ac9b8d3aedea54e9b4cea5926683ddfa62e570e705be7c6f5937441f7f3dbf7034d71268cf1842899df760fe2bdffd644a2dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c817 : Box (0x2010008061000400000000000000000000000, 0x2000000000000000004082cc289e400080000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x51bc5dab8e5196368b566b42dd46d1166f363356fd5566b4aa7f58ed20eb2d5a38c76c574590769b9ac568cc06bb5698b74bf989d968b2d9c5d5934d6ae86b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c818 : Box (0x2010008021004400000000000000000000000, 0x2000000000000000004082cc28de400080000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x71ad5dafbcad7b98a5da5c1e719f3c16c9e2c570ddf68f39a68aacf21a29335be4cb60f4564d6b05b75d130da6de1945ea95b74f2e2b036ad7218aeac9d2694c2b319ab5f9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c819 : Box (0x2010008021000400000000000000000000000, 0x2000000000000000004082cc28de404080000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x1cda660756aebf64d1469b670eec51b406f75ad4d2ed70794c4bab2734f46f97acd35a0590e9b26ec01a0d260d305ae7a9705b65e69acd71ad4c88d58280ebba34b2f1c5af8b2c9671bd579a593956a1a62cd8ba4b77baed1ee303b8dfeef34dbad099d97f2a275983cab71f0ed973fcbf98ed266d903c8ea99a796e3269e347c9cf954ecb8d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c820 : Box (0x2000008021000400000000000000000000000, 0x2000000000000000000092cc289e400080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x7cb52d27784a1703d6bd26df0f066478db3c599c76ed76188ebbac5a50072be7b62778669944b94ea2c5baafa459db35ae561ca76216a372f91ced3087c267dad0576f1acd1aa9a7cb7c6741b58cdc1db301c3335dbd0ec449fef2073b7e09583f0fa7cff9c8319a76fd5b4fdb72668311f6dfef238f7eea376ad9c4835adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c821 : Box (0x2000010021800400000000000000000000000, 0x200000000000000000008288a89e400080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x456f7489763729d8eb873acb24ccb323f9a93509c64ef421b390342641753652c4cdbe1d18592665991f8ccb9dac7a7317e9ab6236468ea34626c96aed590d14c096a3689fb8aa7076c8cc6b5f17d953a0d53bb1ab5a69b3c53e1d89cae57835afe1aa643ae0eeb865b38c82db611c9285ccb6a6a37cf53519cce2c8982d23ad7832fae13399f6cb5b62d64cd0653483b87a0ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c822 : Box (0x2000020021800400000000000000000000000, 0x200000000000000000008289a89e400080000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xa5e2c6d989f09b610fb3619029cb6bded4f86a1634e34ef04bd1063fd33a31eae987e3b2db6ea6cbbd3fbe10c793dabce34d9d977a19d987596d46eecdd699d18c3d4bb36689fb36f7796c37ae5469c98d5fdebd2d0c52f5f16eaf5e3baccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c823 : Box (0x2000400121800400000000000000000000000, 0x20000000000000000000828ba89e400080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x36b4d921862c26ab0c3f3649f77e617135d9aabdea3649f0dc0d9b5f9864f9e166036ae545cf5ebb10c1f81bc1b05f28f9ff3666cb4f8fc11b0c36bf14f5b4c41f89f30cbf3fe7ca60f8fc6a605ae50bb054ff742cac6ab347f3ae579a8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c824 : Box (0x2000400221800400000000000000000000000, 0x20000000000000000000828ba99e400080000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x64d8557bec353425ce37665775ebab0b207887e6376600fe8c779d43de8ab40f563f36041dc2d726325a2b60883f85bd683f1dedcbf8f497da05a0ef6e109905aaf8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c825 : Box (0x2000400021800400000000000000000000000, 0x20000000000000000000828bab9e400080000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x15b5b23482d9807d6d6602d254fc412749ba3ad98833007f8c16f0d1ae8e1e835cb3395260d50d56c7837fbe5f8fdd5c4cd724dc83664f5c167376bf96132d32cac4fb0c32c192d13fecda2f8441b32266195cbd774d4fc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c826 : Box (0x2000000021800400000000000000000000000, 0x2000000000000000000082cba89e400080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x54aff27202f0b181eb559e54601e83acf2812d21331f8dd3d344ac6a36c065a84c223d70590744eb941f8d861356a19d9f5cefb619c33522607ba40f5ab2e24dce96ab90e3a8c19aff71ab3917466cb48bbaa17023bc49d656a0ba2c8baa14fa224d1303f528cc99dadd789249b199a4d1a18ef7a9dc68c37accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c827 : Box (0x2000020021008400000000000000000000000, 0x200000000000000000008288a89ec00080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x56df3ccf2db346610d1329c7fbd62b78aeb61def6c3d59f559e4cfa3db365ae30fac9464164969b0cc59b4d2ef74947155d876290765b730b54a9eaff8979a457557bbdee335e77bd31d04378a7729c63d6c9c264fdb6d5ecd86797714b8c49de5059e650ced8c4f16d851ac7b639723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c828 : Box (0x2000400021008400000000000000000000000, 0x20000000000000000000828aa89ec00080000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x157113fe96989e334b170233e6b6dbe3669319bacd6eea72662acf188d878f9d6b01b2d62e4b6a9b2d59ab5b01acb3bb35c989a0cd3e3ebaad7225cf3f4cdc0bcda7c83b37363132efcb735cb9735ad133f1caa66f1ca96b456270ce669a756c371269f3cc2c08a99a78e8bd783518b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c829 : Box (0x2000010021008400000000000000000000000, 0x2000000000000000000082caa89ec00080000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x6cd2233c3c24709334647678bc822d26912b3c19e5b688db3aab4e468cc555be271825fd7c3546e1683847febb6cf0cabddbf7199b546ab40eb31ad72bf4caa45668196896a344f0c219ad83d5feceb5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c830 : Box (0x2000000021008400000000000000000000000, 0x2000000000000000000082cba89ec00080000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x2b2d920e871a6e0e68b98d556011a2ff4e37ebade25f6dbcddb6f3576d3847829772a64bd7b21772a33345f1e2810d177866c4e26d5ffe6931eba8953acc6b5b039af462e099aec4b7b03189755f0d34b051912401fa990c1956b467595a2660332cb257916d0b225dad9dc2a512e391dd760929f2a9cd529c26711f6709692361b2f9cce658d8d6b01b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c831 : Box (0xa000000021000c00000000000000000000000, 0x200000000000000000008288a89ec08080000000000000000000000) :=
  ⟨k 4 6 3 5 12 0xecfd50da511f8cb3d9562d187c5aa796ff2cdbfc24eaf19fb9e254d1663426934cfe25ac77be7dab3f9ad5a6db56827866c3018267fa56b21acc4e39022361d574bc50972dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c832 : Box (0x2000040021000c00000000000000000000000, 0x200000000000000000808288a89ec08080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x25b17b6d8e65dd56de7093805b011bed7a3edb1d260ec5daab2f4cb9d2a5332cb6ab763b96934cf10c7f9b74c283b13d9b4c7db77dd1c075e7c0cb4491ec42eff42302e19aedcc816bb63bf141c99ad6bb60e43d5e7cd3678b18dfe6d9e85eee074b5e9b13d58e32d2d23de9996200b54b2d9f6f998c5488e7a12b361bed7a19ccf6aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c833 : Box (0x2000020021000c00000000000000000000000, 0x20000000000000000080828ca89ec08080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x2f2ab4cb15b84436c227cbc767a0dc219684c56aa6cf62227fdd0be987a94a58d6a19fc5dd63463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c834 : Box (0x2000010021000c00000000000000000000000, 0x20000000000000000080828ea89ec08080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xafcdb3df36bbf0740bce2c66af7750a7d58fc684d11249acc5a116c3a9aeac315016742ed344ec3e2d59f67f885ee97b8ed83be48ec48342f63e3d544a2f1047f1b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c835 : Box (0x2000100021000c00000000000000000000000, 0x20000000000000000080828fa89ec08080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x123572fcb3c59f1217d4d9e64206986f360f638b2cf7da85d78ab7f9ca49999605dad9d0bad24db3a17dda9cda6130f066982e5982d72c78497109dd1af8f2b15b53568cb2cea175ab2c89ff32c91f703669f6e08f3f12163463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c836 : Box (0x2000000021000c00000000000000000000000, 0x20000000000000000080829fa89ec08080000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x5530b35a8acc339d8090e2b7fba1fe8c7e355a8154c665a0d7be020d5e7d35058d0bb4d32110dcb92a45fa6957e1f89e084084d59b2b13f4b5353fcfe90b92d8eed5c46058b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c837 : Box (0xa000000021000400000000000000000000000, 0x200000000000000000008288a89ec08880000000000000000000000) :=
  ⟨k 4 7 3 4 19 0x4b85ab6e078659f6f2c7d9303cd196091ffe2f7ce136d9f118df2676ae92a7e1337860d0c76d09eac45b119e2d1f180e534248bfa7e30dcf06684f6db8726396081647d7da3fbf49d7a53998d6b32eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c838 : Box (0x2008040021000400800000000000000000000, 0x200000000000000000808288a89ec08880000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x551653166ad608ad7391ef4ccbb3e8d08f5cc9107b350fb3469d966423⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c839 : Box (0x2008000021000400800000000000000000000, 0x20000000000000000080828ca89ec08880000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x42b4c38bb2b913cb907b0e19e1f6cb8a6cfe476a7fca2e6582db3c59d4f6b6c33ad694f4b5759b81b8d5ff964c56bd332c066921fdd0d375ba267768ba042765dcdc85cb803b2ed5ea259f50909b2d01ecd42e83056f31f8d96a0dfe3336db35aad31abbd3c909996837f967db2fa0d22593a6609cac1fdc8981b42eb350513d6898355a6efc6a623c56681ccf9583f9e6d12e6089ad62cecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c840 : Box (0x2008000021000408000000000000000000000, 0x200000000000000000808288a89ec08880800000000000000000000) :=
  ⟨k 4 6 3 4 8 0x3e58baad1a117e9a4d9ede909524e60384d179accf1c89217842bc316807e961a7d9fd2877a2f3aaecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c841 : Box (0x2008000021000400000000000000000000000, 0x200000000000000000808288a89ec08888800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x63f68f2652689b992d6ae4416f47daa1726765cd7a6195582cb40f3465de6aad4999e619d9757ba5a9a2ced45967d6652469b2d4e665da9d5102916946e603444bfb9110bea6b46f227a3cb982d32c546ba70cf110ceabb1d26929dc8b03cd2ad5e2c553226e7484ecbf582a4f8db9dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c842 : Box (0x2000000021000400000000000000000000000, 0x200000000000000000808a88a89ec08880000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x3946b894df678af7f8e5faab75a25b45f722595665e65062ad7f2af1ab1240c60dcbe2f1fe39f6cef7ad430834c5b28ba1b910a98e070cf889e76cd3b2dc695609a3e18b5e972b4232f5f8ee9d243bd005b45c643be0cda62494385a35f5bfb28bb2d76c904e44e5af34c99eefad4d94868d712a2da926af3c596cb5cbabd9cdb3ef6e0effabdef7767d0bd84cd9d8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c843 : Box (0xc00021002600000000000000000000000, 0x200000000000000000208208209e400080000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x95aa41bf5a2aa08d709e1deb89a43b1975ea7e887bc1ebe8894cfb9c375dd9c2e9e9c73913e26e37313484f2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c844 : Box (0xc00021002408000000000000000000000, 0x200000000000000000208208209e400280000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf5a182d7455345c3ed5070437c5e6abaa7a916f034895dfd2ee36f584d39ba78d5550df9eaf969fa1a8cac2ab1a11e6d61a3b9d9a7e87a15c6f94e077ddfbc89a7a1302d171ba92afc4b4dcdfd57a9b1fdc66ac6b2a761d6aeeba78d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c845 : Box (0xc00221002400000000000000000000000, 0x200000000000000000208208209e400288000000000000000000000) :=
  ⟨k 4 4 2 4 6 0x264898370357b9a44f86b97262b5309a44deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c846 : Box (0x8c00021002400000000000000000000000, 0x200000000000000000208208229e400288000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x7daa936e026a940f84d474aa97260f6816b64b9cd74bb5fc94e036a68b62f8e177750e45eab1ccabf5638d3aad86b0d5182b0d930322679b4b379afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c847 : Box (0xc0002100a400000000000000000000000, 0x200000000000000000208a08229e400288000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x22d64cf116d0e99fab93bdb397be0b8ad06354bbce5eb9cb937184d47eab48e4f315a69539a7e755a2c77f269b579e459b93706435b24abc29506b0182c4d2aeac32d4ec972fdce1913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c848 : Box (0xc00021002400000000000000000000000, 0x200000000000000000208a08229e408288000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x757be73a3a6f0ae5db2e5e99435270b8cdd54e3fdceee4e1a3b9087a145cd4889631489f870e17639b0e6d1729d47a6fa59cdc3ed35e6b435e6ea43b7ad2b25b1780e5a6799ad4d84e70b1e60dceb5b85b0a395346b9601fac6d8d5144cd7d9f17c4f6db2f85deee26e1761d0f7335f0b91ed72c7bce1f7bfb27778a9bd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c849 : Box (0x448021002400000000000000000000000, 0x200000000000000000208288209e400080000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x7cbab1311a9556a1ab0da5cf049b0d9eed97a44e9e34c2f8905e2b24fb87354e9f45c56abe34dbab34cab52dd58f5dda3eeb1bd1d544533626e5c0d12f04e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c850 : Box (0x408021002400010000000000000000000, 0x20000000000000000020828c209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x14d05f373709ab35228d7e693708a456e9b54fe209685ca664ddfe898a72f71b0d12f7801e31d9200d9ae71bbe5f38cd32e309873adbb581763548c77e68349a6a1dda94bacf96162943b52139ad56004e34cf17950a52426037e18d86fab8c466af90ef04d4f14ed38c14e6a1785b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c851 : Box (0x408021002400000000000000000000000, 0x20000000000000000020828c209e400080010000000000000000000) :=
  ⟨k 4 7 3 5 11 0x19b51ba6d6bd3363d520ae2684a2cc6d9a3f37accc14e23336777d526268b6ef20d4278a9605cedca3ada1e3ddc86f72ef6a5a0d69be485a130ced500e3960b749470e4d38f07ac6518a5e2592614bf5a0e3e276dd552a6a641d03d0e85a1332e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c852 : Box (0x8400021002400000000000000000000000, 0x200000000000000000208288a09e400080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1449b225eefaa5b8618aaad127f465c2e1dab99fa374690f1a2dd1b8db3a3c2960364f00c953e7196419bc0a77cb95f2956837cd9cc7e3d4d159f8225f6f0d56c705ce47235907e332d09eaff7caff434552ee55a374b9e0930db671db65dd4f9b01ee83548f77a6a5e3d3532ccd36d8ede9aa58990de6fd38eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c853 : Box (0x400221002400000000000000000000000, 0x200000000000000000208a88a09e400080000000000000000000000) :=
  ⟨k 4 4 4 3 5 0x54865136364a1f57b61dcd22fe11305ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c854 : Box (0x800400021002400000000000000000000000, 0x200000000000000000208a88a29e400080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x6e7e690d8f3983dd7c2d12adc12c7aed61e16c96da6952777aefb034498bbca7c1361dcdb1fb9cebaafd27557b963cc13a7b1ac3304a4386b96e2af7a972cda895ef0f166aceefb57dad5e43e1ae5d8eeb5cd290c56ab72163b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c855 : Box (0x40002100a400000000000000000000000, 0x200000000000000000288a88a29e400080000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x2e6af3ca031990b056afb1a55d02b1cb348b361bcd2a4089d3dd633c231f0f54aaf8c58acdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c856 : Box (0x400021002400000000000000000000000, 0x200000000000000000288a88a29e408080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x44f114fb1b87cd7ba6b9048757b39b8dd0b0f21c363fcd23e12d64ba9c6f85a27c6b916f05b1d5982d5e43e699f0972d59d79b736b3305a8c62bdbbf8b7b9aea6555b3351a7c31a960985610c73b0790c1a759a72bd3781a7c7e1d2162cf36f7742aaf0bc6af0183416c16fc16ecaac01e5779cbd5b9d6e3618f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c857 : Box (0x810021002400000000000000000000000, 0x200000000000000000208248209e400080000000000000000000000) :=
  ⟨k 4 5 3 5 10 0x7cd3743825d8d453ced226c5be7cbb1aa49182d69a65204b04f9eb55425f5cd70e9eeb6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c858 : Box (0x10021002c00000000000000000000000, 0x2000000000000000002082c8209e400080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x6a56f4bf5317e2956c4fd6476904b394e49be42fee4ea69a7ef40c5d2b2ca1e7bdd1522d4387391997436a8c5c7fb23a1ae441ba4464187e345bf7fcdcad8b98f5af5a1db05e9b96740eb524d48c30c9f75a6065c8f47c34f925f15f255ba44b4af150e97866ea46b5d0d639932e8e86f8d147bbcc2bfeb46a9f1d53e9a5789316c4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c859 : Box (0x10021002400000000000000000000000, 0x2000000000000000002082c8209e400880000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x226c4d4accf12f137476c89b89a399256c5ba52f0cb13c5b66acd52415bbb76252957c8977bb386f9253613d1b6dd4991e160baab1f0b63a23b3ba12e46d5dadd3f863b53b1d2c427b260ff027b130d2b9aed58e63fa5a57b1d6b2b93aed5a65fd9f1f660b4af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c860 : Box (0x10800021002400000000000000000000000, 0x200000000000000000208249209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x71ac45c41aa347326bbac1625e25ef3ac5bbec517b264ddc3fd1f3825fd78919b35fe8a92b013366bb26c9d769ac669d38d13cd98cd19b7fb62c66dfe9ac6680ca98d6c94bd098a74a4f5a77c561f98d4c4f39a7344b766c5be70e547bc79034af21b05e1ca875873cbf56aff4436aca6fad931569a55faa8f49a9e2ab64fc889a35df762364c6bf591fa82d97a2ec4cddabfac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c861 : Box (0x10008021002c00000000000000000000000, 0x2000000000000000002082c9209e400080000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x39474b0caf319be31cbe48954feba246b82fe6a26e3f19abdc16c9baf1f130db4507f83cc1cd5eb7cc1debc6ca55c51b36a07ec1ec9f1b1364b913ba2858900c583e49b0fd3e9b8dc9791a96d9223d44d606cc4b532be9b089c82e4178b4fb89e8a1fe483aca1e5403f1a13dda6be771b20ab52cafa07802bfb29c0e35457458660b86d96dbe5d090322624db24412fe16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c862 : Box (0x10009021002400000000000000000000000, 0x2000000000000000002082c9209e400880000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x15919a69f0059a8777ad4b34f813b1597acbd216e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c863 : Box (0x18008021002400000000000000000000000, 0x2000000000000000002082c9309e400880000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x9dad90a43c39e01ae0b6ce6f536d9834db55d5867a2c072a6dcb69b7b1da5236da7f270777da7ca2c4635c650bb82480fd69aa5314b8d0f62a260a35957bb716cbb8aacb9a24d44943351229f6c19b95a487a130e75ddb1eaed92e620bb6217e545a0db6a9f07d1f83eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c864 : Box (0x10008021002400000000000000000000000, 0x200000000000000000208ac9309e400880000000000000000000000) :=
  ⟨k 4 7 4 4 16 0xd2178cdb679b727f94cdca7a24aa75a81c7735b2c58d328fec93ecfacaf534358f1a1261956f05857ab978978271f135da356cc9284cc68e1ca82f702ded97594d29aacf0ba278ab2e606b627534ce4b8e2158d705da746f5a556f5d164b8729a1cdef55e229387bd59a2636ccd718f3e5ba128ad32e350f62426e1eb3194f5322bb5171a543954c56c56c4dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c865 : Box (0x1002002100a400000000000000000000000, 0x2000000000000000002082c9a09e400080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xa52dacc0a450e38e06db355adb50b22c0b24cd59794a17e4ace12ee890acf2c08b14b8ed8c4c8bb670bca6d9cb9a0d41b81b24c5590e944b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c866 : Box (0x10020021802400000000000000000000000, 0x2000000000000000002082c9a09e408080000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1cb6cbbd0a6d5ecced9223d1055a67661d6d95e6c3350a3cf1ed9aada542c8b14e71c6400b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c867 : Box (0x10020021002400000000000000000000000, 0x2000000000000000002082c9a09ec08080000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x2648fe2bb96a9ff348b5e72903dd7f359363050f5e684db3c342be1acc52f9753c3075283f18f74c715ec931a1e4482d09aad19a99bbc89ccd468df4a6382d0b22dd692a1764e39abd6e36cdb344f1c36d5fdb6ab3b263350f225dec86c3497ce2b05bd775f58163fdb3f2c13420af58fca57909a332ce95e9c91ec5691eb3dbed42303ce37b22955ef56cf7f350e47bb1ea7cf6c56775b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c868 : Box (0x10001021002400000000000000000000000, 0x2000000000000000002082cba09e400080000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xb37fd42fc1691bbb24e258ad5744e8d21e3c77641744d46ab3450f53c56b8c6b85aa19b23fac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c869 : Box (0x10100021002400000000000000000000000, 0x2000000000000000002082cbb09e400080000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x6244ba6679e375a6756484efbb6ab95e25a3761e277d1f8dd76a694ee8445a335aefba4790e38f2185bccc858c66a5334e82ae17db44e96e9e8f982dd3d25364829707995654de685ef439f3e83e663daad09dc694cdd6a1e34a264bc71e156fb48e94f0777d12eb34b3e25d0986d4ee1b50b22f974e2441536cb95684a5d4d4498e16c990d56ab346605c2a513695607bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c870 : Box (0x10000021002400000000000000000000000, 0x2000000000000000002082dbb09e400080000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x19ac4b78cd5be369578db47952eb1e3131acb6c9c56eb748f24be245a299d4b20c334ad68cc54560992fc31c938e45b11b27dedba5423f4b9db54dc0d699aeedbfe4847a941755d32b37468f2c7ec20b22d0b70ab4865cd569005a25d668d04bbd32e71b6a8e24e35957895151f6db7ca884a759a33fac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c871 : Box (0x800021002400000000000000000000000, 0x200000000000000000209249209e400080000000000000000000000) :=
  ⟨k 4 6 5 5 10 0xc969a35c925cd94d528c30e782abb4e1c4bbc804a5a60b61b233a39b63f64e17eb45bb1779aa52f8ff919539c872af02c6be5a3789ee9b678b27900f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c872 : Box (0x48021002400000000000000000000000, 0x2000000000000000002092c9209e400080000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x189f760a7b8b66003df27dd0f1b65bc91c0d6b9b62d7d34158bddab4c0745d650facb9353d73e952c49a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c873 : Box (0x8021002400000000000000000000000, 0x2000000000000000002092cd209e400080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x4c89e1b66806137fba71d28dc06830dad9a2e53b0f529af153c286b95ba7621ea3d78ba1f6da8f31c801c347fa5c6d9a3c4be16b58b3a9a07cd09fcb76f01ad380e7d28d166937769f36fc4e9ea7cd6d946625ad416c3e9b29938193380c83a07566b4bcba55b80c4a8b55aa066eb6b1ce0d380586de209e2cf2e934588309b442786d0198e0985d7e635db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c874 : Box (0x100021002400000000000000000000000, 0x2000000000000000002092c9a09e400080000000000000000000000) :=
  ⟨k 4 5 4 3 11 0x22df384d5db436470b79955f6886d374897e48cd8609618ab119bb16b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c875 : Box (0x40021002400000000000000000000000, 0x2000000000000000002092d9a09e400080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xcb47bb3d31b4a982eb760dec4d84a7d369b74da7c399665b9acaa734ca0f4b1ae7307a3cea974ea575caf37404792dc2f86f5aa431a629b13ddc16d7e02e57cb3cf878b5c728934491e81abb05e6ecdea28b982dd3d7d605ae4794358691f292e7f4636191f64b97765a2d6647b668849a91002dd712478f39231341ac791a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c876 : Box (0x21002400000000000000000000000, 0x2000000000000000002092dda09e400080000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x2964e8ddd8c3496f1f490f1a70b78eb425c4b59a278d2a6a971d1827e39dfe397382db324d1b0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c877 : Box (0x448021000402000000000000000000000, 0x200000000000000000208208209e402080000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x232b41eeeb7a6b139a6335186ddf2b4f1b88d0876992e40f6221d2963b9a2aee50fa5dc754f2e7f414232218d14da5cc4460585bcd5638e49bcd32b0ec7336b96e189a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c878 : Box (0x408021000402000000000000000000000, 0x20000000000000000020820c209e402080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x6e5c3ad8fd9894edfae45c8900fe846b9acd8f46b4a6ab426a8c1499fd08e49dadc3c66b96e149e214fb53233b71aa81022b50687930c684d336ddb1ca415c5cce3cd542f2a33b6d92e60d9a130cbd19c18a4d8824f94afe43f39a24dd6d974e71373f2d33a97a332c66b9e192ee54e30cef9e20ce84fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c879 : Box (0x8400021800402000000000000000000000, 0x200000000000000000208208a09e402080000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x295ff0f2bed889b6d9a8a334e0c5982a0d0194d42665e074bbfd72aeda1ad381a57fd125f9ad741ae54869d56f92e5cd418acb7ee09742b1a75792cb7700b6afedac4a3bede0d0517fc1f42076dd42ee2eb3ac662ceb6e47c16ad72e451ad8ec2b7e19663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c880 : Box (0x400021800402000000000000000000000, 0x200000000000000000208a08a09e402080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x28dba565df6dfe7963c00aecf24cee8d6bba57e9f810f16684cc6936ef33a043c685ba251bb924bc0d46ec46383a26ebaaf0b51a6721e387f9f7b6090bdd19d5865ae46f2155b5699b2e1b4c67348f91d7a4d30b1a641dc3d07579a9dee5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c881 : Box (0x800400021000402000000000000000000000, 0x200000000000000000208208a09ec02080000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x114a2e649d0dc48ee563cdee316babd76f56642c4674992ea4abcf325d481582dee6af5777db3e8dc60b51bbfa936982db0c35d5ee374751964311a8a92ab72eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c882 : Box (0x80008400021000402000000000000000000000, 0x200000000000000000288208a09ec02080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x42dde797ad7377c28b7e182a1eaf05a2ce49b7046a36e842efc5ebd21e264386b5fcdbaf87d910e03ddae032a337abcd87bd56cbdd665a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c883 : Box (0x8400021000402000000000000000000000, 0x200000000000000008288208a09ec02080000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xad41a84ca69b1e824f419e3354ff44443c0d7e1d31685f668f7ce90bf05ad76b5741b8cc47a9e0e316763d757bee866e3311ad5570fd4244d4ad364e9ffcd0bb4d2e68381afc3a42ec582dfbd3214d4c470b7efe0e316e2b557c9d4b3e24e143d04e03059a1332ec7ba7fa43e1e8f1dc755c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c884 : Box (0x400021000402000000000000000000000, 0x200000000000000000288a08a09ec02080000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x153548b4f36e906fcdba42fc8cf426a92085cb823e819aa7a8b332e8fe84b82d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c885 : Box (0xc00221000400080000000000000000000, 0x200000000000000000208208209e402082000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x39adc153e4672bed64aa7b73d2e3224725e4cba6894a6cd96db45bbb535cf935624f9e128e8a0078dcec9822a236bc3eef2e3ba79f3bbc36a514bb6fd0cc6a3c5b365e86278cf19bbc7262364bdad977db94c4f196d4cd60e39e19d613c18cdb9bc32263b5d7cb1db87c9321b7b71fb5dfd2c4943dab26d919b6db22683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c886 : Box (0x80000400221000400080000000000000000000, 0x200000000000000000208288209e402082000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x35639a907065a6d46467cb02da65788d5254c65878c79daad00b2522f1942d1980c7ba012f0628d0afab75ec8a58166b446091e2335215f9315a50ebc62b50f51ad4d5693382ccbea41a6dea2e6c3601d0654b1c9708be033d0a82331e0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c887 : Box (0x400221000400080000000000000000000, 0x200000000000000008208288209e402082000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x87acc52e67a006f4b63227bae9e831dafdc07e345a2cd549bc65a9a14176a4dd9b9077dbe16a4d86837cf92e8351507db6afea4ec865a325e86f56877a76fd526bd54b929fd3f0233d4a37a0a4d8695b6decf8eb6997db516b6d76ce98b1669983de6b33bce1e2ab1da8d63917e26896a67c41f64d214ef3aa59d7cd29ad4f9393f7a58d66531a9893f5a8342ba920fc665baa9fe6bd18b064416764c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c888 : Box (0x2000000c00021000600080000000000000000000, 0x200000000000000000208208229e402082000000000000000000000) :=
  ⟨k 4 4 2 4 8 0x6a70f03cd0ad71b58715383aa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c889 : Box (0x2000000c00021000408080000000000000000000, 0x200000000000000000208208229e402282000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x7553ef3a4e4ee7a2bb45fa95727cb35eaf6a077da52f29fae9e2c1aaaa3ed5f35dba5dedb54358bb4b26e8d7d513f650e86b936b5184dbee2bd5ea4f9ea53954366c370fb4a36af53dcedb806feac33191aea889a5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c890 : Box (0x2000000c00021000400080000000000000000000, 0x200000000000000000208208229e40228a000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xad70eaa37225e6973e5ebb579b0f06e576a8529fe17caf35e6ab75e6a361bcd4a3adeefaf366a5bae9e1fda3b5556d47ca821ddeda251f168e1c439f3bdb476278595a5e3cdd6fd6acaf725717512865cd294cc96aaaa903e63cc4393f553911b9de528d94db5db2e665be46a8e1c71bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c891 : Box (0x80000c00021000400080000000000000000000, 0x200000000000000200208208229e402082000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x136a6d81a0d1e08757384d72663936f0926db4cb819f3440f04d9436cbb389aa7172a6e37a7e8a3b70f9a8c3686d9a785071ef695ce933e112eb6acd689ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c892 : Box (0xc00021000400080000000000000000000, 0x200000000000000208208208229e402082000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x430b0cc7a5c3488e06eb4b89452f969e58695071e663d41ae4e722bb61a54ca6e34c7ee4d3fc40d06d7646f2359f32269f7b70f95d36e0eaaa1f8d4775ae5841c7bb562b6d6b823fd50b04675c369e1f0d03bb36cd8ed1aa534ef30bb3526665cc14ae39e69bb71d988d534101f1c6deff166b4459a8d06d37bc99735dabbad54f3e48155abc2c67ad4c79d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c893 : Box (0x8400021000400080000000000000000000, 0x200000000000000000208288229e402082000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x133eb93f55b55a6459d935ca943812faab1d9e599b6d03cd19e091ae692e755d9319b340b6ab31a53b4fed53fd20d55c5563b4d3ec7c3dea34e262cd32875655e6aa73a92f0366a5469d3316764e95c0e58b0f52a572639627db089334dde7e9b8e49b70c623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c894 : Box (0x80200400021800400080000000000000000000, 0x200000000000000000208a88229e402082000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x95838add7734f81cdabbe574f17d03cad98f7b8a37465b5f92a15f8d468935a679fa34a8d99ae5c356eb4d5ced5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c895 : Box (0x200400021800400080000000000000000000, 0x200000000000000008208a88229e402082000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x32e57b4b311824ed319c7d98ecd7441c9854017574e4aa6a849c10b06969b06c4f0d45863fc7db3389b8d143fb77195edba14e0c76e367bf274bf212785de4c7ea5c4dd5a074a31dc139ccf1b8cdd88a9cbc5be8d06e855580bbdf252867aa59bb12d3663d0cdf3125ded4b25b778b7aaa1a4dc07e4dccac2d76b113800866b47b4c95a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c896 : Box (0x400021800400080000000000000000000, 0x200000000000000000228a88229e402082000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x14346f46b6e9eaa49a0e86df61bd1f1df746f39ae7f28dee3d1aedf3c478d062981c5d439d48cb31ee4cf5dd458afe20f17c653dc2b2f8bd31e253fb0a4c69d576a6ae74accb0db65d49878b36267916429f3e261fcb5abd5e566a973c2f9ee5a1db6ab2ab5dab9cadd82cd499e4cf89b29a08ec16724c19ae41be9e920ddcbb8aaf92ac739961b6089b9e70f3ccd36640ee8c7045490dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c897 : Box (0x408021000400080000000000000000000, 0x200000000000000000208a88229ec02082000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x60d33c903ba9ee016af2e69963892658f63ba5aa9a699c221ee1067eac53eeac76635482d5764d29f670f19ef5fe2eb2e52871b8136ebf9a25f42ed61f0dc6aa0ded3b9463bdb446264cd4984d15adcc26f644ba938bbf3eace69b795522d361c21b4cef4267a36ea8ff5a30b925e8682e352683a1a997264a5c71d5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c898 : Box (0x800400021000400080000000000000000000, 0x200000000000000000208a88a29ec02082000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x6aa50e6d0d526165cf56494705bcad5873c13c9a225ad26f71da18d7807355bd86ad01134b879576d1c9843721a6b9109441ee499802b4cd324963b2a79e48734cab15a1df0353f1b4dcaf25d535564f7247d29da64770ae92643db1a93eadf6a902f453cda6c252621c62ceeb7caa853052ad1669a5aa48ee0b99a459bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c899 : Box (0x400021000400080000000000000000000, 0x200000000000000000288a88a29ec02082000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x14a95c54b9e361285c63ab3dc8ab9cc60ad066a0f150f578b149ee5c6ad3dc82e366663bcb9766ef913b89260b77f526acd867348ea952fd7b8cd25ddc616d5bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c900 : Box (0x2000000c00021000400002000000000000000000, 0x200000000000000000208208209e402082080000000000000000000) :=
  ⟨k 4 7 2 4 13 0x108f735ceec12f5cf5684e1a4d1efda47bfa5e83ef35434fbc7089a6d7e08d4bf31368db6feb8cd868e3536c92d9aa1d2d86c96c73aac369e7010df6f1da8fcc6bbaf1227ae1c8984ef20a55972abf5f15b7d943facf235bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c901 : Box (0x2000000400021000400002000000000000000000, 0x200000000000000000208288209e402082080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x466af72d1bda9c3e4b05667919a8431ab1b3a71da804793336cb6d5e70d5eda8acd335344e3483c2c198addeb58f3dcfab8fb29b4860b9dedfe67e2645d9e0ae9757cd616b59a55514e55785ab186eccd2c785852bd8904627dc7ff519cd2c3d513f9137c5a24519110754e5aa8f156828755b8cdb86311bcd33f97858e7aa978684d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c902 : Box (0x80000400221000400002000000000000000000, 0x200000000000000200208208209e402082080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1981abdc5be29f7224674f267ab7008d3c59f58134c8f7e2bcfd495dd6abf42ca4f8d4806e9e39f1b4d8ae790504518f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c903 : Box (0x80000400021800400002000000000000000000, 0x200000000000000200208208229e402082080000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb552b5aa72edba23c3674785d25a98df55cf1c76fc4f36b71dba90cd519adce6336067cc09aad95018b2abf9f40f1735abde99adceef443f96cd43f915ef01f3825b6d54fbecdc66dc11816034841d73578b1e9b640f65767c4d6b5ca5fc7502b5127ceeb820cd50ccd5334dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c904 : Box (0x80020400021000400002000000000000000000, 0x200000000000000200208208229ec02082080000000000000000000) :=
  ⟨k 4 6 2 4 8 0xd6e1e417375be5cf449a587c421b4d6592775f178785a3304171e1f95d11f5d1a3b71c643cdb07606b546e5bb395d3eef8be0f8dd4013⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c905 : Box (0x80000400021000400002000000000000000000, 0x20000000000000020020a208229ec02082080000000000000000000) :=
  ⟨k 4 7 2 5 15 0x2a043cd1c6fe05ddbe8dabd4073070d18ccc53b4a7a5eeb6d40fa3fa73c7015b6c0d0173163b3e5a2acdf69860c4670b6afc5b83a5abec6e3d60fda518d70c682354d529eaba7e185a5e8b6c7ecc466d9f629c83876694e113b9ef34f315ae579b0d72bc0dac0460586d0db8dc470e9f17af269813d54e4d76aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c906 : Box (0xc00021000400002000000000000000000, 0x200000000000000208208208209e402082080000000000000000000) :=
  ⟨k 4 6 3 4 12 0x85484fa73c81ecdd96cea0460bdebe02d78b87a9617427c345b6e1dc8888b3451db6d16684cd96abd5b35e3b881ae110d4eeb4cb29f7bbd4b0b49ab58f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c907 : Box (0x400021000400002000000000000000000, 0x200000000000000208208288209e402082080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x528304ee7a25cb4ce4a5a5f7b6ef4ac2ed2d9760337ae79066163ccf2e78f719b57a357a1fdb9ad7eee376785ad6a9160f74260aa49953dd2e40f5563b4cb334a6b943d5e4bc5c5988c9476c710f85ad639666d41fa91675b4cbd4a0d4b8e992bc5bdd684c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c908 : Box (0x80000400221000400000080000000000000000, 0x200000000000000000208208209e402082082000000000000000000) :=
  ⟨k 4 7 3 5 11 0x336aa2e98fe53c15960848e79e28c1f38ff40f4a41a963cee6c5fe78e16769459fd051ad0a729894cf1620c89a33048e54807a92620d46b28162cd06ed139179100b92bf00e43507e3d2eeb7cc0d83dd7de5b54b4afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c909 : Box (0x80000400021000c00000080000000000000000, 0x200000000000000000208208229e402082082000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2da4c22e394a42d2e775cb786438cc976e397b9a4c1f79a2e1f847e3d5bad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c910 : Box (0x80000400021008400000080000000000000000, 0x200000000000000000208208229e402882082000000000000000000) :=
  ⟨k 4 6 3 4 10 0x6a7d82414971e690e20eef969062c8893429c2ddde68cfe860371e25d7eb35a222906235bb80dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c911 : Box (0x80000400021000408000080000000000000000, 0x200000000000000000208208229e40a882082000000000000000000) :=
  ⟨k 4 6 2 4 10 0x11a7df568eea4c3e77ce54162b026230ef6e021ed0f4f8be06eb82af721611009f22df40772c933c004cebcbea9ee494e35387404dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c912 : Box (0x80000400021800400000080000000000000000, 0x200000000000000000208208229e40a88a082000000000000000000) :=
  ⟨k 4 6 3 4 10 0x5b4d6907281929ac1dc71c51bad4bdc9942b8f4b57f8c39b2b1e8603581a78b9f12b01ae593352c86b1c0bcf470e29f195220e5c3a4baf332377368efcef215b8ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c913 : Box (0x80000400021000400000080000000000000000, 0x200000000000000000208208229ec0a88a082000000000000000000) :=
  ⟨k 4 7 2 5 10 0x2936aab8c1bc235a3ad95438d7392d49b34d285cd94483996ee099dab7311a9695beddee89f3ebf1fb00eb39a078573bab8c662315a21b98235a12576fdabca6b5341b8bb956aec4a39516e17d8d85dae34aac099e486b5817c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c914 : Box (0xc00021000400000080000000000000000, 0x200000000000000008208208209e402082082000000000000000000) :=
  ⟨k 4 6 4 4 14 0x870be5f65c32ccbddf1e9786852da6b17d0759297069196a60a55f01134cc65a9aa9576aaacab75bee7952ceb29958adca44d8e2d0ab872599e48f43327020f347bffbf3bcb57731aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c915 : Box (0x400021000400000080000000000000000, 0x200000000000000008208288209e402082082000000000000000000) :=
  ⟨k 4 7 3 4 13 0x15c886b51322c8261ad233e4b0d3a31322ac75a46784566536f22721b5dd419b9c32a5b0da9998f3e4aed32f92c37382bb7e1d7e13a5b7dd2b9e84bad2ba1b7788ba22af6a52c16fad5196c08679c3f9e7c156e5dde794a1e6392252d53974a43767b946777dbbc59b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c916 : Box (0x400021000c00000000000000000000000, 0x200000000000000000208208209e402082082080000000000000000) :=
  ⟨k 4 6 6 5 12 0xd3772d7b13abada47d6a3d31dda149a6bcd2265b58ec4ead4979c93c5c3dc8548bf5f57b5bc87a1445f17e8b357bead09dd3acbb3dca9f0b60fb792c1ea5f8c79d28152811731cad7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c917 : Box (0x400021008400000000000000000000000, 0x200000000000000000208208209e402882082080000000000000000) :=
  ⟨k 4 6 4 5 9 0x1cc2f01bdc4d826f98a119e668036d5270d29a2516b8ceb4f4b0b6df02f863cdd4557bc50f207c9cbc7f70cb990d2cc0ba5c284cde6e0fd6b2036e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c918 : Box (0x400021000400800000000000000000000, 0x200000000000000000208208209e40a882082080000000000000000) :=
  ⟨k 4 7 3 5 10 0x32ba89e52ebe0616b9cee7580d66eb9526206832a5ec6b7046e3b1ad4a34af96a907f1e70f70d5d04be3243686c32c9d63cd1263d718ede266b706b346170ff0f3fc9260a04218cd0a16e6b5c23c87f943710d1dc4936e08c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c919 : Box (0x400021000400000000000000000000000, 0x200000000000000000208208209e40a882882080000000000000000) :=
  ⟨k 4 7 4 5 11 0x1541e442967354f2ca50eb71ae750214f4af460ba3368fffce4ded3acc26dd3a4af7a1a24b6f8dd4ab15ba7932c76200b52c26a17a56efb7af32dbb7e8e176f21adc9e71567dbccf38aa260ac73c816844af6743518f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c920 : Box (0x50021800402000000000000000000000, 0x200000000000000000208248209e402080000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x5563d1827b285f5433aaa337daa431a7e305ab375d9ba365e2d69ad6ab8933d59e268ec5b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c921 : Box (0x10021800402000000000000000000000, 0x20000000000000000020824c209e402080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xeaa413d2f7da61b384d6bd55a4bd94e989b53aa1f848dd64e734dbe27c8c6d5ba569b2a4d948914634af46ca82a9d9d3d025f5356baa5a626789e1cb4d8834bd6959e25086756357059960ad982c558bad310ab5675ca99f8b85c87d95da436ac974bef5ae06ea538cf6e02e08194f62b4af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c922 : Box (0x18021000402400000000000000000000, 0x200000000000000000208248209ec02080000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x9774917cd5b236d938db84d6fb0ef1e8fd7abc48332df69b14bb6646c799f8980cb55f68c6804603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c923 : Box (0x10018021000402000000000000000000000, 0x200000000000000000208248209ec02080400000000000000000000) :=
  ⟨k 4 7 2 5 11 0x49bf7c4d8508f5dd72dd43a345459eebeba19b36da2762313e44e8462ec584c66b37aec2789a84cc703a4c254f622131da3b687238db7591046c6d51a4d2cfc57742982eab61134996446dd6493ae448aca76a4d925567506a59f8ac886953e2f5e622ba18cd81e1341866093827422cd356212d47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c924 : Box (0x18021000402000000000000000000000, 0x200000000000000000209248209ec02080400000000000000000000) :=
  ⟨k 4 7 2 5 10 0x6add1b75a72514066349b0b4735bb5f012ed9c26b746f48ad59fd58947c3c607c588d5bc1823743108dd0c543a6623426d8bad1b9324830066d13f939331c27af84e2c5fd5d0f09a0dd2aab5d596411a24a3e135aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c925 : Box (0x10821000402000000000000000000000, 0x200000000000000000208248a09ec02080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x62a9baf03a871a38c2689e68891d89ab3a9a471289bd7a235ecf6b5d8cf263d8be96b8ee9464f69baed11d588d3ad1d0d0637d8dad4cb365f54bf3eac969001a31a68ba10e0db3dae144809d3d0d499a429f84afc1a605d15001582428096838dbb598e47537105acc2cd0b4350c5ce72f3a33d6969c8de9c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c926 : Box (0x10021000402000000000000000000000, 0x200000000000000000208248a89ec02080000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x12d4534fa0e32e96e7c59910d56f5b4d239df65edbbd896a1a0f92d5c8e2b1583b571f0ab7880675343284d220daa47635daa96acb257aa5c7f7e054b8d1db0556a8ebb51865b8aad89f0d13dd4686588dd1cb6c9c2ad731ad6ab1b44b6235723baf92e9427c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c927 : Box (0x80000030021000400080000000000000000000, 0x200000000000000000208248209e402082000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x548311baaa9c8f8472cba534f07d77581365b1b5df36e87a9ac5996cac4258f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c928 : Box (0x80000010021000c00080000000000000000000, 0x20000000000000000020824a209e402082000000000000000000000) :=
  ⟨k 4 5 3 4 9 0x14a0ce49a5876389b55c88f6d13d4b1c067b507b44276fd33c55d98f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c929 : Box (0x80000010021000440080000000000000000000, 0x20000000000000000020824a209e402882000000000000000000000) :=
  ⟨k 4 5 2 3 8 0x16c0d3ae4401aa8571a09fb2808b51caf8bac106213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c930 : Box (0x80000010021200400080000000000000000000, 0x20000000000000000020824a209e4028c2000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x2ed33c555bd861c3db48f1261bb31cda6ca12ea91269bcb44ba832d0623d5a3dabbfe487426959e713445614d12fe20906658f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c931 : Box (0x80000010021000400080000000000000000000, 0x20000000000000000020824a209e6028c2000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6b8c39a210865b65c9ca6bba67a5604bbf1768ecf821287cbb34558bbb2abbad15c6840e70933fe9384172c483ada45ecd3a65ff47b5b233b04a931258ed274ec8ac470b7dcaa06bb7020cf48f58fc8474acb63f222d46a976eca67a57894a0263cd523dce909b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c932 : Box (0x2000000810021000400080000000000000000000, 0x200000000000000008208248209e402082000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x76581275ce9c33d8b04fbf01182d11368f62a1f3b39502f561c419d74abeaef24b8e6b94a9eeb6b9ced0cd51b52dbec790dc229fe90e0cf13a6cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c933 : Box (0x2000000030021000400080000000000000000000, 0x2000000000000000082082c8209e402082000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2a6b37560f719bf7b1355a0cc3c7b88d1e2b329a4189a0d76c901bbd07bb53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c934 : Box (0x2000000010021000400080000000000000000000, 0x2000000000000000082082ca209e402082000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x149b543937a4df1088cd99c24f223c2c7b9ad43b30cf35f2ef8a07be8d71ab3e5844faa35b494609ed59bb361c258faa33c36ca9b7b3dd9d55598824d9fc4233619d36cad1b39b44bb1613ba33cd992d7a6d99a4630d46ed7634cf7a0e44ba834a8718a6a823f2067c91eef911a3329bb5a0fb355a560976309a4542e3c4661b51aaff535b72d3b58963366f4da8cf68860b4d955b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c935 : Box (0x10021000400080000000000000000000, 0x200000000000000208208248209e402082000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4a58f3e19f5349bcd092a81c467913de9a57ea85cd28dc79fa9e5e9534f9a3332d89c27a84f540cc12e36ef9ae1badac09d255bbb7d1a95f2a3313f652909b0c920c8e29d0847924c7e6dccf650263cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c936 : Box (0x80000030021000400002000000000000000000, 0x200000000000000000208248209e402082080000000000000000000) :=
  ⟨k 4 6 2 4 8 0x2676f13c0f4953f074f1f49da43a73bac09ba6ef46627dc8ea1eeb41be7d4d62fe8cba4be646258f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c937 : Box (0x80000010021000c00002000000000000000000, 0x20000000000000000020824a209e402082080000000000000000000) :=
  ⟨k 4 6 3 5 9 0xa5fe7d484e5df4fb9d1d2ec61c2782d76399af5d26c0ed5d3c5fd5244f558cc97c55ec4b4d87758af1e004913a2d20e2b69ab4560f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c938 : Box (0x80000010021200400002000000000000000000, 0x20000000000000000020824a209e402882080000000000000000000) :=
  ⟨k 4 6 4 4 11 0x39695cfa3b7e9f7bee05c269112bd39ed73912c6a349a17b9c162bbda3b90e740afe1cea3766e924de6e5b6a7cd479c02684baed2aae78e5d22d8b4e33e52bd40f9a8c098f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c939 : Box (0x80000010021000400002000000000000000000, 0x20000000000000000020824a209e602882080000000000000000000) :=
  ⟨k 4 7 3 4 11 0x3b27971b73469c8dd3f5e2d12eeb18ea502dd7004b8f74b1d4ebcf86190aea70ce8c89d4034eba529708f3e58db0029b8d4a8c4bab86dced2740dac4274bd468405452f3a28f876a7dd884fbee8130db9b986b527baf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c940 : Box (0x80000000010021000c00002000000000000000000, 0x200000000000000008208248209e402082080000000000000000000) :=
  ⟨k 4 7 2 4 12 0xa94a548945f61569f12b91aedc2fbd56a5e74db2478cd7a79b794f9ad107559e56bbd7e5d2fa43d500748ffd5e773e7235adf34956f219bad116d08e20eeb456b46a948ec78a878ad869b5ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c941 : Box (0x80000000010021000400002000000000000000000, 0x200000000000000008208248209e402882080000000000000000000) :=
  ⟨k 4 7 2 5 12 0x5a409474db85da4099ddd22b848edd863951e8db2ecd3e8da5919e409dd735da506f0d54fbcd2deaa7dd8727b502775ed769dbf4ea7a54a76783558a771abb5d9c861a12eb266d349bb70cf12b4a9c098cd26370cf7a68e0e2cfddeec9bf696b3a69b5ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c942 : Box (0x10021000c00002000000000000000000, 0x200000000000008008208248209e402082080000000000000000000) :=
  ⟨k 4 6 4 5 10 0x1d94bc33c7d262ac08c19865f8bb7eb59b7392f3a6b5b576d13d17d6debe2fbaa1d8919ed3db21c6bb79185ba54bbacb3b695615ee13e04985438ac66f00ca9763d5826c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c943 : Box (0x10021000400002000000000000000000, 0x200000000000008008208248209e402882080000000000000000000) :=
  ⟨k 4 7 4 5 12 0x3acd03b5f254ebb416805e6e7c3f9a070da01e825edf75a56b95631d29578051b9cd3b35ca52116be955ce4406e8ae72203751dd1331e70b53e99bbae170342879121a7e2ef764d70c86a71ed743a838fb91dd7b58134553f80e7c0d26b7541ca57b0de84ce9369a61571cdaf46e8d9af696b3a7d91489e838454caeb1e6e9bbcc93364bbd0604dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c944 : Box (0x80000030021000400000080000000000000000, 0x200000000000000000208248209e402082082000000000000000000) :=
  ⟨k 4 6 2 5 9 0x5e005d9628ab8ff085d1990d3a43aafd19729e3d5354c4b0175e266887049118b33c92258f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c945 : Box (0x80000010021000c00000080000000000000000, 0x20000000000000000020824a209e402082082000000000000000000) :=
  ⟨k 4 6 4 5 9 0x3968825be7427ea85ea6a1c8624c4d66e120f6ab41da8342669526b596dbe2a5b977f3e68a6790d33fc684c19a269a1dcf1c059bf5b4222480d69b0d16c1734b1e07c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c946 : Box (0x80000010021010400000080000000000000000, 0x20000000000000000020824a209e402882082000000000000000000) :=
  ⟨k 4 7 2 5 14 0x1cc03db97c145400639c168f0a838055a9749ce11e22f958b058291349a2da1a6d818e419a8c154230753d2bd1d592bb73acb247fc2f8783247b0bf1312e69c1c75d86bb4e83c51da60675c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c947 : Box (0x80000010021200400000080000000000000000, 0x20000000000000000020824a209e412882082000000000000000000) :=
  ⟨k 4 7 4 5 14 0xa9b25d0e4475d1fbc368ce12293468f787a873a588ebb7a91efe5a0d2b34e0d4a112147743354f807b6cb9ed1fda8cf982ddee3faeb41d604c81cd3a06639225575a68d1e29311a84ce96b21a091fec110e591a74ce86882646c48745f68135a36665897291cb33ecbb7366c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c948 : Box (0x80000010021000400000080000000000000000, 0x20000000000000000020824a209e612882082000000000000000000) :=
  ⟨k 4 6 3 4 9 0x3a4460dcef7cd3a9384b9d4763d01ab59cc1739b36067cc927971b3186cb7c4277596418ede96d1c09759d6ebc7b6de3d8675c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c949 : Box (0x10021000c00000080000000000000000, 0x200000000000000008208248209e402082082000000000000000000) :=
  ⟨k 4 6 3 4 12 0x3a463adce48d42cab73a20d626f95afc2466590d121a51699e55cd0e9a65ab938a678d5f54ab46c4c66ad6e9a637019a0f46a95a9d36226418474e2d345d1e106c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c950 : Box (0x30021000400000080000000000000000, 0x200000000000000008208248209e402882082000000000000000000) :=
  ⟨k 4 5 2 5 7 0x1b68f7d3bb74c91e4e6575ba6ef026f9bbccf02313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c951 : Box (0x10021200400000080000000000000000, 0x20000000000000000820824a209e402882082000000000000000000) :=
  ⟨k 4 6 3 4 10 0x43d4ead3447e4cdd58b43ce16ea460b0ae72228fa92ba1a956c4399eaa25c9effa25ca72d6796e3832619d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c952 : Box (0x10021000400000080000000000000000, 0x20000000000000000820824a209e602882082000000000000000000) :=
  ⟨k 4 7 4 5 14 0x43754e9da6bbafcaa62720f2c43915f1b336182d92e64e09691604eeb1dbe71a012ef3ad069e649e27c1963971bb3e4be56b80d419b046cd06e6c1e7a14b3a07ef1f3cd3d1e1429bb34a74a91d690a77565b74e0a75e0b832d99a70b8173a6573b7ab19e9d6db48990e1b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c953 : Box (0x10021000c00000000000000000000000, 0x200000000000000000208248209e402082082080000000000000000) :=
  ⟨k 4 6 3 4 9 0x435d9746dac76a9196d0ee2994c4300f9abfaf781a1381b8b15e8f5b9adcabddd323ee9e46b58ac1e38a43cd17af81c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c954 : Box (0x10021000400000000000000000000000, 0x200000000000000000208248209e402882082080000000000000000) :=
  ⟨k 4 7 3 5 13 0x1d35791421374aee86b489b457da4813749374ad4b35a6b4099d7a325a4e9faa46190be46e8d5429f5a7ea267d366b7182a1c9b9ad0a7e146ece12dc3ae1981b73a8e47ac6e7745a1e56dcc1335b8e13953ca3b8b4d1f6b7545a39d37637351f0df3a36a9c2c58abe689fb28f2b9cf09c4db9dc287124ce373a026845a2663cce6a9e6b54fc3eca9c79b11ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c955 : Box (0x10008221000402000000000000000000000, 0x200000000000000000208249209e402080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2a7bc8565ce505ba66a0743d38f59556d43ec84912d38cca19b3a4ad7add3f95e8db893eac27095bc0a498ed9563c45650ba26c431c0cb20523135787fe4936f2049e13749b7527c335ea1662f083f8b0087c0d4a31624d5acdace375e0904308f9681f2169c640f7ac46b1790a4ed3ac475e1397d02da9691b6fb6cc42d17495df829044f2cc683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c956 : Box (0x10008021001402000000000000000000000, 0x200000000000000000208249229e402080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x1b280d40e1453de2c46ab0b687c16876d1fb259f23dc311a8f12838f45bcce2406c01b8eb3a743ad28f15b0d439b02fd175e06a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c957 : Box (0x10008021000402400000000000000000000, 0x200000000000000000208249229e403080000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xd6cf7569d5a1cd5a3a6bb569978334188d21e98d1c2f90af7bb6c7a046389f25066c12743c5ebaf332aa5a21fb4c675533f171263cde6a539bb37caee9578b99c7bda74ceccf478912eb5c0e86ad73029dd398fd48d23dcb903bab270a0cdab0cf1e47d1fd6fa986782d1274b21ed43a4d1acb32cd63e99c4cc61952624c978867cbe0b47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c958 : Box (0x10008021000422000000000000000000000, 0x200000000000000000208249229e403080400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1560fd2fc940e4f41ed83cd72be1855650f15f24d8a3d9b8b104be55135c6be561b63b6615603926a277a42d0694df68b0f6b65008ca69d0c705973c1a6783b299f89c8d14d8f4bf0c52640d9974506cc799676bb21d12e59f8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c959 : Box (0x10008021000402000000000000000000000, 0x200000000000000000208249229e4030a0400000000000000000000) :=
  ⟨k 4 7 3 5 14 0x85b1faaf166aa355e3e2b1e1edd1d43b50fa4d36f0e47db4dbc8b2e8a9240334a66a79bae4107cd3607879bae008cd3a214b3605159a973bda41f0c881e58ebbb8deaf0b765d1dd7cab78f04be851910a7b8decb9d0b9c6712d459b79a05c570aab638aeca8ce82720ed3711143cec3be4742e66334d1e17868247c4c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c960 : Box (0x10000821000402800000000000000000000, 0x200000000000000000208249a09e402080000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x3110540389421c17edb13837a320b8db3cd12e28ce7096469b8e352f0fb0411e40c79583317edb2781b649ca977519cd06d9e865605a29d7d941a2792e8a039a02d483fd0cc1f6c6a7593a45b4dd6a49f654989391a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c961 : Box (0x10000821000402000000000000000000000, 0x200000000000000000208249a09e402080800000000000000000000) :=
  ⟨k 4 7 3 4 13 0x69b4b6c493acab3e526e75a78da4790319a6cb89fab91ba509b11324525c0f51aa36c9a9146d9731a8d12edb447439188d30a493d9c1fab5f0ffa7eab2e3b6a86393d0c19926d97459da9b6ce872712d0709cbdea922774ad76325cbe78a32c95e1511bd472eb69a75c2954ac93ab20efb0431eb431c9c062fd0292097e215b66eb4b3e1de79d5d9c15468c198d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c962 : Box (0x10020021800402000000000000000000000, 0x200000000000000000208249a89e402080000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xac98d3d6d8e18f678e3a2eb64988185609d104e3c4e9f03d29086790bd9907126c9c5de75df21073ab1acb5df954a6631275914dd7cc705a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c963 : Box (0x10000021800402000000000000000000000, 0x20000000000000000020824ba89e402080000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3505a842b598c78d1b158a364764cd7233ed94a1615a25f998c0b05a6790e3135d88b6512f0484d6b19abb4986cdf6ab779a4cc69a2a2529e475680b506a163b6dbe347a615f2d19ef17227a6fccc78f2df21b3e5ab4c6964c0bc6402a1f04679015b64d84a33d0bf47c4b4c8b5aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c964 : Box (0x8010000021000402000000000000000000000, 0x200000000000000000208249a89ec02080000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x317a77e4a0f947350f15a2ad8e3ed6278ab58d31db8d0d2016039abaea6d4d83ea8199e63680d08450b65c0f34ccd46a10337f9f6b5379a63d00346480931d5615817c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c965 : Box (0x810000021000402000000000000000000000, 0x200000000000000000a08249a89ec02080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xfb59649d5e127db24224a3ed1bc09d4d9aed23915b16a3834eeb2c9b746755bedb3cac39a5dfe6c9702bafff10f4268cc46d9e54576b2ebd915698eaf77943f5bab3badab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c966 : Box (0x18000221000402000000000000000000000, 0x200000000000000000a88249a89ec02080000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x66ad80b57b90d127c4834b3bbdc1974bcd9982d03fad226aee9f26af76dd33b1106becf6f5f2407cd33a2649b56fb63324d068ce5225e0a3307a8d92158329e9f334c121e54537066aa3bcb10835519483b264903cd6136a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c967 : Box (0x418000021000402000000000000000000000, 0x200000000000000000a88249aa9ec02080000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x3942ffae505463d493e103429f9c7257e71c1375a3249b66cf325d78f6346056fc319168905a8463ddb748cb26aceabb1bc7239705945c6a6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c968 : Box (0x18000021000402000000000000000000000, 0x200000000000000000ac8249aa9ec02080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x6aadfd419c3ddaa524db37584e153dc1e48791de3f774c90caba7aec76ab78f67f5602a949381b677bf861366694c7681e3357b15ab5c16ab6ae18ed25b1cf575546aa94deb461e6eb927793afd9cbbc641b8d14763d83eb7b06af4fc4a63b46b2318f42b7e38c95464a9cf8775d2ee8cd168d700d57598c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c969 : Box (0x10000021000402000000000000000000000, 0x200000000000000000a88a49a89ec02080000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x189d4d9f496af77485f921301e8fea9abcde6a13150b972c757b15a5c23f860ce52845acf2ca5cc6685eb5ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c970 : Box (0x10820021000400080000000000000000000, 0x200000000000000000208249209e402082000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x1c6a020c443606275a9213a9aea1c76ea4dc62ac4a563d6220a5dd99732491208921fac7e6c52eecdf69b77da6dcd52b31c0c79f645283c59ae4314b5387b383eb6a0d2937c8d070944f62c198eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c971 : Box (0x10801021000400080000000000000000000, 0x20000000000000000020824b209e402082000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xe3548e3709a9f1f3db6857e074d8bb1a74218cd4a096caa4746ddc6a57e18d6e360f778cda1b73eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c972 : Box (0x10800021010400080000000000000000000, 0x20000000000000000020824b309e402082000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x976094f0728246846c4b81d58cf69ed4a2a293b4aae66f83b1b27588dc68a75d38a324daa5694f13474bc79865d6dbe07af74e28f172f55f1059d353d5792a4c67a7dc08c675a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c973 : Box (0x10800021000400080000000000000000000, 0x20000000000000000020824b309e412082000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xbb44f3445e3a6d1a6c5d77419bed9aff4ac3e004e1b3c4b1226c936cbb046dd6a4ca9ea7cf45b0455c33a4553f1c57cf4e5d6746c31bcd83f1c56a9c560775d93e491ec413b11278e9cd0790aa71ab8d18db3742783a0d42764c3994d3db75f83dc70cd30bb3bab2654c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c974 : Box (0x18000221000400080000000000000000000, 0x2000000000000000002082c9209e402082000000000000000000000) :=
  ⟨k 4 7 2 5 15 0x6bc75206f342762eda9cd88d43ddbbfa3e5c73a06685c66eff67da2ec4cdda1f6912fc4c595649e2e97b520efbbc955b95d13e3eb6b50d384485cc07245986da2f29a32038ef4c1225d8b16156196ee8ce5a8364be1e2adab35a655fdab83341d938cda71416f1687b576db04a9227ce8cc0779ba522e777db6c87b5e293bc699574906af6336498a6829e7574d1ba2611ef93e7108cd0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c975 : Box (0x10008221000400080000000000000000000, 0x200000000000000000208ac9209e402082000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x24e9f8a8d13a787344ddfc3063b549a913d04650f5269b50f2259336719a25c66268cc36d17aa21ec5c7e2c006dcfe6897926280b26837a9899d76269ed6ae2e8885881ca3f5e81d31a577ef6b9c42168331933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c976 : Box (0x10000221000400080000000000000000000, 0x200000000000000000208ac9a09e402082000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x15686d836ec10b6be557b8feb53662ff150f5e757b0666b4e6a25898f24cd49bff39669daf96f465b3ef7ba42d88c6d5c664b8331e6736efa1aa45ee8790e5badab626d9249861b6d63896eaa799dbbc254bd575a2f7e08cc199d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c977 : Box (0x10008021000400080400000000000000000, 0x2000000000000000002082c9229e402082000000000000000000000) :=
  ⟨k 4 3 2 2 5 0x5264ba25cba527c4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c978 : Box (0x2000010008021000400080000000000000000000, 0x2000000000000000002082c9229e402082000400000000000000000) :=
  ⟨k 4 6 4 4 11 0xaac0d589c4d26faa8cc469434bcd4666a7b446dcca69333493751c4c2b0cf1c97ef5154c46e1e439b5735090a6bcd8491a64959ac5c4d36fd711a1ced3683266e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c979 : Box (0x10008021000400080000000000000000000, 0x2000000000000002002082c9229e402082000400000000000000000) :=
  ⟨k 4 7 4 5 12 0x18f7286dc0b89890271b282d31efd0aed4b35b346c1a38d87896099462531e093c4f2446a324f1215560b71a2588498f76ae92d4235478946efcb44bead1fef1712623266a59ad9a4da4cc68d474ac877e489db9932ef7496e58e43d383dfd50f3a08f89b8cc6a3536dd5ed29dc4e9340737c0e6e381f2d25bc48aec752693c4e058e93c5cce3cf1024a624eefae7123cdba9a6d5d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c980 : Box (0x10000021800400080000000000000000000, 0x2000000000000000002082c9a29e402082000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x75b89b6d244678a911b8d0d146b704b01a8d52f4a55ce6bd099b72499ad552ae6bbdd19931b8a4eefaa5f8964d5983379b07aaeac46eab4ce4cd89e2792a4e52f5d46e9c8f706cf936f82bcba2b8d8724e526ae356689c481f46f133ba71a258e4598db690dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c981 : Box (0x10020021000400080000000000000000000, 0x2000000000000000002082c9a29ec02082000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x52d562f7cdbd42a444c5e763dd611ee73830847ac6a4d3244639497779a2a45d938608bdc548b412905e7acc54531572ef7fd36e41c624d49ca4368b08fb278b4574a5798af25c7d5a93566ecf9374a4999260a5c43f92f4abc1e551a64b9dd2166322c0b34bb752f2441b65d9b81759e3c908f31a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c982 : Box (0x18000021000400080000000000000000000, 0x2000000000000000002082cba29ec02082000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1eb540c05aaada0cc468a84a40b4038d298ad05a6ce13a3e763dc6eb3736f0cd835bcd3a34d4e623066008b15a83f5aa163283c3e546624d4b3689036a32ab0da1b439f9471180cc4645d53dc4deeb6ab45a03c0691631694ec98a9e548858ec155bd5e2b3588d5736b9d39a2db38a5c694050ef80b9d2dd72aa3aad128c55b779d2d7e1830191663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c983 : Box (0x10000021000400080000000000000000000, 0x200000000000000000208acba29ec02082000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x94906ef346b49807164d2b305bb93126f9c9bab361bcd79a47c1cc647db3f2d4a7cb4b992a92b361a3375accf1ea378a4e6f571c267758ad258397346757b13250559d9e51b24e0a5d469af9fd59998d86c4b1a2c76ee07a4d9f803371f2f2b0d8819b3c70461926f8b0d8967ec9378e645a8fd7928ccb9f2937c5a4dc69d5e25759d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c984 : Box (0x80010000021000c00000002000000000000000, 0x200000000000000000208249209e402082080000000000000000000) :=
  ⟨k 4 7 3 4 12 0x18bd92ad8f6a6c02ed56847ad69344acfc3a5aeeb308f59a43819b0b9aac1f65f8bbd0b6bd761de748f5ac07cbc7d5f1f2d9380c48e9a6dac98f50fb21731e116a4d5acd029af531cb9a89826156329bd5b5f6b6735ba5d5ead9e011301a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c985 : Box (0x80010020021000400000002000000000000000, 0x200000000000000000208249209e402882080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1330e853d2b35a950bd33fb75f6105d0b23c0be1ea95fa4aba51cdc16d054ac16dbec3e18f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c986 : Box (0x80010000021200400000002000000000000000, 0x20000000000000000020824b209e402882080000000000000000000) :=
  ⟨k 4 7 2 5 10 0x54d02faa45d4a46a8f476aa78cf5fb8928ec675d950bf1f6016f170628eefa0dec90e55a8ffec7c4e429695aae2917234b9aae2687ca0dd2bc6a4ed4d8c3767cb48f1dac3622d68decf1752d2b420f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c987 : Box (0x80018000021000400000002000000000000000, 0x20000000000000000020824b209e602882080000000000000000000) :=
  ⟨k 4 6 3 5 16 0x56a72f2935ab96605bc4d811e3b48f7a75587315024d70e0f8f792ee804f7953c8e96afc0dc22e5305f2300dd9beda600de38a54b11a5689b2e0705a47aad5a7578738db046ca57831e684⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c988 : Box (0x80010000021000400000002000000000000000, 0x200000000000000000208a4b209e602882080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x59a2c00b378e343a7cb52bcdaf406fd961bb701a3cd3819b187decc1339b55c19d8dc609ec3e19cd73c373f91913b31bef1e29c1d674d08d952e84c5aa5c56f13e3e2f1752c79cb59bd766dbc5d090339adb569c4f861423de130576e59dd014738f387434adb9d2d3aef35e6b8c83b371b793a6e38c870e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c989 : Box (0x80010000221000400002000000000000000000, 0x200000000000000000208249209e402082080002000000000000000) :=
  ⟨k 4 6 3 5 9 0x1b3ed91ab53dbf488d7e0db2e4dc09c64046d42f9408010605dd72afb6ef44a96d5e2a9edcc989580debec0654b3a60c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c990 : Box (0x80010020021000400002000000000000000000, 0x200000000000000000208249229e402082080002000000000000000) :=
  ⟨k 4 6 2 4 11 0x1e6a9e9782db014b905d411e059ad02027c379a8cd328cb9a8791e05d24f9c781013baca7a47f8db6da09ca6ef50cac7dbec99c302cba8dc8ddde096dbb9b6df43c8b02d96e8958f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c991 : Box (0x80010000021000c00002000000000000000000, 0x20000000000000000020824b229e402082080002000000000000000) :=
  ⟨k 4 6 2 4 10 0x3cbd00f657a03355a74f9693079177ebc0f8b2cc179157dd6337568f6e1cb75d57c4c2b3da2b419b2f83dbace54c71260aeab218ad902b58e02eb651e6a5e1f66b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c992 : Box (0x80010000021200400002000000000000000000, 0x20000000000000000020824b229e402882080002000000000000000) :=
  ⟨k 4 5 2 4 9 0x1d953c20dd0eeccf3759ed0270194799cd76e1b40b9ed71a8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c993 : Box (0x80010000021000400002000000000000000000, 0x20000000000000000020824b229e602882080002000000000000000) :=
  ⟨k 4 7 3 5 17 0x2d293603b35db6d879ad79481386d992586ecb0c14896be48131e2715681018e7450e65ea5f03a60a44058da7cd840e186d909452c7895b73252a4a2712856997943b64af5b7f787df89036023050bcb9578df53b81322edbaf5c79de6461cc727962bbf861780d4af060594d12faaeea13d1d6bb365e3f86e33c815670f76421cd634⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c994 : Box (0x80010020021000400000000000000000000000, 0x200000000000000000208249209e402082082002000000000000000) :=
  ⟨k 4 7 4 5 12 0xa3548cc454bd19cb52f2e7093a9aea4acf1339b77bbad4b6c9d364b992b29d63cc12057581379afb6ff7244bf9204c081279b6c07a55931a0f371a6d6ca3019a6d61a0d878f55d101b8ade4b8c6705c290b02c8b23e98e5087daa9ea099bedd4a5e14a31e76b3c43f52832a467499485e9485d250775a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c995 : Box (0x80010000021000c00000000000000000000000, 0x20000000000000000020824b209e402082082002000000000000000) :=
  ⟨k 4 6 3 4 9 0x123413e0378192d89a7dec843b218a68fc7e772644d63f26a8877cc2bb5a4dd79ef9d283114070352ed48f84d13165ac5fc7da91341837d4c122c1f8b25be301a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c996 : Box (0x80010000221000400000000000000000000000, 0x20000000000000000020824b209e402882082002000000000000000) :=
  ⟨k 4 6 3 4 10 0x1b401d70da95a9e75690553c081ccb6e0c0bb501ea8fa8169aa80a08d1a6838da158132663366b23e833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c997 : Box (0x80010001021000400000000000000000000000, 0x20000000000000000020824b229e402882082002000000000000000) :=
  ⟨k 4 5 3 5 9 0x44ea95674e014d202719593a31d9e549ddee1205c73a027136c87489b22abd56881643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c998 : Box (0x80010000021000400000000000000000000000, 0x20000000000000000020824b329e402882082002000000000000000) :=
  ⟨k 4 7 4 5 13 0x4acdabc8b05a849cb663352faae4a9cc09e4f5596781bb076e2a0dc09a71d5153ef9c8dce647d01eb8e0695c323792a352f930452e19d36e7b347894b2e9b42f42d38ca9582c174a452faae2679223e70744d5ec33a0e6cb6c59b4392033bc2b052aef3a8278302c46da82e8ef98e47b63753c1897dabf73aeb702b123a6a3ecf12db5aa9e63d7188cb69f269a5e0c81828f73aeb375933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c999 : Box (0x2000010000021000c00000080000000000000000, 0x200000000000000008208249209e402082080000000000000000000) :=
  ⟨k 4 6 2 5 11 0xa9ac5db686d43c8d68e9a64d284c76b0d68073356b8823c8bb470a110b9c02b15b1c61a2352ecfa8364684c19d4d360f1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1000 : Box (0x2000010020021000400000080000000000000000, 0x200000000000000008208249209e402882080000000000000000000) :=
  ⟨k 4 6 2 5 8 0x1ba7c2ebb478edd49999ad0bd294fd4edd89a26a6e1f8b7db15b177da9592f71b691eda965df6a909604eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1001 : Box (0x2000010000021000400000080000000000000000, 0x20000000000000000820824b209e402882080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x5902271083b5dbb6d7db84f869582d6d3e2961b58f20d2e44af8674c16cbb0e9de6861702f7902f75b12dfa0dda6dd674d54d8ecca9aed02312f3758cde39d37660c6b15ba19ae74ac55282577a50134200d120af779add79d4b3a63535aed5db57893b3bab1ac037aa75552c19d4d3ef4401891d385b1b0a74d47d495933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1002 : Box (0x2000010000021000400000000000000000000000, 0x200000000000000008208249209e402082080080000000000000000) :=
  ⟨k 4 7 3 4 13 0x6a78290371bc990aac663563dcd6837521ef53787ead57581311b47d671f92aa04dab9ab1a4cd2b55e1695a6d9c1fad252bbbd82db24e0df929589375b3404c068925eccdd9a6746f0db25971c774dd654db234c18d639f135b4d4a26674d3275e94069b5182e01590454b8e0336a8cddfc04895a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1003 : Box (0x10000021000c00000000000000000000000, 0x200000000000000208208249209e402082080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x65023a4a5d6af3a6f5e0056ab4b204459640aaf9ae2624e5321e8a59e47bb8c13893c9e2fd296c3acbd1ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1004 : Box (0x10020021000400000000000000000000000, 0x200000000000000208208249209e402882080000000000000000000) :=
  ⟨k 4 4 2 3 5 0x42a5efb6528581fc36c8f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1005 : Box (0x18000021000400000000000000000000000, 0x20000000000000020820824b209e402882080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x106eed713906f644a7c33cc1ee1d20dfc929f1f89b6d6ae0c19b2bc352e266b6c8db789e3351ca6cf7116b82d76d02a89c09e8d2aed95af83519f3059bea9ab8104f49abc011703450f4e30c92c00e3b59833456cd61c07076ce1d13d4f2439f6d66f83e3dd116d94aa481341a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1006 : Box (0x10000021000400000000000000000000000, 0x200000000000000208208a4b209e402882080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x991efc392c1d9da5dbc387263707996409eeda4a563cbfda6d02613d180db7fdfe0a405af79e19e45854fb2049add24ceeb01a0742256b006a568d99ba6af71d4b8bba56946591bc9957bcdc3ff1c980cde9f640937931099d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1007 : Box (0x800021000400000000000000000000000, 0x200000000000000000209249209e402080000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x136a9f93c3eae553f93c34e6255b792b5f526d4ad26c29d006249378e95d8d4982e7eca8ed29c20ecfab814d4ee4346a9265339cd3343c277380773dc201fcb8624c13d509d633aede7eca0cb3a25f9259f0a01d4609d7c3b198eb22dde0740cd0847da8575a69ddd691e25daede830f9e3119c269a83760834a74b97af2c694eb7ab01a4d13c41b4357faf2deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1008 : Box (0x8021000400000000000000000000000, 0x2000000000000000002092c9209e402080000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1d9f5e2fd5b2caa580fd597275d69583a16db60b01f17a35ce8403f5663f4847dc26d11b55f0824cb3b04e2c744634e6474cfcafc42cabfb425db351af97afb29ce3a3126f1ec69b40e24f5a9355a9917ff9369f901d39ca948a12fe8c6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1009 : Box (0x21000400000000000000000000000, 0x2000000000000000002092c9a09e402080000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1caabe7eae5b669ced48f12eb26789ad5f1275f76f0cc71348b956db07d1302f8b1cdab0f8b0ff209784a9625cd7c95aa4c2f892ef5ecd31b0c87b245399d564eac7a8640906758d53e333618d87099d6b766eb6d5288406720e6f9fa81ba0d76e17c38ed412361a3339be7d08760e974d9d19e321eb0f8998ac6231c268b3a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x80021001400000000000000000000000, 0x200000000000000000000000001e400000000000000000000000000) :=
  (s 83 (s 125 c0.h (s 140 c1.h (s 100 c2.h (s 115 c3.h (s 85 (s 138 c4.h (s 134 c5.h c6.h)) (s 90 c7.h c8.h)))))) (s 74 (s 87 (s 125 c9.h c10.h) (s 81 c11.h c12.h)) (s 86 (s 125 c13.h (s 85 c14.h c15.h)) (s 77 (s 125 c16.h (s 90 (s 116 c17.h c18.h) (s 100 c19.h c20.h))) (s 81 c21.h (s 85 (s 68 c22.h (s 71 c23.h c24.h)) (s 87 c25.h c26.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x80021000400200000000000000000000, 0x200000000000000000000000001e401000000000000000000000000) :=
  (s 125 (s 138 c27.h (s 136 c28.h c29.h)) (s 140 (s 138 c30.h c31.h) (s 90 (s 116 c32.h (s 128 c33.h (s 74 c34.h (s 134 (s 131 c35.h c36.h) c37.h)))) (s 83 (s 115 c38.h (s 100 c39.h c40.h)) (s 139 (s 95 c41.h (s 130 c42.h c43.h)) (s 76 (s 95 c44.h c45.h) (s 69 (s 153 c46.h c47.h) (s 153 (s 62 c48.h (s 55 c49.h c50.h)) c51.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x80021000480000000000000000000000, 0x200000000000000000000000001e401000200000000000000000000) :=
  (s 90 (s 128 (s 123 c52.h c53.h) (s 116 c54.h (s 104 c55.h (s 140 c56.h (s 152 c57.h c58.h))))) (s 104 (s 130 c59.h (s 105 c60.h (s 123 c61.h (s 60 c62.h c63.h)))) (s 83 (s 117 c64.h (s 93 c65.h c66.h)) (s 140 c67.h (s 139 (s 130 c68.h (s 105 c69.h c70.h)) (s 76 (s 95 c71.h (s 105 c72.h (s 130 c73.h (s 115 c74.h c75.h)))) (s 62 (s 153 c76.h c77.h) c78.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x880021000400000000000000000000000, 0x200000000000000000000000001e401080200000000000000000000) :=
  (s 105 (s 77 (s 90 c79.h (s 76 c80.h c81.h)) (s 93 c82.h c83.h)) (s 93 (s 79 (s 126 c84.h (s 140 c85.h c86.h)) (s 71 c87.h (s 67 c88.h (s 83 c89.h c90.h)))) (s 87 (s 125 (s 114 c91.h c92.h) (s 90 c93.h (s 117 c94.h (s 130 c95.h (s 140 c96.h c97.h))))) (s 97 c98.h (s 83 c99.h c100.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x82021000400000000000000000000000, 0x200000000000000000000080001e401080200000000000000000000) :=
  (s 87 (s 125 c101.h (s 90 c102.h (s 140 c103.h c104.h))) (s 93 (s 83 c105.h c106.h) (s 83 (s 138 c107.h (s 69 c108.h c109.h)) (s 85 (s 119 c110.h (s 123 c111.h c112.h)) c113.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x80121000400000000000000000000000, 0x200000000000000000000080201e401080200000000000000000000) :=
  (s 82 (s 136 c114.h (s 128 c115.h c116.h)) (s 117 (s 83 c117.h (s 95 c118.h (s 79 c119.h c120.h))) (s 145 (s 93 c121.h (s 147 c122.h (s 83 c123.h c124.h))) (s 152 (s 68 (s 142 c125.h c126.h) (s 54 c127.h (s 93 c128.h c129.h))) (s 68 (s 159 c130.h (s 166 (s 90 c131.h c132.h) c133.h)) c134.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0xc0021000400000000000000000000000, 0x200000000000000000000080211e401080200000000000000000000) :=
  (s 104 (s 130 c135.h (s 140 c136.h (s 145 c137.h (s 135 c138.h c139.h)))) (s 83 (s 152 (s 93 c140.h (s 69 c141.h c142.h)) c143.h) (s 97 c144.h (s 76 c145.h (s 69 (s 153 c146.h (s 167 c147.h (s 74 c148.h (s 86 c149.h c150.h)))) (s 48 c151.h c152.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x80021000400000000000000000000000, 0x200000000000000000000084211e401080200000000000000000000) :=
  (s 86 (s 136 (s 105 c153.h (s 125 c154.h (s 95 c155.h (s 100 c156.h c157.h)))) (s 161 (s 128 c158.h (s 138 (s 100 c159.h c160.h) c161.h)) (s 156 (s 100 c162.h (s 105 c163.h c164.h)) (s 128 c165.h (s 138 c166.h c167.h))))) (s 136 (s 71 (s 138 c168.h (s 82 c169.h (s 152 c170.h c171.h))) (s 76 (s 95 c172.h (s 105 c173.h (s 125 c174.h c175.h))) (s 83 c176.h (s 95 c177.h (s 85 c178.h (s 79 c179.h c180.h)))))) (s 128 (s 95 c181.h (s 138 c182.h (s 130 c183.h c184.h))) (s 134 c185.h c186.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x221000480000000000000000000000, 0x200000000000000000000008001e400000000000000000000000000) :=
  (s 130 (s 139 (s 92 c187.h (s 98 c188.h c189.h)) (s 146 (s 151 c190.h (s 129 c191.h (s 159 c192.h c193.h))) (s 151 (s 92 c194.h (s 98 c195.h c196.h)) (s 131 c197.h (s 123 c198.h c199.h))))) (s 139 (s 120 c200.h (s 134 c201.h (s 116 c202.h (s 90 c203.h (s 98 c204.h c205.h))))) (s 133 (s 90 c206.h (s 146 c207.h c208.h)) (s 136 (s 120 c209.h (s 95 (s 76 c210.h c211.h) (s 105 c212.h (s 85 c213.h c214.h)))) (s 124 (s 134 c215.h (s 138 c216.h c217.h)) c218.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x400021000480000000000000000000000, 0x200000000000000000000008021e400000000000000000000000000) :=
  (s 92 (s 87 c219.h (s 79 c220.h (s 77 c221.h (s 78 c222.h (s 82 c223.h (s 81 c224.h c225.h)))))) (s 107 (s 129 c226.h (s 93 c227.h (s 87 (s 138 c228.h c229.h) (s 141 (s 139 c230.h (s 146 c231.h c232.h)) c233.h)))) (s 87 (s 68 (s 62 c234.h (s 162 c235.h c236.h)) (s 62 c237.h (s 104 c238.h c239.h))) (s 137 (s 159 c240.h (s 95 c241.h (s 143 c242.h (s 151 c243.h c244.h)))) (s 142 (s 77 (s 129 c245.h (s 123 c246.h c247.h)) (s 82 c248.h (s 72 (s 68 c249.h (s 104 c250.h c251.h)) c252.h))) (s 128 c253.h c254.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x8021000480000000000000000000000, 0x200000000000000000000048021e400000000000000000000000000) :=
  (s 92 (s 139 c255.h c256.h) (s 142 (s 77 (s 90 c257.h c258.h) (s 90 c259.h (s 62 c260.h (s 95 c261.h (s 83 c262.h (s 76 c263.h (s 146 c264.h c265.h))))))) (s 137 (s 77 c266.h (s 72 c267.h c268.h)) (s 87 c269.h (s 147 (s 77 c270.h c271.h) c272.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x21000c80000000000000000000000, 0x200000000000000000000048821e400000000000000000000000000) :=
  (s 124 (s 90 c273.h (s 107 c274.h c275.h)) (s 129 (s 133 c276.h (s 139 c277.h c278.h)) (s 62 c279.h (s 90 c280.h (s 133 c281.h (s 126 c282.h c283.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x20000021000480000000000000000000000, 0x200000000000000000000048821e400800000000000000000000000) :=
  (s 105 (s 124 c284.h c285.h) (s 87 (s 90 c286.h (s 120 c287.h (s 115 c288.h c289.h))) (s 90 (s 124 c290.h c291.h) (s 85 (s 81 c292.h (s 63 c293.h c294.h)) (s 115 (s 81 c295.h c296.h) (s 100 (s 81 c297.h (s 129 c298.h c299.h)) (s 145 c300.h (s 120 c301.h c302.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x21000480000000000000000000000, 0x200000000000000000002048821e400800000000000000000000000) :=
  (s 116 (s 129 (s 139 c303.h c304.h) (s 133 c305.h (s 126 c306.h c307.h))) (s 128 (s 81 (s 147 c308.h (s 139 c309.h (s 142 c310.h c311.h))) (s 67 (s 87 c312.h (s 105 c313.h (s 85 c314.h c315.h))) (s 144 (s 46 c316.h (s 39 c317.h c318.h)) (s 53 (s 151 c319.h c320.h) c321.h)))) (s 126 (s 81 c322.h (s 67 c323.h (s 151 (s 60 c324.h c325.h) c326.h))) (s 124 (s 107 (s 129 c327.h c328.h) (s 87 (s 90 c329.h (s 134 c330.h c331.h)) (s 147 (s 90 c332.h (s 146 c333.h c334.h)) (s 142 (s 144 c335.h (s 67 c336.h c337.h)) c338.h)))) (s 120 (s 134 c339.h (s 142 c340.h (s 136 c341.h (s 129 c342.h (s 133 c343.h c344.h))))) (s 121 c345.h (s 129 (s 115 c346.h c347.h) c348.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0xa1000400400000000000000000000, 0x200000000000000000000008001e400080000000000000000000000) :=
  (s 128 (s 147 (s 87 c349.h (s 81 c350.h (s 71 c351.h c352.h))) (s 137 c353.h (s 142 (s 123 c354.h c355.h) (s 138 c356.h (s 140 c357.h (s 150 c358.h c359.h)))))) (s 126 (s 140 (s 83 c360.h c361.h) (s 152 (s 92 c362.h (s 83 c363.h (s 68 c364.h c365.h))) (s 146 (s 96 c366.h (s 160 c367.h c368.h)) (s 92 c369.h (s 116 c370.h (s 74 c371.h c372.h)))))) (s 130 (s 116 (s 135 c373.h c374.h) (s 146 (s 168 c375.h c376.h) (s 140 c377.h (s 156 c378.h (s 66 c379.h (s 76 c380.h (s 176 c381.h c382.h))))))) (s 116 (s 142 c383.h c384.h) (s 124 (s 146 c385.h (s 138 c386.h c387.h)) (s 138 (s 125 c388.h (s 129 c389.h c390.h)) (s 142 c391.h c392.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0xa1001400000000000000000000000, 0x200000000000000000000008001e400080400000000000000000000) :=
  (s 87 (s 138 (s 154 c393.h (s 133 c394.h (s 140 c395.h c396.h))) (s 126 c397.h c398.h)) (s 97 (s 126 c399.h c400.h) (s 107 (s 83 c401.h c402.h) (s 137 c403.h (s 72 c404.h c405.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0xa1000400200000000000000000000, 0x200000000000000000000008001e401080400000000000000000000) :=
  (s 138 (s 87 (s 154 c406.h c407.h) (s 102 c408.h (s 142 c409.h (s 137 c410.h c411.h)))) (s 124 (s 137 c412.h (s 87 c413.h (s 77 c414.h c415.h))) (s 131 (s 100 c416.h (s 142 c417.h (s 137 c418.h (s 87 c419.h c420.h)))) (s 89 (s 147 c421.h (s 87 c422.h c423.h)) (s 152 c424.h (s 159 c425.h c426.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0xa1000408000000000000000000000, 0x200000000000000000000008001e401080600000000000000000000) :=
  (s 131 (s 145 (s 126 c427.h c428.h) (s 55 (s 140 c429.h (s 126 c430.h c431.h)) (s 64 (s 142 c432.h (s 146 c433.h (s 138 c434.h c435.h))) (s 46 (s 172 c436.h c437.h) (s 163 c438.h c439.h))))) (s 116 (s 89 c440.h (s 152 c441.h c442.h)) (s 126 (s 152 c443.h (s 128 c444.h (s 92 c445.h (s 140 c446.h (s 134 c447.h (s 88 c448.h (s 146 c449.h c450.h))))))) (s 86 (s 138 c451.h c452.h) (s 76 (s 138 c453.h c454.h) (s 71 (s 141 c455.h (s 146 c456.h c457.h)) (s 46 c458.h (s 56 c459.h c460.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0xa1000500000000000000000000000, 0x200000000000000000000008001e401088600000000000000000000) :=
  (s 131 c461.h (s 89 c462.h (s 130 c463.h (s 126 (s 83 c464.h c465.h) c466.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0xa1000404000000000000000000000, 0x200000000000000000000008001e401188600000000000000000000) :=
  (s 107 (s 126 c467.h c468.h) (s 137 (s 85 c469.h (s 83 c470.h c471.h)) (s 72 (s 142 c472.h c473.h) (s 77 (s 142 c474.h (s 147 c475.h c476.h)) c477.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0xa1000400000000000000000000000, 0x200000000000000000000008001e40118c600000000000000000000) :=
  (s 116 (s 89 (s 77 c478.h c479.h) (s 77 (s 145 (s 99 c480.h c481.h) (s 131 c482.h (s 152 c483.h (s 68 c484.h c485.h)))) (s 85 c486.h (s 79 (s 107 c487.h c488.h) (s 83 (s 93 c489.h (s 69 c490.h c491.h)) c492.h))))) (s 126 (s 83 (s 152 c493.h c494.h) (s 97 (s 74 c495.h (s 128 c496.h c497.h)) (s 77 (s 88 c498.h (s 74 c499.h c500.h)) (s 102 c501.h (s 142 c502.h (s 107 (s 79 c503.h c504.h) c505.h)))))) (s 131 (s 97 c506.h (s 83 (s 77 c507.h c508.h) (s 137 c509.h (s 77 (s 105 c510.h c511.h) c512.h)))) (s 121 (s 89 c513.h (s 83 c514.h (s 79 c515.h (s 85 c516.h c517.h)))) (s 141 (s 71 (s 124 c518.h c519.h) (s 76 (s 138 c520.h c521.h) (s 83 c522.h c523.h))) (s 76 (s 146 (s 123 c524.h (s 147 c525.h c526.h)) (s 138 c527.h c528.h)) (s 138 c529.h (s 124 c530.h c531.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x2021000408000000000000000000000, 0x200000000000000000000008009e400080000000000000000000000) :=
  (s 125 (s 147 (s 154 c532.h (s 145 c533.h (s 82 c534.h (s 172 c535.h (s 73 c536.h c537.h))))) (s 131 (s 140 c538.h c539.h) (s 107 c540.h (s 143 c541.h c542.h)))) (s 85 (s 147 c543.h (s 123 c544.h (s 107 c545.h c546.h))) (s 90 (s 128 (s 147 c547.h c548.h) (s 140 c549.h (s 116 c550.h c551.h))) (s 120 (s 83 c552.h (s 97 c553.h (s 140 c554.h (s 76 c555.h (s 69 c556.h c557.h))))) (s 130 (s 55 (s 93 c558.h c559.h) (s 65 c560.h (s 70 c561.h c562.h))) (s 135 (s 70 c563.h (s 65 c564.h c565.h)) (s 140 (s 65 c566.h c567.h) c568.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x2021000400000000000000000000000, 0x200000000000000000000008009e400088000000000000000000000) :=
  (s 107 (s 85 (s 123 c569.h c570.h) (s 79 (s 90 c571.h (s 125 c572.h (s 70 c573.h c574.h))) (s 89 (s 90 c575.h c576.h) (s 77 (s 123 c577.h c578.h) (s 83 (s 69 c579.h c580.h) (s 97 c581.h c582.h)))))) (s 99 (s 97 (s 71 c583.h c584.h) (s 92 (s 125 c585.h (s 130 c586.h (s 135 c587.h c588.h))) (s 82 (s 125 c589.h (s 120 c590.h c591.h)) (s 102 c592.h (s 72 c593.h c594.h))))) (s 83 (s 135 (s 152 (s 88 c595.h (s 116 c596.h c597.h)) (s 137 c598.h (s 97 c599.h (s 92 c600.h c601.h)))) (s 119 c602.h (s 139 c603.h (s 123 (s 85 c604.h c605.h) c606.h)))) (s 79 (s 123 c607.h (s 131 c608.h (s 139 c609.h c610.h))) (s 119 (s 85 c611.h c612.h) (s 123 (s 71 c613.h (s 85 c614.h c615.h)) (s 97 c616.h c617.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x80000021000c00000000000000000000000, 0x200000000000000000000008209e400080000000000000000000000) :=
  (s 81 (s 92 c618.h (s 137 c619.h c620.h)) (s 116 (s 142 c621.h (s 98 c622.h (s 147 c623.h (s 133 c624.h (s 97 c625.h c626.h))))) (s 86 (s 137 c627.h (s 107 c628.h (s 142 c629.h c630.h))) (s 76 (s 128 c631.h c632.h) (s 71 (s 136 c633.h (s 146 c634.h c635.h)) (s 136 c636.h c637.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x80000021000400080000000000000000000, 0x200000000000000000000008209e400880000000000000000000000) :=
  (s 117 (s 116 c638.h (s 86 c639.h (s 131 c640.h (s 146 c641.h (s 136 c642.h (s 76 c643.h c644.h)))))) (s 107 (s 105 c645.h (s 85 c646.h (s 125 c647.h c648.h))) (s 97 (s 116 c649.h (s 131 c650.h (s 71 c651.h c652.h))) (s 102 (s 85 c653.h c654.h) (s 92 (s 85 c655.h (s 89 c656.h c657.h)) (s 82 (s 142 c658.h (s 152 c659.h c660.h)) c661.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x80000021000400000000000000000000000, 0x200000000000000000000008209e400880080000000000000000000) :=
  (s 71 (s 97 (s 135 c662.h (s 125 c663.h c664.h)) (s 85 (s 107 c665.h (s 119 c666.h (s 123 c667.h c668.h))) (s 107 (s 93 c669.h c670.h) (s 93 c671.h (s 89 c672.h (s 83 (s 69 c673.h (s 125 c674.h c675.h)) c676.h)))))) (s 119 (s 85 (s 81 c677.h c678.h) (s 93 c679.h (s 83 c680.h (s 89 c681.h c682.h)))) (s 83 (s 135 (s 116 c683.h (s 96 c684.h (s 140 c685.h (s 86 c686.h (s 76 c687.h c688.h))))) (s 63 (s 85 c689.h (s 97 c690.h (s 61 c691.h (s 55 c692.h c693.h)))) (s 55 (s 140 c694.h (s 70 c695.h c696.h)) (s 151 (s 39 c697.h c698.h) (s 159 c699.h c700.h))))) (s 99 (s 81 (s 65 c701.h (s 92 c702.h c703.h)) (s 86 c704.h (s 82 c705.h c706.h))) (s 107 (s 85 c707.h (s 89 c708.h c709.h)) (s 67 c710.h c711.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x2000021008400000000000000000000000, 0x200000000000000000008008209e400080000000000000000000000) :=
  (s 97 c712.h (s 125 (s 147 c713.h (s 102 c714.h (s 152 c715.h c716.h))) (s 146 (s 95 c717.h (s 100 c718.h c719.h)) (s 76 (s 160 c720.h c721.h) (s 69 (s 160 c722.h c723.h) c724.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x2000021800400000000000000000000000, 0x200000000000000000008008209e408080000000000000000000000) :=
  (s 87 (s 125 c725.h (s 90 c726.h (s 76 c727.h (s 69 c728.h c729.h)))) (s 79 (s 125 c730.h (s 105 c731.h (s 129 c732.h c733.h))) (s 95 (s 141 c734.h (s 129 c735.h c736.h)) (s 85 (s 71 c737.h c738.h) (s 89 c739.h (s 77 c740.h c741.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u28 : Impossible (0x2000021000400000000000000000000000, 0x200000000000000000008008209ec08080000000000000000000000) :=
  (s 95 (s 147 (s 90 c742.h (s 146 c743.h (s 125 c744.h c745.h))) (s 67 (s 129 c746.h (s 117 c747.h (s 135 c748.h c749.h))) (s 155 (s 51 c750.h (s 59 c751.h c752.h)) (s 163 (s 51 c753.h (s 59 c754.h c755.h)) c756.h)))) (s 119 (s 85 c757.h (s 87 c758.h c759.h)) (s 135 (s 87 (s 147 c760.h (s 116 c761.h c762.h)) c763.h) (s 87 (s 147 (s 125 c764.h (s 90 c765.h (s 116 c766.h (s 120 c767.h c768.h)))) (s 131 (s 125 c769.h (s 90 c770.h (s 105 c771.h (s 120 (s 145 c772.h (s 76 c773.h (s 97 c774.h c775.h))) c776.h)))) (s 67 c777.h (s 155 c778.h c779.h)))) c780.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u29 : Impossible (0x2000800021000400000000000000000000000, 0x200000000000000000008208209e400080000000000000000000000) :=
  (s 79 (s 93 c781.h (s 69 c782.h (s 87 c783.h (s 99 c784.h c785.h)))) (s 87 (s 97 c786.h (s 130 c787.h (s 124 (s 67 c788.h c789.h) c790.h))) (s 97 c791.h (s 93 c792.h (s 83 (s 69 c793.h c794.h) (s 99 c795.h (s 89 c796.h c797.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u30 : Impossible (0x2000000021000400000000000000000000000, 0x200000000000000000008288209e400080000000000000000000000) :=
  (s 119 (s 136 (s 83 (s 87 c798.h (s 117 c799.h c800.h)) (s 99 c801.h (s 87 c802.h (s 85 c803.h c804.h)))) (s 124 (s 141 c805.h c806.h) c807.h)) (s 123 (s 126 (s 116 c808.h (s 137 c809.h (s 147 c810.h (s 142 c811.h c812.h)))) (s 130 (s 76 (s 98 c813.h c814.h) c815.h) (s 136 (s 146 c816.h (s 114 c817.h (s 98 c818.h c819.h))) c820.h))) (s 107 (s 124 c821.h (s 125 c822.h (s 130 (s 116 c823.h (s 117 c824.h c825.h)) c826.h))) (s 99 (s 125 c827.h (s 130 c828.h (s 124 c829.h c830.h))) (s 95 (s 147 c831.h (s 126 c832.h (s 125 c833.h (s 124 c834.h (s 128 c835.h c836.h))))) (s 147 c837.h (s 135 (s 83 (s 126 c838.h c839.h) (s 87 c840.h c841.h)) c842.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u31 : Impossible (0x21002400000000000000000000000, 0x200000000000000000208208209e400080000000000000000000000) :=
  (s 130 (s 131 (s 93 c843.h (s 87 c844.h (s 117 c845.h (s 135 c846.h (s 99 c847.h c848.h))))) (s 123 (s 126 c849.h (s 76 c850.h c851.h)) (s 135 c852.h (s 117 c853.h (s 143 c854.h (s 99 c855.h c856.h)))))) (s 124 (s 131 c857.h (s 95 c858.h c859.h)) (s 136 (s 131 c860.h (s 123 (s 95 c861.h (s 120 c862.h (s 135 c863.h c864.h))) (s 125 (s 99 c865.h (s 107 c866.h c867.h)) (s 120 c868.h (s 128 c869.h c870.h))))) (s 131 c871.h (s 123 (s 126 c872.h c873.h) (s 128 c874.h (s 126 c875.h c876.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u32 : Impossible (0x400021000400000000000000000000000, 0x200000000000000000208208209e402080000000000000000000000) :=
  (s 85 (s 123 (s 126 c877.h c878.h) (s 107 (s 135 c879.h c880.h) (s 143 c881.h (s 135 (s 151 c882.h c883.h) c884.h)))) (s 79 (s 117 (s 131 c885.h (s 151 c886.h c887.h)) (s 131 (s 157 (s 93 c888.h (s 87 c889.h c890.h)) (s 151 c891.h c892.h)) (s 135 c893.h (s 107 (s 141 (s 151 c894.h c895.h) c896.h) (s 123 c897.h (s 143 c898.h c899.h)))))) (s 73 (s 157 (s 131 c900.h c901.h) (s 151 (s 117 c902.h (s 107 c903.h (s 137 c904.h c905.h))) (s 131 c906.h c907.h))) (s 67 (s 151 (s 117 c908.h (s 95 c909.h (s 99 c910.h (s 87 c911.h (s 107 c912.h c913.h))))) (s 131 c914.h c915.h)) (s 95 c916.h (s 99 c917.h (s 83 c918.h c919.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u33 : Impossible (0x10021000400000000000000000000000, 0x200000000000000000208248209e402080000000000000000000000) :=
  (s 85 (s 107 (s 126 c920.h c921.h) (s 123 (s 82 c922.h (s 136 c923.h c924.h)) (s 119 c925.h c926.h))) (s 79 (s 151 (s 125 c927.h (s 95 c928.h (s 90 c929.h (s 105 c930.h c931.h)))) (s 157 (s 131 c932.h (s 125 c933.h c934.h)) c935.h)) (s 73 (s 151 (s 125 c936.h (s 95 c937.h (s 105 c938.h c939.h))) (s 163 (s 95 c940.h c941.h) (s 95 c942.h c943.h))) (s 67 (s 151 (s 125 c944.h (s 95 c945.h (s 100 c946.h (s 105 c947.h c948.h)))) (s 95 c949.h (s 125 c950.h (s 105 c951.h c952.h)))) (s 95 c953.h c954.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u34 : Impossible (0x10000021000400000000000000000000000, 0x200000000000000000208249209e402080000000000000000000000) :=
  (s 85 (s 123 (s 117 c955.h (s 96 c956.h (s 82 c957.h (s 89 c958.h c959.h)))) (s 119 (s 83 c960.h c961.h) (s 107 (s 125 c962.h c963.h) (s 147 c964.h (s 143 c965.h (s 135 (s 117 c966.h (s 142 c967.h c968.h)) c969.h)))))) (s 79 (s 131 (s 125 c970.h (s 120 c971.h (s 100 c972.h c973.h))) (s 117 (s 135 c974.h (s 123 c975.h c976.h)) (s 123 (s 70 c977.h (s 157 c978.h c979.h)) (s 107 c980.h (s 125 c981.h (s 135 c982.h c983.h)))))) (s 151 (s 61 (s 95 c984.h (s 125 c985.h (s 105 c986.h (s 135 c987.h c988.h)))) (s 73 (s 117 c989.h (s 125 c990.h (s 95 c991.h (s 105 c992.h c993.h)))) (s 125 c994.h (s 95 c995.h (s 117 c996.h (s 120 c997.h c998.h)))))) (s 157 (s 67 (s 95 c999.h (s 125 c1000.h c1001.h)) c1002.h) (s 95 c1003.h (s 125 c1004.h (s 135 c1005.h c1006.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u35 : Impossible (0x21000400000000000000000000000, 0x200000000000000000209249209e402080000000000000000000000) :=
  (s 131 c1007.h (s 123 c1008.h c1009.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 127 (s 96 u0 (s 81 u1 (s 91 u2 (s 131 u3 (s 121 u4 (s 116 u5 (s 126 u6 u7))))))) (s 91 (s 117 u8 (s 130 u9 (s 123 u10 (s 95 u11 (s 137 u12 u13))))) (s 115 (s 82 u14 (s 96 u15 (s 81 u16 (s 87 u17 (s 92 u18 (s 86 u19 u20)))))) (s 121 (s 87 u21 u22) (s 139 (s 95 u23 (s 79 u24 u25)) (s 133 (s 99 u26 (s 107 u27 u28)) (s 145 (s 131 u29 u30) (s 97 u31 (s 130 u32 (s 124 u33 (s 136 u34 u35)))))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
