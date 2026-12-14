import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x201000080000000000000000000000
private def initB : Nat := 0x20000000000000000000000001fe000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
        i.val = 108 ∨ i.val = 117 ∨ i.val = 91 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 117 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 91 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 117) ∨ i.val = 217 := by decide +kernel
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


private def palCh0 : Nat := 0x2d7aad2330223427332977a8a7b02f572eae9d8ca3af3176a93582aa882ca4a53d5c5e59a25f984b5262656b36585a38327f5d447980839a3b3a99566a787c8a546784a13f96a6696094a0494f9e43509f514d9c378b55619591816493903c409b89394c856653487b8d3e47974292878e464e45
private def palNc0 : Nat := 0x2028b229a8229d2f577a773d2e31aeafa3a9b035366b2c3f326579a74399675ea2aa385d3a7649a48c44a5a6885962607c5284513b3739838a61804b589e9869787b7f9a4d5f3c82939c544f6a5c94a0555a9fa1819648648d568b425085663e47954c53469b97909140894587928e4e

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
private def c0 : Box (0x24000601000880000000000000000000000, 0x20000000000000000000000001fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x13b70fe574eb6cd96d1fcaebd7eafb8932de2ccb9dac5e018eb6fdf0b44ba38a788c62362c731368e6047eb17cede182d011d5ed0984d7581ad5df78ae231bed1be070c168e7ebbefc46584d61b7dfcb05020de0c866231c89643c0ee299725f7c0aa6797af84d7b2d71a2365a65ab7b4bd3f2d96dd1d7d31cff25c018919629e1dd61370917efc26aeeaa9a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x20004000601000980000000000000000000000, 0x20000000000000000000200001fe000000000000000000000000000) :=
  ⟨k 4 5 2 3 7 0x8da4348213cc8f70e62a358d74ab364683884e26395a4efd4f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x20004000601000880100000000000000000000, 0x20000000000000000000200001fe000100000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1c6bd7566131e3b68bddf0c526734f94534cb2e95a02dd2478d30c91eb4267a3077971a44c16eed1a6045274395a7c25b94aa3ce2b755aee643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x20004000601000880000000000000000000000, 0x20000000000000000000200001fe000100100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x540e641944a90800eaab3a659b3e9f672f5e6101e56d566439d3668ff9be456dd156e135660e1645cb36ddaad185af2eb4e799fa4001b84e36df345cac4d375a65f5d398356eea435cbab5e60cc16d3731b7a2b9fd3445d1e980e4699fcc9e3a3a27db85d8426ab707e7ebe51cfa66a36c69160586714f9a5279d8deaee378981f85873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x400c000601000880000000000000000000000, 0x20000000000000000200200001fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x16dd5a5568744e65db740fc7f26f9c97f7e64f691659f202d09b658f6abef5b46bc5769c4cd7df026b1623d12b58fa2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0xc000601000980000000000000000000000, 0x20000000000000000240200001fe000000000000000000000000000) :=
  ⟨k 4 4 3 3 6 0x24de3d11a0e212eb8a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0xc000601000880000000000000000000000, 0x20000000000000000240200001fe000100000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x16ddf4f375a5270764a10464b62b21ba5d5975ef9758e440df5b6ef0e7036ef8a4270426dbadbffd9e59ada94f968d3faeb689d8f520d7197bd2884c63b57a5039e363439da46b71a278a42700777791c8b6d691345e19cde1374eff76fdbe2b326dd0c52841af552e936cb9ca3dcaafc98b266d9c3e89ee8b7f54c5866ef8aa1ad7f368fcc4da23d84798b0260b6fba2ba56d33cc92eeaba21a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x800004000601000880000000000000000000000, 0x20000000000000000200280001fe000000000000000000000000000) :=
  ⟨k 4 7 4 5 15 0xcd5659f6b2782dacd99754a5a5caa12118ad577cd960b6ef220225f305478b5da757894ccbc5ada03820344003bdf1997fcc16df0cf7cd975411f583315b211ab5f540ed416b8d12ccb7cdde2440bbdaa531cd566c80231ac133da722b54ae25d1ee35d22d06658e6a9a2d9e3e48bc2d1aacdf20cecb0e699d3d8065ad2dbbc725cd053311a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x8004000601000880080000000000000000000, 0x20000000000000008200280001fe000000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x634cb2b12e9dab584f16da7e29a2479a493a408bccbdc819d8d81ff30c91e249523d172bd06588d03f9e4b7ce2846c16ff35a7f5aafe7c7b4a5ed6e3e200b88d6aed22571fbe60ef3324c8badaf4c2c16a97c221b674635e281013147fa67ea8d643be4df322c3998d038ff7086369971fbe2b3c222ec213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x8004000601000884000000000000000000000, 0x20000000000000008200280001fe000000080000000000000000000) :=
  ⟨k 4 6 2 5 12 0x2c89785b65e368efd5975d6899def7ced5a4eab2cbadbae4cf490b70013e22e68891468eec26ad55f043e10d192f29e84744d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x8004000601000880000000000000000000000, 0x20000000000000008200280001fe000004080000000000000000000) :=
  ⟨k 4 7 2 5 13 0x4ed6a9dad555e2d0397309a5dea88f09aacd1b1f2b344e7c5c94e1775a4268aeb7fae7a44566031da67b849778db55b732188df6dff6998ed821f2c072112dd25de09a4ea6fd2f01999ede6f178189faff3a4c18dcecb15aaaa5df365b1395b550492f7207029221d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x4800601000880000000000000000000000, 0x20000000000000008280280001fe000000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x61f4d83de72e7fb116b5f67c26af26ea53e66acdc6fe5297cde988c06ce58fc2ef2fb58b7a71584d0c99f54b6c24acef365f3795fbe5559e13564385b3455b47c132f403ce2ad688dbef544e76bdc56e0cc68862aadd7939c2e4b42453⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x4000601000880000000000000000000000, 0x20000000000000008280288001fe000000000000000000000000000) :=
  ⟨k 4 7 5 5 16 0x1094e0ae0fac4f14e9c3e0e218bc9326f8c97a59f559b1643c54efc36c747a5189c5d137ff9203108adf09e8344391b34ed30348725c53f2f11e5ff5e967d9a21e08dc06a8cbb2f99b261a2ed24d989c9453eae3691e4a2bc0d91a94ef9d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x140002010008c4000000000000000000000, 0x20000000000000000000000005fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x3f3f5ed50e2499a8721ef3059aca2f2b61ab4db9b0d44b9d512d1669bb5ccc70b9d1065076315c6d6c21f84dccd8310fa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x140002010008c0080000000000000000000, 0x20000000000000000000000005fe000004000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x19b8b95b6db1f2dfeec276d5edc32b1f0619fae1c61acc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x141002010008c0000000000000000000000, 0x20000000000000000000000005fe000004080000000000000000000) :=
  ⟨k 4 6 2 5 11 0xdb74edb42aab45b3a1079586423b55de54912f4f46695261cf325123aeb17243aff659066031eea12ef9526754245a1a473fc99049b425ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x140002010008c0000000000000000000000, 0x20000000000000000000001005fe000004080000000000000000000) :=
  ⟨k 4 7 3 5 11 0x126e9c43aa35995eadc4e270f7e5fc6dfec8fbf311f033dde7413d5efb62772362b79bfe68b97fd38aa819b73d4ad4645f7d61354754c63bfc950e7ab41383c4a8f568bf4b760d45967370b8667be513d8de26dccb384a2a98178b03609eb1d7e958a3bcfd60f97004d34eb347076afdd08a3119cd01c333d866fb166eff251d8d718b6cb74ed7132af9eb36e6136a9ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x4014000201000884000000000000000000000, 0x20000000000000000000000005fe000040000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x83a25adf1f2dc6913b5b3cd1a9933fd5ef67a3222d725236d37776db3912f99e7b8d2262325ab5ab3b4ef9e0dd71cf9130278af7b5efcd6f54718e6efa14ab74f7590eeb6eb089ddd59a973b54e5950876e6a354fcc51a2df33db8dabde8feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x14000201000884010000000000000000000, 0x20000000000000000040000005fe000040000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x66cf7c6fcb14dea46f14f76e29c5894f56a8859ef8cc26b88a683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x14000201000884800000000000000000000, 0x20000000000000000040000005fe000040010000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf2f5c8f81bc595f7ea499edc66792bffd6318b26f035781367bbf30c93722e29ce4b869fd9b63026934afe4ad7e33bcdadcf8e39c9a7c3844fae5ad4196a7e7c514df33df19ad6537dbbf728e8708b49b07e5a03927e98a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x14000201000884000000000000000000000, 0x20000000000000000040000005fe000040810000000000000000000) :=
  ⟨k 4 6 3 5 12 0x1f6eb705bab4f984d47caddc76cd143f38a70afc7cdf1c32d70fcde6ea6ff6f34636adaaf49bd36e69348be534bd7fe785f53adfeb92757d21f8b6bbf8724f510a822d469124f16287e6a378b8a683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x4014000201000c80000000000000000000000, 0x20000000000000000000000005fe000044000000000000000000000) :=
  ⟨k 4 7 2 5 13 0xe6eb895adf3ee8f6e46be64b786acf171569ff7fccf707a6b7239bad5ed6988ca6fd7bafc978bd5f2faa7ee51d22c0b25d9a3dbe9b95a56f4e1409afc5f9eb729ab554dc7f9bbf9a68bc2e068861614d6198d024ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x4014000201000880000000000000000000000, 0x20000000000000000000000005fe000444000000000000000000000) :=
  ⟨k 4 7 4 4 17 0x15f40888151b6dc58c3c29ee0495cadaad56dff587e346799ce46cbeb6917e1e4748b9edfe2d3cb11ab3c4dffc5ba54f7ca13dd631a44f32b9b4e916239cd54e759dd2b3c6ec05bdf244fd9e8fa6e54f7bfe8b3926e6f4ed33ded342adef4f4daf3dafcf5bb8ed3b598f297d17b379adcd4bc5b81925c9544b4eb6b7792feb34babafd31a6eb57f7145e1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x14000201002880000000000000000000000, 0x20000000000000000040000005fe000044000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x21af359446944afc22629e39e44453eacc6be5878792bae46c8df0a58b37003954bf452d851cf337054c724421d917d729ba301c4de3a354f369845f4e8b954ac9bb81ff115c59d8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x14000201000890800000000000000000000, 0x20000000000000000040000005fe002044000000000000000000000) :=
  ⟨k 3 2 2 3 3 0x226d520⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x14000201000c80800000000000000000000, 0x20000000000000000040000005fe002054000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x6cd3cdd517f2193d5b47ad6535f6bd711a8f56b8cafba05bf0a292673587d38e18f033dcad702cf55c3f73cad7459edd1c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x14000201000880800000000000000000000, 0x20000000000000000040000005fe002454000000000000000000000) :=
  ⟨k 4 7 3 5 15 0xcf433f99bcdd4e734dd690389a19a0472ab85878b1823dcbd79ee99e2cd3e998af77eb2c6999ee45a32e713459559e4594dd2f10f929aa32adf1e0dd7bc4f4dc8b61e0778f2ac442b488b5fd20f769a7d87d7d03fd2adf1e09308ba2e15e69cd93f86394aec64bd55b7ffe67aae3a2f0b018eda6fd5c0fc7ce48b34f9a68f4bf0bfce8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x200014000201000880000000000000000000000, 0x20000000000000000040000005fe002044800000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2e76fc2eb1e8b3db4c403340b4aec6d57a2068b7426e93563ed41e8e2f17a6c9613546fce099e74bb57e9304d538d4af451777dabeaac962ca2e09dcddaa218ed5e9405a67464b7a90763c2c66d379e3aa8f16d1fb525b6d6da73569f9c4db9ce4ab4d75185817ca95cf6cd3d1bab5ef992d420e9695795a83eaba16603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x800000014000201000880000000000000000000000, 0x20000000000000002040000005fe002044800000000000000000000) :=
  ⟨k 4 7 3 5 11 0xe6c9fac85857aee209ead1628d5a2cc5d9a70980ff9a8dfadd4f841dbe377e0032571a57bfe41385d325a8c2c6681f5bd175402cc69edd66a2116754859eeea6402cd22cc063b6efaa59fdbe1615a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x14000201000880000000000000000000000, 0x20000000000008002040000005fe002044800000000000000000000) :=
  ⟨k 4 7 4 4 12 0x2cba4417e9752b469e49b64b5c6536daddc8b09ab750ef29bfdbd3755180ef2270ad8563ea65352f3c81e950b3df0b2f6e34c6ab329afcfd93dc88a6e17c4c66eb731aa371b7ff1660cea60374ed057a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x800000000000004400201000890010000000000000000000, 0x20000000000000000000100005fe000000000000000000000000000) :=
  ⟨k 4 4 2 3 5 0x558e2ad5eb434c940253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x800000000000004400201000880010000000000000000000, 0x20000000000000000000100005fe000010000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x132ab5ce43badae38153452bbd5af5c843f09ea6c7b8c6d8adb5fbe6ef5ae66e35d357bb2227010d9e4f995374aade674af5d2bde8a5332086d326402ea64588e16a8cb8ed7aec7b9f18b4b9bad03a284d122d1487e958d2535c91377167e4aba57bb44f472e664c4b4608db76817d03d85a60902cc9ae669d163b4b3147059718db34db321db6da56bc07d694458d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x400000000004500201000880010000000000000000000, 0x20000008000000000000100005fe000000000000000000000000000) :=
  ⟨k 4 5 3 3 7 0x657476dd62420e8bfecf49083a4382799e5abdfe4ab69563⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x400000020004400201000880010000000000000000000, 0x20000008000000000000101005fe000000000000000000000000000) :=
  ⟨k 4 5 2 5 7 0xcadb5a95443d3ea73934bd334c51abe27934f9c20435c5e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x400000000024400201000880010000000000000000000, 0x20000008000000000200101005fe000000000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x56d63e13aee81a2f83932e31cb1ed57ccc76923d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x400000000004400201000880010000000000000000000, 0x20000008000000000200301005fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xa5be574d9ccd3cd26f77b6dd5e1509b3cccdc36dbabcb559d23b658b0613509028773df2ccf74b66859bbd964a98af6ef0e64bb119a5af8a2ca11e9d2dbe777de5b6a10477c227458f74b9446570eb6f9dde09a156cc8767b4688b0e12f0d9aed41cc0b876b31d6d0513dcf7023dbdde2b46e8d8abacb991bfe769fa23a95b374973bb87189a5799a3ba67804435523b5f154189d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x4400201000880010000000000000000000, 0x20000008004000000000100005fe000000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x10909bc5b589732a2d331a355cff255fb1da7f9795a63445a2bd0de1c31bf5806e77b49b232f357bd1a43fcdd7f39532e636c6342ad8b3b7ec3dded88cc66937c59a579340f08731cadf544ac680b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x4004400201001880000000000000000000000, 0x20000000000000000000100005fe000000010000000000000000000) :=
  ⟨k 4 4 2 3 7 0x4dac0f9394be4beb98d46ec301825cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x4004400201000880100000000000000000000, 0x20000000000000000000100005fe001000010000000000000000000) :=
  ⟨k 4 6 2 4 13 0x7db45cc851d2ee95b8d5be14ab910e52fabdddfabc2d5e626dcc4783d3da94dcca6a57aafa62594dc3fd11e8f98e44e24c3018cdd58aea05b30f3b365af5adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x4004400201000980000000000000000000000, 0x20000000000000000000100005fe001000110000000000000000000) :=
  ⟨k 4 5 2 5 8 0x1f934d179dc12afe705b87f4abe050361b25897b48859c082739faf69bef9c8b3811403⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x4004400201000880001000000000000000000, 0x20000000000000000000100005fe001100110000000000000000000) :=
  ⟨k 4 7 3 5 12 0x31a4dff159f04940b8ad5536e5ef7689f45c4fa9f4f46d54f76c816c3dcfd7604b6ffa4bb3217288999edb4d6cfad46d1c7698d6bc9bfb4abdb38998dfa3e72fd1f389fb3bac06b95afb9b4e970af6c00b826d94a5ad11890d348e35bbc10c9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x4004400201000880000000000000000000000, 0x20000000000000000000100005fe001100111000000000000000000) :=
  ⟨k 4 6 2 4 11 0x192179f118ef5c81a66568bbd00dc859ba4cffb933d88f6c59d520b9289755326e59289c4b46e5e1389157bfd81740f5a28d6e15322f660321a4407a2d865340e2905a2cdb8b4e72c702eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x4400201001880000000000000000000000, 0x20000000000000000040100005fe000000010000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6251d16f24031db6b5c137b25176329aa24ae6e908f13722926b95a137228a7d5d073908cfb789d9f00727dff698df665dd067794da7e9bed18623bfe937de9144dc95074580d969b89c0f69d5ee274ad19e0e12db7e6d97f5c8b6da4df16f635a4e70f409bce789d3745f6e0d69b0e29cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x200004400201000880001000000000000000000, 0x20000000000000000040100005fe001000010000000000000000000) :=
  ⟨k 4 6 2 4 9 0xebd4c7d8da3ee3fc089b2c12d22cb191709377c01f399129359be7912d69374a4234de8397fb1cc9e2c51a4ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x4400201002880001000000000000000000, 0x20000000000000002040100005fe001000010000000000000000000) :=
  ⟨k 4 6 3 5 12 0xfc89f68be9ac7dde5cc97a64cee0a233b80d18c4d192f32d79d3d0131d0c7ba778b3cc913a9c31ae912d6536fbf2a2cce6dc23da446657408abb57d178dd255f4597b15dd8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x4400201000880001000000000000000000, 0x20000000000000002040100005fe003000010000000000000000000) :=
  ⟨k 4 7 2 5 11 0x326b2a9339da48b51a27a924fa165b2546fb738a409bd4ef6ce4ef52d2596c4eebac7a92f6db06b74b9decbc668325be5d8b9bb8ada8f13ea70c96c9464b6725ab34b7fe4c5a8d52dfb1eb5fb3ddac7997025feed77b34cfd5ea031fac5a93d99e6ca1fa463177fb92783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x4400201000890000000000000000000000, 0x20000000000000000040100005fe001000011000000000000000000) :=
  ⟨k 4 7 3 5 10 0x4dac745da1a6e67b497f24f3549db093e03c5b0911c9633deaf19b5cd0126ff3d3536f13a6f24a4db6db31add8ce6a2dfef480b6f80d12d98d6c0b19a37b9ff91a68d55700bddb83924448dc41a8ddaf9917c57dda6000ba2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x4400201000880100000000000000000000, 0x20000000000000000040100005fe001010011000000000000000000) :=
  ⟨k 4 7 2 5 14 0x1092f44f2407ceee933d67da1168d863c944e01f30e3bdea8f76d9effeb5daee18519a4e49e0d36b0c389c0efb44e43f27c67b7695302b1c5314ef129bb72cf57f279375bb66778ce775260329a27c5049cae933300d52ef6322c69dab1c93eab8b443e5ddb9a6d24fda91ed2086d87658cd2ee2dd61bf75e117b4d96bd6b72c9487ae1158f256e308a6e1f9af169cbbdbaa45d8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x44002010008c0000010000000000000000, 0x20000000000000000040100005fe001010111000000000000000000) :=
  ⟨k 4 6 3 5 11 0x62467f83f29b67e670b44f94d54c9a8d51f289679b6e448b77b09bdcb4f8c61608e16d37161973e76926e64a2dd225dfef569b92757235b02ed569e93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x4400201000880000010000000000000000, 0x20000000000000000040100005fe001050111000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3264f9e55e45992200d66f2fb39749c9375b14de691f99f66f37499282de5d2765bcd52724df6d14536264aa7bda4447b03c975341fe776c9557240724ff39c523adb2e29816e94044eb6d303945991e82c725d5028cf5747ea5c4f4df3be2d52e27a6e4580c1b493303d1783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x4400201000880000000000000000000000, 0x20000000000000000040100005fe001010111010000000000000000) :=
  ⟨k 4 7 3 4 11 0x5a23be2688e55127591f25b25e69d7f5c1cee7cd6992a909679fd7a5827f3c9a4489448eed89b2b10cd22eca8651d82e0306b4d110fb777dae10e47ad1bbff318d25c0ca3aa5ecace3b70f08920c8b15b05dd2e5ea98aa00f2bb05db3eafcdcbb2d6998d923be94ab596c9526cd64d137ac4d8e6d930cf33e7558b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x4004011201000880000000000000000000000, 0x20000000000000000000104005fe000000000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x64dd78662723f6bfa1ce6fb8803ce5cbe4dd74a197758e47975d46e0ebe6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x4004010201000884000000000000000000000, 0x20000000000000000000104015fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 10 0xd9af544b5c0d8df6a0cf5377eb09bea6efca774fd7d548ebe18a37a52b752bad29e28de991bdd7eb833566a34cd1f58e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x4004010201000880000000000000000000000, 0x20000000000000000000104015fe000004000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xb750bf15a44799e199fed399c3f81745e3a716655d0ec25b53c5d4aaf3cd0b83397ab92fc4e35e0746b533dc99a6477bc2b99728985d695e2d1d4bf224718b301aab6dfe67b74fa970b4c59ae4d8b5c092b826cb6768b3aa2244fc8d94d7a82566f96d6a9ab31eedcd1e55371a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x40102010008c4000000000000000000000, 0x20000000000000000040104005fe000000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x14b426b178a8dc02f0e3ff869b1cb17e228ea9f0037fae59a60358f527e4fd7f869bc3df2d1ceb329ecd34cc5c25c771b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x41102010008c0000000000000000000000, 0x20000000000000000040104005fe000004000000000000000000000) :=
  ⟨k 4 5 2 4 7 0x62db1b6b6d1ad6cd96e8ceb1c9d2138789fba12cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x40102010008c0080000000000000000000, 0x20000000000000000040105005fe000004000000000000000000000) :=
  ⟨k 4 5 2 5 10 0x358f99b6dfe2f818fbadd5136bbf1b7cceb75c1c31221ac7de6ef626eb706e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x60102010008c0000000000000000000000, 0x20000000000000000040105005fe000004080000000000000000000) :=
  ⟨k 4 4 4 4 6 0x24ee8e5daed7a34326044daa5c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x200040102010008c0000000000000000000000, 0x20000000000000000040125005fe000004080000000000000000000) :=
  ⟨k 4 6 2 5 9 0x1d6bf713dc9b4b1ff849bb671343bc4d30c3f487724da93e5b25ecb65bea67be531e8e96d3730adc734099d9213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x40102010008c0000000000000000000000, 0x20000000000000000240125005fe000004080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xbcd6d62d48134ebba1cb1e75a71ca931cf121325db6d04a2dde35b5274b61884e99c4d06e3449d89bfcfe81b9a6c8690746867ba631f34fcff1810dfacd3635d52fa07b787bc9a1346b2930594cf63db4771b81b77a1331d6dba5decb4eb8ca8c26caa17b5d9cd1a6234db60d3627ceab469dc6df6c910998ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x4010201002880000000000000000000000, 0x20000000000000000040104005fe000040000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x1093394d64a56aba30af333c09ac7a938bda00c1209cef6b9dc499906ba5ab4e96b02e20d1a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x5010201000880000000000000000000000, 0x20000000000000000040104005fe002040000000000000000000000) :=
  ⟨k 4 6 2 4 12 0xeb49bab703de6d3ea44dc49d5d6841d2ac65f177933d51cfab6dfe75ed3551a20e877cc8d665c107982ff0eb16c21305c7856d31b167435a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x4010201000880800000000000000000000, 0x20000000000000000040114005fe002040000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1c8e5668f14b832864cc092371954271e19c151b8f2eb62ef3ad9926c53b6d7e64ed7a0702675acd09cb374e65ecc4f740cbc9dfab47f170ef62b5dc938b8a658a1e6fb76bd0b2d47237ebc5137021474c8a00979be1ead17ed0ee3bf9d6742f3775db3ceb5e89981249a4dc6eb378807f98e6c580dabf9d51e69a2534c233426e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x4010201000880000004000000000000000, 0x20000000000000000040114005fe002040800000000000000000000) :=
  ⟨k 4 6 2 3 10 0x352db6798f2d2a7f4c10ebb8ea5ec0683965faed7d5b83f0a0f35268492609eaf09abfe26ea926e389baadae653cc78db546a57326d3b5df2ed71e257927a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x4010201000880010000000000000000000, 0x20000000000000000040114005fe002040800004000000000000000) :=
  ⟨k 4 7 3 5 13 0x1daf533dd56d1399ee98bca70ad759a02798d250ed61b4fc8c9b2fadd694ecbaace3d6683351afcef317ab706596c99da63eb1370a7557acbe98debad476af92bfdbed66d1351afcdc60ac5d9759d04ae3b7968903883da7a51ead63d088765dadc724e669a621ed7333f520351a67cf35c90776b0487fb463b563d59b80a466b3479e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x4010201000880000000000000000000000, 0x20000000000000000040114005fe002040810004000000000000000) :=
  ⟨k 4 6 3 4 8 0x214cf11bb47e4f311a3cc13cb6c7f48ce16160984d01d89db7ce5a1b2fd6e119eadcee95d89c1a54665c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x44006000201000880000000000000000000000, 0x20000000000000000000104105fe000000000000000000000000000) :=
  ⟨k 4 3 2 3 4 0x1a352f602c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x4006000201000c80000000000000000000000, 0x20000000000000000400104105fe000000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xe9d62d56dd6eb5f4de6964cbf2ed9418cd0c95ec0b2e257a361403cdcad59b861d9748bf27fb9647ffecde9c0ef6937d2f21a036191df51fda0f4390b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x4006000201000880000000000000000000000, 0x20000000000000000400104105fe000400000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x3ae5f7dd972f7232de923459ee56b9443637bed020de95f92e0df0cc46bd759bd1b6419b5ae5ff345183b6a92f02793850220c599a6d925956e194ac198d3a49f2295d1e175f38c59e8df6f9eb4ade830c7bb978d5a747be037534fb072d0988ca6faeb77ad96f3334f8ad5af216e833d82cecb465956f4187c5c2d1dc31c18a34b315d4897bd301a8da3b84665972e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x6000201002880000000000000000000000, 0x20000000000000000040104105fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xe4c268ff2e7244e724bf327511116ed2e3f47ee6f9e640e8c11936eb6c55a586737461c1ddb1344d2957cf13f7be48b8cd03fd6959cd2ee9439b6df0230c96c7a06b7cd9ee83988eb3a278ab9edae456a0663bb8c8906f0ab6ea33e2765d0d93450a0392ee3b473bfd5498b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x60002010008c0000000000000000000000, 0x20000000000000000040104105fe002000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2aebe54bb8d6be6ad077fa42136d1526de45b6035081cbfdecd0209ea84b658334180d33d6799309aeb4cf6acb3d26d5326d82c943ad68a04c7774324ecf0336dbea139648759744a4659906eac21fc247ff7394bb8d6b6b55a3ec6d97092cfd6c2c84664f59ead139948dd6ff565a8c1213566d67713771dbad917a0c909742321b658b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x6100201000880010000000000000000000, 0x20000000000000000040104105fe002040000000000000000000000) :=
  ⟨k 4 5 2 5 7 0x46c537324f6f71a09acd7a08df66b34c819a93b2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x26000201000880010000000000000000000, 0x20000000000000000040105105fe002040000000000000000000000) :=
  ⟨k 4 5 2 3 6 0x1ab526f1197bb75bf95f3d5a23c5d6098712683315aacecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x6000201000880210000000000000000000, 0x20000000000000000040305105fe002040000000000000000000000) :=
  ⟨k 4 6 4 5 10 0x1f3036dbe95c97a623ccd9457e97cf13f4fa789d9ed8bc0dfaadaf4f59b2d1a64eb3ceeb2d34dbf369b26e8ebeb71a67909d12876bb75065a789b9d9e136cf65d6f6d9e9a563903d6945c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x6000201000880010000000000000000000, 0x20000000000000000040305105fe002040200000000000000000000) :=
  ⟨k 4 7 3 5 12 0x6da278029c672443e2ddadb2134c6dffc9b7474184d04d736bd5a67a3107e4e29bafd0ad1dc45dd6937c8bbd3b9aa5b1375b79f25aad93178f1598cd9db0b6cc6b0f6f4f4e76e314bd6788f114bd3223b4dda558ca0de2ad7769c6644c0699ff5d0d29fcd565bf6cf5a75e8276af59b25287bb25e915e4752fb3d8b19d0d6b1dac474b3608a5d8b6bd5b8e33d9b24d8f11aa4d06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x6000201000880000004000000000000000, 0x20000000000000000040104105fe002040010000000000000000000) :=
  ⟨k 4 7 3 4 12 0x356d8d9e317ea42d019908e2893b75f25527ab541978b64b96ff76c917d3066d9618d747b9125704d92dde1453a35b6e0f7228264a038ac95b8a4e523c061cd0914e46a97b8ed97e56b7c971f4bdf20cf59eadda073ccc8d1e59715c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x6000201000880000000000000000000000, 0x20000000000000000040104105fe002040010004000000000000000) :=
  ⟨k 4 7 4 5 15 0xb4e2a4c890a270e26473f6df026252b52769226036cd9e440ae114b8516209b281fd54bf1251961cd1463122be9a07ccf5703a30479352f0bc04567b49bb43f51ff8b35104f2bbd403f4d29bb5bd233b1bed2ee3b4d36c9aa59382e4b15c97cb40e47a13c9a39dfa1170a39f1194de2ccb8593f331c4a32c39c5334a3785a0a18f09aa4fa9b10ca14cf0e70a37620f22bc6683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x4080201000890000000000000000000000, 0x20000000000000000000124105fe000000000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x18a7b509fe689e9ac554192af362cf22089da686021b45a2c791387f963e571453795bbcd3721d88f1a6f2b3ced205d97ebac8a6e5e2d1eb59b74377f51e644b56b40b41c50cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x4080201000c80000000000000000000000, 0x20000000000000000000124105fe000010000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x638b758c5e475c949d2db5c07a0479931f0a93f6fa340974fe98cd15bfcc66dd7fa72a678a770e05fd75278d9c535d7c0959db8df4ecb81c3a358bc5ac7cedeef0149f0e76e4db1d9619b4f8ed72e5518f5dcc96c0c46c3bee9a4c0dff064dd3241e8e1642cc97152113c98ad1ee4405eeddbf46ea43629a0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x4080201000880010000000000000000000, 0x20000000000000000000124105fe000410000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x12bf00f04a3321e93e7a32d008d4603059fa997cbc56e537a70ef25345b70b39426acd12ab5e8cf9e65689ca60cf8b55a8ddfec7d95631d669731a7451c4115fafae66c9419ca837a0acdd66b90d4639213abde5f4898e6cb95b5f82ed6336c9b3b7fc0d6db87b5d9b3b9b17c9da7af4a0db2f573be4d92d38a623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x10004080201000880000000000000000000000, 0x20000000000000000000124105fe000410010000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1194bdbb8ad438d187137eb8d59ee3a34c323d5513c4f29b980d12a5cce9b72fc3f0d19fa8064f73a6f998e5b363e65d446dc1ad54684e84dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x4080201000880000000000000000000000, 0x20000000000000000100124105fe000410010000000000000000000) :=
  ⟨k 4 7 3 5 13 0x66d5271c1cbccf0095f2d7a73f052f642cd16a0426ab5172c1acd52f9b58f522f3c0e81d686cf868b56945a247fb3a971678b72bf873ecb9261a2d36437f2478f724084d12e7ba348337e766e8aca19a47ff87e1a9395cbc44e16d085b0b75964edf7f94258611ddb696e7af070c62fd596d1f46da7c5973b52609b8fc8dee66368e0cd8b8a72a67c2456e02eec3f5426e5d9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x4000201002890000000000000000000000, 0x20000000000000000000124905fe000000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x207c2d6ee099ec8becd1edfb65ef844d97cbba01daf6f8c75a21edf1060e8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x4000201002880000000000000000000000, 0x20000000000000000000124905fe000010000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x14db8ead329a8c3da034ac147ba135f9dbeecb94df261fdf97ce29394a796358edd9b7cdcf0ac5a39a66e77027c006940ab5ea44d1992dd7edceec6cd3f2c26b778e297e67662bb4ab7f2c87ab64a6e951dc0f198a467831cf90b361e1f68e37c4d8ef578de94c0076963a04662dd72c5963ecf7759a15ddd2b850670076db6e0e7967698d765d064cd31a43a18128c74b75fd639f2167a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x10004000201000880000000000000000000000, 0x20000000000000000000124905fe002000000000000000000000000) :=
  ⟨k 4 6 3 5 12 0x6ade2069859a6fc3ecb10c64581c9678c7064139553c9733fd9e2369967540fda20c3b967c80f4260a4aa364b855fef494cdd6cf361aad9efa3c51adcb51bf4423a99d863443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x4404000201000880000000000000000000000, 0x20000000000000000100124905fe002000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1d5d5cb2534fc6676d0d6998d3273f462cf63ab473c17a6f13b9cedb4df2d5a603fafb2b5cd3e0742621dd239fd3516886c07a06b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x405000201000880000000000000000000000, 0x20000000000000000140124905fe002000000000000000000000000) :=
  ⟨k 4 5 4 3 7 0x424b329f201a13dc8ed32e0847c25cb526eb7275bed5a4cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x404000201000880000000000000000000000, 0x20000000000000000140134905fe002000000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1d68860e24dbaff5dad63feff274810eb7cf316be4a8eebe6b9c97ba03bfd29334810eb09b4dc3bd97ab6c94779b72dd7eae87357fbcfb7ee31764b5eadca1367a14dc3810a6af2af6c4d5b8dd459c3f5adac5a8f19eadc3eeb7fef03b5a996ad73edf4975ceda66ada04cc0875fd67b72b898b406641ce540efb408e58d6f95bd09c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x4000201000880000000000000000000000, 0x20000000000000000104124905fe002000000000000000000000000) :=
  ⟨k 4 7 5 4 12 0x72d0608df66536c7f362681f6857bf6ecb412073223fe26cf20732f6763bc8b3db8375c19e8f8bc516e5341b91eec865499edc8fe88a77721b17b334df64582b58ea4d8ac704e3209aa2660404ed7b962eb46c33f041873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x4400201800090000000000000000000000, 0x20000000000000000000000001fe000800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x95d027b380f9b94d720455b670201f2549f1957099772c6ba9b7aba73760648bb3ae78bc661b993f0e5e0d876bdb3a2e5c3b7b67468b6c60eb9ad77fd0bc039cab9655203cacb3f35c19109b96ab935801ee5813a2de690f5168b7c1f1562404da9d242f9c85e54c9409ae7693905cafeb3345ca980caba9a9df2f2a6d3073923c0017926a779d1a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x4400201800080010400000000000000000, 0x20000000000000000000000001fe000810000000000000000000000) :=
  ⟨k 4 6 2 3 11 0x26716ad7461374049b05b34e36926ae266685cf5467f45b8cc91b592274ac67035dbad2d76b59640b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x4400201800080010000000000000000000, 0x20000000000000000000000001fe000810000400000000000000000) :=
  ⟨k 4 7 3 5 17 0x1da43f75a3b487617959b6d6dbfcd14ae7994d02f2fa9ab7a81dae32a6e35eb45b35dc8d92232488b4c0a78d934b9ef43b50153b9d911d99edfafb99e6c8898de07f34556f7054f2909d4d73d5f485d62cc47eb73f55a94cc8a9ba4ce0ecc98b529ab3b9ed2db375ab4d47034c5b72a70e950813486e33e7cae1156b4a0969ca9b77adf79dbe68e3852cc177662ccadca8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x44002018000c0080000000000000000000, 0x20000000000000000000000001fe000810010000000000000000000) :=
  ⟨k 4 5 2 4 9 0x20d82f0edf81099077697789fa913c0b549d60c09e258f6066d8dad06c171de81302dc664⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x64002018000c0000000000000000000000, 0x20000000000000000000000001fe000810090000000000000000000) :=
  ⟨k 4 3 2 4 6 0x11706b850b403da⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x44002018000c0000000000000000000000, 0x20000000000000000000020001fe000810090000000000000000000) :=
  ⟨k 4 7 3 4 12 0x15afe453b8c398d42177326eb76b05dba3008068e073a2a304c73280fb4b5912ef713653c307535cfb584dc4ed668a76e5ceb8dcf12caa35af0b9f02c349d783d1a2cde1936188ea6d977ac6ef20c1867abaa8861993c7792b834c9a66ef7993a11b0d56b645997371e2b36ef1e446c345b3fccd01973bce520c6fb0cde6a309b149c18ef57e26330ce66cb0664b5dad763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x4400201800080000400000000000000000, 0x20000000000000000000000001fe000850010000000000000000000) :=
  ⟨k 4 7 3 5 12 0xab83493e4b77805957e953ad59e758304c6e0f130cdae0f7711bb3f9b89c3a011fd69539402cc078359b99141a4c8a3c995016d778561e0ee6adf0aa3dcb33d54bf2b41a3329a9c4556ef32bc08b9bed2bfe1f78c3f1a57aa70772ae3a2c970712d0263b7828d071b70eb5c9783442d721a4525a264f27892a70b8364bda41a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x4004400201800080040000000000000000000, 0x20000000000000000000000001fe000850010400000000000000000) :=
  ⟨k 4 7 3 5 13 0x1896bf03e190259edf6893574502f6b27b8fc9811e4f2e35054cb9ecd1db800b2b6c9535ae1649d3778b2258876f5b749edc492b626996668313ef37be1e5db88f3689694ff6f06bdf37ca1759f37dad9c0f5fadde5c05e253316656694a2d2a56928a4f14ac0d9530261dae0fd695be5e592a67912e601355a5df838e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x4400601800080040000000000000000000, 0x20000000000000000040000001fe000850010400000000000000000) :=
  ⟨k 4 5 2 4 8 0x10b89d2ee4a83d26ca05e484b41b02e3087c86a6d76eb4baf8566e2a8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x4400201800080040000000000000000000, 0x20000000000000000040000005fe000850010400000000000000000) :=
  ⟨k 4 7 3 5 14 0x18976e441976e4475e4d25ff3149dedcc9f3aee0b4af2973a4a60b52be64e9abb5a54cae1ad0130d9497a809caeeb1c817fac679971a75c93a2f07892542753c4e27a9daedd245f124b4a9bd753d502ef4ccf19d974c9aa04ecba95c08c4f12cce49a0c136dc96a569976f3940a4227d3d5ccdd614c38250ee6f9b5b75a97222f3c4ed2c9290894588faf82e78e7ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x4400201800480000000000000000000000, 0x20000000000000000000000001fe000850050400000000000000000) :=
  ⟨k 4 7 3 4 10 0x62d6bcc25e3dd7aca31a2a8456655d4659695ef331a67e27a48f66265fb9df536ef2735a79596487ee433d1b40b2a78395c4f8945a2a7b5b6498d94a6b44ddfae544bc0fdc9115e5a604cd2b451de2016944bd0695e8db25ad3c48bcae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x4400201800080000000000000000000000, 0x20000000000000000000000001fe000c50050400000000000000000) :=
  ⟨k 4 7 4 5 14 0x18e1e1412aa2ca9caded025a65ff545991c691d39c1b3a4fdb892e4f9d1096e774dbd4db997fcd73953a2d2b0adf6e1f79d34a80b6cf424903265fc156835a799a0476c99349fb7124ad19ba68f124bc3205b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0xc4002010020a0000000000000000000000, 0x20000000000000000000000001fe800800000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x6e56aef25aa40a6c922496b9427cdd5215d5325f8d2a93eefa5414f27675da4aacf5490d737fa69dada1ab305bd5d5383fc3b306b1270cf6cae5e1ac487b46826d1712784d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0xc4002010000b0000000000000000000000, 0x20000000000000000000000001fe802800000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x8342ba1e73378100fd124f13444007c27eb698642bc1de40e15d9375956aa05da990766f6a59e79da81c51124b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0xc4002010000a0000000000000000000000, 0x20000000000000000000000001fe802810000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x25ec26cf52497c660ef29e364bd2e33be70b54966d9655d6dbfeb1fbbf33b4e973937df9983d1a8df478cf9243cc90adfdff6865588c3224959a5c748fba02603cdb87b5b645581748704f07b8bf54dc6c2f8502fe41392de6ed157ca4261fd82e84d18d5166360bae5560725ce572f447ad30684c55737df663b761dceabada4b7f38cf064b487d36cffee20ab1ae6b5cbb7fbc488402353⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x844002010000a0080000000000000000000, 0x20000000000000000000080001fe800800000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x2b78eeb668edc67b95839b2509e0ecf215eb9ccc49725b89bbad555a0578375a84f2b0c96e0be09f592d126f6a0d61b48803a80c0df4d3cf372679589349b67a0d0ef34e5497fb9ca7cce1813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x4c002010000a0080000000000000000000, 0x20000000000000000000880001fe800800000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x41b256b40f6b7ff6a19c05e8caf5207bb3726492cc691e84f452dc2fcc8274b7c118714f0c0654c968937a2508d4c6b0fec570cc508017a3368d36a093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x44002010000a0080000000000000000000, 0x20000000000000000000888001fe800800000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x65cae34c2f15d1385ef915c498bbfef0f16d480ce56e078cf60be0f79815e0f2bb5bd3469e1c9f0ac131db6b706cb34032b1be9910bf13e1c0dc2e341292654d137c2af53467647d4da27378d7491a0af13b592624c3680c3bad5ae43e6e2404eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x45002010000a0000000000000000000000, 0x20000000000000000000080001fe800800080000000000000000000) :=
  ⟨k 4 6 3 5 9 0x8af361519c1056c17460b6cf385eb6f32d7b7c62c462488d3bfddae01a3e70904dd3a74a467eceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x844002010000a0001000000000000000000, 0x20000000000000000000081001fe800800080000000000000000000) :=
  ⟨k 4 6 3 5 13 0x75a47bad26e84c0fe5e26fa8b3c4bbc873ddb25e859feb5408f121cdab05b5b55bfcd22c476a3492f41459689e1a706bbe5c293dc0a48398d51395427d3d09295a96586787e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x44002010000a0001000000000000000000, 0x20000000000000000000881001fe800800080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x3264bdf192c4d5b25d68971abe7e24be2d5c534c9d7c2d4f2843cf17026034602d5233c2b95c11140981609a56023849f30e60d668e778bc97827a345193dc483434eeb0cb0d61b97b61ac4f1cafc679c491f008ef37dc87aadc0f557fb12f121ce89913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x4044002010000a0000000400000000000000, 0x20000000000000000000081001fe800800081000000000000000000) :=
  ⟨k 4 6 2 3 11 0x238aab6db6041c953d093151bdb6d1026ecfb9ae740d11244d13e5c0f144b8d7f178855c099575f295fa0c987315d1b6dfe055cdf19229bc035e34c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x4044002010000a0000000000000000000000, 0x20000000000000000000081001fe800800081000400000000000000) :=
  ⟨k 4 7 5 5 13 0x7addf6503781135566f6bd63ee7173b2013ca1244dd6f57cac52aed51373b49a04c89953a493fe3b915aff45af79843f2f5aa0abe26d5e29577a4489e503fac5ee00c5227e41cee68369bc8f0084fc78923f168732bf122b6d77eb2b81f7a0dec3a9dadcaeeb2a6aa47b9fa66e75afd8bbbd942690eb7f73f5055b5667b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x44002010000a0000000400000000000000, 0x20000000000000000004081001fe800800081000000000000000000) :=
  ⟨k 4 7 3 4 12 0x93513536eb2a1a7ac1db0d2be6f6a01359a147b6db05e25ae48e05b92262b4731377bb9571bd193cf0715735aadde446da45f2856a012615cd039df3b5b6b6ebf2b5b5b79975954d6ea44ccd9156eabcf407384dde5434da9c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x44002010000a0000000000000000000000, 0x20000000000000000004081001fe800800081000400000000000000) :=
  ⟨k 4 6 4 5 10 0x49b44b5ea153c5beb44f09965d6dcede9abbbefffcbccc389497c202488086932d5f13b5a2543136bf51d132ae5696e57c444d13c2f09b1b9454dabf2dc9511345f09957c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x4400201220080080000000000000000000, 0x20000000000000000000000001fe800820000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x176fb4f9a33fa6f6389aedd06e0ea713de74d14eff3ca02c07835db8e7f805873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x4400201020080080000000000000000000, 0x20000000000000000000000001fea00820000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb91263709ab92ef7cc863444e8a1a2b6e7e400b29ba3cad55564b12775d6d4448ccd868d32263ddbfdc1ce8855cfec681c29c643d89a55999c53cae92348a0932ae95ce57bcd6a7d5a240f358744f0cf3b58dc26ed71a663c5c6e3b57834da9d5ded1af6b62991379a05f5d19261ca81f43b32aec625d7ef5c03d94cf116c35948b52a24d64b776b31d833bb258c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x4400201020080100000000000000000000, 0x20000000000000000000000001fe800820080000000000000000000) :=
  ⟨k 4 7 4 5 16 0xdcca519b912f5cf3c89ec75cd5499c7b5c1b78e534e82994d3abadcb0da031bae48866b6e71e5c8e33dafdfc8a32af6a1c1c44fd2cb83487ea2cbbe393c84c2af574ba2b33e1c53d0c3d9abc65f272ecfb9dc4f87c1a34c062b469c789accc6e298abb1c205d12abdcf803ded19d632215a421a2e24ee69354be570e0fe8803618a769bb700f55ad6d4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x4400201020080010000000000000000000, 0x20000000000000000000000001fe800820180000000000000000000) :=
  ⟨k 4 7 2 5 14 0x1edca2a4cedc726d715a44eab8da7cf9a2361827cf6cda2d633723f67c24b9c96ce949719cb2e4e069b5c89cf86093e6d6136176e9cfa6e7885012aef3c7bbae607837eb25d84d6e6632e70ef1db92dfac389c41a2c745bc7aad06e6dfe621caeacb98b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x4400201020081000000000000000000000, 0x20000000000000000000000001fe800820190000000000000000000) :=
  ⟨k 4 7 2 5 12 0x45b2a8976e5c9e60401e24d6d30b388b389828b189bb372f0faa9a114c08b454fc651dce19c588b599d378dac4663b705ea2afef0b9b7341c4d1612d5e373a23b745be31260a2c7237076a297389e2db2e55ba66ea35d0154976335be7003df5c80401cfe68976e79c35a9dc936cd2dc24adcb544d8c2bb49ac389d8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x4400201020090000000000000000000000, 0x20000000000000000000000001fe800821190000000000000000000) :=
  ⟨k 4 6 3 3 10 0x3659967aee8b73ffac1aedc07b48a459583a230d15cedf62b9ad6b9952addbb664b86e70171b4330cc26d8ca94cc26b94536f6e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x4400201020080000000000000000000000, 0x20000000000000000000000001fe800831190000000000000000000) :=
  ⟨k 4 7 3 5 12 0x89a3dddeeecf29b2ab0893da41ad6ed85d99574994cd15c805ad3ed5382d722802fc093de30d56ce7c41afb459ed7bccadcbfdac70dba42ae240ca1ec62a45ed72592f72b136257192ebcc0ceeceecf28b9aa8a4cfd4d88fb44224af19ba4d99bb341d28b704c7135060d27b3bdb4dcc0b2c655da6f6705de173bafaa6988c54936d49908a08e26d291f6b02d8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x4404201000080880000000000000000000, 0x20000000000000000000000001fe820820000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x1eb66f425298ea6e1f48b9535498d53cdce95233f26dc3c1dc235cdf27634f56b7fcdeef5af5389b88ce1b50975f071d974cf2349b96ece795fffd975813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x4400201000080880000000000000000000, 0x20000000000000000000000041fe820820000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x27db2ea17a25d7d55b59857d33b8f7375e404d10a1a7c36db4445a84e08e48469e3f72f0aef3b5b1609d2e80330bb454c69824d0be0997b164ceb3a44f22df91e850a422b31db0f0ec86375b978dee2ba5e2a7cb09c53666b931a3b52ba258f8692fc9897d100b99a55fe80634ef38bfbc802ef64c73d5b5c26c31657de1b8d92c4addc7edc3fdd779e0c4635ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x4500201002080800000000000000000000, 0x20000000000000000000000001fe820820080000000000000000000) :=
  ⟨k 4 3 2 5 4 0x1e6ce145c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x24500201000080800000000000000000000, 0x20000000000000000000000001fe822820080000000000000000000) :=
  ⟨k 4 5 2 4 7 0xc96493fe870e3132e5b570c2fcc29edc76e93bafd476ee40b62d0839d2f65b278663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x20004500201000080800000000000000000000, 0x20000000000000000000200001fe822820080000000000000000000) :=
  ⟨k 4 6 2 4 9 0xb5a09cbdc84cdd49bc53320ad32333cc9ad420518ee3a84866e35c9f72bec51c852a4aaec639f201813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x4500201000080800000000000000000000, 0x20000000000000000200200001fe822820080000000000000000000) :=
  ⟨k 4 7 3 4 15 0x189c4f3339b7514dd68d3b7520a8f7c5f156eb3efb4954ba72c725bad02ef375d495be689559cdd2e7c0adc7536ffb6bbf4bd639719f705bec63d535e194ce26f33ecd0669305cf49aab5f89fa4630f12d7e516fdf85cc26e520fc62daadd681229b92c76b749ecb5fc502bdded9eac46c5b2b10f7ecee71da2da5324bfdf27d9dd669d4eedec5d9757b34c743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0xc400201000180800000000000000000000, 0x20000000000000000000001001fe820820080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x5d74094971ffab3c2684db1e26df6e120695ef95198297a122b4cb8022ab1799d41c0e6b0da1b5061ced23bdd9a4fb6af82d150d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x4400201000180800000000000000000000, 0x20000000000000000000081001fe820820080000000000000000000) :=
  ⟨k 4 7 4 5 12 0x73566dfecc69563b578c723d058dd2c43bdce053d654d26fb58073c48d3f5c20edf561e56344ac72a75362857809b81a0f74b70044a9bedcac328063fb925b4361c1fa6a9316a249f633b236735e9a73b1acd63e877e954c22b54977dcb0ecb1ac394cf863b585dfd57b42972c35cd2b57442e683aa6b1aee6ffd80c5eaa54b2e6bdc95009d8ef6cdf61725cc69821cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x4404201000280800000000000000000000, 0x20000000000000000000001001fe820920080000000000000000000) :=
  ⟨k 4 5 2 4 7 0x6215ec52dd6693e679cc956446bcd2632e64b4631560dbdceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x4404201000080800000000000000000000, 0x20000000000000000000001001fe820b20080000000000000000000) :=
  ⟨k 4 7 3 4 13 0xe576e05d669f0f25cf173e1680d86ab07faaaef2c70e779d51acf2a70217344812abe50220c97663a54ca17551acf982a8bc99dc65cf94cee9b2c16cb09bf316b5fc38af261b2b9e8401cae7d80e6833cfb3335dfe485c0999ee13f4d7c512db3d53c3c1f9931cc2d92e6371d9768686d567ec3186d2ad460f8e96f214635ad06ad2c69178b4e888033daec87b9fd55604d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x4400201000080800000000000000000000, 0x20000000000000000000001041fe820920080000000000000000000) :=
  ⟨k 4 7 4 5 11 0xaba147c05722246f66744b02976e3427d197316ec13ddafb5f6b97acd956e3255f75a55f72cae324cef2b926f69fa200e99c4d2acca4cccf6236195758e8d8a664b90765d2bfd8a4d9d73a3e4c52cf0db34644c96e366bcafb7cf806d1a6218fe997313ed8d527e5f8690e226d70fd3332630c17c889ccb3cd20d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x4400201000180020000000000000000000, 0x20000000000000000000000001fe820820800000000000000000000) :=
  ⟨k 4 7 2 5 14 0xf394a5a4b749f1da9874b4b9de49bb8a2e95b90463828f7d2fa51eecdedcd8765deaf04e88a990fa6952ce85d06c5f45f4d2ac97c136a66916e192a49719b97b1664f2c26d6db5d14cc844fa8334df8f6a2cc49ad1672ace1c31a841badc610b509dc22447b0cf1c59ecc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x4c00201000180080000000000000000000, 0x20000000000000000000000001fe820820820000000000000000000) :=
  ⟨k 4 6 2 5 11 0xe7ca2b93719e850aba5e64c36b3374b109300c9e034e86d2dde02e14cb953f1a34cb9c25bba2739ae50bd558c380937bcc53051a64db61e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x4c00201000180000000000000000000000, 0x20000000000000000000000001fe8208208a0000000000000000000) :=
  ⟨k 4 7 2 5 14 0xcb379bc29d2c21355e0d8a2b1a839e4e36b1228b9a56ab85f60cdc6973bdc6b5371f11e993aa84d6ef1359b12ed77bd8e16977f034c10e695d9709d2f3509b1821cf16d5e5c1a799c0fea5aab36890e35f15ddf5668d30e596958252f014b55990683808d36a373e18251283c6eab19b81069e4ed37c2e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x24400201000180000000000000000000000, 0x20000000000000000000008001fe820820820000000000000000000) :=
  ⟨k 4 7 3 4 9 0x1563d514d33c41a90ce06c92d62965956136afcdb844198d57ea2925f36a5fc086b5eeb779d9655d246fb3c590cd17a1aa4e26c102b1da66b3197329ad7aab1eaaeba4d244f6ee8352bb2caba1a0daecc7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x4400201000180000000000000000000000, 0x20000000000000000000208001fe820820820000000000000000000) :=
  ⟨k 4 7 3 4 13 0xc1b3577d03e36957458209500c36ab70526eadd99d17bcb1acda606d5664435aa409bed40642a62b46febca869d0d338e52fb3c5914d66d9eb58ed1a63949ba4e25dfe565a5f6b978b344873298863a1b97d8a2d8ba5aaab5d0da3cb84cd55a8cce935797009f0dcbccce251e34f06a0f87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x24400201004080000000000000000000000, 0x20000000000000000000000001fe820920800000000000000000000) :=
  ⟨k 4 6 3 4 10 0x54f27cca6ccdd2597c2e31adfee2cdbd2b61c101b4ea1ed774bc9c2764ef287210e8d2b6b31d274837f63c12cfc1a47dcd67ee359764c97b835cba530d078cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x4400201004080020000000000000000000, 0x20000000000000000000200001fe820920800000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1c937489a6d4da85c7285c6b2b2e651d05ae6b5b976a35f05be0918db9f8d31d6ab9dd664b4e97307a64d69c153056e396434c9771ee8461db958d3d212c02ad7ecc32c772edcc9a45d2b567a394b1e6415a44cd3e5d68c683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x4400201004080000800000000000000000, 0x20000000000000000000200001fe820920820000000000000000000) :=
  ⟨k 4 7 3 5 13 0x336b7eedc773005a27b28af6ae5ec96b05b834b98d3a1ba8de0398246b4c02446e58ed25e89cbb933b5a24e4f463462cd6d1cb342b765ef572b41accf8639305df36b1eb9e1b0c59a29b46f6efa089f42e78ac34aecba67a044f56264b62bad65683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x4400201004080000000000000000000000, 0x20000000000000000000200001fe820920820800000000000000000) :=
  ⟨k 4 7 3 5 13 0x2b6b9e0a7dcab052a68056d9799ebf06d10ab1a617d83ab785b6654d1eae87db14c26ddf61af2ab9fc538bb3345537cb5c1d993d54749d88a76dd62d52d7f50df0bbcc69fed21fea99159953465cc26dcfc564864d1d114d8a09fad20edd86b72c9a2599ea618b8a17341913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x4400201000080000000000000000000000, 0x20000000000000000000000001fe824920800000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1e9f5bd4d98a9e2742725c1afb378e35c668d77217067bc1289bd16c389d6ef168d26a14b9b0a1913b5eddf0cf4b316869c385bec896670fd37dbd2cce1dfedd9aa6fbf43412ccc6979bffad7c4d137db1599bb3a1f8f9274db4f9fd7262b2ce9742391cfd165a8c76b25336bb72d1a01eebb168e7b2578e7bd11684c14fb971c98cd6a21e1992dbeee02916a13a2e6b6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x60002018000c0000000000000000000000, 0x20000000000000000000004001fe000800000000000000000000000) :=
  ⟨k 4 6 2 5 13 0x6ada1a4ffba5241a4083b8aecd49833c5426c228b37fb55560ba109f7ace39ab355a38cdd6fb5b275be8d568b0ae107ed335bd16d74362bad78c39c0d71adda8a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x140002018000c0000000000000000000000, 0x20000000000000000000024001fe000800000000000000000000000) :=
  ⟨k 4 7 4 4 14 0xf99cdd38a05eca14e54c9b64398e7286455b73f6bf0fbe5f99ad63995ba5ac8914f82f374d2dd0b37495facd4b55a63586e92e619bef0dc76c1333fa46ad6b74f532b1b1c4ca924958662ced6c38ed614cc8aa65f6839a96b3bceb7fade779a2dc7eb4cbf894b9ee9af16604c86b5ecbacc728a15a2b93faee7a276bdf214e97eb7ca96b371d4d026a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x40002018000c0000000000000000000000, 0x20000000000000000000124001fe000800000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x1aa43db2d6b81664d991056d9f8f8210dd58272906fca57ef3137c7d8dc6ab5ce693da136c6696bf2869b8e65372b0a62b5c10b20ae66e50c681557cb5b8b5c090664d408c769371e2ad6be1c398dc2d799b2da715c6496c60ff3f98e64465c120302e26d530f1873866e965366446c997516cd96ebed272adc8983315bca1494a0e69b93eb0e353⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0xc0002010200d0000000000000000000000, 0x20000000000000000000004001fe800800000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x46ab4be019a8e0a66833dbaa35ccdb9ff8d6aadd816ccfd6ea826e375b87b7495e60f5f2a235afc60b76b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x40002010202d0000000000000000000000, 0x20000000000000000000084001fe800800000000000000000000000) :=
  ⟨k 4 4 2 4 8 0x18b48bae4ab867804d575749d67f9ebe18e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x4040002010200d0000000000000000000000, 0x20000000000000000000084001fe800a00000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1ed76016ada3fd2f2b9eadf2baca60800fe8518fac1adf68decccd3d5e5b5be6eb33d8c758e4b5b2c4f88ecc96ed01609aa9e6dce56cfe96220c1b4d8eeb6b64e5eb1a09567c4e06d0627e3e1be3ab58e199d33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x40002010200d0000000000000000000000, 0x20000000000000000004084001fe800a00000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1ab7d7ab39b75aa5d7c6396ad1de6c92bf9915d5b80daa7fcda1fe50ee3867e9ca4259bc24581187b34d3e4cda00cc4199ef87ab53beaddbfab849570c25a57b2489d5b67cbd7139b8e1e2f08da44d36a77daef9b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x140002010200c0000000000000000000000, 0x20000000000000000000004001fe800810000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xb2590a71dd4329645814d4357c37c4306fb8a4fbf10cfacd2bc5aeeb11ae42acd6fe49fecdd59a242b6bf7844f16bb75ee27dda876004166c377b93fd0f5465f961911b5415f9365b25bbc261e52d1f3e3804f1e10b33990b306760432e92e4d59f57199dbe4bcc3373f65ba6c4a5eaad312b3559ef99f44cf6e60ee3bb2d5bf2b71eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x41002010200c0000000000000000000000, 0x20000000000000000000104001fe800810000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x1d4131cfafd7ed67e3ba8738d2b3b1dd89cfd588dd40bb2b2f52f3663e5719f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x40012010200c0000000000000000000000, 0x20000000000000000000105001fe800810000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x252278ee8a6069a24bbfa5071dd43530499fd31cd41f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x40002010200c0000010000000000000000, 0x20000000000000000000105011fe800810000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x4642896857ecf9614a0ab0cf771a718cdf3ee3a6ccafccd977795de5b3eaf8b44f1fa3f9ba4f9ba434d77b3cdd325b5b97834e1a5bbd8d3ab8ac1449bc61aea449e78340bee729b25e3aa88e0f6c086b46db703498ee6ea358d335b1df46f97d588d93136e717310eed305fef79fa670cd6b9fd698ed9e2877c7b5d218359f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x40002010200c0100000000000000000000, 0x20000000000000000000105011fe800810000010000000000000000) :=
  ⟨k 4 5 2 4 7 0xeadcabdd759fa4c51fc832accf9e2d0d50ac33cf9c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x40002010200c0000000100000000000000, 0x20000000000000000000105011fe800810100010000000000000000) :=
  ⟨k 4 7 4 5 12 0x1551448559cd3638c73a0a3d5c30d36c376bf369b5237311fe62b450ed4fd20f564bd1a7a325a4cd58ee5cec7e9b8eb0d34d95e735c73586415075515da71359f5647351ab6abcb0a118651639977b1b4106d4e06b578cf9756340ad1833ddb55e1d7afd5ae3daff224d96d90d6c73b1c3d78d3463b40bab1a9db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x40002010200c0000000000000000000000, 0x20000000000000000000105011fe800810100010100000000000000) :=
  ⟨k 4 6 3 5 13 0x19bb7fa5684e030da24f2a9280d3f5592f4bba0da035465e8ce68d1526771c7da72da67037d3d543e531b832c3205f83e7eac96bf08acda9ead56ee36f12529955735fd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x14000a010000c0000000000000000000000, 0x20000000000000000000004001fe820800000000000000000000000) :=
  ⟨k 4 7 3 5 10 0xcae725c27ddae716779a2d58535068b099ba55baf00b726e953ed569ab35aadd49479b4eb19b44847cfd296a486e95124e09b8f6b21ef129ee2b3a69f53df3cb59f52f8959e0f72f71cd7cae4ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x4000a010000d0000000000000000000000, 0x20000000000000000000104001fe820800000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x35b63729d30cbaab9199e3f34d3f8b9c0b8e20c144ee26f6678381a0c325813fa887abdd9685392862391b37a11c6636b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x404000a010000c0000000000000000000000, 0x20000000000000000000104001fe820810000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x13b6293b66f31b8f9b59f0a30e132cae35e18dace68ada3b813c33d5ed60bbb689c7837660ce2692e34f9f209cb41bef2b3b97f06fbc3e7b5997d7298a1928e3dd71cafab832d8b65a571fd10c598286d3e02d23d829578361f8dbbf9b099b5e3449475e32b8fd2aa2da6bbadb66b3664c15c28fc86b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x4000a014000c0000000000000000000000, 0x20000000000000000004104001fe820810000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x32d2aa57199e968be5700dc568ebc20e89edcc1bd9669a2f6b74a813ec695759da3af0cba833dd9f440b4c739718d763586b82aee6ab5989bbab331accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x4000a010000c0000000000000000000000, 0x20000000000000000004104001fec20810000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x364cbf909e69eacc697368c876de76b32d1de458c313cd254c9b1c670ec3eaf8b0552f0d66caf05a27180dbc83058cae2e36c932fe4a4c4bdae09c24568e8ce0939328ae0ac5c7159ea7cb11a578f188a6e1ccb68eb0af07a479c9d7d533666d6e7274455f9193bceb97321572eaceb683731a8dd2236572b7105684823f18bbc99716e6443719f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x40002010000d0000000000000000000000, 0x20000000000000000000004009fe820800000000000000000000000) :=
  ⟨k 4 4 3 5 6 0x1344445009ad42517b5ce50b830cda983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x40002014000c0000000000000000000000, 0x20000000000000000000004009fe820810000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x529370272da1bf4ff80cd968668b8c850b98d65956e0423fe5698376273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x40002010004c0000000000000000000000, 0x20000000000000000000004009fec20810000000000000000000000) :=
  ⟨k 4 5 3 4 8 0x2e3ae7e5a189dd40faa15b2f2ef4b4cf9de40f0a1cb8d39b2d23cd7b1f4a9cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x40002010000c0800000000000000000000, 0x20000000000000000000004009fec20c10000000000000000000000) :=
  ⟨k 4 7 4 4 14 0x7cdf2b3a5597741f91cdbae90af5d7fa7b5c4fa5dd068d42e0c6a7b5d1869b35bb5c1c631e2706cfda70ce325dd1bb93ab35a6b459a73b1b2d65b998c65415798e7e4e92e6823359f45af10c64426c9539906bda6e9a3c732f5a7298dca0a7add387dcbc6ab3e6462c15471ccb98476ab1667cf96e2e4567e51ce58e1f365b2e6433f9f7da719f4a7311493ee9c86e47b09b0df498b361fcdb5a2ce8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x240002010040c0000000000000000000000, 0x20000000000000000000004009fec20c10800000000000000000000) :=
  ⟨k 4 6 3 5 8 0x193c2d2acd230c563279a1d9655f27cbf5a0a13cdac7c365ed60b2c365952e9e13c663bc9577cec3bbef3e72ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x40002010040c0000000000000000000000, 0x20000000000000000000204009fec20c10800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x40d3ef88b3ab39b947342b0a18fcbb222531c52e84eace684de4d66d847312e124b8cf0996237ebb0acdc770a3e74309aacd2064cf725731c85e63f24592f9b6b9f90963bd74b1795ca6de6878b45995990b9ad757b5ba8297375f19f7d48b741aadcc9e4a4fabe182e2da3af3a84a2b74d1daf051a76b8195bbb70cb0fab11913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x40002010000c0000000000000000000000, 0x20000000000000000000004009fec24c10800000000000000000000) :=
  ⟨k 4 7 3 5 10 0x8ce2df2fcfea8961c674644d927dfd3e42364c5654a3051db43138225829f381a62d489b930adafd36b65631da80f367026e139fa409e97502763f4e8c47ca9953d1d4a1998dfae159f365be772fe40b6c8e94615b4c14bbc778429e2dadfbb7209dc2b07cf0a27702644ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x40002014000a0100000000000000000000, 0x20000000000000000000004001fe000840000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x4aed7c4a91f35c91f89be706e7b932f152a2c89e22b4569002e86a5acf56a9f0375bd96c95202517f355b8517b92d6bd5b8528623f9aadc3865fcd2270fd5494655e6dc2e2bfc3de4eb0b816c36338df060359834e2bfcdcd1a623dcf2ed73e2f22ad2bc11916b4dcb3392f9bdc126d4cb31dc4e43b490cad96ab3690375995663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x4000a01400080100000000000000000000, 0x20000000000000000000004001fe000860000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x214c84dd426b5a95e381114ed3693270b95a82ee935594596508e7a4af38a62911ab48471964c64302edbb24cbfc83973db3c4193506956e1c65525e59e20c9ea547d4e9687750c93a5e38327e4059560953af317191f635c557a9704dde92bd4b832783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x4000201400080900000000000000000000, 0x20000000000000000000004009fe000860000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x57511a551313e78a489c96694bcf684752b25c63da64b7af051cd1f83281350e0470a44f698a917da45fbb4cbfaa5e6239b568ccb982d15f88223cd2ad4432533d523cc6d1333db0c15488b9f1d64b44b314978043ce170afb8f69d17cbb5deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x24000201400080100000000000000000000, 0x20000000000000000000004009fe000860800000000000000000000) :=
  ⟨k 4 5 2 3 9 0x16ad5f6bd0d8a50ddaf34867435205b24d5c818dc1a54a8627cfb2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x4000201420080100000000000000000000, 0x20000000000000000000204009fe000860800000000000000000000) :=
  ⟨k 4 6 2 4 12 0x251fee56b2eccebe071cbdeb519fcbc58f4514e32b79f353e5dd10f1347b5394e07559c3644fb7bbedf045828936192df2aaec6917a2c16b8cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x4000201400080100000000000000000000, 0x20000000000000000000204009fe020860800000000000000000000) :=
  ⟨k 4 7 3 5 11 0xf4c1cc8895abaeff7de75725864af46689f21776143692b4674aa1d0da1be5ad70e4bb1bc705b750ca18d0ab69f8e86c9fb4daf18a6a02c092cc9122761dedcab2466c8d4e33008679a3af266d1d4b69c90d32e6f347bb71f325e6a545bcd328e08db2789567390e655913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x40006010000a0100000000000000000000, 0x20000000000000000000004001fe400840000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x7c9e689ca48fa2c0bc66821349b8c7349a34d0844f1a2e188d7256be69af3f2dd600a89e39a8750e68ca477f297ac4f4445a139523c3bd9776903250af1cd2bc866917228ae32438c8f31a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x4000601000080100000000000000000000, 0x20000000000000000000004001fe400860000000000000000000000) :=
  ⟨k 4 7 2 5 16 0x439425b75c69472e7548944ab3050a65df1355c7305f3ccd2efb5b1f03c499305b47baf5bef07ba31b1e74a3f20e6d7f553f90ed1a68492ce6d1e527b7ab251e433a3fd2a7a9969158a1fd5733e734ef267026d73225a4adc5e6aa5791e49df195c002734e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x4010201004080100000000000000000000, 0x20000000000000000000004005fe400840000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ab57382b6c52cf519572a2372f567336cf2bee829b65734cc585dd975bed65332609c1a55a8d14afea1a74311a2c63eaf20d72e2bc32aca6e1f698f3abaca6996b371ae58b6b583b58491569566ccaee3a35f02a4d9caed473ece776195853a5aca6cd56953e89be0d46634489c19c3cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x4010201000080100000000000000000000, 0x20000000000000000000004005fe404840000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xf5300a41f804db6901a7ac8cd5e0a94f582cd176a10238e277922b1e7daa1de5c9acf12e401a67badea89026e047a08b8c87307a64c0b0183ccd961d9343ae78e2b1674fb70e034cfa3b2d47b4ff394e5da7acf9ba9d66e4eebb45cdbc508f65aceeb3ecb163cdd713be4eb75108734ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x4000201000090100000000000000000000, 0x20000000000000000000004105fe400840000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1c6e5754bdd67e79dd86f177a3b36ef6a35d2beb08ba5b4cd6fab555298964b35e8f4db4cd67d59974b5b2c4c386e334c60f0a91094c69ed3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x4000201000080110000000000000000000, 0x20000000000000000000004105fe400850000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x527335cd82aab7c5b44608b138d34db449b68ea405de68f197191625a289cb869a0276382a9781a6de8e60465cfabf55231bab68e4597312d19a6dc4ce78e6575eb344b1db0dc56d031d588ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x404000201000080100000000000000000000, 0x20000000000000000000004105fe400850010000000000000000000) :=
  ⟨k 4 7 4 5 11 0x58d46fb4053a18c94165cd0218e80f69eed8ee53607e48cc69e248fb48658f2245069832a467d5fcdf55e23329a67ed009864cf467ac53036714eac55d93dceb5baadd6197b4866ea8bc28ee0b980c4fd56fc96f87662922e6287b4c69b73c495fb3756a37c181756a9d6e07da433252ee09ae00c15568645f878da634d18cb1f634699774666cd0963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x4000201000080100000000000000000000, 0x20000000000000000004004105fe400850010000000000000000000) :=
  ⟨k 4 6 3 4 9 0x94e689373259a6b2c63358117052efacb3957587d5a26f371b2c8d28f658968cf93671219b47adb475e2932bc69ed3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x4001201004080000000000000000000000, 0x20000000000000000000004001fe000840100000000000000000000) :=
  ⟨k 4 7 3 4 10 0x42cbadc56f5385a54a75361897496491346df722656acdc6d6fd2fb28572664d415f04c1478a770a354bbe6cbbaf94ce75b2ae586df6c56e56d6bcaa9d94c9d8ecb2ac15db8adcaff6892c2d2cf2ae520dc2a972bc1996a972fcaadcc80381a0dccb219f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x84001201000084000000000000000000000, 0x20000000000000000000004001fe004840100000000000000000000) :=
  ⟨k 4 6 2 4 12 0x5699a35bd0db3e9307e0425095c6ab3a5b65d5bb938e76a51d3e615bedd5b637ee2b5fbd968b55d28d5cf8435192d1e4b5071b7599285e94f56bf74eea3da073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x4001201000084000000000000000000000, 0x20000000000000000000804001fe004840100000000000000000000) :=
  ⟨k 4 7 3 5 11 0x31d6e936bbeb7d5b04c2b47caddf564bea5fbc532263371beb32592efcb9afdec61cc1bad1ce8a7de8dcdc6c9776eb47e7a3d5bca836da29727bb4abe15e8c869cf569dea4ab608eb5064582cd743e81e669aafab54ee4c867ce768124a7304acec730a11394c9417024d312ab606db72f23c29d177592d824918e72f36c681adaad4af3cf73440422c39c6dc2f535eaf9d075b27cd2eb35a6351b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x4001201000480800000000000000000000, 0x20000000000000000000004001fe004844100000000000000000000) :=
  ⟨k 4 6 3 4 13 0x14b95f06dc7957c33640a5602a8cc845f2f908857d67539b88e0ad74850b9ed11e237660b6d71509d5263724f3254ef392ad5263f211315498e79a53255498d1a2e4b10eb55c7649de6738b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x4001201000480000000000000000000000, 0x20000000000000000000004001fe004844900000000000000000000) :=
  ⟨k 4 7 3 5 13 0x6cd0c9732bd5364a94ac5860bbd9146db7cbd0da4df72af89d0d2a2e644c94bbd9083ae97a63dc892f5485046891fc463dcc90bb92913a2dd9aa5929cdcdcfc2867b11aa4c73cc5894c16782c01a7dd06ba679e8f59fa4c4510ed492f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x4001601000080000000000000000000000, 0x20000000000000000000004001fe004c44100000000000000000000) :=
  ⟨k 4 7 3 5 12 0x18d31b0cec371068d129a2ad073073243314a8dcdf786177f4f841cf314bb39a6a902e344a603c9ba1e8c92bc1469a57dc9512bd57ba9a645d89ee1cc339dfabba797a995621a8da265b2c4dd5f8b1e58d46d1e3b6aba8cc8dce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x4005201000080000000000000000000000, 0x20000000000000000000004005fe004c44100000000000000000000) :=
  ⟨k 4 5 2 5 7 0x49ba7c1734468a8a458772ae952ba4d92c4b9ce1d2857a4d9af8254ab118d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x4001201000080040000000000000000000, 0x20000000000000000000004045fe004c44100000000000000000000) :=
  ⟨k 4 7 3 5 16 0x571a34d06d1f0b441de4bda12d53acd5a69fb6e431daab4093dd6894e4aefd63d355b71d4ae55eb38fc555b7cc8745d6d860101d134f69b9a73162245619d2a72dba672a1a694e36a6de5b4ce690cf06ab4492682dcf5bc33dac4771de3c398a822bf2dd115f1983202331a65c3855d53d5b54d5b547175ba54c828d302253aa7168b55e1834219f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x4001201000080000000000000000000000, 0x20000000000000000000004045fe004c44140000000000000000000) :=
  ⟨k 4 7 5 5 11 0x99325574ced37371a3413f4d04de7eebaedfa99167cd06edfcb7064b457074534ec69a7e7894d3990d92d2b6cb77954ae808f2cb734ef335bb9109725aa55267fca126644aec9dad52212b91f839e61cc576f81bb7e0aa655de3db934d469575a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x4000201200094000000000000000000000, 0x20000000000000000000004011fe000840100000000000000000000) :=
  ⟨k 4 5 3 5 7 0x37d25a792bc49c6d4ae89f6669d96af54e8b61a44dc9c8f728e91605a335fafa22669483⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x14000201200084000000000000000000000, 0x20000000000000000000004011fe000850100000000000000000000) :=
  ⟨k 4 6 2 5 9 0x50d45a9b15c4929f973b753d5907581142083227f99cc53f3ea691f6752e44f06f99afe78642b9132ac16be8985fd255f9ee37cf6a096a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x4000201200084000000000000000000000, 0x20000000000000000000104011fe000850100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3ad149b26b89a6c9be168f37f8c13641d2bd59b8920e9504c89f5771d525c7546a938a653406a9321c2902ee949ac0f14a841896eaab5c6886f3d0714ec694d9a7570c367e9f3c8655d43a54330754f4a8c46e3506739bed72be83044acd399f96a368097a3418ea231251faa1e8bab863530daadcd8a37b294ed9f672f0cf97d9518337c86dcafb2a34acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x4000201200090000000000000000000000, 0x20000000000000000000004011fe000844100000000000000000000) :=
  ⟨k 4 7 3 5 12 0x27209173660e72059e4c7a4d38731d92520e4b9c9822253a4ef3292a83a201a199e1169b6c67dec691f3c12ea990f7f8bdc8f251e0170a65c4847cd4f34a6d4c669ed3da05cd305b90354fcaa2e242be293cf23a7ded68969c23e36b7302d29b0d43c9603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x4000201200180000000000000000000000, 0x20000000000000000000004011fe000854100000000000000000000) :=
  ⟨k 4 6 3 5 10 0x225bbc5e39ea16e9ced4a6da8a95694fcbcc95e6cc53679554d4e644faa09da44b69dad5f04f3fa956b72d2ab4ab124afcfeab2c96b8abef9110ab0ca73e192d65be5f5765c6ea5598e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x4000201200480000000000000000000000, 0x20000000000000000000004011fe000954100000000000000000000) :=
  ⟨k 4 6 3 5 10 0x54894cd34c947cd529cc16c2555e29cbe8b02ca692951865368833784931264b506b7316517549f05854c063dd7a25a042c12745d2b31a0b406635cb51db9281629f25a745a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x4000201200080040000000000000000000, 0x20000000000000000000004011fe000d54100000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2325de89009e39239f3a1a77911698a9d0a44627c648e7cc0b6daa48c90c13e02d50eb226d375ccbf323ef3c5903ee2cf07996ef17aa7e68b32889b98658623b585a231e5b53cce5229eaefcc8b711c3cb159e0248f2169b522ac1359dbaded03374e2cc67cd2992f5079f34c13e7aa489cd7b58af6bb37cb165d6334899e4ab4a69cf155a2cafc689a9f570c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x4000201200080000000000000000000000, 0x20000000000000000000004011fe000d54140000000000000000000) :=
  ⟨k 4 7 4 4 13 0x50da2eebe323cc6993a27523e72b49acd33dca3a0582d3c85771c8d5e08c894445d0d5a7b4c598305b54e170f0be339b4cc16c6de063e969f05139f313e56ede9f97d4ecc16a5305555ee47c8d76eb46e7e5a0d03d691912ea9b53256a02d02c52d5c4aa9cd0f689c97b24cafc564a4df02e5bf476701a9a6d0aea2ef34c77319f3c192d1a7b4eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x40002014000a2000000000000000000000, 0x20000000000000000000004011fe200840100000000000000000000) :=
  ⟨k 4 6 3 4 11 0xcd05aedf18198f56af2e6e1ca3b54d4ef375d581455e522a092821b331916c3545e72b33f2e53735a60b371ce5049bb75a026ccaccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x40002010000a2000000000000000000000, 0x20000000000000000000004011fe600840100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x6fbcb446573b547b9d1a8431f977933a91b354c715beb751a2cef38c21adda94bc579896a9c2fac0491fac049568cdd680427c90af36e8cdb8cc1de42ad37fb565d3b4ab73aa556e7593b01b67dd32acc62b1c15cae56cf0ad08a59f38cd52d3b9188f0085cfb8831af1a9937546c170a9e74adcc66f9e17a1179a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x4000201800082000000000000000000000, 0x20000000000000000000004011fe200860100000000000000000000) :=
  ⟨k 4 7 4 4 12 0xb4e65c783a0f4aa38a193269d10cbd4664d9c13f4c6686a42b97ab780a359ed04b8cdd751f35ab794321b75c2f3229759dcbcc8190af75cc6a4dd20deebba74e8de172f826e352219f3eced1d6ca72b510286f3579b5305ab923f0f04c668b70ae960b8663904d674a7cd4b5e273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x4000201040082800000000000000000000, 0x20000000000000000000004011fea00860100000000000000000000) :=
  ⟨k 4 5 3 5 10 0x1db7b507b57b72be5a7dccf39a9c16f04c8be5b94c79f74e0b7da00fe6a1d2b4dba3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x4000201400082800000000000000000000, 0x20000000000000000000004011fea40860100000000000000000000) :=
  ⟨k 4 6 2 5 12 0x72ad3c3cdd5b1dccf18dd976479e075eba833ad099a0f734c33a13a4a1765aa7d58e7d37cb7666741a9c11917098d2efb4dc9f0ddae87e5f217dca2f94b71acd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x4000201000082800000000000000000000, 0x20000000000000000000004011fee40860100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1891e67828b356d6e11a37c741976946f8a37567ab44f148de39b1765d5acd63d08535c8e746f49a0e11ba284c29c731cacd861550e14cf42607cd688d4213eef3958becc6a3bca9d1bf967cd3699c8f42ee4926a62b4a6ddf58b2bf2b192837b63b744cee4d67ca2ccf9a2c2d80c3499ccb59e8d92cab6a0e5dba13d68658bb2eaca84704dd699e0249d6cf7167c34cf86f04d6f24e35e273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x4000201000082020000000000000000000, 0x20000000000000000000004011fea00860900000000000000000000) :=
  ⟨k 4 6 2 5 12 0x79a0b251982facc16c660bc660bc3007499bd2f0065c0d67e4c878bad52ec5ab7c9f57a9d6e8c3e7346ccf68f74e69168cccae6ed70af460a3b6071cf20cf919d7925b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x4000201000182000000000000000000000, 0x20000000000000000000004011fea00860920000000000000000000) :=
  ⟨k 4 7 3 5 12 0x10c372ab4b5396b3717d98d926106a5737a3386997e966e641b7c994fa98cf5209514f5e596036c92b3498f9536f975af95996559cd367acca6d8a51286456ea2ff53eb0ce0896c93055cd7c95e273e5f26a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x4000201000086000000000000000000000, 0x20000000000000000000004011fea00960920000000000000000000) :=
  ⟨k 4 7 3 5 12 0x9b68f045a0746bed1e40f6997328e9cd8182d4097ed31da8059f8fd33dc4fa10b19126e331011e5a25c077328ecde959ad4e7a3436b912bea655d249bb0dca8e6cb8c205495cde838516403676bd48dd36b93d1eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x4000201000082000000000000000000000, 0x20000000000000000000004011fea00964920000000000000000000) :=
  ⟨k 4 7 5 4 11 0x14ad0a3ab42add4c14d1181f668cd419b2c60941a365ac2c8d20b7c998f52e4f66b2da18f75c62380b4f3394b2ecab32f806374c01662911b90b9eb304c013c36d05e393862f3db95d02a5c9e2bb07b67cfa8c7cbd962e6bab15050d7823cdb4752167e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x1040002010000a0008000000000000000000, 0x20000000000000000000004011fe200842100000000000000000000) :=
  ⟨k 4 6 2 5 12 0x4b43b8e741330f9a1cf0bba98c47d949b5515f66e84f6fdb2fadcd863e16455cd623516cb49b34f4dd6dfec90bf5988c4b7522fbb72bb6c36735cd1a9d5f4122fe584dd649aa759a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0xc0002010000a0008000000000000000000, 0x20000000000000000001004011fe200842100000000000000000000) :=
  ⟨k 4 7 3 5 15 0x223d9eb96679c67bbc00e03029491e21f29d69b3528ae6badaeb42801a6dd691eab769a0d46735e2e3688d755a15cd9d133e64dd33f9b02bab23ba0d9bf2b0db6415ccdd6fb49bc6925f8216992eb34f9fad4be09f960b7d6df2d96535a9039956eb1c0e0a7f21ce6be54be09b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x40002010000a0008000000000000000000, 0x20000000000000000001084011fe200842100000000000000000000) :=
  ⟨k 4 7 3 4 13 0x173486b755b17f8d5a25b2d22f6504cab21a5790402a44c581792d038d3755af89feae2575c86a551704f96c969cf7371872c5a702f54ee4cb9a67b6099f311a7cd62779cdafe66937c8d95f82ae284a6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x4000201020080008000000000000000000, 0x20000000000000000000004011fe200862100000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2939467878f579c78a559a5782303ead34ad665965794933af22b11badc54d863ba7192f4a8a44cd5bd9f26e32ae6b9cc5e835c3a98c464dd79b15f82ac69f27c98b71b9cd13c62bbf326cd102af9215cc6e3a534982a32d4b3e68a2c575ca8fcf2220d527cf597fda2c68392a11bacdc6336288781badfc8ab1a2f34e689951353⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x4000201000080028000000000000000000, 0x20000000000000000000004011fe220862100000000000000000000) :=
  ⟨k 4 7 3 4 11 0xe4e3743ed75521adccbec99ee4c1b3c86b792da056e9b608dda21cf9ac52c139b0c92e144facdc735d8d7027829f3ea467693284ca4b9da53629eb38da24a3ecc9f0dfa6a002eac5681e53487acdc79b7af3e18e09bad33b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x4000201004080008000000000000000000, 0x20000000000000000000004011fe220862120000000000000000000) :=
  ⟨k 4 6 3 4 11 0xb2895ae1ccd26e343eec594db8f9f7d67891335b64a305a4036e0d6ef4c11e8d80659cd1661b72f4af59b8ed6cf5c9b2b3fc4578aeb7ea12e09aa756d9e25c568bab4cb324d6a58251f1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x4000201000084008000000000000000000, 0x20000000000000000000004011fe224862120000000000000000000) :=
  ⟨k 4 7 4 5 12 0xd68ad66f05d4bbdb49158af94d4b0da63b2629f2f5b96b330dd5204e4c149a55cd69c5e6436d817db8d6c4ac168b3807b60bb929bf127352e73a4d9b37a0f6695fb366f41e8ca6e3d66736e8b4e45535b74c2b858afadd6b668770bd06bcc86f97d5a6794d6e9343335a0d4bf1badf4c1139eb7d5a9cd5a437190df2f8b65d10fbb50c6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x4000201000080008000000000000000000, 0x20000000000000000000004011fe224866120000000000000000000) :=
  ⟨k 4 6 3 4 14 0xc94db4792e43ce4c805b24c1573582c13867a60b8b3d4a7364a278bd6db24ace6f9386a5d0d3191349bbc5e60d9bc6863f18ab830a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x2004000a01000080000400000000000000000, 0x20000000000000000000004011fe200842108000000000000000000) :=
  ⟨k 4 7 2 5 12 0x146e6588470dfa6c50e695734d56c373e6d3ace8376225fa037f4890b3526d95a6f042738270af475b87f5a31cd71b4c6f5355dbe09b666b427135527caa6dc05bd42374c0167aab444a362b162568cdd2a36fc003680a3374ad3d1c29f775b34d5acdc771672a05f99af440e32db72b4e60b50e1cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x2004000201800080000400000000000000000, 0x20000000000000000000004019fe200842108000000000000000000) :=
  ⟨k 4 5 3 4 10 0x1d95a29a0b6c9853b53a9a4aab305a14e39bcdfced3320e779518261b9932ae8b16a0ba73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x2004000201020080000400000000000000000, 0x20000000000000000000004019fea00842108000000000000000000) :=
  ⟨k 4 7 3 4 11 0x29f7167a4b335fcd8ad1231f45d9e8e060b402330e1b558234f9956099e034795e8db6057fce88ab6f0344c336982c6d620a6a9cacf9dcd8a19f1b4062cec99cd35a4bd7a0ccbf4f937881b2b580e39e2adfe9aac586e83da64a65873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x2004000201000080000400000000000000000, 0x20000000000000000000004019fea20842108000000000000000000) :=
  ⟨k 4 7 2 5 15 0xf9b994e40ecbca72b93e53d795233f49cd4667360fd92a6561c92c522963e398a64bacea33167b5e3a786ec786d33f69f24dbfa459c960a548cd47f37e69adebd6b2bf9b64c29fcd3261c75a34a20b735a3c467d788d86724c868f05b9adebca919ed3e6873e182dd38882eeb4062dc14682374b8d0c9d5a3362fd2534a8f924d128c9262ceb39a6c14a973659792c7307326d39ad3983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0xc000201002080000400000000000000000, 0x20000000000000000020004011fe200842108000000000000000000) :=
  ⟨k 4 6 2 4 10 0x26a9a9ea2349a79623ce1715daa62ab9e0e8691392cd6c0f2c3ef18e8119e3f34884b60764c1dce1c0aabf2e93d404ab698739a62c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x2c000201000080000400000000000000000, 0x20000000000000000020004011fe202842108000000000000000000) :=
  ⟨k 4 6 2 4 13 0x72740a3706f7ccf21b7ebe178e60e48b341be8d46a136671793618f360987aa9ae2b75a0dd96daff068e33958662311b379d5e64baa353⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0xc200201000080000400000000000000000, 0x20000000000000000020204011fe202842108000000000000000000) :=
  ⟨k 4 5 2 4 7 0x59bd7e1f86872390c9ac672bb5b5c86c565f25b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x2000000c000201000080000400000000000000000, 0x20000000000000000020206011fe202842108000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1f34cf9da8ce681cc546fd5f67aa1823f533da9c90f764f460e6ebdae3e729ea8608e52ac93da9f93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0xc000201000080002400000000000000000, 0x20000000000000200020206011fe202842108000000000000000000) :=
  ⟨k 4 7 3 4 14 0x59aedd092a0364baa4aa37ec9124b56795e67af93c890325b27e7760be0fcb0db97f96b3160a75cbc9073baea8d76f47c1b17c962cd61b3c1b37883e20ce69f0940fbc4778acf2b79be5956ab5c9d41cc5244d46ed3b704b84492da9dcec10254d5349a7dcab5982d64864b9c31669f32ae69f829a47d51cd81f965073070b872264b64f51b836a783b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0xc000201000080000400000000000000000, 0x20000000000000200020206011fe20284210a000000000000000000) :=
  ⟨k 4 5 4 4 10 0x2be8578e796075469136bb9ca6396cdd9da72bc9864b684940d669f059a355e1bc9073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x4000201004080000400000000000000000, 0x20000000000000000020084011fe200842108000000000000000000) :=
  ⟨k 4 5 3 3 9 0x18cd750cdebc4b2f44a5e848e6acd522763f967360664⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x4000201000080000400000000000000000, 0x20000000000000000020084011fe204842108000000000000000000) :=
  ⟨k 4 7 4 5 13 0xea1c0187f9a6b707ace32addb3e3cb811913baa57443bb754bf83aab711b567b44eedfc6d006b530e71340fb4aae69fcd0dadce86877f2756e7c3a1a34422577956f97f940a2dd7d2a44e70ec8ab92ed225e9da703438646a754c66cd772730b307064d7037cb8ba9a870e7d786d6a2012ed6e67ab1dae4e18230db1df2956cd2b30e792730da9c1bee5787242d1453266f9f20e3332accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x4000601000080000000000000000000000, 0x20000000000000000000004011fe200842108400000000000000000) :=
  ⟨k 4 4 3 4 6 0x16b5c90405b54d151b399ad2b4222cde1ce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x4000201400080000000000000000000000, 0x20000000000000000000004015fe200842108400000000000000000) :=
  ⟨k 4 6 3 4 9 0x79acc39acdf72e35a93e8b39a87361549e1cf550ea9eee09b34ac16872078ccbbcde48b0a614799253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x4004000201000080000000000000000000000, 0x20000000000000000000004015fe600842108400000000000000000) :=
  ⟨k 4 3 2 5 5 0x9db91ad3296b7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x4000201000480000000000000000000000, 0x20000000000000000040004015fe600842108400000000000000000) :=
  ⟨k 4 6 3 5 10 0x65a7dca91be64af92c1683a3a232d09caacd39b337a0dfb8337bbca419a934215694d6b32c5e9a23e5a744e7c7660ce01cd2a61ead54a5342783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x4000201000080000000000000000000000, 0x20000000000000000040004015fe600c42108400000000000000000) :=
  ⟨k 4 7 4 5 13 0x167c80e6457d46e151366ba302b8b6394dbafc99af45e8e72b535c39d2e9d808c0687741f579b4a92886bb7d1fa4f68f347243615250950665da748f8600d068edc5869441c91e7a35a32d6175f75ee7a72abee83736791ba5c3b2c9365b4db336769b466ebcb6499569d099f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x4010000a01000884000000000000000000000, 0x20000000000000000000040001fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x3cfd113171d2d26e077aba699d540077a11fd3163b44e44d56da274180c0b75b5f212e80078af582dbeff5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x4010001a01000084000000000000000000000, 0x20000000000000000000040001fe000800000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x12f6af9bcf84b6fbe05664b4cf33791b0d45ba2d7034f9a8cb294da55b1cd440f92a93ee62a9e280fbdb76074cd53e3ada94f0656098613bf08b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x4010000a01000086000000000000000000000, 0x20000000000000000000040011fe000800000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1b344f056b428240dbe1b789ac7e2a5356f8b83f62b1d2312c86f863d28e3499b92d60b69bb8cab2bc58e3ad7e713528b583edcf9ea5c8d9df1476aa019bdc95cf440e269a5ebd37f135ea6cfb4ddc704fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x4010000a01000084000000000000000000000, 0x20000000000000000000040011fe000802000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x12d5e2d4de6b7c78b936198a729d8334c36bb5060b5798bb1a05a526b4558a7def5ebb8df9dad2a8678dc824f944fcbcc25a7c8e655358c7483b83bd202dbee596673ce3baac1cf99580c959bc323bda90ecad86a8fc685c0d911dfc81ba451dfc98b55a850376a6b0c93302ea9f903e8aec889bed1adae1f32ba5bfdc4ba8c1619e5f8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x10000a010000c4000000000000000000000, 0x20000000000000000040040001fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2d7aa4e1b6d9b0d93913d4c9c59dcdaa6269fae75913f173b5689bb32ab0a76b44eacc646bcd103dc66a795667dcd559397a7b355814f1f1795f8d0291a048721eadf7423fbd7022662305b959789b865a98f41a97a5a2be40b66ee3cb450235a24c2d8ce252d33e721b55afd30dbcc66795ef05bd325b0414c46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x50000a01000084000000000000000000000, 0x20000000000000000040040001fe000040000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x55f4f2acdc68538e4ed05ab415e6b29a15cb303cbc392598cd453210e14feb39b27acceb54facf1614c5997aa4ce8b9793e62e06f594d074493f491e83065597aac178647394e1fce839b8c2691384290d3e1e4e949e990dcad0619d5b1870d982d439b0f274a46c7a7aa8786dbf16db70fe8781e5635b62e468a60995e500b09a7494f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x90000a01400084000000000000000000000, 0x20000000000000000040440001fe000040000000000000000000000) :=
  ⟨k 4 4 2 3 8 0xeb6de494ee1d7c7ca15c0b17ea53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x10000a01400084800000000000000000000, 0x20000000000000000040c40001fe000040000000000000000000000) :=
  ⟨k 4 4 2 3 5 0x49a5bf8ca1db6d576375e54add49b80deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x10000a01400084000000000000000000000, 0x20000000000000000040c40001fe000040800000000000000000000) :=
  ⟨k 4 7 3 5 14 0x296dbc4f5c5255f520a6bcb62ed4a795a6d89bccf2bb70399ed63f17635b59967b64b174cf52274a71ce46a4dc8ee34cedb78bad924c5a2a493646935c614f82d386f93de9369bb8d478cdd54b8b96c73f3b2abef10cfdef706923dbd319af49975ca266cae323d9a49be33a99b16bb529c9334ca50b1248d5e0a5c61765de614e49dcd5e1a71b9560a6fc82c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x411000a01000084000000000000000000000, 0x20000000000000000040440001fe400040000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x5add4c1eb3317a9e1b6d23d0f2ca534b39bc9cbceb7a8eb5ae2f93c7ad1d7337ae4053⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x410000a01000084000000000000000000000, 0x20000000000000000040450001fe400040000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xe6c67810d9e751798b10b850e3a8128766137f9c8d22e25e62cd2fa6a570224c9ef3791859a349b4b4e6917c4fc42c87b3dcab32916993ae2ca6bf3d2d95eb94d7e605a4dc8f8b34705fa626cf7e27e69791d5a2dff415c58bc50f5bedd3cf6dff48b7676fd250e5f3c8db4d722f316633b4ebd7948b355688b65d3fa9f166b5efb074ef3783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x10000a01000084000000000000000000000, 0x20000000000000000044440001fe400040000000000000000000000) :=
  ⟨k 4 5 3 5 7 0x3daf37970b72af4ce99ad3dadc126fcf93c246a8f158feca5147959576bbef0dbbaf515614f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x4010000a010000c0000004000000000000000, 0x20000000000000000000040001fe000004000000000000000000000) :=
  ⟨k 4 6 2 4 12 0xcde70f39aa7a4c3953ef54a9b5c8f83168ec827544ce5717f542ae6c69aacd86fcf769375a63fedae6331ee9f301c0dddb83bcc17dae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x10000a010000c0000004000000000000000, 0x20000000000000000040040001fe000004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x146ede4c72417c4a8c3aafdaddddb8edbad63dbc36ab36c95635a1dd09d9d730c9576c08e68f9c3aaecce69d4d511264e57bdadd3b5d780d3af4b8268a27aac19caf5f3573debf2b6d3641732cdd75189e76926b9eedddb8361a96bcee6cd3055e7c65826b961baa8d3a7e15375bb5a96eb76f93bad6014c798b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x10100a010000c0000000000000000000000, 0x20000000000000000000040001fe000004000004000000000000000) :=
  ⟨k 4 7 2 4 14 0x2ed2659328d69938cccdaa4779e68b9c49c34199a58bb2ff9aa6b4f1e3dd9cd3d491c6b31e2ddaa64ac20b809e6e973c17863b3c19a42864f275af7e5192a9e6d73c17421de02c9ed6eb40ec349bdd305a64f126d3b45ba44e3b3de277807a764f03a2b64c6b6367d51200dd9bad19ab780e79833d2c9692d5a7620f864792f313b27c828a58c778fd4ed78007e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x110000a010000c0000000000000000000000, 0x20000000000000000000041001fe000004000004000000000000000) :=
  ⟨k 4 7 2 5 14 0x6c857209b41bbf14b0be857d25bfd2a344c9a8d7add646e1a691f9996786236c857454db93719833aa29642d6f9c8e2b5792ffd6b5fcce2c2988d69a6d6da039a5db5dc029787d2ce33c2e59ead56bd5d31265ae3759196787cc11cf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x4010000a010000c0000100000000000000000, 0x20000000000000000001041001fe000004000004000000000000000) :=
  ⟨k 4 6 2 4 10 0x3426ed61374b09a27b3dbad97051395e1ac1913d93d2ed68beb3c191ade0d8b35a0b4478e911ed1b260ccb25915d966eb66b6bbe536bc1e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x10000a010000c0000100000000000000000, 0x20000000000000000041041001fe000004000004000000000000000) :=
  ⟨k 4 7 3 5 12 0x108f7e5aaf64e3da6ab0c0f3827737abbb72ad61d71bb66c87ceb98675dbcf7826e9726a59676f0526e67b01bae1e8269a0ae015ebc669982f05cf3118289c5fa67f7260dd70fa435bddae4c3a6d82550d6c199ed83c794b4cfa5a6d821ad06767b6bb266b4b307f508f812f7069b76bf182a936d5afeaa9853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x10000a010000c0000000000000000000000, 0x20000000000000000001041001fe000004000104000000000000000) :=
  ⟨k 4 5 2 4 8 0x9cb1d04706baeb64efcb266b6a9ed7c9048f6137161d93d2f1aaf335cbed7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x10000a01400080000004000000000000000, 0x20000000000000000000040001fe000044000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x2eddbdd44a4b31a0cb1ca64f25ab4b40aee348795e0d93f0057b198db29439a44dbd296bb7a51f98806769dbd284342e52432b17142f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x10000a01400080000000000000000000000, 0x20000000000000000000040001fe000044000004000000000000000) :=
  ⟨k 4 7 3 5 14 0x36704a81e0867b71af7b8d127f4a9c1636ca510b75124449cad8db29442c19d6d3e2d2297b73cbe04a3d6889309b875db97a53319ed6e216435a78826788607b0bb42bd9d4a56affcc16239e72926fd89499f82100dc6c16011ad35e7297e79f59f3c88a7893d4b2d6e7e7bd7c987559984f7814c1c044ee6ad66325ab4bcc4a4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x50000a01000080000000000000000000000, 0x20000000000000000000040001fe400044000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1a6196bf554e4f5521ca4ce247a7e0b3354a0d764b29b245356a4f126e365a1493f2f31eaae64b41a15cb20cd69e2e01670aadd48d9da5f8436dac78a3a4a7a5b8dcbfc69931620d21937495292be570b55a5ad37ad53f5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x4010000a01000480000000000000000000000, 0x20000000000000000000440001fe400044000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x3f2d98cede05c56b95ae03ecb6d71b6d52db6a9e94c49ced03a8dcbc0f8acc6195224ade47e806e956ab7dd75e92302e2b5c91f3dc9529d9ccd26e945a6035c91f1cc569ba91f544dd8016fcf4b6c971d4c94cda6ede09c1cf38534f7239e54ae52801a6d52db34dd29e5ef0c8ecc66986065373db9795feb894eebba5e02cdbe7e32d7188dc6df758b31ef1c8b4deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x10000a01000480000000000000000000000, 0x20000000000000000040440001fe400044000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xca95ecf3de0146dd7def3a6fcfc9def507b4d69a47b9debc18b34c9d753e45be377a60cd86c9e7b55bb9019e2aa8b79273deebadcde99adc2fbc7bcf2604bc962c3a6a5f64a8fc3cc1e8419420edb4d1ad9e54616c8bb5ea9e60b59d2d0b19e6597be0f3a614cb2e90c9141696a46ccb3f4a9567a46318ef901b89725a664946c9782d19e7062cf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x10000a01000080000000000000000000000, 0x20000000000000000000440001fe400444000000000000000000000) :=
  ⟨k 4 5 4 4 6 0x12bb5637eb29a24ed6c720f6da24e69aad63d6b81393⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x140000a01400080000000000000000000000, 0x20000000000000000000140001fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x10973ef6816e37f3bdce86b12d689bbeb6d768b729f5f0912ccf771d12f146b9971f56695ae8bfcd261905c90e954683825c24152226291afa0e2812e47998381ee332e95584362b31f0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x100004a01400080000000000000000000000, 0x20000000000000000000540001fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x49a6788d519824c2c7803582996059251329a38e408c784562dd30c043590d36a1d096ff91b1588c7d914a3310588d102b69d92e2d484257319e4cf7ef034294b80a32ad152b95ea913fb2294783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x100000a01400080000000000000000000000, 0x20000000000000000000540041fe000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x4a8de41d1bc4b5a84b736da51db8d64b4e11ae8be56bf99096bf98e5dbf6cf426d7633db5d742aee557bb28a67b598e7b262894ee3ae9b3d8d625b2d8ced771daa1af01575623d573e2b3257aedbae434a7198a13c0de3c1895cabc1f289c6b31df77ab5225b839ae350f25e060d56fcc56903a621d89b14f13a1cae7542381aa79da94c4f6dadb489c532ae17a1cdf1e0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x40000a01400080100000000000000000000, 0x20000000000000000001140001fe000000000000000000000000000) :=
  ⟨k 4 7 2 4 12 0xb5eb17065d649bbceb6ede69626a4d9494cf69547316db03de6dcdd52e7440cec76b71f90f40de55cec4c4793769169776025b652f100c22663804d9cb133e6a5e4d8af03487006218672bd57f710e5c0df4ab70e31302ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x40000a01400094000000000000000000000, 0x20000000000000000001140001fe000000100000000000000000000) :=
  ⟨k 4 3 2 3 6 0xa579d29f798⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x40001a01400084000000000000000000000, 0x20000000000000000001140001fe000010100000000000000000000) :=
  ⟨k 4 6 2 4 12 0xd9a698a20f00395d9982a31546f891eeebb57ad9da9d77a43a542c773a039591ee143e0abee36ed835b21dd8f559b1753456dc6ec775e256a736c768b6e37232a11e3fcda955b7da41a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x40000a01400084000000000000000000000, 0x20000000000000000001140011fe000010100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x45a69a07cc1616db3b8c95aa825bb94d0f2f21ee5f551cc542b21ee47c531ac735199ef517d8dd45b6cc82d703489986c96aa98612619a11cb182d7ad2b82ed416c1797fad122ab1aa58a52c402dc6693e1a44b43bd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x40000a01400080000000000000000000000, 0x20000000000000000001140001fe000004100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x13209dad28c93e5b799b05c2a0bfab3ec67c6c5b53923d39f1e0ff294c29a2d71a25b0deac2689c48c60cd699a5c896c1f00864b69699edbe86ac25a6306605ce5152b2cd9fc2536371db748bad18cd307aa44b7ae4b6489f0db771daaa4886344bb1dfd78372f25a13639d24e80b44ba53cac29830e0f78a3dda3d8ebe0dc1638198c16ad128f6ccef5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x8010a01400080000000000000000000000, 0x20000000000000000001540001fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x428443569da40b85493214e32f5b4c0b06c36520dc57aa5ad3024a6bb5cfc193b5ecfc90ae74fe680e06aa740af15caef2ceb45503a1709a7ee3f29da01f795bb33d8334670af7865cef7a0dc876bdea4c67e60b94ed29bab00bfce0ef3b25cab818a54b32d18389f6380dd49e0d52c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x20010a01400080000000000000000000000, 0x200000000000000000015c0001fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x994ced697e4de1d4d2a7a8e01d28aa07b1b5a16793c82e7efbb487237fb9002f6b72cf3b424b802e32adc8e87a500c6b09afb7681b75795be1fe150007ad76ed0840e15ef4ce0f6695749f6148372e2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x10a01400080000000000000000000000, 0x200000000000000000017c0001fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x55d48d68c14997235288c34a90d62bf91ad2b8491c1210332c564fe597c042c4b3ca37da7ab884b9e8bc9ab5e49e785217c2669906f5279924bf3da60cf26c92fb052901bed206ea6474f1d0a4592b3a51215771aacf698a7ce0cd4b9da4909a4cd5bb8b1c793263592519bae0e07824badb2d2990d9381182473e0daa9af794a685bd0536571be5dc95ba962b6c7f0332cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x80004a01400080000000000000000000000, 0x20000000000000000001540101fe000000000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x35295de6e264c47b3c53d298962aa44deebd6576db73a0a40eb3033214c38140cdc79360f890d32240a7336f8744db03f97de6f94e57c60cd2998c269262b09b14accf28449adff9197eb55bfd450d6a592db399e2206a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x8004a01400080000000000000000000000, 0x20000000000000000001d40101fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x725d72bfccd337cc946f12265d439ccef883857befbd02a705ced99aa4dc68d3d643fda892e4a1ae3bdad7af06ca0c20a5cc1da8c49a65c90d293c26ac2549f33ebe0e541b90e4905251acd0621c46e0e06f5b8d66c91c6c0d8ee3590c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x2004a01400080000000000000000000000, 0x20000000000000000001dc0101fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x1edacfc7732071d58ba9e0c71e22354f7ad470a0517c93444ba125214c319769c4a9810d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x4a01400080000000000000000000000, 0x20000000000000000001de0101fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1c9fbee3e870211bf7a93e50b218a7d48715d650f52119a53254028aadb27b271c16420e6bf79a4aba4d33f69688382e32642188d6b19b0714927c0a2bb488b2c3c8d8bc825f652a232a633644558feb11a479520a5e1f44f0df0914e31af530b6b915c1f6921a170b8d37b3fc299709f054c86f3714a765d93bab8ccbf0834da65e374823c1bd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0xa01400084000000000000000000000, 0x20000000000000000001540141fe000000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x21695f034af2277350f0358bdadb665589673616912b25cec29339b6bd524e09f9acd7385343e64e6bf30a2ac14afc1c0cd70ff0795bbdda873b5a182a8dd6caddee26ed61caced3ed0cc0c39ad72ae4630a62319bede0a4fcbb35433791b85acb377f0cb8ca8c643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0xa01400080000000000000000000000, 0x20000000000000000001540141fe000004000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x55f406cd45b87b7a33e0d16adfb59cd4dbe354973b49511e018c0e49b216ef6d420670389a15c920ce2bb18a541d374bad0a79344f0491352ed39dd0398c83b1781d6b21a568cd1476929ec13fa81985254937cbed052322ea93190dc698b5300ce55b3f94a6b5b8dc0630a6235a6cb6cea5ed4abc2d06752cd22655e052e14526303a910e54c68335c982188c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x4400001a01000080000000000000000000000, 0x20000000000000000000140001fe400000000000000000000000000) :=
  ⟨k 4 6 4 5 11 0x4ddabcc6ade693a16615b65cb2c9891a58de26c6413117559974a758a07074f32051cbbbee37ccda30e09934b0add274d6b866c933ce8ca559f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x400001a01000084000000000000000000000, 0x20000000000000000040140001fe400000000000000000000000000) :=
  ⟨k 4 7 5 5 14 0xeb42bf5e59162f04b24f2c9de9a2892f316725ebadecaf5c5825c8df562fab01af5cf99ed3a714e1dae141624d0afd5d294dd2c4b82d0777d22e4e339cb30af5568a2de46dc7d79c4d0bf484b6e6ab6afb8d6305eae7cdcbe4a872c63d771a2cc9225b41651d46d6735eb873d1e642ba2d7a780ae2c0ccf34a08c5f578335abdcab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x400001a01000480000000000000000000000, 0x20000000000000000040140001fe400004000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x74b9fa35261f8afa27315d4b534cc4fbdb4d36f40ccebc545a0dd4885c3247b5aed738ad23f8b66e1e7a7673ceaf0694⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x400005a01000080000000000000000000000, 0x20000000000000000040140001fe400404000000000000000000000) :=
  ⟨k 4 6 4 4 10 0xacb1f2314e999d43e37ae396934e905b2706b5a4dda72f6bdd3ded3a01be569419063bb5b97a58965356a6bed1666ba2ddaec66aa126d5369cbe50e0520b2a22d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x400001a01000080000000000000000000000, 0x20000000000000000040140041fe400404000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x7362bf314b8ad3ace6c8eebb59a0f529003549d0db6d29d3a5f499372d8b2555ba7c2ff16b5e967bdb65af97f849cd648967c313dedb2d3d2dcbe5d3e9e3cc19bed2a457c00774dcff174b72ce83b62b92e960b76b73c00d6f4e56dbb4b3cde8e59d0a6a2db2c4b35ccc8b272ce90cd79c2a14305b92bf16985f6bd7675ed358e8dd7d0bbdb35ec4331668348fb2ebc96c90b5a6e5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x500000a01000080000000000000000000000, 0x20000000000000000000140011fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x175df29da1cd26ad60a47b251a4d72e8b6c8869625c4d32ee11d3c38b5da48f64a3867e923d4d6db07a932143f4e9f59b3fe4613c550b0af99baa2c33eae1be5a6bdf0cc48e6dd7f1b10c0d78a85f8cd49b8f0fb75fd6b5fd5c30848e32ab799a1f14c59925d7282990dea1223c8697a350fea91b90d6a245873248b755bd78930d3681073b5620d6e590d26eb46b14cc90dc96f5e24e4ce99b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x400004a01000080100000000000000000000, 0x20000000000000000001140011fe400000000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xb8ead29cd687391e4a923f06a33e513cf9a5b0eb38598f556b0c83c8697ca54a5c560b47ba09649333e7a5aa50b3ada69f7d4c3301d65eb9a957b9a47e8f0410339db679d28fd284620886c4f582d46f0cd5d2c96e9c848ecbba780d3e70c326e4f4c1fa039acdb5f9f781e0d1ee74e952e015743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x400000a010000c0100000000000000000000, 0x20000000000000000001140051fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd6e91ad1666b7498b9b35dba05bd2df39d1b3866796074fc53ca6b4d1e7db64fc399b35e1855d0fd44f0f6318245b831b6dc6d2e68e3bda4dc067cdb3a7fe740f75f87cd81936cc7769ae4258e683e7ea3cee360b4d8a4e46cb43982db2fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x400000a01000080500000000000000000000, 0x20000000000000000001140051fe400040000000000000000000000) :=
  ⟨k 4 6 2 4 9 0xe6e57500b4c7e9eacaf43c5207de6bc31c7d923e96a332cc850e4debf5308c720ad93f566b44b26694⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x400000a01000080140000000000000000000, 0x20000000000000000001140051fe400040400000000000000000000) :=
  ⟨k 4 5 3 5 8 0x15b81d24c12465cf83ea1f324d83665346691e9b50f6e1331bf8cdea66cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x400000a01000084100000000000000000000, 0x20000000000000000001140051fe400040440000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2a526c1ec4f4a30c37a07992c57d02ce32c791e3344bbf752f574b15b95e98fdeb6c8e86496e25330537a86188f723d66cff249366993e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x400000a01000080100000000000000000000, 0x20000000000000000001140051fe400044440000000000000000000) :=
  ⟨k 4 7 5 5 11 0x1a692c1cd98cd839b714917d58a68ee0f2879577aff19cd69e91f35ce09523dd98c621b3b48b68c9569e773d5afa4f5930f9d334c9ab93bdadc3262a958cf646774c953c045930f6d1dc677cafb25451a65f76c826645e8cb9e476011eb9c02cf17d5c1f3ea1e6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x400100a01000082000000000000000000000, 0x20000000000000000001140011fe400000100000000000000000000) :=
  ⟨k 4 7 4 5 13 0x1d98213eb3845ad66c121c06e8f01938fcadfb9389bd54a9908eda6dd7b1ed0e056ed46e1f43919796d64b5487a53523ac92e04bc48d805dc16a16d34660b5299260809de3f2f0a7734d90332c528de08e752c1b162350feac5a67ed08dda43faad76e9daef932ef36e5f250f36723248906429992438d33ed609d5696ca696bcf9f9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x400100a010008a0000000000000000000000, 0x20000000000000000001140011fe400002100000000000000000000) :=
  ⟨k 4 4 2 3 6 0x6526f8ab48230d0f1575b435263c280c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x400100a01000884000000000000000000000, 0x20000000000000000001140011fe400022100000000000000000000) :=
  ⟨k 4 4 2 4 5 0x10d13cf92a847c267a4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x400100a01000880000000000000000000000, 0x20000000000000000001140011fe400026100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3f35943edf594380dc1906155b2da625615925b314e669b391bd9eacf877b0c1eae1fcef6043827993ca1fd514d0e737071943c86b95a790af51f09982d32704f6803d5a6f3cbfec3719acb6c7d5bb389b60f99582db2e0c5a73344737786e7c2182db230dcb3da5c43cf68968739b83125c74f88b7ab3268ccb33dd132e8b50635bb50ce8904f41a3375ca5ad8ff96956ba664c127571f90e3b27a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x400100a010100a0000000000000000000000, 0x20000000000000000001140011fe400802100000000000000000000) :=
  ⟨k 4 5 2 5 7 0x2b24dd86f8ccf8cf9caf2d39dbb5d86d5197a32512413⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x400100a01010084000000000000000000000, 0x20000000000000000001140011fe400822100000000000000000000) :=
  ⟨k 4 6 2 5 10 0x8ce9d994b60824e09f21991b6deda8ce06690a70405acd839b78cf1621d03d51162fd8ee4b958938231643412dde17a5b4b50743a5a24ea98683438222d942f667e5e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x400100a01010080000000000000000000000, 0x20000000000000000001140011fe400826100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x690af03e6c87da75ad3f9a4df4877f8dd573ccd97ab47bc00b4735c62473e69c8d15b232500e75a47325257e7b2c6b940030af684b60ef94c83bec9c1741b05e39b96636cbe549f47036bb9b8187bb15f1923c88b5a03a2e5c36824c33a0740243cf55004eb8192d34f0e47ab75cebcbd1a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x2400100a01000080000000000000000000000, 0x20000000000000000001140011fe410802100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x6672fad79de7cfa9b2a5f0ffd7c3307e9ea52f059cd46e2b669e0dad1a27962f19b67d51990d2262ccb74c3775b53619f27abc19ed1eeed3e07dfa919b2c3293d5cd3f5007dfab6b39a8dc940b32dcb153efd5c9a4916658ad04a93f490f6b9a093⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x400100a01000080000000000000000000000, 0x20000000000000000021140011fe410802100000000000000000000) :=
  ⟨k 4 7 3 4 11 0xd60e14248dd28eb493eecdac53e4ebc5b8ddaccbda32e27cf685f8cce3a449d9dd6fd3d475a321eddfc2ff232cf3e7d4f00a191d6cb73f3256612c942f65b1dc29993ab82ed4d6b3a259e4f9a33ace89f59d82e7cf6b256ee17fa40691fcf9c8c2865d0dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x400004a01010080000000000000000000000, 0x20000000000000000001141011fe400000100000000000000000000) :=
  ⟨k 4 7 3 4 13 0x85b14558cd559a45bed126d36ab5a7262b0d725300b05b57fe0e5ff34c95ff19a7200b647e4144ac19f6d60994bc9476e8ec30f4b4cd9ec7f175e26c56a3c5f114f5e5e66d35d60a705a2d11b54f5a2daaf1c530d73d56ab61b640f4afb9aa6b2d798f1d26d5aba1e8d83e2b3cdad71b84e81567599073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x400004a01000080000000000000000000000, 0x20000000000000000001141011fe410000100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x74fad9f4cbf93a4b9a5019a542df3ed2a361a3385c6d561c048720b20cac1cb7ce33326ce66b6d3dd2807cb741011b05bd7a5da76699f0029576334daff069ccf6951e960a8cbae87706696e472eafb2983b0a1ca60e0c71ca99c79a5b91eb3e6994db4c4be03df40cb21ac7cd34e6921956001c66ebf9dd5db833ee397eae4e039c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x401000a01000090000000000000000000000, 0x20000000000000000001141051fe400000100000000000000000000) :=
  ⟨k 4 4 2 4 6 0x1e9ebceb96bf10685323d0b51a63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x401000a01000080000000000000000000000, 0x20000000000000000001141051fe400010100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x25f4c1e7cbada0d4723af4fefa342f924483da73bf540a66331b8a0b7a9d9c0df6f5e2495e966ae36e7a7c4262e440c47a94b583b1705bd6e48ce16042f260ecac414e0b14a96f5d660e8df9307724d0f9c10c679e1a9b699987ff8f4d6692bf0c3614e0e997e3b342d112422485eb85188947664bd867f381faa66182505f712bd2ed5cb32c6ba95a79ad94a1663eee43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x440000a01000080000000000000000000000, 0x20000000000000000001151051fe400000100000000000000000000) :=
  ⟨k 4 7 3 5 11 0x392e782ebc969579dd12f50aed7aa09b0d14e91654d3cc24d76677c96d1cc596e58160ccf20b608638530e325b29067567c72dd2ca87d39ed16c64c4b149f3d2c53a9623a5a785f2c853d27ad19f24168950df90babf05b01e99cd3e053b1b9c169128e63253aa09792debe840c6ba87ebeb275873d2f94f6b170429a5643768121ea374a656eced51b986e06f5c2d501472ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x400000a01000080000000000000000000000, 0x20000000000000000001551051fe400000100000000000000000000) :=
  ⟨k 4 7 4 5 13 0xd31414956eb48fc1b97fdbf87f1cb39a62cbb95acbfc916e78160cc52c0af465307a195e85cad374289bd5b8f46aa6e741cb9c3a764956b4e7695e14cc66962f6d8f20cee3396db5e885aaf49412050c78bd5e968cd1e52ee1431955cd8a3d7b8d236d7b798c655dcd2b54ff2f312d9ddbff18fea50f4f922b5d985381aed048f0a6d37af30f4c39996a906e43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x4000011a01000080000000000000000000000, 0x20000000000000000004140001fe400000000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x13752f8ee67a31ce99c6f5dc01ad5307fa097a14fefe1eb32d47992480d1be640396bb50ac7aadd2f3a39332cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x4000010a01000082000000000000000000000, 0x20000000000000000004140011fe400000000000000000000000000) :=
  ⟨k 4 7 2 4 10 0x1ca47ed7254be5307b93ae6bb54b6c89255c9a0daa6d34c8778b36cbb765ba4ea94d69a5704d66c32339485a56ab9d48ef16603e4b30bbc305275bad71b95f0d819576a3b4291cdd696fff995b8fb31cd265402414fe66b509cbc6a3d4b938f2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x4000010a01000880000000000000000000000, 0x20000000000000000004140011fe400002000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x1a913d41d5cd86fcbc3a2163972994f0d08588cd669d20d506c162309992679c13651281aa31600fd752698ebe503c8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x4000010a010000c0000000000000000000000, 0x20000000000000000004140011fe400802000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x9586ebb5fbc82ae73e7c6607de46fc10df4fba3bcde5598deb9c1956a5aa553239c9ad1bd8664fca38a4ff69372bc77fa937d52bc75ed704d53c7a2161370fe89301faba8d62c45548de2ca1c8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x4000010a01000080000000000000000000000, 0x20000000000000000004140011fe400842000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x394786505c46a3365a8b9da45d37e296090074fcc5478e250cf6be6dae297008cd56c30cba195750b94d0399233718d7298cc9d401709467f97ee4dcea09aa49bc26e8a9a1f8ce8cbc9aade841c59192a4666360980d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x200014a01000080000000000000000000000, 0x20000000000000000044140001fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x525462e092e541788d466e354b830841adc6a03482daef3324f070a30d99ed32e942dda3349801c67f6fb7d1997a59a5530731a111c5438032f4b7afd780f729b24b2fd6dabd37e05f57d33d05260019b97ab94c2e1575e92e2c60dec846f168588d7af15a78257379b73ed255e49b8d2ac2ba4bd78ab2d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x20014a01000080000000000000000000000, 0x20000000000000000046140001fe400000000000000000000000000) :=
  ⟨k 4 5 3 4 9 0xc9afc21ae3abd63dc660683cdbb6d1e7233ca65fbc0cd4d36cdf9c5d97d9baed9697e9ee22b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x14a01000080000000000000000000000, 0x20000000000000000046340001fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x857bd8fa1c952e952fb3e8b4f528aeb6b15d7f5ac966775ef94353ed7b6bd82f1405f363e066364c9d58e7ced52c7be642f0e5d731f0f23aa5f46c1e149cb9ef43ce4793532a4fd746851f9c8c19a662b55b03c1e88dba763a4ea35d383c5ae0d694c6e996a4d4b2ac92fdeb6a97a991daf71965d65efd503a8d7ad8b9a18d6683bca1e0d7e775d4385ea5159903bc35d2deb1e654e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x40010a01000084000000000000000000000, 0x20000000000000000044140041fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x84d6e6242e73573e9614f96d6e90c594d83cd6855d0c74b75d4bf1f67572fca78de2287366016d9262519851dbaf0c1af79a3351bdcb45b4ba5e4c5ba478aa475441d0e16d67459fa8d7c9b38d38c7bb7470a129a59d6cac4e4a8c53436562719a6a6a1dc98b512354b1752f32d3588a559f4a41853fae1433a5a325cbe0156bb7462d9f4b41f2d72c6a126cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x40010a01000080100000000000000000000, 0x20000000000000000044140041fe400004000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1575a6e4dfe79cd4bd849a35f22fef9c52e5361999d2c0b5552dcb25d08c8549c99d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x40010a01000080000000000000000000000, 0x20000000000000000044140041fe400004100000000000000000000) :=
  ⟨k 4 7 2 5 13 0x264eb9cde4d93d704e3297d29d351ae739bb789395d2dea09b6666e96190be79a2ad39564ed605b962cf26b120d5640d3a9314c51538b1aedb8f89333825cbc1f4a042cdcb54d05cb8c5307b9354e57cd3e6384599d343d7ebc7ddaa5ec8c64dd16fd9e09a059e966354e55d7198d43b863d4863952a72727f5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x10a01000080100000000000000000000, 0x20000000000000000044540041fe400000000000000000000000000) :=
  ⟨k 4 4 2 4 8 0x17956f75df80c2bcd6dd731d64eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x4000000010a01004080000000000000000000000, 0x20000000000000000044540041fe400000100000000000000000000) :=
  ⟨k 4 7 2 4 13 0xac8338a2af8ac15b234232dc1b15d97c973a2957c2befb6265c7eb7ce06f9b3eaf632f305c57c903f2df2af60ccc6db6dbb9dbd8aa14a4d336742b2e075350f3157f066558ad838a5418d8fe591a65099b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x400000010a01004080000000000000000000000, 0x20000000000000040044540041fe400000100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x4d7bd0fa18f1642d29b5462e16d96e335b158a629178f15818d37db7190763d0874f03b07e0c7c38fa0f14a4c19b33938b67aa61598c46a134d85bf5e0197d5d647b61fd08f4e374b808b7d4d361598ceb148a4930782425b6efb58d96f25d9a8d4260341a99a163839966cd9375def8a64a0618b6981831096db64e33b19476ebfa2282b51b2014eb019abb20196a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x10a01004080000000000000000000000, 0x20000000000000044044540041fe400000100000000000000000000) :=
  ⟨k 4 4 3 4 7 0x4ad9c1bc5328b7e1a5ba4480ddcb51ae3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x10a01000080000000000000000000000, 0x20000000000000000044540041fe404000100000000000000000000) :=
  ⟨k 4 7 4 5 15 0x628b7327af3dc468b0e982b6d25d92a26b75aca3225924ab9e6fcd4acbb0389d6e1d8fb231b2d80558535a7234e81344875d4bb55087d1c5996798511a74d4b69a77bf31671415ca95e24d99a324c36a582f164b1c0530ca930d65a9605926ebf6579baef409ce5d7ec8eb6571a97c42cdb3c42dd4f32dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x1a01000480000000000000000000000, 0x20000000000000000004140101fe400000000000000000000000000) :=
  ⟨k 4 7 5 5 12 0x74cafb7723bed78b718cf6174096e22bc11deb34c3f15c4f51b6d50741dbd449f1b64958919844d19c0d3551f540d22665956a5b6533b469c3fbd60dd9f5e4a537afc1951c6d90ab5125da8ad254acc1568ce3387d0e374096e34ab32c79c0d2a15f822b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x100a01000480000000000000000000000, 0x20000000000000000004140111fe400000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1e6d0357af6146b9675d26df42d558a7b7e968dbac14236ab21d9776fd27aea59d685b4dd3b25cbecc5186ede942beede9482d4815a2e7ede9432643d4ce8723ae33e5dc8064dda39b3d2c86ca2a7464e9244652114f6fb60578ae4f4f5f4b52c4b64a2d52cd34aa59d76bd93f279324f33c514e4fa9de38c49b948d8af75d71ccddae1327a5cabd63cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x40000a01000480000000000000000000000, 0x20000000000000000004141111fe400000000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x1d9d3dc3cd83d803056c2b092126e371bb517a0d4630c932a9b24b7da65e978b99bafe5fbc5660992d2cc6234c699416a48ab4eb8d56f07c5657e4c556b9adfae8ce14cb366f5825b2b4d949bbd6dfa40cdcb12dd2f7b94a54874f79b3b4c9ee444cab99b67c530b490d46f6cdb2e1b3a5bd5c6d2b6cdcd4bdebd9696c9b8fa96f4c40cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0xa01000480000000000000000000000, 0x20000000000000000004541111fe400000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x19dd7be4e0a479d657aa7a8569de57853acc51d1275ef24e91e75957d48cce6aa60bd23125aa553d495997c5b2d19a7492d52cb60b4649919fed12fbc13ed7a92b32d4b99b81d8a17306e3b7689bda50894c302e06d8e4cda7cb8adf48c60becd699909e43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x40080a01000084000000000000000000000, 0x20000000000000000004140101fe400400000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x15b0785a35d8f4498bc72400f5ef0a64b6440c2a0b35a8ac424f8b14b4d69b5582f40a2320705b258ff05dd0717638ce94e589a2db769a6cf6ab9d260aabb1ec28c62e2338cc1f5cf1f170b54bc0d82f8a07a369b49b1f99fce954699905c26b37c55cd574f41873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x40080a01000080000000000000000000000, 0x20000000000000000004140101fe400404000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x6c81f095268d1419c5ce57b8d073fcb9e8057802dca68dee534d576fc1aab435b933a6c99cc1f678ae4d9d5449b8d4a4b21ef118d3a70b15a2d120735e643dabecf078b30af06f1f02ce4ba3bda05a7ca78afb59867b6198dd3cad9eb9ca4962bb3089bed91b0dc9c24b8c2ce7404a9f634b4695a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x80a01000080000000000000000000000, 0x20000000000000000004540101fe400400000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x25249f6e145e6db5097b9d0b3652a33e4a26bf02867c0ecfaa90e674e3d79c536dabdb6a921d97c011968588d3bc494874c59856ca4922e2354995729e2cc992115782071577d3a15a75c56a170353d96977d3b939f8b166cb41cad367d2eb27422e49b5be4e692383f250f72456a5e1f5f93424c11d62b7c987f7e1d4d20614cd9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x80004a01010080000000000000000000000, 0x20000000000000000004140901fe400400000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x114e8dbb91ead6689b6ce0435daf9f2865933baf3b42b92d350a1b38e70932f2c2a13673da05f64cb0e6ccec69a92ffb374c19da85f20870a1789e6c8ac46c1e2384b852aa568452d320dc811155186cc29a534ce57d6fdaea53bde819a938f03a6de4f5933c69fb90d098a95d86c9c88658a8971ad86c9d08f5a96e3d699e9493f16a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x10000004a01010080000000000000000000000, 0x20000000000000000004940901fe400400000000000000000000000) :=
  ⟨k 4 6 3 4 11 0xecb675235a8d66a1f47d5658f557dbb3aac17e486aba30acd6d6aa866e4ed5c9bfdd9416a5bd096d90bc56c946b4e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x4a01010080000000000000000000000, 0x20000000000000000104940901fe400400000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x5ad43832859e99b6f4246bdcd6b1e84ecb92f36db839730cd1746f507b65efd0e5a8d4bd4d2c82668b64bdae6af0ccceb71be7cefa4d34cf25aade4296a3b5a093ad185643a55211d780913e876aa17be6486fce32140de942843a506e25a8faf92d7bd2b2fdfe946614b6cb9f8a45f0dd214d82ccbaa1a7ad92c494da6066a48b57bd67486a47b5cf0a62cdf699ea4259d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x1000a01010080000000000000000000000, 0x20000000000000000004140941fe400400000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x3648e293ae563d4bd4d6683f110d198a458c37c98f7252c1d2f077db07acde1778b2199623556807ac2ed77acfc10531daf7c9ceb8b46655a6d8015f8b92a79012e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0xa01010080000000000000000000000, 0x20000000000000000004150941fe400400000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1a920145af2981992199c10641eb31452c4b64a9e27a2a79132ad19828cd4629e258295665aa5cb0cc1f49a6c02390d83e92968cff2473a72c562b910526a44c1db7a96dcdb30cc2b65b07ace811aa3359b8caa32c876a74a58288d23db2e59d6d96572d4b11aab5590c2b718b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x14002000a01000080000000000000000000000, 0x20000000000000000004140901fe410400000000000000000000000) :=
  ⟨k 4 4 2 5 6 0x34d8572f73519aa8563cd46d96d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x404002000a01000080000000000000000000000, 0x20000000000000000104140901fe410400000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x70d4a18e99ee474d838d51a84723d7799e4169f4bda6b3733a478982472c0ee374e658b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x4002000a01000080000000000000000000000, 0x20000000000000004104140901fe410400000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x21207dcd16e8cda68e6aee6dc78e5806575abddb6abedb611d8a47999615a981bb465aad03a0ac95ef55f1d77250a61ed35c91550b382c0681e2cdbd285351994d32ef26dc597936e6b579ab3ecc0c6bbcb91688c1602f7ce4499977926fe9f1a2d774a3d6b354f618d759b59aa4c342b85a65c011ae5c46a337ae958f542cd3699426eb566426e4da7059d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x42000a01000084000000000000000000000, 0x20000000000000000044140901fe410400000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x1a269b55c0e546fa487a2e2d368dff4c981fadb765ccfe66d9b13f9ae36d9d2ed66cae755020be4de7ff6bdfe1450b66b34c3ec7c1e6963ec92b627c5e8ca3bf4340c1e8ddc959d93e778e573c67c956e6983c88a3627636840d62fdb6d9b167507f16ab9941e82a4a1651ba1ca9eb819d365d2eabb5b31a6a53a209ba7a0ec073⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x42000a01040080000000000000000000000, 0x20000000000000000044140901fe410404000000000000000000000) :=
  ⟨k 4 6 2 5 11 0xf6b25b9a9032bdca3b25c5379b5cd19ea7524b3587c5fe449944341aae058f26c923187159ed60c364b0e6746c831a6a035ac3467a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x42000a01000080000000000000000000000, 0x20000000000000000044140901fe450404000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x35a37e7752e091bea813541cec6a35cbfe439a58160d5751b992ae05a06b7260927e122eabc9674e129b4b9b7dcd253a7a9d18d6e4d97eb6f02d2dcbecbde0baae4d28d905e0d8ae12a9828a7acb984d09b71bfda69b55bcfbf20b74bd45683aceb4d52f0aa5f179983c0a2b6182927cd698ce674eebaa5c12a5c0d806306ce95aab93d1a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x10002004a01000080000000000000000000000, 0x20000000000000000044540901fe410400000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x65028292e1364905a3362904d7a04dbacfdd48b74265d1fa4a6b4f4f4ba2d66855531eebd732e154752f0b408d8c5b936aa5525add4d37b8dc26498f85b82f933b52ba93acfd05724ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x2004a01000090000000000000000000000, 0x20000000000000000144540901fe410400000000000000000000000) :=
  ⟨k 4 5 2 4 9 0x194d5d2d979acccc94351ae3527398549a10e8cb8b5e64340f993aef6a972a3af1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x400002004a01000080000000000000000000000, 0x20000000000000000144540901fe410410000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd4800a64ccd46fa992d0707e7773b91ea4366a34e94855ded4bd328de49065465d8cd30a53519d51c8f5b6548c453519b9049acd727d6843a70a34019f64ab51ca8b07955b354d0d4ba506ea475aedd24a7d7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x2004a01000080000000000000000000000, 0x20000000000000004144540901fe410410000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x9befbcd51ad34198b1c654a4d36b00ae15b967a9fc02b9352da6b4da6771f32cb2ca54637204d3a27ce7c1d83735acaca4fbc1daa6af6a5a67e81b952804e0f7c77b7cf6ccd699ff5a9705e8f94a6a12a9273551ae3526bcca6d97bce7393f9191c9eb8c6230acdde4469337bcd2acc49ca8dfeb4ca9dc9c16a59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x2000a010000c0000000000000000000000, 0x20000000000000000044540941fe410400000000000000000000000) :=
  ⟨k 4 5 3 5 5 0x651dba31643078b70ad66f2ab33562726cb634c7162cd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x2000a01000080000000000000000000000, 0x20000000000000000044540941fe410440000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x176d8d062ed32df9c365f683bad1d8bdc19c5d8d7efa93a62ccb2676e21c19c7ba4c8c6b17e4d8f8b35a958dd21fa1ca8cb3a6a5b250ecb4abe3d92a5c57934eb9a60b53f26a1ecebb64bb8d8a7f5e9666cb1bd9f32035da8732dc66980a5f162cf86a10582379224c5f41785d7bc031e7463e49d59f4be53aec5e849c522982e298b52cd9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x10000000a01000080000000000000000000000, 0x20000000000000000004160901fe410400000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x12983eb33420bccd6690081b355bee47912984c939165a8f6bb26d3290215634e9ad69b4f274cd98f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x80000a01000080000000000000000000000, 0x20000000000000000104160901fe410400000000000000000000000) :=
  ⟨k 4 6 6 5 10 0x6b60f3afc5a991eaab784b93a5b75cd6e9ec33384e03270b58e65c39a8da66cd26e2ed71a72e1274e1cbc38658f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0xa01000080000000000000000000000, 0x20000000000000000104960901fe410400000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x6b65b5c559384ccdbef69af3cc9d7848716234eb91eb2a59d70059babdeb9ae58d33a383ea6f9e14e2c38a3ddaab72b41c5734338bbfa25023cc97b5d832179d63b12aac7f71d0a0519249c1629acd9d311b07c254b991d3d18b75e6d97aa1d332e2c59ae6bbd9f441e1c518f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x800052010000a0000000000000000000000, 0x20000000000000000000040009fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 16 0xb309c2e6f049a689a1ce482bb9b378aa906bcd61797d0394764b0ad966839e849a07524df99659ac3815d6ecc7d348f07d112d12c2f4ae7375d0e754cf6cd112d0f6a3333d422d2baad085e2d9a95067591a2156fea98799086238c8710f31b3599629c45265cd62366f4542c86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0xa00042010000a2000000000000000000000, 0x20000000000000000000040019fe000000000000000000000000000) :=
  ⟨k 4 5 3 5 9 0x499bc36d13a563a552c285e439aa265b508a9c939dbb9124092784f194754f43e14cb1123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x800042010400a2000000000000000000000, 0x20000000000000000000240019fe000000000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x7e41b96d93eaa060b87c9f5901b0c3fb81fca02d92fc4c5703eeb25e2bb3ef57ca744cd796c93f1c2d32d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x800042010000a2000000000000000000000, 0x20000000000000000000240019fe040000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x193dc0c74ca19c6fb37a1206493ee4dd0da74cc71cc72ca15f27f638c63b4cf02158b92429e4eec748f0b17e8bf707574144fcb95b1cf23a8cf37ba5fef080e776db7587c0b7d9663bf9613a27abab2b569a0a260e8cef1cf1c8ecf62bd9bc4ab3347c3a02a12567324a50cef0bdcf842e8ac5c9be85f9724e3247d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x800042010001a0008000000000000000000, 0x20000000000000000000040019fe000002000000000000000000000) :=
  ⟨k 4 5 2 5 7 0xb6b1d26e100d19393135c4d9600d26ff831916eb4354b0bc892b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x800042010000a0008000000000000000000, 0x20000000000000000000040019fe000102000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1ca678d32d43c69a3aaddab36dbf3c1e5aec9692dc272146c3b5ed2dae219130f306aa7b5c6b85af1f9d66d980e940894082b099b7cf566c33553af3dc824458e91fada2d66b1d0fbe49352e2b05b156c18d83f59a03b7eff7367ca87e4d7e617e5dedbecaa95db72dafcd0f25a8cc4bf1a2cd7e5ac007556bdf0659ed3da7b509152d89936f530b4d9897130e76ba9b6d901ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x800042010000a0100000000000000000000, 0x20000000000000000000040019fe000002008000000000000000000) :=
  ⟨k 4 7 2 4 13 0x27387a93e4efb58ad0bf1a4dc931df2b5480684ea6ff795a24239ac962f43c83beb57bf011cd76dbc40e85d948f3213a1629db1b59c2c473590e72847ca92f26bc1c0d038a9377ef5364f15a167923d9b70f58d4252c2654e26c91aa88ace6b5192b530f42f352592cdf9b66f1a3568cde84adf89f410c36c9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x800042010100a0001000000000000000000, 0x20000000000000000000040019fe000002108000000000000000000) :=
  ⟨k 4 6 2 5 9 0x166937e693c0259a5c021da5bf23c4ce06c9ea6c93e2f449e715acd9c81663499fedc2189e675aabad1633747e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x800042010100a0000000000000000000000, 0x20000000000000000000040019fe000002109000000000000000000) :=
  ⟨k 4 7 3 5 12 0x128171750ea47d1066a0fce65e8d94b1c13c5c9bfd343b01645d10399e656936dd73b871899023d09d167b5569d7b90ffee487631a5687fcc797e311a41420eab24e9ed9adb8092af3dc8b0491f558cd9bd09ce66f42eb4cc9ae6888f02a5ac1f980d06e6c3ac12ab05c56aac72aea306abc7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x800042010000a0000000000000000000000, 0x20000000000000000000040019fe010002108000000000000000000) :=
  ⟨k 4 7 4 5 13 0xc4c9640a4601eb3379d118b4dd247a9296d1f826b5db4534c39d642bce4c9c4dd31c21a4d5e5ae4519ccf0684d133d29d18eb4a2e4b74c708e85d19a38cd2ca66b31be66f11d5763dc258f542b3c583f73232260ef99c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x80052010000a0000000000000000000000, 0x20000000000000000000840009fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x4a8d02f79bcdd978b01c1eea7334cb45c6990f9742ede4a910649d1c172963eff0d3c55269ebaf7c94f16b44314f14de34c188f3682bcee878204b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x80042014000a0800000000000000000000, 0x20000000000000000000840019fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 8 0x4645b0f763b9f35da4ba3b88cc6fd78e12f6047711d4d8e1f31af07b29e6633dbe5e600d32a64a4b954019ec6bc2f978f91a7495b24f151c0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x80042014000a0000000000000000000000, 0x20000000000000000000840019fe000000800000000000000000000) :=
  ⟨k 4 7 3 5 10 0x50d3cc168a0d56290a32caba048a24c060c9c421e1cd14e9cd3a521bc14b3622f1eea0f366174b850392eb28445c27e3707f7cd26d5337f085d6707e55c0f5585d6d5af29e3cf884ff2d5c440deb94f083a93571daccc60f0bd8ee02c6b51dedb20a707f1ce6685293939aab78283d66fbb5785c664e2519127797aff385d73358ca270b6af884643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x80042010001a0000000000000000000000, 0x20000000000000000000840019fe400000000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x9e3c6ab691e1c126bb51225c39896b940475c8f74677d436783d7a2aeb923fae5598ceef68575382fc6957a2d86b1e39926258d6a93e22aa120d0d324e93718d3485b0785655c6839e1679620977a61a3434d32340109b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x80042010000a2800000000000000000000, 0x20000000000000000000840019fe400100000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x849f308b32b49fea7922b70611684f9513e65358f85a3395a7c4bc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x80046010000a2000000000000000000000, 0x20000000000000000000840019fe400100800000000000000000000) :=
  ⟨k 4 5 2 4 7 0x18a1762fc93ae3d47add2afa1762f9b50be2884af8b21bab2a17d25189cf903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x80042010000a2000000000000000000000, 0x2000000000000000000084001dfe400100800000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1192ee4371476f16a78e417d4f26a9e02d1a6c54960876a93d3fcb467462e4dd5da431671625f4dd0bb60ec404bb8cefa84351a6cf52c5f88b6b062eb447816fb82fa6e9c8fa9626b425e17ca4dd62ea34649abfe9e63ef8ea4df62f3b547a385aa0a9c16494bd08c5d4691e87cb38b2188e150e6c33da69d14ba4cedd3eb168311d9774f3b44b4b01851f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x80042010000a0040000000000000000000, 0x20000000000000000000840019fe400102000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x26e9062e4b58b8931ab8ee9e24a9ba3174fba674a3c09b5a68920fa321b53bc90db6e24e59b4d127674f1269c9b6c5f1459b4d90433a0975358f55a2c91cadfe2e40f93cde408cd5997598dcee95e721def4bbae429f130d52ca6e0bfc5c81c2b01a21a4d83f15d76cd73ec25aaf60533af0bc612c346b29e13b5ecc8c5327b667585cb3533b5580c26fb13b9a2cfb3743a51b334709c19f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x2080042010000a0000000000000000000000, 0x20000000000000000000840019fe400102040000000000000000000) :=
  ⟨k 4 7 2 5 13 0x196e149720cb4b690c0bb524ee175cd4b8a89fd93e66596d1a34db3c19a341884626bb78b2188d138873984b23351a785c265985335f3cf381f346af346a1e8451e0e2ef3791af0a0643799b53449005b24e55a9f314b21a42790a35b150fdea4c361443f082b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x80042010000a0000000000000000000000, 0x20000000000000000002840019fe400102040000000000000000000) :=
  ⟨k 4 7 5 5 15 0x155126cc0fe5305a87e97640b46607ce98b2405aa7f082eb764db1616d10878d28c92434692c023a08c4886bb40be0ff29487856ea4d9410c093468249670ba06945cb8039b330b5db45f0330f9acd42d2921a936c80b04b75ce1f04a868d18f923a89136e92a3a550431621689d4dd4826da816665ab8821ba8968f4bba7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x52010000a0000000000000000000000, 0x200000000000000000008c0009fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x4ad7ade2b82fb90db5de2b5e172ba389f2a3cdb442c03c0f0f29b34ab40fa348f04d5c0c2c479b733a312eeb468f449debb71373721a24efb4a8db5de8d2dfdf321b56cb84165140f0b11a871a0e544535625913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x142010008a0000000000000000000000, 0x200000000000000000008c0019fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x16bdb7eb16992ee6791fd6b10845625c288edb65e803d19880d132d47db65681fa2499b0eb93cadb514df7d5a26a382c0f460688c86935884d882803cc893b2495bede4831b95b4581f3349be04c301e8eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x46010008a0000000000000000000000, 0x200000000000000000008c0119fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x1d45406a35eb13f2fac7ad76901a4db7ce2d2d73ea313aa21913249931e234868aa51444c46bf7ba450f246a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x4000042010008a0000000000000000000000, 0x200000000000000000008c011dfe000000000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x3a89e936dfaf5e163923d0f444bb522fe483e58bd0fc8e937d8ba812c0b82e12a71626719825e8962b82cf690e23c09d6ff68fb3c65bf6fff05e164b7d6a1388c5d4797753b719be6ebc2d6a8ae0b12f4659f5a77f964dd161131a76a7b4885b6176b2b46fbe04bb7dbd64b540bf58bf9eef12c6974c96f935e494bd89c576b589879d643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x4042010008a0000000000000000000000, 0x200000000000000000048c011dfe000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3d6ea589ba64f1427ad2f325a97c1317b6ef308bb56a356b218a9b10f4cda40bea25769b2c58596a1268e4ea3458f9b7980791ca6e8cd895871d2936a9f6747e0491b575b6aba2479b71a48f8b3acd56bcb8bd2daaedc1a45ccd7f80b21a22ce06535f35b80b21a4d98ab7ec9e25a51a22cf47cad78a6f9655cecba07d190eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x42010008a0000000000000000000000, 0x200000000000000000048c411dfe000000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x11371f11bccc46bd6c5d95bbb56aaac524ce77ba29f05c8d11aa589149e65554f83d4674d580d5af470a237c67423446f8d96a8939001c8d3af94e94bd18ac1f4aa5ba579b0f8bd49de3cb5ac5c6fed5c4eb377a9e4db352228c39f26b735e39e2d46a501d497fd83c68a5b132c90e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0xc2010000a2000000000000000000000, 0x200000000000000000008c0019fe000800000000000000000000000) :=
  ⟨k 4 5 3 4 7 0x4ad64f17024bf29d78effba7a210d452f62f030b92723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x800000042010000a2000000000000000000000, 0x200000000000000000008c0099fe000800000000000000000000000) :=
  ⟨k 4 7 2 5 13 0x1a3962fc425ded51ac4c5354ae62076f1ec413de69704f9a621f146b505953e529a5de484bbbedad5ed4f07a91f304c0162295e161b54e404683bcb171cf1627c0b489e74393a818e48410b3c2c46c2db5fc5e7423ba10d52d47a3e585a479d30f9aae60394cb161b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x42010000a2000000000000000000000, 0x200000000000000008008c0099fe000800000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x27b6ff05b24d8bcf7b42a4b8a64ba357d1dd92e92fe147059535db59c2d1850acf9cd42f9eb75504783b53e6a64b95359be353e2df185e8eef⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x20042012000a0000000000000000000000, 0x200000000000000000008c0019fe000802000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xc5a57de9ba3219a91c1986d3ae63a48e4dd32e75c8e46c1e33df3d769938e646f11ddc4fe775e2446b74039a8ad89a8d85b6ff7592739f1dd7db49bba72490eeb26e9032723e2dd41bb292762bb4c2b0c2ec83bb6266b5962e0595389b578b1c8501c264f7535e2d20bc74c8da9f9c528d95af22ecb87d1fe2eb1668d9250b24b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x142012000a0000000000000000000000, 0x200000000000000000008e0019fe000802000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x767f284c46b4ad1e0028e4e49b5f9df87aa8de479d079c2d4d0a6a39db14231ce94dca76b841d61e795180eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x4042012000a0000000000000000000000, 0x200000000000000000008e0119fe000802000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x4e42b9732b8cebef55f960fcafe366b07ff96bc8fa329df34580cb4b7c633d56e7454dabb5d91374dfe639d7ac85725c03bfea215f2b88ec969d16ed2b85aaeffa4bfe1a238c9e8ed3008b88f548028cea4b919af332593c56ab253a62b07e22aea359709ded32733e272006aaabe34acc691ed6e0c12074202e8bacc50b38ba6f0db6db78a81e8eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x42012000a0000000000000000000000, 0x200000000000000000008e4119fe000802000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x791533e062aa325aa0d98a612a3364566b637cb36f29bfd83fc2450f3c2ad83dfbc5796a36a7b90207cf16e3cf1aa997290ceb25aa22b6a02796dfb05de4878089cd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0xc2010000a0008000000000000000000, 0x200000000000000000008c0019fe200802000000000000000000000) :=
  ⟨k 4 6 2 4 12 0x55b85ef8a7b4f656925990849f8913031cda601091f0f0b248d22f11acdb4a168927c7c98ac92a3e2c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x80000042010000a0008000000000000000000, 0x200000000000000000008c0099fe200802000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x15485a44844d63c3c4f986d3c8170b4f84345d187ec124362b9a9233da976aa052342b07bff8a4f8ace0ba4f0f0b3ce1f2c5e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x42010000a0008000000000000000000, 0x200000000000000000808c0099fe200802000000000000000000000) :=
  ⟨k 4 7 4 5 12 0xb5e59608e19e70bc9206a7dac0e15368b8907ef5300068a83c2effbb96612581934543d494e3c0a6fcec6dae1ebc33da4d62e7c52cf37194e2587a91b38af526c95ab5b24cb89735f2c022e25399e165470e935baff78853c2d7803ddbc5014f29ab5ef6b0ca69169585c9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x42010000a0100000000000000000000, 0x200000000000000000008c0019fe200802008000000000000000000) :=
  ⟨k 4 7 3 4 14 0x5ac5f9b70f6bcf8758248f8bedb609d39b059da49b92b0c876923d580932f1c23d3691f5595351daaab7276c03e133eda49b3ad0992770f5281a47d6e202c91f90d325d49121392c16f6640cfc4994477b4f9e178e1ebcd0be2d66e34c0739c3d0852b433d51e133c9530884acc3c4846f34861fc348fe05637fb882a6a312918a8ac50ac170252a721022b8785ee606c0f829644e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0xc2010100a0000000000000000000000, 0x200000000000000000008c0019fe200802108000000000000000000) :=
  ⟨k 4 5 2 4 11 0x2169d09ea6a2589f03bc461788b3f1a2594d36781d23c4e45c498be245cd934e2b81aa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x80000042010100a0000000000000000000000, 0x200000000000000000008c0099fe200802108000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1fb47ba3395b96ec43ba30a9c16236e708d19d7b4b76acff254c87691391fa9c3d401665a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x42010100a0000000000000000000000, 0x200000000000000000808c0099fe200802108000000000000000000) :=
  ⟨k 4 7 3 4 12 0x2e4efa3f09c913cea49aac5eb7dcf4b7e75b56ab55bf2709159b0796923b1f5bb36990677eb416e0e92654c4bec90d2a61fc29fad2ae64ceb7493ef0e9aa5a68c3fccdadd84ca9a8e465b592478135fc047a96a238ab5f74fc7491a4135ea4c5eb26c51fe48735ea512231215ccdfb52b6ac544ee9c2f8675fe4abb2b1795a43b9de8d6bd48e878c5d72a3c2715913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x80000042010000a0000000000000000000000, 0x200000000000000000008c0019fe210802108000000000000000000) :=
  ⟨k 4 6 3 4 11 0x542f0a1d1af114b93cf337ad7bfed1e45a13e5dda4de8b0739f124c39cacd55609165b30e33d42f2443bdbe76045c4f960f9cc939180c978bd66460742fa3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x42010000a0000000000000000000000, 0x200000000000000000808c0019fe210802108000000000000000000) :=
  ⟨k 4 7 4 5 10 0x6a6cb33a75d29d4578db9cac11e8d21b578b17b5edb6dd384f2f35f0306a9a800c963dea213b5b6df14a96130e7c3c1e964b305d1759538b359aa72bead783fe670fd691142d60f60eb4a0eb8784c53c71183de3ad624ace463b40e17b28572e01d09d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x80004201800082000000000000000000000, 0x20000000000000000000040009fe000020000000000000000000000) :=
  ⟨k 4 6 3 4 12 0xd2de252d26db0cd35cca225b649d061d2d8a41bb365a4921f132869c3eb992a3741bc4866c3aa1afd20b4d974f66997b1d92659828475ad3359605f1c05419968359bf8cb6acd61d250783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x80005201800080000000000000000000000, 0x20000000000000000000040009fe000022000000000000000000000) :=
  ⟨k 4 6 2 4 13 0xc6a0b1a0c451a21ad7f93541a4d66e642274a1c33d68b5a172a87a266f2a4df3a51cc68d30e88c9ad08ba9cadecc7da14e474e0ef063443b2eb8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x80004201800080100000000000000000000, 0x20000000000000000000040019fe000022000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x8cb020445bd143bc728b92d36e6788baa4535aefb902ca67cc968b4264ce1585149e86d174a01ab9cd1edad58cef0b1dac239ce439d5333953ef87871c9c0d24b825a3933299f3251deef7d10cd860b5c955993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x1080004201800080000000000000000000000, 0x20000000000000000000040019fe000022100000000000000000000) :=
  ⟨k 4 2 2 5 2 0x2cb8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x80004201800080000400000000000000000, 0x20000000000000000010040019fe000022100000000000000000000) :=
  ⟨k 4 7 2 5 12 0x8a0228d20dddba5173a5c22485615735ad141a87933a2cd68f2b56f019d2ad3226683468f4464cb6d2986c1ba5557499afc4f3e00e73952ee199fb66bc3039e2d029624d71d93c1b03707fc4e6923bda07cd2184cc86c505749eee4d96be0326c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x800042018000c0000000000000000000000, 0x20000000000000000010040019fe000022100400000000000000000) :=
  ⟨k 4 7 2 4 12 0x49bce1614237cf6a032e60bd9221826775e332ce56ad66441831349baed2ddf8c0516497202f7376e0a240cd56eaf8c39d571943ce749d2c710f2cc67ba79afa4ca71976f8c5f9402df6ad3266fb7b20b97bb270c719a70fc1fa69569e0326c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x80004201800080000000000000000000000, 0x20000000000000000010040019fe000062100400000000000000000) :=
  ⟨k 4 7 3 5 12 0x7aa97d5b601eb34321adeb37d9393e05371ee49be9c16d57e679e0d03d68aaecd5669b0d99cad5afa73503eabd532d060dd7ce80f223481e4ce8b06734a839a5d3b1c9b4b8ab5875443de2f45b73c8ccfc6095ae64d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x80004201020080008000000000000000000, 0x20000000000000000000040009fe800020000000000000000000000) :=
  ⟨k 4 7 2 4 14 0x835d586f360b80956bd50e14b11cac76db6c01965c4d659f4a0ed7a6a74fd546c3aa961ada2ecf74935aa31366b59984eebd3b359980eabcb17605f656f34d6d0df8168f93d202b33619645ff7dfc999248346621d66f0c26fe9d2f6bf8a01833a4fa64f00e3addcc43bcd265574340f4582f926bb27335c9e5e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x80004201030080000000000000000000000, 0x20000000000000000000040009fe800020008000000000000000000) :=
  ⟨k 4 7 3 4 10 0x2416007b2a032d99eacf10f4959b64c0987a387b699e3fdb2fe405a0d0699333aacd6e283464ac7d0cce76a81386dae7abbc05b2763400555f8d12936c8e35a86cbb0e93336e9f8e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x800042010200c0000000000000000000000, 0x20000000000000000000040009fe810020008000000000000000000) :=
  ⟨k 4 7 3 5 14 0xb352681714935d9eb67b35b478a0664cd26b2d26f3c41b2daaceb057da5b5065c5ac07f905ab5f95aa6623a4ad18cb3545c726db56bb6d733ef2b4c41a4d30d55cb3f19ad9fd9967d01acd33de0d46f67a97d43ff8bfb3c1cc6962ebc72ce562a84b733d3dce847bb40e8915a19d78f06a3331a28bff46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x80004201020080000000000000000000000, 0x20000000000000000000040009fe810060008000000000000000000) :=
  ⟨k 4 7 3 5 13 0xadafdcd7ce8c5aea681e8c7186d46ea744c1ebce3b92d985f2e12cd026ad36e1e3984e14fba892e37d46ed5f1315ec3371ae572cc1fe951068cd96680b6544cd61b47f433d36bb0183331aed9bd0557e587bcc96e1e883302fdac7abc14880372593a2e73835c9d90b752d5ea77c805ad79df7478ade5b826a99990f5c8b5f918fc763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x80004201000080880000000000000000000, 0x20000000000000000000040009fe820020000000000000000000000) :=
  ⟨k 4 6 2 5 13 0xaae7cc9d19c6bb3258099f0ab774b65c6bb338644b1967cee4a1a7966eb5e30adcb7523e92bb499c9213448a70899b9325d21a7884ce6b0e0d7334286be237f8c2feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x80004201000080800200000000000000000, 0x20000000000000000000040009fe820020080000000000000000000) :=
  ⟨k 4 6 2 4 10 0x4ad46f5c65b63beb7a4bfd5afe5f4917c44bb4ca5623e5264ded432d66cb33da47a172da8cd15eb2da8de6ac749c3d1bfd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x80004201000080800010000000000000000, 0x20000000000000000000040009fe820020080200000000000000000) :=
  ⟨k 4 6 3 5 10 0xb34aba2543a686d5a26afaa3d58af868ae7ecd92ea77ac6884966b352b8cf91a569ebdda35f86934546e34ccd66a979659c949fe358d7665930da3426663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x80004201000081800000000000000000000, 0x20000000000000000000040009fe820020080210000000000000000) :=
  ⟨k 4 6 2 4 15 0x3966f450dbe72adf2d026a22a9eb71a61a10ef321b4a9f82adb560b54f02c76e4e56b971ee99706789ad2b0da1465870abae5e59a2d724234e1235dc4d72c0da952c0e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x80004201000080800000000000000000000, 0x20000000000000000000040009fe820021080210000000000000000) :=
  ⟨k 4 7 3 5 11 0x8da2e2368ee1ab35b40c72c09b2489b1b67c3c68a4ecfa4fbd6dbe8e72ce8613489d248e446bd475cd13e9c4dee5198de235cba3e2c97ba4638f5598e431e6da203316933cf16fd31adeb451a0db63151bf3986d72b1478e6ca6b65b8531bdcac9e6de0e7661ad1a785be54bae4eb0ad15ef83ea6b538e828eb99f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0xa0004201000080000800000000000000000, 0x20000000000000000000040009fe820020800000000000000000000) :=
  ⟨k 4 7 2 4 13 0x24b84fb358ef7a0967494085a57d407202daa4a6e71f559885d250f9660b6a9c984d56e5b6069348fecdc52e4dab35b5dd85577311bed52c6b05b94b2cd66a5725c2e40b49880196644ee62449abcf8acdf6b9107966d52c49e8d3eeea837accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x20080004201000080000800000000000000000, 0x20000000000000000000240009fe820020800000000000000000000) :=
  ⟨k 4 6 3 5 13 0x3b6ccd72d06e49b10a087d805aa3e3b71ae192c99dd77573d79c5ef3c5c6bc53ee8ce192d99824d6e1e1ca299ac31ad868f7ccedca241258d344a27099243988d3ee15cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x80004201000080000800000000000000000, 0x20000000000000000200240009fe820020800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x92da877660892cb926e76c5cb23bfa4f1321996c34a965c5373b04da76e7764e263588db1fcb24b84fe50f861964deebecdb9f9246a498754ccc166237bcf9792ccfaa24cc32d6b19a3d986a16088d96bbe0d1230e96ad635b0d63a092c69c26123bfae754e4c13db58e64891ae39c25c90321eb1c6f11a85b9039e28005a1c32e482b96743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0xa0004201004080000000000000000000000, 0x20000000000000000000040009fe820020800800000000000000000) :=
  ⟨k 4 6 2 5 10 0x5258e82d2f7e2648424ca67dc968e494aa3c8f168f2cd9be32787ebad06a59bd6c3e266a8cd57379a61f81f483474690b6b3361d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0xa0004201000084000000000000000000000, 0x20000000000000000000040009fe824020800800000000000000000) :=
  ⟨k 4 6 2 4 12 0xfcd9724c1e5cfb6d26abf5cae7cf8ba2f78a6c7db5cb522543fd6945cff3c5c36802e6058a4d6fd78350f0a419f2c9d9eee3b02b81b6c9e9b2573c9ef02e67cf566faac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0xa0004201000080000000000000000000000, 0x20000000000000000000040009fe824024800800000000000000000) :=
  ⟨k 4 7 5 5 13 0xf6cadb3fd17361a9b6cf67be3d9319bc763ad7af1e470b5c85ba2e67dd09fe5858f52b04dd7970e6bc1b642e1f7550af6187081556aadc66ef55cd0bfa1da7ddf247aadc9be60a01adcefef786457c1f32324d5f4311b0d03d0fc66b52c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x80804201000180000000000000000000000, 0x20000000000000000000240009fe820020800800000000000000000) :=
  ⟨k 4 5 2 4 9 0x95bf40ad23385a29616d9c88ee72136f368cadddcef87e5879344b1ff2acca85cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x80804201000080000000000000000000000, 0x20000000000000000000240009fe820120800800000000000000000) :=
  ⟨k 4 7 2 5 12 0x492ef49c3d86bb7f2713784b2c9a0d16d250b41b85b0f1f2f276a2ef696ef85f5aae4d568e4c99a75a16fb6569339aeab5ce0fc795bfe01b469f5e4cf2852c0af62c98ed948932da3442666499a267a4e26c3fdbfb49fe4df89be717aeccb69508764e8b1aff349a2e934786d41d93d526d65f8205aa39376cbf05a5665cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x80004201000080000000000000000000000, 0x20000000000000000000248009fe820020800800000000000000000) :=
  ⟨k 4 6 4 4 12 0x14758b93695aecf72b9c0dc51d1068b708c30c1691ed2743efeb64e473944e5edb69d5e406d4c0d9d1c985acd93ef229c87dd81931ae9349b261465da6ce8e1e748a1ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x8014201000082800000000000000000000, 0x20000000000000000000840009fe000020000000000000000000000) :=
  ⟨k 4 5 2 5 9 0xb6d249975e56c09674365b5bf3ad968d551c6b40822db07d9d26bbdd741e3d54ac0f8d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x208014201000080800000000000000000000, 0x20000000000000000000840009fe000022000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x66dabc2a0f9b74b32d4e32f6b36f9d9719b3812f3e6c6bd4fc5c8df0d36c233b5fcb2870d940c5ba7c369b2b4b815a965b68e27e5dce1ea5e49d972b64ba9635d4d966261b3497399a05d992cb1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x8014201000080800000000000000000000, 0x20000000000000000002840009fe000022000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1574ac396076cf520d799e1a246b17ea5daf70f55b5deab46d95aa4973aa45b61072cd12bb40ba934d52774e1375e76a8e59b4d43daec2899c2d5214662fdb5ecb3520d6c3a1ce6efa9ba2392cccb37d230ea905d38ce8bae236eba096743f19e6e888b259aa16de25c86bd9dfe064b301d4d860f752a39f2e174619f2c73b1df75cf790004c57accb1e16695db8180a060c521ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x8014201020080000000000000000000000, 0x20000000000000000000840009fe000020800000000000000000000) :=
  ⟨k 4 7 3 5 17 0x3178f870f5518f83c365eaff77b07ecc51c8c183b5736b869e345a0ef1c84874e921cc1aacc6b9f4b05d8f0bd49d70e5872829664ddca6e5996fbc7a961a93d5c5eb0e19a4d4aaa49c868776023f4aed0e4b3aa40c18140cf1856fef8a5a292fd2ac7a31db0c5db6332e860d5e650c3a4d75b752e3d49a6ebe0dd4b0f753649b966ce4f0c5c2f8b85eef186f2b6d36d3634ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x8014201800082000000000000000000000, 0x20000000000000000000840009fe020020800000000000000000000) :=
  ⟨k 4 6 2 5 12 0x25303696a9298b523535da97d532d22d68e45668e16b9cd99274bb80f790b71bc156ff5375ec750f15241a2c81b1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x8014201800080000000000000000000000, 0x20000000000000000000840009fe020022800000000000000000000) :=
  ⟨k 4 7 3 5 11 0xaaf9b5c85e274fa5f66c65346bd1b7794d81c36dfd48802693135ce51029e2cee9f8e76e575a69a49ca316b483b5cc89432e9ad13314edd75a52f22321c76e2986bb0cce1a4f8ee3f934d909d045a2b558d49813a1e25c6a8260f02e1367a1a6d841b168368410edae1b3d56668d549bd520e4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x8014201000882000000000000000000000, 0x20000000000000000000840009fe820020800000000000000000000) :=
  ⟨k 4 5 2 4 9 0x84d5292c9090b635407548381bfb4999b311a0c44d321f68b88cc7699f63c635a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x208014201000880000000000000000000000, 0x20000000000000000000840009fe820022800000000000000000000) :=
  ⟨k 4 5 2 4 7 0x66592a4c3ec7372cd38189b9b307f365c0982a3d1c2d63e80d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x8014201000880000000000000000000000, 0x20000000000000000002840009fe820022800000000000000000000) :=
  ⟨k 4 7 3 5 11 0x36468f6db7e233fa568d120c3344e1f0c33d1a0d1a849b36546c5b6519b0cb225e952b1adab04ce866a6b03066254bdbf6e3795ed76a44bc6d305069d0fd75223e9945276ae78d239c29968ee9f8c536dc5bb6bfa1faa9e39c31140bfa943936c43b850c76794e5387c70698a56faa438d346c7cedf4bb3c4d8eb65d2b77e926f7fd52c4688e868a579896dca6dd351f2ade7b6ab43e8e4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x800008014201000080020000000000000000000, 0x20000000000000000000840009fe820820800000000000000000000) :=
  ⟨k 4 7 2 5 12 0x3541235c365e39e795bc342d150f07c28346993668cd323475c0a86d9e45a13fdb642cc73019e7564f0cd081cf86a374216614ce531da8342ca6a13f1d2d49acdee9f0dcb3cd65c989a30952b4679ae6c02b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x8014201000080020000000000000000000, 0x20000000000000008000840009fe820820800000000000000000000) :=
  ⟨k 4 7 3 4 13 0x8468a6b9ee916dd35db6fb018bf6fff19c3fdd1737ac7365edfe25e3a2c3e9b1cff5ad4ceb9dae4d36ef30949f1c270949f1fa5268d6e403ba6c93541be36675b9eba1ba086e4ec8f0ab23ad4729cbfe1e93f29b266b90d599f8c05d3eda6df95a99d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x8014201000080100000000000000000000, 0x20000000000000000000840009fe820820820000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1c3511665359bef2878f65199a8137a0be8aecbf8f0699adb6948962c8d983ca19ad2cdb6d1343e1bb3c1ba1897234b2f49ce7c3167e365cbc9b772c3926aa4ff66f430db65da3cd417648b446e4d59a7ac40794e93479a3a0005973a48f259b97261394d97c1fb32474911cd15093792addaefc6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x8014201000080000000000000000000000, 0x20000000000000000000840009fe820820920000000000000000000) :=
  ⟨k 4 7 4 4 12 0x29307fa9b324dd3717965b6fdcede979604db4cbb3a5a805b10e22e216779353ac1223351ecec1640c79c9b9c4bf4241d0f735c609b6884cf07b64a220dc8cce1f8d173f16c6842445bb3569efca6c10153c6a3cce8fce4f783153324816c341b1d93519a85070a3a941c26d9377860bd12429052bd63bba1dadd721a0916c58a7862cd168ed5a40f5893f36351f8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x20014201000884000000000000000000000, 0x200000000000000000008c0009fe000020000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x2235e2c6cd4ac39809baac37c1dc35afba675a4f5493f2b8b23baae6fb729bd6997af048b71f957ae8683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x20014201000880000000000000000000000, 0x200000000000000000008c0009fe000024000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x4b6d1608edae5a158c550f1655788734daaa858b195cf212745b8286231ad336ddf66619173349dd237d0cd52681643df60d667b11eed30d67167a3c5acd9f3cdebae7c7136f3ac5e0746bb1b26e8b323a3a6dee1b10456393aba5ed8ac86825db2c9c1c6f431181695a28d49ce8d6808ec7a044da83e9a5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x80020014201000084000000000000000000000, 0x200000000000000000008c0009fe000820000000000000000000000) :=
  ⟨k 4 5 2 3 7 0x3d2e571d0ff8d747708bb9f3d0c49c4d2ef8b709ff217c7b349ff1c1adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x80020014201000080100000000000000000000, 0x200000000000000000008c0009fe000824000000000000000000000) :=
  ⟨k 4 6 3 4 13 0x1136e3a858b1fbbe4dbe47ee30b02992d8fe162b24bf324cd7a092f5c163b6ced47ef8a3cce9a9e98774db8f20f218cd3359f91b15dc611f668690ed9dcdb9ba711852cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x80020014201000080000000000000000000000, 0x200000000000000000008c0009fe000824100000000000000000000) :=
  ⟨k 4 7 3 5 11 0xa549a9369988d86e1ee059e252b61a2b87d5685e2e1156bd7f054cb224fb3671238fb3a1eb29b64179edc6998b109b9719863d2aa6639059061c650685ed78a54d1b679662b12787d4dc231a61b4714e5bed615cdbe116fe37aef34dcd9a2db085a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x8020014201000080000000000000000000000, 0x200000000000000008008c0009fe000820000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x2e448e172f5a29576a1042d368ab578472ef697116b9e2d268f5cf08d5e2d6be193360ff1c5013a1a75a2d610b95c2b7c5ef3e96675cc0635ba4990b798b3e3b2157c3ed0c20d785e8d83e85647984dcb7c807192f45f2e58f5c33da50132c8def5e0d183cabb2706035cb3a425ce1f2ba06bc5b3dcb4222bd6244261a33657cf72068a8ce2c80f0cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x20014201000080000000000000000000000, 0x200000000000000008808c0009fe000820000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x2f26decb9235824b9839a5a4036d21c20b84992b372c558e85aad9e1dfe5301770270116cb71e16d9a1bc09032da2381bc3848138628502a2b1165d0d93437db8528e2395bc4c443c6074b6c919bede3c004dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x200014201000880000000000000000000000, 0x20000000000000000000ac0009fe000020000000000000000000000) :=
  ⟨k 4 7 5 4 12 0xadb6bd16ee5c2d366e99db6bf72eb7653773579c6ab68fba0139264ddabeb5687daecd9d0e097321daae6dc0dbd2d713373f64988d904bb5c04fb2e50af410df65cfd94bf46d599304a680d119737ce9c01931a74385b6b8068b7be49373b2db6531cf95a0594d06e03027ea2cb5ee0df314e5993624244a69333210eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x200014201000080000000000000000000000, 0x20000000000000000000ac0009fe000820000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x11b2b4a8e7cad21b5e5b58a8bdadb2cdd891be1ed9320afc6990bc58b3736d6e30ffad7e01eb4f6604d16c805e83337c993d4c9771bd61783ecc930f0271d1686d2e6e7b1e993dbfc50c924dd980364b9b1c7d91e0139a723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x8000014201000080800000000000000000000, 0x20000000000000000002ac0009fe000020000000000000000000000) :=
  ⟨k 4 6 2 4 10 0xad6fe594bc3c3cb690c4cb38616990afc16b1196d69aa5d32430263cda6b25af51afce8739b3d2de6a49e1feac4118f1c60c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x8000014201000880000000000000000000000, 0x20000000000000000002ac0009fe000020800000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3158fc511fab8f936421c2d7eb75367fadcc4f1324f1264526e904bd71332a3d0d6270c93b2c4bd6ec5e936ebf8d46a2d1aa2c098f3d4e6dd1dae14172711ba77213e05962cca689e21d2278802cc936e1ea3457f6402e6412ca6ad08c0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x8000014201000080000800000000000000000, 0x20000000000000000002ac0009fe000820800000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2dab5479223a720c5f0c3d169e5cf21859e56b11cad9155ee7a41d96f6bbc3c394312cd4a6ede6415852f30728879a6d23e1e278f293038c850485835813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x8000014201000080000000000000000000000, 0x20000000000000000002ac0009fe000820800800000000000000000) :=
  ⟨k 4 7 3 5 12 0xd3030f148a4a9c1669b3825af521af470344a010da83c04bf7a149b2190072b478b4ed46b026b34c94809a78490ca8f5daf616c16d47490c570f81a237093479b168b457f6f93fdb2dee827daec9f76b642a6d7e289e3cace1e3cae7596a65386743dafd48ed4acd961e2207891e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x2014201000880000000000000000000000, 0x20000000000000000082ac0009fe000020000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x3268feb58fc9b81f7a727c74391c2dfc80df9274c90dc0fbd2d73531789b2e86e374d1ec7b124e6a05dc4933534e6d52722a9e274f8982e4965d0e568d38aca6b6d8a93c2f88aa1df0680b51a2c9394da1df0c8341a01828af599643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x2014201000080000000000000000000000, 0x20000000000000000082ac0009fe000820000000000000000000000) :=
  ⟨k 4 7 5 5 11 0x1d247c8e8f3a3c2c7dda1ff74b8cb994d27dc3289768f785c3de9c715dca1c8d32a449a380c3f93838092321f66dbbdefc93a65f83c92767dde49286e32cd1f47a828a4715d5351a05e8e4962e4f09f5aa73991c57e906abe1747d9b7ff1631eccedb55c09c8c87e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x82000014201000080000000000000000000000, 0x20000000000000000082ae0009fe000020000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3b2e4537476fdc262dda3f4f29c2c06e13263f3ecca6df774153631724d3f16b6d46e5cf873b4dbd5301ca4cb2bb66a9a3ec8801ee4f36fbc2757d4ad3e696ffc52fbdfb15f3048053c2e86790a6df34c3e6b8cb3762c5e8b7a2f8bd62b3d45edf7a5d51eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x2000014201000080000000000000000000000, 0x20000000000000000882ae0009fe000020000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x193005ba14af26ef71c4af0fcbeb5e2c118ad8fc083ce14bcd98abde65de40f6936f8cc260901bcecfa6df4b11537b2fcc5652fcc570f365b301cad1536715b578ba7ca5fbe255b8545785d2c5e3ce49966e6e02124abcd3648d557ab98ae53c2e924fb0f451b3cda3ce96d1198c701bce87c992ef5d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x214201000080000000000000000000000, 0x200000000000000000a2ae0009fe000020000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x146cad8be5680e132b5e9a5a155351a436abe166cdabadad97245af5f8c06ab7b6e882185a170c5220069b1cbc50b9a603406907ab3d80d13a101f52b3db95de84e991e70cf5689b17a5c8c1d3e2f11b7c424c9b733d63b24bd788241c8d6694d42637a2bd709aa6a36f365d66ebe10cbd2e073b74f4cc5050923ce048c8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x14201000080000000000000000000000, 0x200000000000000000a2ae2009fe000020000000000000000000000) :=
  ⟨k 4 5 3 3 10 0x14b87c1e06b1c7994d6ae1389d184c4d5b4866de062287592107f48de04839b31e553⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x2204201000880000000000000000000000, 0x20000000000000000000840109fe000020000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xd3a700878c90fd14af03ef275dd1448c365a430fb59bc263da9c20edfb97fc3cf58d0c759238f2dbbf9c3fd1ee515d65d387fa2c46b964362e46db6f7b67f83c383ced6ab10f8aecba0a64e5b16536a99dd46b8c15cb325276352fb9efb74282ecbaa6a28d02c0fb262b55b480da865e321d0e568ad9ed9242863350689ef86953f2f2b741021dd771561ed74351509807aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x204601000880000000000000000000000, 0x20000000000000000000860109fe000020000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x21317ee6184cf94af6f5b559bac3dff303b2f16a8579bd1e420ccb49ad953e1f23bcc131f59baf45caf78c68870349b81de98f449bd17f1eae462e550d70331d6413208f60a7944c1daaddeed32c1839de56d7ac793332173b7d80d1aa800c6cd77aa1af0457abecb7fdf663c935deaaeb7ac46393043fadfddf4c31e57b1ce0e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x400204201000880000000000000000000000, 0x2000000000000000000086010dfe000020000000000000000000000) :=
  ⟨k 4 7 3 4 11 0xe97ac5b5ae0870544c87b44addc2dd3906cc1070148f8a21dd6ec128705d5b7dd8f6b7705aa90e89a17b37ef1c81c484cd73a77ae96d17f089337a2e72340ef5cb798444703b570b4880897a2c72f46d9fc26b164391a0e19e2f67bd9fe4f45eb70d3b5b0902bad320991abba867036e7e441a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x2000204201000880000000000000000000000, 0x2000000000000000000486010dfe000020000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x1ab0d7349af98af89868017dbb1705b3d34b3c29b2687eaecaa767d9c8d75421e170b5f8f4d959ac77a52f6ffcbd44e863952f15d2ee578059910d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x204201000880000000000000000000000, 0x2000000000000000002486010dfe000020000000000000000000000) :=
  ⟨k 4 7 3 5 17 0x23d96ac76a9dd2a73625765231563c1aca0da5ef54fd2636ad93eb6028c26a357bc031cce870b1c14c357383d46a155073a2baf96e81243038ad5634847ac1eee6df7a3e48345d466c4ac5541b10b2be8d31ba92cb1550e5d16d48f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x604201800080000000000000000000000, 0x20000000000000000000840109fe000820000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x85b0053c312b4b170a38ec6e1fbbdad5efc18b937db6600eebd1b14c9d0e7ddf58ffac2680c466c2db85d78c5f3284c1b8dab14dd31029f7e4d423100cc7c9fbcd334c6dfe0580d168d367ebfda63c70986e14036ad7207bac86aaf9ba0ae121401eab97d9b199072148c95772f3897d9b1d7394d8f061a90743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x204201800080000000000000000000000, 0x20000000000000000000844109fe000820000000000000000000000) :=
  ⟨k 4 7 2 4 13 0x1d9738d59e72b37c681cb1490db0c3a5815cdcebb46bf6d71000fc4260664119a6c69b01264c29abba8aeebad7dd45faae30e70cdb6d8da194dbe3f37343fa71c265c39a355b8723b993eb11f65afa0addb264c2bf2d7b9e6c0e715a177933df136c31598a8260fb1b90564dd03cd8e555441cc4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x204201000080800000000000000000000, 0x20000000000000000000840109fe800820000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x12d1cb9f08a46b31b539c8e7868d77241c3863b1de6ef45c73b60c8e070c635cb3c5af706016114e5c3a4320d6936b77d70cfd28b434c7437acd38d252b6ad568909b3c83576b5cbcb3c669a2eeb1cdfe59bf78a80eb762a437bb80bad475b79907ac90e86e1e6d0e198f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0xa04201000080000000000000000000000, 0x20000000000000000000840109fe800820800000000000000000000) :=
  ⟨k 4 7 3 5 12 0xbcc1c8225c8d4ff2c26ba4d0d100379a35d56c172dda935635db1c0e4b7cc91c54473596d2380d82da98d663ec8307307c562b152ccb696dba7cb1588dcbb5ad99a3570f734259f48f2cc729b414bbd51336a74344dad6aec4ed6dd4166cbc81f19eee3590e6b91a0c35355399389ee68e5cc6b0da8cc1345b58545685d661243158afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x800000204201000080000800000000000000000, 0x20000000000000000000848109fe800820800000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2a6e1e1443d11b5dcb8034240d45adc3c4b21bcc79b85dadba1a61a58b7ec160d50739662b59ab247c2c382598db26727d4b506ab7b397bb7c0e5e15e0956fbc2e12d4e89a6daabc8dee4d4e26bcd31de6cbc2d99de4ce478a12c5923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x2204201000080000800000000000000000, 0x20000000000000008000848109fe800820800000000000000000000) :=
  ⟨k 3 4 2 5 6 0x1e691f0fbc87333c648e3cb3d23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x8204201000080000800000000000000000, 0x20000000000000008000868109fe800820800000000000000000000) :=
  ⟨k 4 7 4 5 10 0x2268bb91f37573b6cbd365cf7a41f0d4505bed334346f6832f7a36eba261b482f04691fb9a11c9b17b9da466e70814cd6db2fb773c3e135dd041fb9627c981b5351c270f92b7f9adbe7242599cd7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x204201000080000800000000000000000, 0x200000000000000080008e8109fe800820800000000000000000000) :=
  ⟨k 4 7 2 5 12 0x1e35e6f0ff692e09fe503934d36b051e30df0ff0b67bc6cfb44e122732866c5c0d848cd12f49c3ddbf5b967b81c8d80c411e17c3eca012e035ebf4b330f70b57b518b2468b4d6e1e62d16f0ec6e0ffd2a32a7c3516a8d0bbd7abfcaee24eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x8204201020080000000000000000000000, 0x20000000000000000000848109fe800820800800000000000000000) :=
  ⟨k 4 7 2 5 11 0x358631ef413e2e92d731e8cc2f928cc3d86cb74da15e0886176ceffb4dcc90ee7d8b7d80c2681ec61e872125f244f0076c16341da0790d79358a43935ca871a68c6e4112f5d8a0b7261743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x204201020080000000000000000000000, 0x200000000000000000008c8109fe800820800800000000000000000) :=
  ⟨k 4 7 4 5 16 0xd24b928f13ae31da6c5e052b307143561b4406db186d448ac3311a8fae86a2418662372eb6c30d98a8c79cb43f4886a45685b279773678188e5b488db9fa50b41e303b9b65b8846cd12a1c59e9bf1fd3441180f14396cc2879bfe816c545e17235523cad6a6aa47f4e8da825fd2e580eb6c724e1c13a86aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x20204201000080000000000000000000000, 0x20000000000000000000848109fe820820800800000000000000000) :=
  ⟨k 4 7 3 5 13 0x350db27dda1ffd2ef585f4433619259bd124eb98be19d731bd36997e97cd8fe917afa23d80dabe88eeb8a445f333d0dacb526b21eb310b91e267bae9b4422279174f49f271be721eb7272644570cc6b4cb17d0d5c1416eef588ccb2e6b9e1ab9c2e96d1de89ffab94b1dc0af24d17d953be699ae42e1e21864ff6672345a39117df0985c650bb9296b6c732e681a998f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x204201000080020000000000000000000, 0x20000000000000000000a48109fe820820800800000000000000000) :=
  ⟨k 4 7 3 5 12 0xc5a55c49c3585289e69c2daba1b162de1b457cf86e1f6ef4563c12d66e1fd942e86dbec06bf714c577cc564b0f27f87199f0c936b75dae6c02b320aa64d9cde29bef85c8d3a62e73ab04b45b5ded506d4c9f65378b1341dc5f71591aa5e172778b9c625953a1c8e56a650b9778e68d71f2c30ac3944b364b721adae52c1e4126897ab07c1f548785c64d6d7340d4cb76f90bc38dce872b50b8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x204201000080000000000000000000000, 0x20000000000000000000a48109fe820820820800000000000000000) :=
  ⟨k 4 6 3 5 13 0x18e9ce851dd3d8a26e9b7fdf0a9da74bea99eb4f171613ee8999926898d61b73b851973966f441be4b19eb370df9adbfd9ba07195219dd5df7d61325859259bcd7237063⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x20008004201000080080000000000000000000, 0x20000000000000000000842109fe000020000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3cdf3a4deee3399bcd324973c4e1068eaddea6e5382db3791bec777c1da921394db375fce0347236a78bd420ed91cdee3c4e6ddac03584d56e01a70e26c60e546b9ac722406c6cac5f060384484c73c2599b0d30f8d392f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x20000404201000180080000000000000000000, 0x200000000000000000008c2109fe000020000000000000000000000) :=
  ⟨k 4 5 2 5 8 0x74a171a0ed1db64de996df1890369d33b8d7fb448cddc50d0ac7334c6963⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x20000404201000080080000000000000000000, 0x200000000000000000008c2109fe000120000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xacb9e693a62e410b6525018136563805a6693abe0a438fde9275c8e9244ff6d2dfcb3302775cd3a5b7f81551cf79966bb599db49bb310553f202634c1c38fd26773d25b7584ceb25b23c8d6933a561c57d92a589af6b55ad9c0e5ead8cb7f63d2a6391daccaa77b49f5dfe583027e32be8ee22f89bac4996d44a11d6fcecaf299010868779a5f9933611359bb8de12d1a7358906b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x20000004201000080080000000000000000000, 0x200000000000000000008c6109fe000020000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x3ada481b089b2e175243c8b8f31552b1a6ce6b7cbac161b5af3ac2687bacdea5a29d0d059d4d16290f311a25954b5e4b375961b7160136db346dfcaa8e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x400008004201000080080000000000000000000, 0x20000000000000000200842109fe000020000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x225ebe5fd129348f03386c9e0ee3b87c32cfc643d95a04c983dd34c34e52d4f4b34cb2ce0491ae7c2c568bcdefb50b0bc4cb39a76a0185ab506993256a138f4b9261b51208de42b197b23d97212491c5865c978e9476eaf8ec7b5e2cbe340785894cdb5f18d3c9a01a9eaf8d30c34e4bd2d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x400000004201000080080000000000000000000, 0x200000000000000002008c2109fe000020000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcde817b1d7df0f29a6c95160530f926e315113b5f96524c4b1555b6fb0a61e21a6c9eddd192c2da6d51c6404be1ba435f0f470f42d3e6967f36675c8e943955d1f065a402f0d97a6193d2c4fb3e8b76130de92c9e6db4b9ceb06d4749df00870554ee7b55f484f81e3c2eeb34ba708ebb53489e74c4e8690d8b41a83586278b2b77a7d0db2f67fd3f07e5d4dca49e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x1000804201000080080000000000000000000, 0x20000000000000004200842109fe000020000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x213a7b0d53ec7b5baf9f5c9e468d4254b8ae6b1cdce26e6a64f27b271a6aa6445938d3b1dd8f70bc97be1d759a9bc5f868d634e498bc2e12d7c2448c5cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x1000004201000080080000000000000000000, 0x2000000000000000420084a109fe000020000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb6b68935e9691fc57c75ba472a2333cd6d976e432909d199da9cade40bd8ebef54fd6817919decba7e26b7763da481e1cc1c8d9a724ff234ca0d23a5ed493166315156ce0ecc8a343681604eb76c346fed9c1de92b3cce96ddf409df362eebedb35f07e89b761b35f4a49e9369b9b4d934c09a8d51b34399a76cf1b2f06e3c2f13e7864f9a76b6b7f83aa5ad35b7ff62f0fedbe763cc775cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x4201000080080000000000000000000, 0x20000000000000004210842109fe000020000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x3a4eff265fa71a1e1b692343261343c4e4089d0d9392dbbe952c9d0d23eef697490e623702c9618d26af70650d6ef89d188c96c922bd3ecfa3bf02eccf189713666fad02f89a281e01a9a03889bfce376669320b35523ca843c5b64d22dbe31ad725ca1b85f61a58875878e4b4db73f0a550276b6ef0d31cc9771e0f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x20000404201000081000000000000000000000, 0x20000000000000000000842109fe000020080000000000000000000) :=
  ⟨k 4 7 3 4 14 0x24c00e5b757924c621e9b871e9b2cd147699c8d8a766392e6c5e30c0c1b8d0186290e6e44749c50165b4b697349a2c93cb147e346cbbbc2bf8d2c6d492c1497b2cb274aa76a3bdf80312c38a02ca6e1753a578dc983a48cdd262306dd18727aa74008b82e0c69ca909ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x20000004201000081000000000000000000000, 0x20000000000000000000846109fe000020080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x562f064ea31502ea2f3b8c20eaa0cb1a42e93648037e022e34c475b7ca669de049a1be46a7f58bc6f226d4c86a8b4d90c8e972c6a950b0e6f089cb30da2cf271d0d20879adf3a072ea9e648f09eef4b85d48bcc798b030e60f57bb2607ccec6f16d4d13279bdc663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x400000004201800081000000000000000000000, 0x20000000000000000200842109fe000020080000000000000000000) :=
  ⟨k 4 6 2 4 12 0x424a4771c28717b904cc0da999c768178efe799b278e1970a2ba76a16e8e6283026e34bde0704b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x400000004201000081800000000000000000000, 0x20000000000000000200842109fe800020080000000000000000000) :=
  ⟨k 4 6 3 4 9 0x2db4374bb1a41abcb249d0d11b0731b07b1cb3a1d8d6a16d101b57999ec7a4a31624d33d08438746b6cf6393179bb270f8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x400000004201000881000000000000000000000, 0x20000000000000000200842109fe800020880000000000000000000) :=
  ⟨k 4 7 3 4 12 0x29a2ba24e344522c2691c383423f80d368d74163c2f15bbccda65735ce308b054bdf6b194d05164f301897ca4782dd795900b025dadcaedf18ba067160d311e8d70f350e259964be741a037ab19364b33bed02096eac7c851b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x400000004201000081000000000000000000000, 0x20000000000000000200842109fe800820880000000000000000000) :=
  ⟨k 4 7 3 5 15 0x14a670da1543154134045196dfa1386dadb43adac589f33849bd09c7093e0a9666324e30812746a361a3dd63fc19c593dc11260401bedae6ea35f458d0b0b9a65b50fa0cec350ac19c48530a3bff67dc160950fc65b74ed412e5350b28ec1d29abe8b1a8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x1000004601000081000000000000000000000, 0x20000000000000004200842109fe000020080000000000000000000) :=
  ⟨k 4 6 3 4 11 0x1de99e56d01ac54730a88ed18e780262be7d26671e6976b445e7f11acce8a67726178311ba589724d1ad33e908dd62b1ad78a3e4d94240b8548c4553⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x1000004201800081000000000000000000000, 0x2000000000000000420084210dfe000020080000000000000000000) :=
  ⟨k 4 1 4 5 1 0x12d⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x1000006201000081000000000000000000000, 0x2000000000000000420084210dfe800020080000000000000000000) :=
  ⟨k 4 6 2 5 11 0x95aa30e431468f5c1947929aeab74e43c60902f60684e1cc198f869844bd7b3d85da64b5502e21d7258f072a406bc5c065913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x1000404201000081000000000000000000000, 0x2000000000000000420084212dfe800020080000000000000000000) :=
  ⟨k 4 7 3 5 15 0x5cd1a31ef374b8d71ac96dbf336cfa4f86bb72e1a9100c670c9341e864b17d2eedc0b5523c87434b5da070ac5b1aaa264f41e9a240ff78900962b33166341b67dd264bdd1a269ba0c4734ca3a47d1272ee0a2b35f4a47841678a23f1b9196668f7d8f6059a6dc1c340212ffd5ebf81ed98dc983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x1000004201000081000000000000000000000, 0x2000000000000000420084612dfe800020080000000000000000000) :=
  ⟨k 4 6 3 4 8 0x18b671243a594dc4e90898d66b48be0c46c54a81711aad238d25446ab5c6638cc561c828e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x404201000081000000000000000000000, 0x20000000000000004210842109fe000020080000000000000000000) :=
  ⟨k 4 7 4 5 15 0x196859ea47513a1517d20376afe07f0830e78a87e2b7361e240f4125f1895a2dc407f5e27cf735c907a05984dbbfccd02b3fb1116542182686f6d02f49aab70c8cc42e1f3b939a6520fb426c73d2c698d6d36ce031841a83492c26bd7f0636ce2cc5611bfc08f145992ed368d78fda800ba225655d33f291372783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x10000004201000081000000000000000000000, 0x20000000000000004210846109fe000020080000000000000000000) :=
  ⟨k 4 6 4 4 8 0x36b508f2b2a35e9526d7ed413edafc09e1365bb9b8f853acd431192d6513d9125493b4477fb25b63bd2e484b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x6201000081000000000000000000000, 0x20000000000000004310846109fe000020080000000000000000000) :=
  ⟨k 4 5 3 4 7 0x5adf6ed474a9323aadaa465c8341ac46e9420e033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x2004201000081000000000000000000000, 0x20000000000000004310846129fe000020080000000000000000000) :=
  ⟨k 4 6 3 5 10 0x2868734f50bdf94d21df958694391668b7ebd2d93a435c6b1188d11ba7e6017327246989c39a5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x4201000081000000000000000000000, 0x20000000000000004310866129fe000020080000000000000000000) :=
  ⟨k 4 7 5 5 14 0xa1a4719a05c6ba8dbe48d61e2e9a162acb7cf02735b24194311d291ceaffac55ba4f637bbdf086d4c968df54c48d307098ee2a14da86a34ec99246ae9e5ced6a7aca6c11729a6634f4b0dac7facd7c034d06b330e62394c2d1a73589f6f7c43e6886e33186d6a11c54d7bbb11a9a4db8d849ac46a3cdabccc90d16c83243a5f928118b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x4201800080000000000000000000000, 0x20000000000000000000842109fe000021080000000000000000000) :=
  ⟨k 4 6 4 4 9 0x1768002e673c97730c4a61b999a997261d749d232acd5db95b30d972f9913c2df27403c33c4bd4b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x6201000080000000000000000000000, 0x20000000000000000000842109fe800021080000000000000000000) :=
  ⟨k 4 6 4 4 11 0xadb09b7c2a1c4da3cd0dbcae16e365ac50dd13e3508d1e4ae3abc12654c5b187269b2da3d87ac198d26d3719bb5f27c496f902e1465d6d33817c1913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x4201000084000000000000000000000, 0x20000000000000000000842129fe800021080000000000000000000) :=
  ⟨k 4 5 3 4 8 0x12d508bcdde8ce8372b8172272375e63d38ed6e833e2b1f6794675ca74f5b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x4601000080000000000000000000000, 0x20000000000000000000842129fe800025080000000000000000000) :=
  ⟨k 4 5 4 4 10 0x4adf4d379af838f6587f978c1ebcf3d46c9e4eadbec060354ec7873d3e103ccf5e7f0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x20004201000080000000000000000000000, 0x2000000000000000000084212dfe800025080000000000000000000) :=
  ⟨k 4 3 3 4 4 0x527cf8bd3223⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x804201000080000000000000000000000, 0x20000000000000000000a4212dfe800025080000000000000000000) :=
  ⟨k 4 6 3 5 12 0x66dc7e2b12f916764c9addc204e1828b18b93f264fa982c5793231676bba5ba463da681f4013be7830b55a27dd4c8f4bd5b7ed8c498b673269795df181306173423⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x400004201000080000000000000000000000, 0x20000000000000000000a4a12dfe800025080000000000000000000) :=
  ⟨k 4 6 4 5 11 0x5f2f3a24eb870cf0cb9b27c4e37b1eb1ec482cc74cd138c16734cd28c4204d2a7260b86735b5e240e41dd199c58ca0742421cf0b460a19e9789c3e1983⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x4201000080000000000000000000000, 0x20000000000000000004a4a12dfe800025080000000000000000000) :=
  ⟨k 4 7 3 5 15 0x28f1bb8b36f29af34cec594db2f4bc4ed37338b269e073d2c9f7354a945b7b0148f6030e53775058600c3867b9a74b59338d006fb5db98646e83747630e30d02f4be4ea9d6eb270e63771d66c52d63dc48d0863daef6e57cc3e5c9233bcd12e04f2fc765d16f897063c1e177354b8ed9478f65e5b25b334919e76ff2dc785aad92c08b8903cd391a6dfad4cd7a66dc7198e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x4000100201000d80000000000000000000000, 0x20000000000000000000040049fe000000000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x627fb8e596dd7dab83df2b575f7a6a49ce5766ff3358a657acbce6a9e1739c5a60198375f8a3d310fda7703fdb5e98dec4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x4200100201000c80000000000000000000000, 0x20000000000000000000040049fe000100000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x13974f37826af84ede1596bf0b91b54866238ce967ae0bb7b8d8e774c4bacea269badaf5d2854e33b59f375adb74e66ed356e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x4000100201000c82000000000000000000000, 0x20000000000000000002040049fe000100000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x1d6ebf144ee39f23e60b7cba8dfe71401a8cdc62b5284df4bd879715bc7937cf6ad06f68312e550790e6e98e6862334891b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x4000100201000c80000010000000000000000, 0x20000000000000000002040049fe000102000000000000000000000) :=
  ⟨k 4 6 2 5 8 0x59a94b5fba70f6acd36bf2cddfe08d33576cc733364f04e31ca1e2312a182ccd4638cb28c4a5afc4b24d1e08470aa5dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x4000100201000c80000000000000000000000, 0x20000000000000000002040049fe000102000010000000000000000) :=
  ⟨k 4 7 3 4 12 0x257c88ef1b5addd1245932ca1f4e0b50f55d53c5ceb460d84cc14a93828377a48d93db365ad79ed8e3d3ba69cc768e6e9c8d5bee90b75b7fb5f8588dd53bf4d9177ad08cf9ba8ae112b64f64fd41982d13a339da273154dc73351bb9cd9ecd91b64d86ad48dbaf99eb66448326e8de3271943b96d6943609603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x1100201000c80000000000000000000000, 0x20000000000000000040040049fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x85b4dfdbdbf48b556893136c645c8f8bb5ea10a52739a479d68cce69d111cb99aca85b9cd589d58f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x100201000cc0000000000000000000000, 0x20000000000000000040050049fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1cd4e04d16c4529a6767f94f2927caf1de01abaa7859576b3e51dfe5b7eb348d39c5e4db27cbb75a300ad4b05b54a5b64e66d52b363cfd5484f01a0bc5f0eac86f001af5da8eb31aa4034e6634f983339b2b646a77ba607fa15bd5ea687237c99750b5a42260b46fe39bad29c3fbb7d037b9492ed61ec43775cf8f4df681785a64c87ba5f1b38dab65b54519d623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x40100201000c80010000000000000000000, 0x20000000000000000040050049fe000040000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1cd6c9d66a4dd39a9c7a62db3481388b376b11c3088cab764d06bd7ca75e0ce76fd1d2535a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x100201000c80010000000000000000000, 0x20000000000000000040450049fe000040000000000000000000000) :=
  ⟨k 4 7 4 5 14 0x1936801d496509893d938cf37406e9403a7334dcd83bd34e2cd31f576bf598d7535f2719ab9d1b92dd6d46b9d68f4ee980cd686434d28ccd6280cfabfc98d12e897518d8a7053cc8b3ae73f588d46bb7c7f6897d48cd869f7109cba7afcb78b9e6a5957594020f6856d6615acad5ee5afacd956f1275204764db277d53c6ffa03fab2e9d694f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x100201000c80800000000000000000000, 0x20000000000000000040050049fe000040010000000000000000000) :=
  ⟨k 4 7 2 5 13 0x59a37febd4bb9e46f5ea47591266930efb9ea30ef327335e88c59b65b8f0b15bd791f3b6cfe7cc2f4c17143ac88230521b84d5df777264e56a938de9a738db7567f0623106a308f5a4e64b9106f627df23b7925a086de98f38db650b4efb2c3f16a733e5331ca773e03365b2c3d19a8c06837444e3c7a69dd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x200000100201000c80000000000000000000000, 0x20000000000000000040050049fe000040810000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2cc9c13b85fb87590d62365ebd93462294f0b2cd5701a0cd14a7e49cd956b123dd669d7d5e25a9484bd4dd75a39bc5a734cd112b5ef4e7364d1985986ce6bd066a314b31a87e47446933c64f331aede78259923e8756f4c9583b0491988cb2e31381f4e723419d58f3b5e54e7237abe2c96bd7bcc436e36437c9a0d43e130dc8d1da4670b88b6d0929e1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x100201000c80000200000000000000000, 0x20000000000000002040050049fe000040810000000000000000000) :=
  ⟨k 4 7 4 5 14 0x10bf40b519daf1e73479a939cf50911301acb54889a7314fae17d40b51b9363252623446dbefa93988eeba6793b13eb8f79a2f8ef52e1612acf617ca27a9f9370b4672b51844cb63b621908cb2e016bcdb270bb592569bd324c27cd463ce0bd4813570b99be91ee6099813ab3565ac4c06a97466e3c4c1e0a16a9773f1625daea49362446ea391a3dd39c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x100201000c80000000000000000000000, 0x20000000000000002040050049fe000040810200000000000000000) :=
  ⟨k 4 7 4 4 13 0x1d4ef3dc4ef5f86f978e29e96b569ddc716e96bd882f8c6e537af0b6a9e16334bbbedb270a0169d2d32e2ff33d3cc8b24b1effb87b1c9b631d03ad34a6e963d89da77811ebb281146b4e4879d2d423e233⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x1012010004a0000000000000000000000, 0x20000000000000000000040049fe000800000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x27359a2a2173950a6640354a26b2b5f05d16162444d960fc661e63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x5002010004a0000000000000000000000, 0x20000000000000000000040059fe000800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2b456990d7474315faf47a0d22d1c903e40181395552bd83e05267b924d2a4cd6b8257fdc9019db0ef3a341a4c60459d60ad75519cc32292f5488b6ad716dccd0a262d722617fb252611ec0654f52809bac39cf28f3d9f8de2c5607259a98d6055f45fec8f00c499a89085cf91aa735a7495ae01d982d409598d7c89f065422deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x81002010004a0000000000000000000000, 0x20000000000000000000044059fe000800000000000000000000000) :=
  ⟨k 4 5 3 5 5 0x6521be58ae00af175305e03e699ce5cdc521c0c284b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x1002010004a0000000000000000000000, 0x200000000000000000000c4059fe000800000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x1682dcbd8cd03c93d33551ee7191ba74f1b47b926ea6b64c9a2464cceb1cd1372759ad13c9437cd13892cf7347b9c25b0d0b8db2aa327f95316e0b3ee176a5af87a26295afb4496ae8854eeb5cbd16b98d52c468f752044b650ae9ce0bb5c57375894738043d489e6cc536df2f13ffc9837739c8fc6e0a235e2b60a8923f2deba9a45c4c77adcd644357449ce727cdf34425813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x500201800482000000000000000000000, 0x20000000000000000000040049fe000820000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x25247aed4e2d379b6a09c9ad78822ce861b72dac860b4d589c1ef348654d176ebb67bc964a9c5a68304ce0e06cdc4ffe235783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x500201800480000000000000000000000, 0x20000000000000000000040049fe000822000000000000000000000) :=
  ⟨k 4 7 3 4 14 0xc6f2a0f06d86660952c6d60b75b79a4a989f4b735fc5639e66340b86a0dad73832674b48f4147e85ce295e26397b5a3314abb65cb022d39c9530663749cac48385ca5bd6d71ed781abc4925ce04927033acc6e06c916fb59975cad9fdb3830364cc83a9404c06fb756474455f5287c163441c1636ac10240e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x100201800482000000000000000000000, 0x20000000000000000000044049fe000820000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3e766f6d72bae47319536b051e2e48f3a273c1c6df201388e76bc0680dc2d80dc2db785749baf816814cc71cc16580b70e6c718289639e21504703d493fca915f36be6005f1cdae48864a83639daad372c5693fc4f41da9b391b6779c6d12b52e649d2db600396496be1124272ca914f11e56636c533a71b52bb511fcf3883d512366b4e36b5e54c1e0d466a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x100201a00480000000000000000000000, 0x20000000000000000000044049fe000822000000000000000000000) :=
  ⟨k 4 4 2 3 7 0xf68a4eb608f281ed687c58f169dac1e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x1002018004c0000000000000000000000, 0x20000000000000000000044049fe200822000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x8ce9176817cb83a5513349ba1f0c718916d5023cdb7ce66a5399a88cabe6d90e3b531dd36ce92386911906aceb2cca4466344b4396d99ab4d0fe95af83d04cc14e816c84cf6ba1ccd2cad3c003⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x100201800480000000000000000000000, 0x20000000000000000000044049fe200862000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x106a37027c91fb5aa9670b8365a60d248b91b65c2899be587b59edde743d493704161ad23696e35119022f783cdacafa4c23c79459d7abab745cc10be39b5ded43e17fe2d301e287aaed6eb81e84ed3aeebf2a31e273780b40f236db90d927278db8415a230a764e54d83cb2fea4fb51ca89c06c530adc68d4d22056a0c763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x100201000482800000000000000000000, 0x20000000000000000000040049fe800820000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x197731b5ab5180d63ec9ce0360b521daa7812ce958f509cc06d10a87de0497a4a86af0bbaf32bb54b1e1a542cdc0de6ec2e3384c7a7331d29a7e96c72b69549cb287d37894dc2bbe44f8582d34f976ac2b62fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x101201000480800000000000000000000, 0x20000000000000000000040049fe800822000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x176b1e0354aefd4913966ca434299ed34fe1f6c71cd95482b34993ead931370fa3db7db44c8bc3ed9dd99edd1ee68bc2d9713aa4ead96eb2cc4d34c8b69bdc6c86d13eadf2e795a5bbbad8b5023⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x1002010004c0800000000000000000000, 0x20000000000000000000040059fe800822000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x4b7cbad4ad42eb91ed9d6f965a54e8aeff201825cf3350b8f63af66ba509a8cf2d7f26e373b5111a135abad558e030f22743bc9df2b68600c79b4eac9d3e4f4e9b8241371bf2f2b4c884d8b06471f28402fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x100201000480800000000000000000000, 0x20000000000000000000040059fe800862000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x15a4b81f3db24fb629d93d503d337a7b9a3ea80d19ea817d9ebf158943d31391e3986767abe2dd345faf1e65b7cb12db87b13eb9289f568cc16b1fc1ce15f2bda118a088630496e1efcbba689e1f45bb44cb698da273cf10261d0f9367983a6e30f6dd344ceb7dbe5d0e4369b8f622e8925c8d0a111ede2eecf41801e1763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x20100201000484000000000000000000000, 0x20000000000000000000040049fe800820800000000000000000000) :=
  ⟨k 4 6 3 5 12 0x21b6aa596dd1a079b21b82db3e8d42d4a4660999ae2507162b70ff4412e0452c293ce873368e043075dadac8cc21c06e8feb65a5df69eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x100201000484000000000000000000000, 0x20000000000000000000240049fe800820800000000000000000000) :=
  ⟨k 4 7 3 5 17 0x3124902593f4f24150fea4667b44b817434c9f7f5460175724fd75324c65bd0fabba7cb910b06e0d30fa150f96c96e7521267347b88fae47a9e0734ebeb78c58a892c01614ec9ccd35a69bd0abe40747335d9d0e39f25cfcb4ebc90937af2df295ed65b713be9690eead0b3055d13d5bfa200d2103f2026b360f1c960ad43e890a596d438f70a7f5913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x900201004480000000000000000000000, 0x20000000000000000000040049fe800824800000000000000000000) :=
  ⟨k 4 7 3 5 12 0x39b07c563d1fc6d90b8030deed1d72c9da25e2e952fab42f53f5b64d7aa8e64c1d0c59ac53749d006d6a5d6c654d1d4df2b2d179a00a990daba9b536899076fbf3379c8727570f0b14b1ed966663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x20100201004480000000000000000000000, 0x20000000000000000000048049fe800824800000000000000000000) :=
  ⟨k 4 6 2 4 12 0x5cdde4354bc93b7f9b2608d9c391aaf6da659de9b8aa49b044376590d1045e6d27fdd18a39d68f6b2db658b97fbdec9391f9713⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x100201004480000000000000000000000, 0x20000000000000000000248049fe800824800000000000000000000) :=
  ⟨k 4 7 3 5 14 0x15d23901b3102176193071c89cd6db1964993ff36f1371a1feae7ba522c90c4b91e6d62e127d5d389e76c0d39b079a16e9b2127c8849c65ebcdb078e7d7d59a4bbdc764b82d62fd639c0cc66bd56c15b27a498ecbb5338240a464374a0d54bca3a05d8c14a9e8f0b61a0a87056ae4982d9fc6f5e7c127c3f2f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x900201000480000000000000000000000, 0x20000000000000000000040049fe804824800000000000000000000) :=
  ⟨k 4 6 4 4 9 0x1cb6be500874bf580d4e09296605479c5eb6f9303d8b069912ff2eab67b06c0118b6ac97b4407c0f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x20100201000480000000000000000000000, 0x20000000000000000000048049fe804824800000000000000000000) :=
  ⟨k 4 6 4 4 9 0xeca664f75c589eaa41d7aec4d5c4de2f0b4cc9e189cd73496af57b5345fe05c52ebf27cf021b24e286c91d9321af5c66c1fe46106cb4d9f0d15a0c2a66ca67d901aa5897fa15a55d061764f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x100201000480000000000000000000000, 0x20000000000000000000248049fe804824800000000000000000000) :=
  ⟨k 4 7 3 4 11 0x55f498026f9b180db2e87360e7ca5998d24fd929ec36cb99079f56e999b25e0774c9a0a58960b6217ae054d3996d0bfc8869e539cb049684990cd4841c55ab39ad7d0ee6c159c83162b456d0daf1562e99e6d3a55f7299cd158af6503acdc7dab39b0c9781f150de9b0db0c5d93c2f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x5002012000a0000004000000000000000, 0x20000000000000000000040049fe000400000000000000000000000) :=
  ⟨k 4 5 4 4 6 0xc3488168b6e1688753e783dbbe8b85b6ffb60977fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x5002010000a0000004000000000000000, 0x20000000000000000000040049fe200400000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x225182b7cbaf07384fc68d17f93a4282d51f900e466a179571a6ad669d1f349e1e001d518ff335ff234d56c6d1a603460b6d127ccbc33c7a3e4faa464cd79a43e380c499e6886845d668d7e3dd60b54654e978e2b42f3e6399034e8709a26ac33c76a83edfb273e70b773418699ef8634cc70b60fb6c55d1267a1958977fb0ca2c012f9525d50a44bb0dd1a5233f660a310b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x5002010000a0040000000000800000000, 0x20000000000000000000040049fe000400000004000000000000000) :=
  ⟨k 4 7 2 5 11 0x22e949f98244b5970954b5227a5dad83c48c63360f20f360f126f523418ad1533e911076dc7c2faa91c16bb48f2670ca9865b8c5c339ddb9c5dbf4487463860b72f267d25634d96abd6d1eec1ea351bcccc783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x8000000000000005002010000a0040000000000000000000, 0x20000000000000000000040049fe000400000004000000800000000) :=
  ⟨k 4 7 3 5 14 0x8744f85d63d5416d79a867a9f0f18a5de243e60b6283dda20cdce7454ba4b4f68569f3056270596db7fdde276dba782519c173917d95efbc53e195341b77891885b7878dd224b3127ce0644e07ef177abf96bcf905a0d4ad73c3f27a391ac79e4877796df2c4e634ab89d73459134e3e79bf5783cc783b530c4c9b85edfbccccf2cacd6eb6f75c826ebf3e18d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x5002010000a0040000000000000000000, 0x20000008000000000000040049fe000400000004000000800000000) :=
  ⟨k 4 7 3 4 11 0x798045d17cbb55c87fcf3e4da6dc6c2b94916d582d0bc294053c305a9926695c8e554fbcf0e960f91a7146f245f6242198cf26a548a60b65223c1c2ca519c31a76b038f4488e1e2d5da98f93c7918e44e7cc86894e62db⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x5002010000a0400000000000000000000, 0x20000000000000000000040049fe000400040004000000000000000) :=
  ⟨k 4 7 3 5 12 0x59b3452fc8d70a69974a961426dcae172af2af58a98f805619fa1ae4236db74867305a35c8136d4b44900a62db4ca370a7cea4f9f025a17a3229be42f21953a59a09d14f9e0f4228c7e99f9e19f069dfec7fbfb4c6f349ff979af81fcf5a0ff217d2b56990bc287cf8966f0d56a642f91c53948d10d82c949f7c168432a6a36730798f06b90be5257dcafe907aa5792b31be31a647b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x5002010000a0000000000000000000000, 0x20000000000000000000040049fe000400440004000000000000000) :=
  ⟨k 4 7 5 5 13 0x2f6ded351da643ade847a385b7ff23c4df61a193ac4695c6d2ae55d21b1c73a4592ad32fe19574ab8918e450393e7235f02650f81ab04e5fa5c33e67744b73224ad06a1da690ca983d5069532adc6d9621ecbb9990e242a6dceab1aeb70ab3b742c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x1002010400a0000000000000000000000, 0x20000000000000000000044049fe000400000000000000000000000) :=
  ⟨k 4 7 4 4 15 0x12df241a47aace8f906062b55ae5ef23b50abdf033a62592dd3ee9af8039fbdf247bbfc9eb96757d9c9531234dfa619d069a0d2af8a9968588c7307a11abd699319d2e3b634c5373afcb70be75d7bd3722db864f5c291e434bfca16d5ea406dd763585c6918a98f01d3869cc46a1eb37323de0bc6696b3446916f5ae47be299186507e03a70b079d14bf205ea34f00f3319f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x1002010000a0400000000000000000000, 0x20000000000000000000044049fe040400000000000000000000000) :=
  ⟨k 4 5 3 3 9 0x6a601f2368f332d4c9d0e27a27cd1bbd6f346bc46bd53eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x1002010000a4000000000000000000000, 0x20000000000000000000044049fe040400400000000000000000000) :=
  ⟨k 4 7 3 5 13 0x31713e521a6dd28a18a4eb2662918cd91e6408bc639fac33c7c004c3116f5b0dd1a93542f8b21a0b0321b010b21c66e9f3c547d9b75e962312fd50ff3e2fd719238f10fbac93e5cb37cbf724af14a2bc17168f5747c557d378b21a67c71e3cd39f8d93c1f5993815ac9c8685cd352191a01b0590d52f460354bdb38a8fe483d2eb3eb078f3319f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x1002010000a0000000000000000000000, 0x20000000000000000000044049fe040404400000000000000000000) :=
  ⟨k 4 6 3 4 14 0x1175d1e9f7b4010d3512ef44deebb91acb52f463ddf6f59ce7a7bd08c4bc7d44f57d8201e96cb40fc798cf9c66ef967f5aaa789ecb9dc94c975911a6913848c96f0f2c4685a37⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x110201000884000000000000000000000, 0x20000000000000000000040049fe000420000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x59b55454b5efd19ae6dc679c79e6761b668349bf162119a0c323559fb6c3dc410d52dcb074eb7eab2a0e86a4994cd0fc9c643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x110201000086000000000000000000000, 0x20000000000000000000040049fe000c20000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x115151be8c872cac73f4e8e572f53208795acd06390565cd66e1e17c683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x800000110201000084000000000000000000000, 0x20000000000000000000040049fe000c22000000000000000000000) :=
  ⟨k 4 6 3 5 9 0x1cf56173530a4e58ab27c5319adc76065cf96e32924e834674b71d1e721ef9f29e2f1fdc2e6ccf95cf2ee8b729933867e973cbb9aa0c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x110201000084000000000000000000000, 0x20000000000000008000040049fe000c22000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x4644e143dd5aca744e79af8dead068a744720ed4dcbf3b8563dcd486e5c160f9ea6893ab13e85f21cf3ad4b15e5baf246614ab6e6b168b63be8e4ed7807989756eac78a6499d6e359be91ee154ae5cd324a1c7bd4d72f6b072f72c1f2d46fc7850060f1e4653331cd03b5079359a1594d8b8cdd7666b34296b01a156c51f8c23bb785ee79d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x110201004880000000000000000000000, 0x20000000000000000000040049fe000424000000000000000000000) :=
  ⟨k 4 7 2 5 11 0x76d1725ed5106641a4c9506847c02b9dc7b397198c973600350624d188c2996a10508bfea16172724830eb4499086dd732133122d293ccbd6132c16e086039572d5d217364d5e520923215e0742fc2f55684759d2c857734463ce26b8d0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x8110201004080000000000000000000000, 0x20000000000000000000040049fe000c24000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1cf0a1233353649e306965b2e6797098d387758c82f06f9ea88b6dbea6dae4ec9846949f0ee879f2e06352ee0cce96787285c06f834e980f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x510201004080000000000000000000000, 0x200000000000000000000c0049fe000c24000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa44a96b9d43a5afa213346a13c7496bd8775b6592a31291d0e96a0cda5deebe58a607589b78d11ef971b1dd0dc48ceb5db73da5dac468b6dfb22a85cd46f920ec6f5a2d509381f0a1248df3c3121a38411d173baf7803⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x110201004080000000000000000000000, 0x200000000000000000000c4049fe000c24000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x1db67048fdbf809f1b03cf0980da5c9a178f320e580d150182418c91e615bd705f2c014d8c73200e4364bf0e98cb38f31db77b66b3f1dd8fead9516f0e462339a65f36c8d4983673da27019cd4cc7246e5857432aeb1d005f8c04769a7f198e54e03e2dd5afea639cd9a550b9dcfd4697740cbc4ea90459ab1347b5ca8d34f2ce188cd7c886e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x110201000880000000000000000000000, 0x20000000000000000000040049fe004424000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x272379ed1aaad137344687c07b4abb0e56e775a6835392b739a572b73507630acd6329cc7359c6210841e67706341c892fffa384d53c10f0b01e2ddefdc72fdc199cd1476d9eb4e66f8618566346aa68ae579cd1487f649eeb4d19cd0ef98dd3cf3c51ad905a6188c13397ee5589b75344533b18e718a7d4d939d4f7118f7597077a7c22180dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x110201800080000000000000000000000, 0x20000000000000000000040049fe004c24000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x9cbf7a037cedf3cad426db61951e72a237adc99d384b650e04858a8131505026294264ceb220c6817d1977552eeb4a2eebc3c060edf44399eedb40baaca3afdc8f01aed7ef6fd1ca9e05b301daa1e8785926aa8ff901b8d56cf764cd169a215c76d549302f018d7315c1f1e07ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x110201040080800000000000000000000, 0x20000000000000000000040049fe804c24000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x14768aa6d8cce634c6973d4a0e1b8ed411cdcb1da3dffcbf33bf18a2e71b55682873941e31cc26301ce5038f0bf563fc75fcad79529b9d7005cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x110201000080800000000000000000000, 0x20000000000000000000040049fe844c24000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd6e2a43be8557e35cb8d3d54bcba84689dcd130bacd68d0c7859d3c4bbd15df557ff23d89c5d25de5cd0213d5a3c69e1e03048355897230c1241083db8496679fad8ee1e7311e34dec7a9f3fd260428fd6e30f7ee6db7b27e7858162b4bbd1032ef4200dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x110201000080000000000000000000000, 0x20000000000000000000040049fe804c24800000000000000000000) :=
  ⟨k 4 7 4 5 12 0x17277d5e6b6ddc66177348607ba80d35b1dd6980d9272352df28a75e5eaa2c775a669e1c8cd7ab11b96cb87a958f5fbf90ad3af0f65718adb23bd4b91a2db1d5e28f7ebf53879d6633a7a973d14efc2d970f4ae5f3e1f943a6d93bf0f5270e5c8ff2e7f5619a5bf4eaff2a47598c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x400300201000880000000000000000000000, 0x20000000000000000000040149fe000420000000000000000000000) :=
  ⟨k 4 7 2 5 14 0xa362bfa6411107136cff45e2927ba1a7d340fe08755ec087e9a6e47b06178e46825f7deda3fc6894e00dbbecd7e44d01932c66b743412fbc068cafa8a9cc4986e5a29964b70bced71b1c96c9c698923365a3bae7ea02fba1de8ad51c8deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x400300201000080000000000000000000000, 0x20000000000000000000040149fe000c20000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x175d5ef39aaf81cb6cd570acd2bc466f92252a85e7e31cd4d61f8b5be9c2e8b53bb0dab7cdd6bce7385e4eb34298685bf359a87b91177ce12eb91ae2474b77d52a6d5ff4955e9385e4685f2e1782df9de57bacdc5aa685b8b7d80d46e003a54263b853a6a9e072dd30deab9d324c832d47d63b4cff3fa7063b6428deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x20300201000080000000000000000000000, 0x20000000000000000004040149fe000420000000000000000000000) :=
  ⟨k 4 3 3 5 5 0xf36af6107bf7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x10300201000080000000000000000000000, 0x20000000000000000004240149fe000420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x12955b8ac34b018ade3c56837d3eab32dd3a42ddb3e56a37c1d33563eb765e658f3456263b6d30e2c63362bc13f71e02487a58a81d0be9a7432011870c772e26d9ff4f7ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x300201000080000000000000000000000, 0x20000000000000000004340149fe000420000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x129acde98399649be0f34600d32f53a70415be6aba644690d768570cda6e501f2ba80cb451b90d32cdbb2dd3eb30518c862a6dc2a8e3cd0b71a8d35d2d46b1f5ba0feae3419a9ae96c321a7403a3a73a29346feb2711ee9d0fa59964314aa995add2ce8430ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x500201800080080000000000000000000, 0x20000000000000000000042149fe000420000000000000000000000) :=
  ⟨k 4 5 3 5 7 0x46dbbdf6817665de25ea493f5ea9092dc7fb4d325c81d39541a05aedb6f2407b8c0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x500201000880080000000000000000000, 0x20000000000000000000042149fe800420000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x55dceeedc2bdede388cd2647cd37b3ff8e1bcd818560cd06fbd78a7849635d8390edc72360fc069c8d3260491a344cf546804f1d8d13e378b26f8876e7607f8ed414e96c381f6ab3dd932aec921ce69823fa17172b8b8008e381bd3a5a24944c24f1fc2045389b1378b8034fc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x500201000080880000000000000000000, 0x20000000000000000000042149fe800c20000000000000000000000) :=
  ⟨k 4 7 4 5 13 0xbfeaf2ef3079e27268421aa5f5303cee6b468a5cd68d206059d314bb089e474c7c487b73f2dfbf3c5a27d5d8df1ee5f9f5ee64bb1e6557339dfe9959a6c7c331a75e192e0615fe5140bf0df37ff44dffe9bbb2c98a57bf8eeb948a5e9f563b6888431a2d19ffd761a38e698181609bfda4e3c022603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x500201000180080000000000000000000, 0x20000000000000000000042149fe800c20800000000000000000000) :=
  ⟨k 4 7 2 5 13 0x2f23431b979d2cba57fde58c00be8a78d4054e2d7221873d559b61039a771db3c078d2215c4c14b9f1d556971de26aa5ce0644f36d67e0f3455a55f86b9a6e0d306bf164db5c85ec3f1c30c00af6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x500201000080080000000000000000000, 0x20000000000000000000042149fe800d20800000000000000000000) :=
  ⟨k 4 7 4 5 12 0x154068d6b91205709ebfc0d721143a6ab89bbc0f7180c119c341567451aee0e9834de3691fc2f06772be90b9911f6897ca0259ec32c58163b69b937ce688fc603e1fadacfbf00e8ad7f035ca874f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x100201040080080000000000000000000, 0x20000000000000000000046149fe000420000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x2523344b4bb572e96a17993af71d60096e696aa34126036c6aae5a731c91332dceac682346c0c77f223d5eadc19685aad70e52cf86235c0944d52e74e548f7aeb49532c4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x1002010000c0080000000000000000000, 0x20000000000000000000046149fe040420000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x154292ba423c47927f2026265bf9f833519ba3ab13827ce23419a73d2f878b27f2750278f5f88968bfdccf41a036ee036c69cd8696eb2df076a0349b6e976754f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x100201000080080000000000000000000, 0x20000000000000000000046149fe040460000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x10f5e01b6fb08f75e2d0b4596fc7f3c0992da9b3c00e8f4b2da55fe20cd81fd6ebd5cb6ca50f9635755c09da0dc3364fc49716436da87cb09327cdbd7a11cd42b3d833c697c592d13e24c2f15469c7d5e2659c0c7999f1b4c6f172354bf5f03848926bc27ea5be0c4669ebe58659d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x500201000081800400000000000000000, 0x20000000000000000000042149fe000420080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb9e8119877b2af229e2db5f8e749b162b70b8adbe6a34626c901293b2d0e31db79f89a13fb3dc9725b8fe87a771d7afe286897af6d808b93c62dc90391b67913e9d2661a49cd1e6a53f18be4d0db6d051f160f500e9a11a1b92d63ecf5370aed6813663564b79fa5a180518a7497acdf39a8f18d1c9c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x500201000081800000000000000000000, 0x20000000000000000000042149fe000420080400000000000000000) :=
  ⟨k 4 6 2 5 9 0x55760877d7c6e4f541a043db6af898609de3b56776088631d9e6abe2fffa37c89f48c301b4d2a35f002b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x500201000881000000000000000000000, 0x20000000000000000000042149fe000420880000000000000000000) :=
  ⟨k 4 7 3 5 13 0x22c247b0b66ac4e492a21c48ddd844d73a1c16eef4c930b9dd8453f1b5767df14df8615eaeac17d36781db38c08fe334f3fc9e685a0f5453e4c63a47f6ee8565fc20c877b60701a6837460306c94857db3edbf5e9c53e2f869710ee5db6c9d8dc5060a9229bd31a6aef3ad4a38655da6f13626c532a6e5e3d163⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x500201000181000000000000000000000, 0x20000000000000000000042149fe000c20880000000000000000000) :=
  ⟨k 4 7 2 5 11 0x8764f7571f2dac35dac715aa5c8ae3644f120d9c2b15a17973e4d9c2889b577b4e80799a87b18367db26fca0a3e2c13a289aef95004effa75c69d9d122ddd20cee800f33b4dd0f670af86c373b9d2b2475af9dc0609bda1454ec7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x500201000081000000000000000000000, 0x20000000000000000000042149fe000d20880000000000000000000) :=
  ⟨k 4 7 4 4 12 0x2469de55ceb8e426b9cb980d13b91afa3785cc43a5dd07635c81e344ca482e7e5389a873a675d8d43b31cfc1ae4c0d631aead06b153719eb002f13b94c0fa81ac068b508afa0f8eb61afcd54060445b63d0ca54fc7c35da0716ecf7a6177c5f1d8f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x100201040081000000000000000000000, 0x20000000000000000000046149fe000420080000000000000000000) :=
  ⟨k 4 7 3 4 12 0xf6e9e334cb3a1edcef89f19b4dd499908d97a9bbb013a8d63b7139daaf77ee7b56823b1ba4ab9df9912c4e3360f7ef0b96b934f90d39e971b440aa7792c54484edb48273d2deb41af79802749572aebb7b515b4dd2dc0c1fb9e683d2da6f84399685b560353bfab8fc6a2df1db05b6336c2710a99d4d4572dc22d9a7252ceb2fb6c6243a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x40100201000081000000000000000000000, 0x20000000000000000000046149fe040420080000000000000000000) :=
  ⟨k 4 7 3 4 13 0x1a689d139c9ee14b18813e2c944e8b8ba5a739616d43c53af7087927a887e441346a5988e065b74e9c39b85c0bb88da639535eae87635e16df3a178b5a6b4dc3d8109ba0dcbe2ccb51b0cd3e3f81d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x400100201000081400000000000000000000, 0x20000000000000000000446149fe040420080000000000000000000) :=
  ⟨k 4 5 2 4 7 0x4656b892af86be04332570ea735af5e60b8dcb124d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x400100201000085000000000000000000000, 0x20000000000000000000446149fe040420480000000000000000000) :=
  ⟨k 4 7 3 5 12 0x73515c88b5ab22c73c5ca911af8e64921d64f0492278b2e45f045e1c5c8e1c510ed8c0992a165b489b9f58d40cc6b5fe08f963e5f3aac59d50e198adb5d2351aadebceb32bdc0bf8fcb84bed6bc877334d3f87f1b0d93f08322c56c69361fee53c0da2d5d973521e3e2f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x400100201000081000000000000000000000, 0x20000000000000000000446149fe040424480000000000000000000) :=
  ⟨k 4 7 4 4 13 0x9afcea1cd5331a0cc1dc76e9f967d51a5c3362ddb0b4c19a5c3d3509999cd61a4fc0ed43fab898250f29f181663556973b9fd5f5799114e1357b912471943fa69086614ea9a8d63a77eac1b2fd68b04a2ddaaec3f09ccc6c779e097a5b577b4ef53d6409e5826c60d13d4ddd39634697c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x100201000081000000000000000000000, 0x20000000000000000004446149fe040420080000000000000000000) :=
  ⟨k 4 5 3 3 9 0x11b609af03c8689f95d0639c96cb342e5399c8f8500f99f1b566b65f869cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x100201000084000000000000000000000, 0x20000000000000000000042149fe000421080000000000000000000) :=
  ⟨k 4 6 3 5 12 0xa8510dcc9d3463dfab01bd7f94b369a611e3d1b9ab1e8c1e6e334a907bf572cf242f540b91796eab6965bf15e7ee6d9eec9e27c605b5d5f67aff53afb31491b121623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x100201004080000000000000000000000, 0x20000000000000000000042149fe000425080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x884d52c7999acc8b633999dbc0670c7aa07aa7c58289725b8cd4bcc85625d2b1c1261f0bc08e9b2e8f1ba154a5ccc9240389b35d76f91b88d33226eb4adcc87a74a67b5d977062b64e35da185fa5d8f0bd5b39de899154a1e1ea34f32342de8936aedf95876385099a747aa3412caf4b870623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x100201000080000000000000000000000, 0x20000000000000000000042149fe004425080000000000000000000) :=
  ⟨k 4 7 5 5 13 0x179b2fb7bd34dc1c9f0813cd1201eaac9a6f25e0b1e17db6ce24c3d4a6bd504674cd41363b52ee6443db6957c47f08f7a5e0d53da5ccc954e540b10e90756959b92f0f01b64574f95523f046836cf997af3ce1a5d5300edf1e16035cc22fb0f91f50ac52a9e67afc2c19d3a48d623ec9b2f4c3b8eb0a6f6392c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x4000010201804880000000000000000000000, 0x20000000000000000000041049fe000000000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x1ab45fb6f9f4ec1067926e814faa816b01f2dd19374d65f9c006e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x4000011201804080000000000000000000000, 0x20000000000000000000041049fe000800000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x94e7704f5288455cdb274d7696ee5f180cd4af4cab1460dc1070033b6da64af65e74ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x4000010201804080000000000000000000000, 0x20000000000000000000041059fe000800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x114cfb5b6406380d1ca74d56ec3d5cafabfdf6987439db156c8235266590aec72e00dc635ae756d586acdc4249bc67fbd171bcb255f28e9b0e86ab946aadf326b739db3e4d0c6b55a543a7e3d52dac5758a433e36a5acb2e35003c2c5387e0f60b93d013f86dd78359b957947c9ad1e6579370b718adfe0be34dd0cb51a264deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x4020010201004080000000000000000000000, 0x20000000000000000000041049fe800000000000000000000000000) :=
  ⟨k 4 7 2 4 15 0x354b680cd6e52e914accf2e4849ad1bc49c567585e274af0dae5e46e37592e070a26d1aeb20ce5bbad7270993e1ee046f5c094b5f03649f894c1e35230da0c1a554a32d82705e15d685a2cd566129b60977d94177db35f3dd37ace8cb20ea6d6ad732dfc688e4cb2aee6d77425da65c8feb91a4bd11a1197d5abf0ebcb09bc1142d36c10cbbaf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x4000010201004080000000000000000000000, 0x20000000000000000000241049fe800000000000000000000000000) :=
  ⟨k 4 6 4 4 10 0x18e1e85c7b3d43e826e1fa1c7095c806127591ac24235a24c430cb688421278cab65c3fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x20010201004880010000000000000000000, 0x20000000000000000040041049fe000000000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x11dcbd7b595e56fad6df2c66234a6835090987e964fc7bf019a1078f4d06e508db2cea0683ddac3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x20010201004880000000000000000000000, 0x20000000000000000040041049fe000000010000000000000000000) :=
  ⟨k 4 7 3 5 14 0x29ecc155309aede0f7463748d0df5f6a13130a5d6f3bdcd43c24d9bb391b64734cc86a1759e2319d6e9038d0e4c6cbc342779b2e99e860c16085dcb1182f94a78a46740ce46c0559270559ae20d423d7dcd1fca0683b1c66f215ec6c38ce13972a35d9759f50ae3c367aae5e0b013506837fa7a6eb43ea26d96434eb81a0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x20011201004084000000000000000000000, 0x20000000000000000040041049fe000800000000000000000000000) :=
  ⟨k 4 4 2 5 5 0xd50f81368a416403341853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x20010201004084000000000000000000000, 0x20000000000000000040041059fe000800000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x2523c36feb55d06c8d0789560c1e6c14f72d35d06d0a63c1195a2d01261b7d5dba0ec6634406dd15093b14775a5535b8e76da651b95f47590ff8d6ba25d8335760370581915d7b4c83b173d5aba4d3266a069b70ff4f1682e0dd98530ca1024792f6fbef5fb9bb3649d40c47eb35071e6f5d2d75bae2c724b81be5079f4dcb548570573c5255f4d1be9b30a72931541e794c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x4000020011201004080000000000000000000000, 0x20000000000000000040041049fe000804000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x56da5b5bb23c5247b2d33d531982c9341cad8a6f9aaecb58f17ed5ec83b24b2cc783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x4000020010201004080100000000000000000000, 0x20000000000000000040041059fe000804000000000000000000000) :=
  ⟨k 4 6 2 4 9 0x2a716ae67990749992ef3c79cd069b724f17f05580c93598a68a004934ba6c362b15bb92a77b7a9e0a1d73acda7c9eb67c0e08abdccd7cdb14f06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x4000020010201005080000000000000000000000, 0x20000000000000000040041059fe000804100000000000000000000) :=
  ⟨k 4 5 2 4 7 0x19b488ce8a455dc67a6701bd629d36f14600ddc25e614fbb10763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x4000020010201004080000000000000000000000, 0x20000000000000000040041059fe001804100000000000000000000) :=
  ⟨k 4 7 3 5 11 0x28ddef241ee926c40bcedfacb7b2b9d891123c19ae0f81ae436649d6cc13956196d41c72c78c8b275b27b28ac136534a18933182f083f0b95365d733dd32dd1b89f7660b4b05b022e59a2bb7052907b022e472be0cf358261fb3bd20e0c860ec3b2deb4c83782d1b9c2225bade6d25c8c3f8abb2e6969ba76ac6cb5800d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x420010201004080000000000000000000000, 0x20000000000000040040041049fe000804000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1f2f79a4d3b5e5ff848cb6f960981ddc97b942443833b9ee9d6982e4c530f8376045cad9db6bbb2f6b31aadaaf210bc5c530c0cdcb1eee9db3c229cedc8edd09ba02f378b6db1add8618d76ddf231c10996dadad7d978b2cf5c2b2c1385b95a8784c061dced69baf0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x400020010201004080000000000000000000000, 0x20000000000000040044041049fe000804000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x8b50ba66060c8201a25fbcfd6419f2d3a1ade6c0ba0cf19d657303425b6ef38dedb30d7699f872d9260a0be524f879375b6ed3731ed683b1d670f1cc4d91b9629f2e5b76b7af36f083c18634a0568b6ea5bf264553ec855e4e8156dba56260c3192a1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x20010201004080000000000000000000000, 0x20000000000000044044041049fe000804000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xd972fc014a21634c396fdf058b944a033658185775d5af6ddbbcaae760b24c7277f0c1bdd7933b936b71a67927c0d6a8646279b7812fdd6d8ccf9b646f4e2b453af8dd1780577dd82706725eff733fc97e1237a765e160beb74630b6cbd972f2334e1f6f7ec9b6db122bba31c9335a85271cb1f22cb7863daf80f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x20000010201004080000000000000000000000, 0x20000000000000000040241049fe000000000000000000000000000) :=
  ⟨k 4 7 4 4 11 0x34d5868a57e5301b8957210b54ba70e9b4b2c3a1d8f11adc6a984e85bb2a3a56a58092638eea866934c93828ad52c5c29c575bc01e1649b1045532820f335b3f17c9f536669c19a9576414e53c585a2520ce523c1ad498229fa3e00aebb70b0182707b07e1e3ccac2b31d64d26cf4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x10201004080000000000000000000000, 0x20000000000000000240241049fe000000000000000000000000000) :=
  ⟨k 4 6 4 4 9 0x565009e997055828941f16b975ca97328e3e2fd6a6d1bcca69a659263052cb8eb9aa507830a6f934f2598e2d77a7c0634c8d51cc15623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x801201004480000000000000000000000, 0x20000000000000000000041149fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x12b75374966d94ad48932da54e298a417c6a571588d4a12d736ca492ef0b15b2cd070e9740a74599d6da2e94c3297c975b64833992a4c5acc96566e8664e294facc2cb2d9bcd0663cdc6db74bdc985956a901a2b639ed39395a63868ba9f745a96783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0xc00201004480000000000000000000000, 0x20000000000000000000041159fe000000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0x91a3ded726e9f05d70ae4daba4ad731be56db62e662e133386db62979370bcb2eb8a1d0ad91b6c30d8cc55449f9dd2380d59a3494a25664bac36d8726d5b2e4db1ff04af156b88ea8e42ae0ba9b472daaa64f386a24ec496757342bfed13ed9bcd2ae84436ae52c793be52f92ce8abb2db39425e99d0929e397a164d12675d4cce46bb74232714b6ed64cbd0c86072703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x800201004480000000000000000000000, 0x20000000000000000000045159fe000000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x5c95f8e0dca548950e29867429ead0b1eea5712e8559baf2ccc609bae27f56978c1caad3479283f57880d1485311435043c90b7ccd16dc040466339ba59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x20001201004480000000000000000000000, 0x20000000000000000000049149fe000000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x20d0af17e1ccf379ad8af270ca5ee48af816b15b0585e53fcdabc2c72d35aa4e8312c06dd4b33533d4f13f08ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x20400201004480000000000000000000000, 0x20000000000000000000049159fe000000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0x3b6b1795e25abcf96de1d976ddbaf9ad96311d68d948734c3716ca86c9d075aaad26b30d9ad9bf12190dbcfd9619d18e4066b449e930e0b54e9cea18be169d7f464d1e13aec9b0dd3ead5b274f8be82d7c454ecfb9a0d26ec097aa349990764905719e9c56e34576b92f13bf416e882af75b5cd62b4c6f73dca57cae26c958ceb05ebeabd7fa50f55ebfd0ebd2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x20000201004480000000000000000000000, 0x2000000000000000000004d159fe000000000000000000000000000) :=
  ⟨k 4 7 4 4 12 0x4931a050df76499960f684a59d9f78f5206e41dc5b545a75996e14f69b2a982cc3ea360665bd607d35ac4fcb16a915624d46bdf2dc86953891903a42fb6c1e0c75b3ed649d34f91f8c4a72de566b31b6404509fa59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x201004480000000000000000000000, 0x20000000000000000000249149fe000000000000000000000000000) :=
  ⟨k 4 7 4 5 15 0x16d3542cdba2c9b1eb81ddd0d92c5e16d0c9b6bb40497490149a268dd9b2e5f45ca983c2cb39352f0cb93dbc0cd9ca616ed76ba4bda7402d3635ad9c01eeab7b1fb37964a56b47bbb8d133f1099e56695a2a60b1ec7b81f17c037ae176f7a2c80f4bc2c865915cbcb68531581eab1ecc2a21ae391a644fd2cd9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x4002010040a0001000000000000000000, 0x20000000000000000000041149fe000400000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x94c921de691ec80b0c98c1b4d3532ec4f89ebaa80fa7a364c97d15649f611e6c93375455668a4cf2fd4f909382d122419ba5d96d3426a0c92058d01397e0f435643d16de761b0788a2655913c5b978274b0ca11931cd1e4856d995f91b04986407c34e9d27ebb0c1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x4002010040a0010000000000000000000, 0x20000000000000000000041149fe000400001000000000000000000) :=
  ⟨k 4 5 2 4 8 0x2a9b04b8028ea13540753c711edb0d02cd4c00e06b943d8644f1600982f1426a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x4002010140a0000000000000000000000, 0x20000000000000000000041149fe000400011000000000000000000) :=
  ⟨k 4 4 2 3 5 0x64d01a25d864b57903fa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x4002010040a0000010000000000000000, 0x20000000000000000000041149fe010400011000000000000000000) :=
  ⟨k 4 7 2 5 12 0x19ec9e6a95ab22e2aab05cd28d869d072240188d1dce5783d261531c81c4bb25893e182ccd43bcd2a604a3649e446bcccf699b4ea66eb12609d34cd2ed725b73556c9e40705a223967b90c9524bb1bab9dc43657aa54c0783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x4002010040a0000000000000000000000, 0x20000000000000000000041149fe010400011010000000000000000) :=
  ⟨k 4 7 4 5 14 0x19b736f2dceb9bcdacc25c2be73e533e776e09732056e9da42f004683509c725aa05245d44960a67a0e84e196508ec9662911e7379b07e00daa3223cda6e4b64f3618f2fbda67a62d3b1b034270d36c1e59faec6953967f4c076373bad007f3957981d0aea4c5c879ca5a38022ebc5af03fa62922e291cf8a7e980dd981663773c755a63caca3bfc9201b7394bf8ab7e99175e656f50325bf59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x12010040a0000000000000000000000, 0x20000000000000000000045149fe000400000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x72866bbed2d0b22a67e2c06c37c88d8e19179a83a6bb72f03cd61b436a8f96cd74d3af348544d76a1153226236390028c655be68f24e91dd47923af8b586bcc56d67e08eba135fa4a7a8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x2010040a0000000000000000000000, 0x20000000000000000000045159fe000400000000000000000000000) :=
  ⟨k 4 7 3 5 17 0x728a99c4f5e7eba7138908d9212f35824afc66b172b81e310b3a60227cac5ed2a7e2ca896c1e243442ed35911c599d4ef5cb3dca5eec2ad5c1ef98656e452dc485207329aed27922f8af3c57b9031cd689d189354f1f15a73a2a66b3512c46cde2179bd66a45d7937bd0974cbb780ccec6864d328fc64b552a3d1ea8776b98cf1a5685baa1ebc24af047a59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x20600201004080000000000000000000000, 0x20000000000000000000041149fe000420000000000000000000000) :=
  ⟨k 4 7 3 4 13 0xec8df7e8dc19e9d3002bf5ce895a148db2d993c56f5a4d52f7cab33f536f81ca2bfab1b666b84cf7df1508c584c26c9157c9b3d0c166bc5a37df1340a7c17329fbed3b1590f46d723358be8137357af4b61d4d45c21575b6d718f48f21494f8d10df8bef530d44f4b17e95ebe657dae4683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x100600201004880000000000000000000000, 0x20000000000000000000241149fe000420000000000000000000000) :=
  ⟨k 4 5 3 5 8 0x6e448cbbd52ddbdeab9a66cf4741c28e7a846c384690d950cf2c7f5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x100600201004080000000000000000000000, 0x20000000000000000000241149fe000c20000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x26dbbcc9c3d8ed223a9a0e373658c112e870b6a232681e829379b65d53c6abd0c1f64479e699568dbf6078e151249fa753c67736e35336aecbbea8b6ef7ecb1cd5738502aef534cf5df5ab846767109e337285b7fd17dcb560361dd6a9da9a5ed4260fd5cfc454ab469b976dcee84c1973bdb8a13c3b0fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x600201004080000000000000000000000, 0x20000000000000000001241149fe000420000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x6931a8069cd42446672bead772dbce9eb15a33cd13048d7eb09a2fc301c8cd2c7ccc0d56a131bd91a4d9d8df375a4cb6b9ed7c5e23056cd0e0e76aeffbd9c4e8efdc6d5dd693f533ede25b65af8bc46d9b488c4b4b21d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x1200201004080000000000000000000000, 0x20000000000000000000045149fe000420000000000000000000000) :=
  ⟨k 4 6 3 5 13 0x45a1b442f370a36421669d2c36a1e34ce09f60581acade6917b55e6a9cadabf1ea45e470b72f81d5aa5eb4cd534b2e6234282b0390a34a1295c485d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x201201004080000000000000000000000, 0x20000000000000000000055149fe000420000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x67af962242f15b9597344a0da6c06196dc3d50e9f1f6bd39a24159934b8f04866598538ac56d1d8a6b5ef6362f9bca889827894b9910d0a6bb62f22e159925bba4ebdd0d3e34422ac5335f4693fd2b07f278a2273590ed215d524343da6b9cdea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x200201004080000000000000000000000, 0x20000000000000000000055159fe000420000000000000000000000) :=
  ⟨k 4 6 3 4 13 0xb683784927d50a2b066565b4ce832266990099e2ac165bcd113b542aa6432da45c86d8fd4b85200518d79fabd608acd6a324d1ea827da88f4bb4d8ec3e9f443f87cafab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x80001201004080000200000000000000000, 0x20000000000000000000043149fe000420000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x163693e45cd976369ba2df106d976cca895d5054eb85f334c9cb30da65913d49089a54229acb6d97b4f8d4f12d92a36e6f8ca9e16a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x80000201004080000200000000000000000, 0x20000000000000000000043159fe000420000000000000000000000) :=
  ⟨k 4 7 4 4 12 0xf329aee297e6bcc896b34f7a116d9a7bd08c378cef26984f34235d884b1e814bb10b22c368044f8d4110499e4dbd572dae79131e62930db919f82ea391ee3997aa62b4f314f1f0d32f54c569d730fcd334d13c60d79c3950d8edd34cee7a34c1a64ed990f4c854c89f664f0a66999a6cb953b2e8f797cc8b2e15097dbc0e957b3e8725aa9865cd9735a8f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x201004080000200000000000000000, 0x20000000000000000000843149fe000420000000000000000000000) :=
  ⟨k 4 7 5 5 13 0x18cde6732aa2ad1593c5089ac46d51d54625866c68157023f9b4dc7c7b5a2c186d0b3660360a288bcde4b54097f5bad8f4c34918f56fbe0f4c689324bdbfd8f66097c96619f8754f3214a344b3cf96bcd4691d569d7d02b95b30de2e5e542e7db47723a1d9d2669d8ee6db7da6bb71dd430c90cc9aab66c7080e4b7dacc69a4bbc191389bc74293e938f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x40000201004080000000000000000000000, 0x20000000000000000000043149fe000420000200000000000000000) :=
  ⟨k 4 5 3 5 8 0xb6cade1c290fed69ad52d9bab365ca22e92adc26a9fc309cb32a113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x400201004080000000000000000000000, 0x20000000000000000000443149fe000420000200000000000000000) :=
  ⟨k 4 7 4 5 14 0x2f381aa068a6d99175e58ff680a27edaaf59b89aace6705dbf4eaea49d5e268166b409c85b60bcce46ab6c6cd159a8dbadf3e2cbfa0ab9dd2f1792b1d9a9e4f36db64e0e0a6acca98b668f9c1c92f38a779daaf350cd61d79d8de1b8e068dfd337fa66de7ec614b3e10a59f23a1a677b852522893b9a55e4e257dbb5acccddea8725bed3af67db620c4fae26a5697724d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x201004080000000000000000000000, 0x20000000000000000000447149fe000420000200000000000000000) :=
  ⟨k 4 6 4 4 9 0x2968d76646600a55b98f07545ef6dd5e4b72a29f4ab9c67498190c538322703599a435de78351270494a7896a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x400201800580080000000000000000000, 0x20000000000000000000041049fe004000000000000000000000000) :=
  ⟨k 4 6 3 5 11 0x355f6d93fe6aa019d936eda95033bda5d9aedadb85cabde273cac6bbaa5cd69638526e834b81a0950cec9b18d4ae54ec691132cd2487bd5fb233b5a4ad59f25c608233b2a633d43e9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x400201800580000400000000000000000, 0x20000000000000000000041049fe004000080000000000000000000) :=
  ⟨k 4 5 2 3 7 0x41a07b4e0cafe7b5afb9a142af79a0d2bf822bb071b47bef3e1d240113⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x400201800580040000000000000000000, 0x20000000000000000000041049fe004000080400000000000000000) :=
  ⟨k 4 5 2 4 8 0x6e78e15f3b9ed21ae78f6c0ae19fe62dea6434af26e07e2f767597afd93a10c8903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x400201800580000000000000000000000, 0x20000000000000000000041049fe0040000c0400000000000000000) :=
  ⟨k 4 7 3 4 14 0xb97a0eee5fc3e1bec2bfb1f73a4f2f41c6d314a44a1eb3c907aecf574004c32bde6ccd3261f254e6c09409c37da2545c8889f0de1b6fb30f951fa4677337e9ca57b1aed91030f8f067723dcb1e2fd51e93dcea486a04b5a419d315fe6e73980dcac76e910153bbec1e9c5aeec1dee07c8f3174e497feeedfa6f1321bd695f25dba0d43a8f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x400201800180000400000000000000000, 0x20000000000000000000041049fe004400000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x176b3006f293ef799a9137883349a646d563d71bc2af5467acdc9984ecba03559cb7ecb372638caf7bce1da7789dce8a889d1765d43826782fd4d9b25afa0bce52145c5da835195ffe96b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x400201800180080000000000000000000, 0x20000000000000000000041049fe004400000400000000000000000) :=
  ⟨k 4 7 3 5 13 0x215146bbbe8b68519fe16a66c4e3c4dcbc68ab02d52ab6dfb8fc0c96ad21cc6f6d02f38ac01a5bbcdae3caf86aa54ccded6e313cad79a2864d254cabec3acb17cbca80590c2b14b8d2a64dd61f85cfd20ce9dedf6e3358bdedea7032bd52a7aa8372bdce910130a9af3c5eaa42991341a83699c0cbed2fb559b82a68ba5b8d3be5922c7aadfabe5e55f4dfa1d1c633b85b97fd35f034ab5ac8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x600201800180000000000000000000000, 0x20000000000000000000041049fe004400080400000000000000000) :=
  ⟨k 4 5 2 5 9 0xace9e65f572f418394e5e079d355b97fd517e531b4d13e91c9b18dea79cce85cc57490603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x400201800180000200000000000000000, 0x20000000000000000000043049fe004400080400000000000000000) :=
  ⟨k 4 6 4 4 10 0x2e4c49c5be334326385a57d28eb130195323d8649f153d9aaa642b99a15da959d270b44b3a64ac5c8855df691d47d6032ad32dce1a31f30d9474da6b12b3f7eaf933610f12bce94b6f93226ddc0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x400201800180000000000000000000000, 0x20000000000000000000043049fe004400080600000000000000000) :=
  ⟨k 4 7 3 5 12 0x4c9905fa15c9be74e92b4c3e5f8b59bbd654a4a67abb77024ada9ba4aff237225daad0c8459d3155e0659bb73b3f4042bdd643833b0c810564989744e12cdcb9d5c96b370e62463a4d2789c8c96cba8370be45c39f2dafc676197e4973025d132e15301a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x4000400201800080100000000000000000000, 0x20000000000000000000041049fe004100000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x2654f8af7c53973db34cf99e5aa2fb5a1ad6942aec3742bdba484bbc996b0df574b61866c7b6fbf4a108b2e67cfd28ba5e69e96d0654b8119ed7a256fffabada8b9e20ad583b55b7784da1b551361ad7b9422a91fd5c6749e16c1fc046593e64bd12f4b4a60335b136168912e93ae76be700fb70769b746c35adcb55ba4d4f16bb937d2bc9d369ad4e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x4000400201800080040004000000000000000, 0x20000000000000000000041049fe004100100000000000000000000) :=
  ⟨k 4 7 3 5 14 0x31397e576dff5c40b78cd66253b5a2d829081d2ca945a56095eb95afbb95774f6cdd9ea86f49bdd69e94c92492a655924e8d51542d97d8cf5bf7bbbe545b3c675933b4d6ad89ad6c3b563a56a60b3e7499395e12249f3405b6b945dadbbed959a1ad6bb58703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x40004002018000c0000004000000000000000, 0x20000000000000000000041049fe004100140000000000000000000) :=
  ⟨k 4 5 2 4 8 0xf347ad20c4c173acb28346bb730c75d02679356f8dbc75aa2fc60831cc199197c516c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x4000400201800080000004000000000000000, 0x20000000000000000000041049fe004140140000000000000000000) :=
  ⟨k 4 7 3 4 12 0x64a575a71a5475aa7c72beab5a2d1777bdcd1e64e668ab7a2d17a30bd93b9de71f4781937469d2ca9b592f659c713d29c1ecb0ab8627899d1775dc5d0ba59536f25edd68cd2c5bcc450e96ddff6fd1a9c9cef2ef6b9e6625b91b77fdbe886b79b68811acf5f6fa2bbd9334bf46e91518715c1304b281314a7094af7959d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x4000400201800480000000100000000000000, 0x20000000000000000000041049fe004100100004000000000000000) :=
  ⟨k 4 6 2 5 13 0x6ac6d41f90a975a792b333dba7e8f1c1be54b548985b326e89e22860985a25883aee6d712f8af6bdc9a74899ea8d7e2ba2e9444f72201fa449ce4ffb26f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x4000400201800080000000100000000000000, 0x20000000000000000000041049fe004500100004000000000000000) :=
  ⟨k 4 7 4 5 11 0x6a256ba30bf97cf8892d613738a5f4688d4a8b72f46be49589b4de2e464a25a570cc9d2bbed41c0ef3a594e5a3447b9bcf8f6b49ad6b914ded2ee94fc0132c966ff7a5d160354de7c7b5a57945d2ecf77b785e6ec956c89499f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x4000400201800080000000000000000000000, 0x20000000000000000000041049fe004100100004100000000000000) :=
  ⟨k 4 5 3 4 8 0x26d6e1d7010719a8f9e8854d096ba5424bd0894ee6d7710f594c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x1004002018000a0000000000000000000000, 0x20000000000000000040041049fe004100000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x3d48f1bc92959295273959eda16a75bd256159aa9cc6e0d733dc2b3da3534ce9aadc125f33342ae95a6853a1b29737325c3988b5b828b6ac3fa678c6a86ae46ab6b2bb4468368bc1dd603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x100400201800080080000000000000000000, 0x20000000000000000040041049fe004120000000000000000000000) :=
  ⟨k 4 7 3 4 14 0x1096d2a5a8005a2d1ad9686f1345ad402e57d0ac776bb5698d313652db6ff24c5770b6db7e388eb7ddb6dd32cb6fdfeb265912dcbbfeb9f6df049b7b6fa13b1bb3049d7762ed1ae6998db6fbd00a9508045db61870973c99bf341ae7c5679e23af072926c299a782548f02cafaf5d558f156ccb99c4a76603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x1100400201800080000000000000000000000, 0x20000000000000000040041049fe004120080000000000000000000) :=
  ⟨k 4 5 2 3 7 0x5555018ed60075ac333de6be03ae3b4b30cc0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x180400201800080000000000000000000000, 0x20000000000000000050041049fe004120080000000000000000000) :=
  ⟨k 4 7 3 5 13 0x1999a51f320344b9c67074906f253269b408460f943bf2b979a0d6647a4ac16326ea28bf49b6fdde946435cba1287ebe269e214b7d83223a785d9af93569ea937dd9a0d02ca3aedf39bcc06c33cb1d5593227993286bb56f2678fd3c35afc1f87ac96bf75a256ac0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x100400201800080000000000000000000000, 0x20000000000000000050841049fe004120080000000000000000000) :=
  ⟨k 4 6 3 5 9 0x4a2e5ae5c577c1e66dfe1445a5bff1bf745b874ef6bd73d8b8ae52a5ed7ac580dab550390d72d56ddff9874b1c28bb4e5be7075ce536ff83ec093310743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0xc00201800080100000000000000000000, 0x20000000000000000041041049fe004100000000000000000000000) :=
  ⟨k 4 4 2 4 6 0x1249214d94aa0516aa4559d3e68033a253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x20000400201800080100000000000000000000, 0x20000000000000000041049049fe004100000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xe367bf8c4fbe4d5aae633d42fa545d8e1689a9f66bbaa9519894c068aab6dbe937ceb5d1397694aed4c12d36684cf92a45ac06c4d570024abd5367592a3a6a97ef144b9cb6a2ed4a65b6415250ebecee587ca5ce169b7c07cef6e94d129e649bb8d22cab01853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x400201800080100000000000000000000, 0x20000000000000000241049049fe004100000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x1736b9d9019d16f1db673e6a972e3b569cb2ce9e4a05bd006ab5a9b137c82d0f5bac42d659a5ac247eb1cb3b959655b4d4201ce894df275853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0xc00201800080000000000000000000000, 0x20000000000000000041041049fe004100100000000000000000000) :=
  ⟨k 4 5 3 5 10 0x84af5da837263931fbc2d6ab5dcc2a3ad94aa0fd562603fa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x400201800080000000000000000000000, 0x20000000000000000041049049fe004100100000000000000000000) :=
  ⟨k 4 7 3 5 16 0xa9b05e1cee0b49377b789e045b9c1ad64c7249f75b9cc09b0dd6e712bb6ebb713a75f4d2a0f22e968174ebb915e49bce31d2acb2481cb20772dd363426ca946bd693255a7345bf5dcd649b2d9b6d5db59a86d982ee52a74c72596ace603b66c365f5bcc89b7951ade7186eb73ba576ccf6fae274ebfa69445c1649d82fc49b7796dd862bdde0882ec909d0da3f057775bbccef4e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x4000010201800084000000000000000000000, 0x20000000000000000000045049fe004000000000000000000000000) :=
  ⟨k 4 7 2 4 11 0x631dd9bd5024cc97c78360ff5c0649f0ab1df149934f86c33a18d66b19627cab351f2a255fb6daa44685d24af56f8ae3727f592bad7c9b09f6a375a6ae4e39aa49ff2726e4971e5681eb2aea9c12646679dd3d5e582d48076b4371aa2e9eb01a99c9a87d1a8df287baeb5fd6e34b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x4000010201800080000004000000000000000, 0x20000000000000000000045049fe004004000000000000000000000) :=
  ⟨k 4 6 4 4 11 0xbca52e74e4b45c17a04ce33193a7e30cc70a9435701dad1e93400b933bccf73a7498600c6b14c0dba51897a93782685a2a9c482fb57a5413ddb595180f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x4000010201800080000000000000000000000, 0x20000000000000000000045049fe004004000004000000000000000) :=
  ⟨k 4 7 3 5 12 0x9aacabe7205dea32f7ed7824688439edd1a569704d52d37ef518667b91413019afdef405caf4da2b4b9ff1f36cf828d3205ec70969b45f7f313f89bdd95e25436cb97458e0131c890e72bd10e6e5395e8adb605d3314e4da9e4778170af50233a621d1da193247009c30ab8c81786700cd734b5180c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x100000010201800080000000000000000000000, 0x20000000000000000040045049fe004000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x4bf4a73636d9181c1f5fa85f9cf30cfd776256822c2bd4d0c516fb4db015c6d52df9dd75dbbde004ed422e0996d4e09c154b6a74d439a6ebe0b85de9e1d15af09b75b45c2ef4d0623b1ebdff4d4c8b07003735ebbd6936c68423359a29ee9a9f1665d2da5aa763e6839b20ecf14e244dd527a1f991ed5c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x20010201800084000000000000000000000, 0x20000000000000001040045049fe004000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x5cd8a09f46e8d2ada71a982fb34bbede0e1584db2057175bfce1d03d36208c8b09af5e01429b104e74d33536c7fd9267e2c7ac7c87ac1617ad0743356ae5b50fd241fd63cd06c9e68d5fd5076326d001a58ed0bf4ed4c0d37c05e834da037af8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x20010201800080000000000000000000000, 0x20000000000000001040045049fe004004000000000000000000000) :=
  ⟨k 4 7 2 5 10 0x96af8da47b51323ce09badb1940348681301ae4deb3a60d5fa7d8420ae14064a143cfad55f8f454fac530a60b8702ee41e6e3536a52d9b4db4db1e9929d029b164b146c0aeaa747a7236a6006b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x10201800080000000000000000000000, 0x20000000000000001040245049fe004000000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x42179eda3c1375a05f28e99b214074a675634db66035a6de7cd69985301b6cdb287864c7a580998a43887e978e864340665f648f3a224799e7411e1f4324cfc51ccf04f83a63cc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x800601800480000000000000000000000, 0x20000000000000000000045149fe004000000000000000000000000) :=
  ⟨k 4 5 2 5 9 0x226192a0f4e5a91e7849a2802173943c9e034b72⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x800601800081000000000000000000000, 0x20000000000000000000045149fe004400000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x91a618786b53999ed3508d691e7469a8732396d5f0d73cab5e6034f2e4d1d2c6b5cbe6ebdae31ab04693007bc720515f4002646aeb235c3d2c86b97c957d181e3f06b05afd2cf24c6658e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x800601800080000000000000000000000, 0x20000000000000000000045149fe004401000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xc6e0d2af25fdf4ae5a6db8cfb4a9dedb1c9ff78e758b91d0b7db27cd06b721579a57b1fa4ffba26783dbe193d2f53a435b970e8b54a82115b9a20bd2695792f0bb5dc1719cf72dcd5bcd5a157627f5d248bf6d130135dd2979ab3392c6bb4a9c852fde4b592180cafa31fa6456c4c66d1703c5357a5a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x1002000601800080000000000000000000000, 0x2000000000000000000004d149fe004000000000000000000000000) :=
  ⟨k 4 6 4 5 12 0x65c8fdf8948172fd4db781b0524c098640fa5e6d91754499566e37f29414d9ad1dd98ccb0c81764df7cc68a96ecd1689283590d17a0556abf1e540d71a3b88605ce9b9179e0d1ce96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x12000601800080000000000000000000000, 0x2000000000000000001004d149fe004000000000000000000000000) :=
  ⟨k 3 1 2 5 1 0xe5⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x4002000601800080000000000000000000000, 0x2000000000000000001014d149fe004000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x86c9c2947a9d1aa832cd42b16bd725ed413e5e542e32677ad299476cb852821b278e013e576ef5d574a04a2e33194af19aacab1af36b6d01bcd15aa56dc8b6ae9c13e542eeeedc16e8c34160ce2f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x2000601800080000000000000000000000, 0x2000000000000000005014d149fe004000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x313272be7294c1b472ae06b14b1898f321a95ca847234e88ae4a3b4d92e46e6d1bda5335a2f8bf59386576e550de809b902a1275e4b2ad79aa77bced83f793b779e286c5b8d827aaf375a3ce46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x1000601800080000000000000000000000, 0x2000000000000000000006d149fe004000000000000000000000000) :=
  ⟨k 4 7 3 5 16 0xcb596a832d15e89406bce4912acfc55a4599f038da1dcafccc82be8729e27e11e3c5482e07edf5d321b6bb266ab40857b3ae2a14160f1045bd7cba780e4929be713ab24adea6a97c3fda878019b25af32ad16e1e2af2378e6abcc099d745b299f249972ea7a9d34d7accb857bf4a4b51c6d2572b6de291fc590750fd226ef465cabdf25833826e4⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x601800080000000000000000000000, 0x2000000000000000000007d149fe004000000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x66f1ee4741e110a547fb5e6e77923d70b75d413319bc444ccc87636cba433521c5fa5434d4221c0cd4d48655a0f73cdcf6ad02b92e4a8d3315a785491d06b4255d721a531511a234199e6e88604c5307a929c7254437adcb122b25f2f0d79cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x1000201800580000000000000000000000, 0x2000000000000000000004514dfe004000000000000000000000000) :=
  ⟨k 4 6 2 5 12 0x335fbab769bdb4537f4b197de192c2478536228f8bf55391168aa0fe583c8893717145906f89e1a73520f38502f7b486a56279a539bd68e974443⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x1000201800480000000000000000000000, 0x2000000000000000000004514dfe004100000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x4a3cc58ad16d1f8a118d1ed13345ac3b6ebde29d1aedb7fe99161dd26ce5a912a738fb03cc86b8d1e7335cfe3cab112aa1398535a619520c91d4217634811aee9d0bb51063edb63c1a543b7ef1e408f1e72c1e61f24db2da3a8e3c45ae061e10f01333ae1521e42146271e3c5192e512a56437accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x201800480000000000000000000000, 0x2000000000000000000005514dfe004000000000000000000000000) :=
  ⟨k 4 7 3 4 12 0xa58103419a899a57f24c27b172a3bed48f158275d99a4624b2260a4476e478bd52d35580c12e87e9cbccfa525ad7b360f52238aae4841ef7c961580dcbc28af715b5ab864029e0d05ab7bcc6b96a3555a54dbe5d307e6a991a0591e2b65a15f2f33e9496b5aa91eb2b461ea4842b332f0a31fe75287a2f4b92c89a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x10002018000c0000000000000000000000, 0x2000000000000000000004514dfe004400000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x3111a3cf12bdc6908484ec3ada556b436db157ce391046435891b6b996d56ee18681af24d0c86b5dae9214249224bcc468a434998f14b74b5e5b786e976fc590e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x1000201800080000000000000000000000, 0x2000000000000000000004514dfe004440000000000000000000000) :=
  ⟨k 4 7 4 4 13 0x94c8528db0c1491fa36294c5a71614cb6b13e1b6d2489117c4bcc86b11e6d730c93735e3c92559d76c92a2cb6b4de2d689255a0db30943e870b793c59d694dc6bd63cf5749c8a5c4f2cdd79cc1d684b7085c2d2da3588cb3e79205524a3d69cda6d721990ccf⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x100002018000c0000000000000000000000, 0x2000000000000000000005514dfe004400000000000000000000000) :=
  ⟨k 4 7 2 5 12 0x2365b82716ac89d2ca4123ced2a59133055fad22e2545ca4cf11bf97e6f9e2d79ca99f957bb0e55af51f5ced8aed7e52f70a3f311d8f6d2831e6b5fedae4b0c3e446a0df28441c5a0d19b75c48cfe3a551f5d735acd7cff579ae7c54584d33c46d73eff114ecd140b7aaae974b03b72c952c6cb302d8643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x10000201800080400000000000000000000, 0x2000000000000000000005514dfe004440000000000000000000000) :=
  ⟨k 4 6 3 5 10 0xab27e24ab5a79b140b9bb02f2c5ae1dcd5391132995a614cd54f2951835e62325ab4135e8cb0acb2a9aee1782b8721962b54bc1ebb99497f596d93c26eed81d1250cb1004cb6bd643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x10000201800084000000000000000000000, 0x2000000000000000000005514dfe004440400000000000000000000) :=
  ⟨k 4 7 4 5 10 0x35669aa834a0ac1c3804ec6291d0512a553e37e63350e3de9287a26ee4392c89c3dde7287d3ec497aab47cb7743e9763c6b5d8d7ef0adea0463cddb578150e544585760656d983ad03559ad16dccb2613699ccf757b4643fad150f2ddeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x10000201800080000000000000000000000, 0x2000000000000000000005514dfe004444400000000000000000000) :=
  ⟨k 4 6 3 5 11 0x65ae1ef65a675af5244d3691e15d4ff5c9e5911095e2b7abc9f8de19ef55ad624fcde6adfc5af33da84c1d2479c11ec24b25ba7bd55609aaae34dca02f4643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x40000201800080000000000000000000000, 0x2000000000000000000015514dfe004400000000000000000000000) :=
  ⟨k 4 7 2 5 11 0xd267c33104817b1b259d3720aeda67d295e75c521644f269d19ee36b3ea98ad0886a178bb7134a75c56264bc4db32ade68176da658540c898964b6a6e912d63d8edf9d8d19ac5d842d6163bb1a0c41b976361b891d38aed6586509d392da6e66eb797a2d32d3d0627d0d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x201800080000000000000000000000, 0x2000000000000000000055514dfe004400000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x116d5f01af138bf4bbdd63fd88472accfb1b5790d2aabc86e785433c6282f5e64d320be4886634291e9a8373ce8275e78ac3544fa7bb71a72ec69d321c3345a0dc4e67e2a1afb9b5427706328e85e57c0a2c7357e966790d0b5ae94cf23e2ca60eb49211b24430adca59913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x801201000484000000000000000000000, 0x20000000000000000000041049fe804000000000000000000000000) :=
  ⟨k 4 7 2 5 14 0x4a60311f2a5e2d9aeefbfb76b83b2c6d939d05335067ea140640ed798fdd969d5136263cc76d925bc676b52d062b603d741a836eb8331e7a3e57af270fe8e616e87e81b8c621cd8338ce2758a29dd3131e6d4f9686b3301aa52cd6b065b75233fb3dd9701aa7d174a6c5c96980ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x800201000484000000000000000000000, 0x20000000000000000000041059fe804000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2922402ee34c737ca487b65de9817f502e840cd2bab1493ff2a4bc10b6049e27f56961b64a92952779a55cb053d58130da63d242366f349275b4dfa7d939ba58334a6a789422ae8ee91b5bbc03cd06e052e06897c5accc87a5c4add805dc6e031cd6c35d4b804f122452e103cb20cc7bde74731b00f21e9725a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x8006010000a4000000000000000000000, 0x20000000000000000000041049fe804400000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x3ab37f11348baa4536e0cde84c5d7998127aa7b4eb0fe96ea2f474579cd3d58ee034291de8980124d635dcda67527b9ed0ae0c22c4edb54e9cdf247af38481c63e55d3c933f15590cf68f3d2e168f75e32d7e31741ad7953f0abf5590ce9f5dc757837ee5affad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x8002014000a4000000000000000000000, 0x2000000000000000000004104dfe804400000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd48e934ab05cbf69168b8507302c143b90e41ee7b6d8dea745e88abfac1bbcde95bbc5341b9799d0ae3a04c0b7c90500a0b7fb90414036f2720f13a3ab691d56c91a829ab3b1a1ccab4e719156da4de396df52e16c9c53a55af31279983f031ea68b897ccf8c099b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x8002010000a4000000000000000000000, 0x2000000000000000000004104dfec04400000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2a2743f7347f5c2626f195ecb5140bee7ce75a5b136cbf3cf0312e583cf95a6a1d8989e492adb68502b45c596643fad36b773a0aefc85690108b2383ec13b640f360a7bbed373d04301f674f6bcab16ab812920b5892ac998af8df9d28642f3afa087f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0xa00201000884000000000000000000000, 0x20000000000000000000041049fe804420000000000000000000000) :=
  ⟨k 4 6 2 5 11 0x2549b90f60f1043d23f73aae3345f062408775910a341b57256ae040726f2a4de8b357e284a03f813f6479f2b77d04341a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0xa00201010084000000000000000000000, 0x20000000000000000000041049fe804c20000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x13923a2d62ec3486d4c782a6cf988b44ff980438487272436a63b688d980d136fb91e65deaa87434a81bd55111feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0xa00201000084000000000000000000000, 0x20000000000000000000041049fe814c20000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xdfa45afdd1fa0c897dbb9d01b68b4576431e2730646e2758b90feb1a6a61353bcb2b85b7ced5e8e5b48ff5973726bb48e14fbc669a672d3b8560aa9d0ef7791fd60a231583c79ca6d6c8d06dc0d15d90e46c1065541b62b959b97191515de39a18d398adc5b041557dc64e63c5e60957dedb4c27381e2e46ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x800601000085000000000000000000000, 0x20000000000000000000043049fe804420000000000000000000000) :=
  ⟨k 4 6 4 5 10 0xfb7a86f62ec9cae14e92e47dba5f2d929ad79c25ba6f7dba5a7335a37a298d5d1966685caa0d2c87094a83fb8c3733a1599ad22c863c474f4e72ce19576c6ef389b65f02b79ac26b293342cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x10800201000085000000000000000000000, 0x2000000000000000000004304dfe804420000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xd24c335bf0298e60f13cd3d394b4d82fe9e843e535b83f3e2897debc100c4f4b63815df93592c6646a93d174e26ab08af9d2692f4c19ccf109af4c192cc86d5a23cc5c6e981e48875340ba14d663606cd7d4e5f0d56d8151e2164ddf3fd64ae5ca40e4c23d9f66bb2e04cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x800201000085000000000000000000000, 0x2000000000000000000014304dfe804420000000000000000000000) :=
  ⟨k 4 6 2 4 11 0x4cd52e14c0550714ab79085a0865b41bd962c1e2acb74685cedd39a639a05d08c36ec1a11c0d8af8087a839ae078a160d022b365b1c0a966558f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x80800201000084000200000000000000000, 0x20000000000000000000043049fe804421000000000000000000000) :=
  ⟨k 4 6 3 5 8 0x8a9dcf1596fa915fadc9398f02b61b15c9ba89ac56d1245cd124def990434e70b6cb8772da43faef6d977ee29a272079813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x800201000084000200000000000000000, 0x20000000000000000000843049fe804421000000000000000000000) :=
  ⟨k 4 7 3 4 13 0x353595299b94f4b01b3798cf6aed0e3f30a2731233dd2c140b854b345457a6ab6bb96d0a725a73ccc9fabb2e833c4c1f431e76a5b7427321ca81725d2deba4d02fab7c51a58f35da5580be91b311b0de55e031b9eafd4cd12794cd7aa46a731e3e4e93803647f5b2dd7ebd79e13baeb1f75df192764e6cd86a0df049a462b7e8edc4bfad49cd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x80800201000084000000000000000000000, 0x20000000000000000000043049fe804421000200000000000000000) :=
  ⟨k 4 6 3 4 8 0xda25ea6c509bb310b15b65add12e849cc369b35e6c3586c53664b1cb99b8036a145365b2cc9bb33eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x800201000084000000000000000000000, 0x20000000000000000000843049fe804421000200000000000000000) :=
  ⟨k 4 7 4 5 12 0x1b9fa60e0dbd5ccf73d9ec8f34e61ef170774ce6b579da9ce2992668795b6b314d39a2add8be5e1cd59a69657d31b53ca60ae537ca406873f242d99cb2368f78db35b6d7a2779a52e439da2529c25c6ca6cc4ee0592696853620cd15b94e6b206cea6f57d7c1aadcae4cd1e2d664ba879880a96703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0xc002010005a0000000000000000000000, 0x20000000000000000000041049fe804004000000000000000000000) :=
  ⟨k 4 6 2 5 9 0x5974aff45e86e176a83cabcb381b85c67eb9ce75383e924715a672331aaa0040fb4d5f02a4ae9387cbf7214b5ca9aa69824e96d17321474a995f4a99789302e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0xc00201000580000000000000000000000, 0x20000000000000000000041049fe804024000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x85a540369529cb2e19cd9674b599b545bedb1be7b6c1f59a070b6cf1224627734b696db8da54165b719246ae73034391ef95a98299b1749e9a65ce824fb6e9740736d5abe1e34b9c4b3d9e58bde6eb4969a2dbea6ad88c9a56fb409798162cc74345f6f7bce9935ce0ce92cc3229b8d987e8865c3254ca61912333a2c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0xc002010001a0080000000000000000000, 0x20000000000000000000041049fe804404000000000000000000000) :=
  ⟨k 4 6 2 5 9 0xdce773a425bbb5304ad0abcaea95795857b932157054bd68179d32b02e16c0cbf17a14a2153c2fae49b6030cb50533581e4dd8201893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x8c002010001a0000000000000000000000, 0x20000000000000000000041049fe804404080000000000000000000) :=
  ⟨k 4 6 3 5 12 0x5270bfae3383eb36de6949d26d6d3775b9b6cc85374abfdc1799bc0ec8566198ab29386d82c695b71214c39b562a0719a1dc2b026cd90073a0d362633d938acd749b1d6c0e62dd5da47b1a703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0xc002010001a0000000000000000000000, 0x200000000000000000000c1049fe804404080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x14d92b032046ac9ff4b4b46824c09e30413a6d4bc80ca992d2810af7890e744d1397a26e31d76a15355dc9d300d40a627b991e443652a6ad9b4a57d13a583a891b5189aedd2e8900da843be70b6f6b172074da965b730cfe68b867398cf69b85e6005f504985e89c6097699f500695b0d1afe755b53a614894200ca9cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x1000c00201000180080000000000000000000, 0x20000000000000000000041049fe804424000000000000000000000) :=
  ⟨k 4 6 2 4 10 0x14b69c6e156ce122b58bd7cbcc36ead9ed9d2af3ced9e69659ded53d16558bb18cd5a05771bb6d8d7e124304633b03686d19de57534c226dbdc6e6af3e54ff235c2034b19ef1228e824c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0xc00201000180080000000000000000000, 0x20000000000000000010041049fe804424000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x134697234648481689b1e16da6b0eb21dd26d6cc289deb39790e144ab066e934e66226e5f078262bb4db305cbd898d6d8b44144b76accaf549ba07bcd95304fb75658fc70345467eade9263cac36a2717654dd34dc2fb0034b15e2f49b3dafbd212605c2d6ef63d52ceec377805cd674051e00db67631af86fb728b926715fc6a17667e370b8d3a5bc5c49990ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x80c00201000180000000000000000000000, 0x20000000000000000000041049fe804424080000000000000000000) :=
  ⟨k 4 6 3 4 10 0x934898baadabd810c137b4ebb518990b2d1706d9ec368578c1b67b61e251516cf763ba51a59755a57b94a84399101fe396cf7855b6df74e130233299d2b7361c27c30c0ed3719dd57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0xc00201000181000000000000000000000, 0x20000000000000000000841049fe804424080000000000000000000) :=
  ⟨k 4 7 3 5 12 0x17691c12d368765c2bde957b894574a4394d9da965c2717a55c880bbe695bedc5ef9c09b13339234cc62b2ce109a875a150883690ef9aed0a55b3855b6d1468866344af00e143346b087edbf6396703149d05081ae90ced76b1216b28539519dd3362d120d45da020b856e6935da0069da51297853b18161b6c502dac3f1e1740f3543596998537dad3686079a218d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0xc00201000180000000000000000000000, 0x20000000000000000000841049fe804425080000000000000000000) :=
  ⟨k 4 6 3 5 10 0x186e3017a0a47b9e02d3717d95da987c499d319ba78902b3ccb016d8bc62f5482f1bb873c980d136bd1a5318f31cacb37db4dd12c798e92fc424b3b6daf2c654⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x800201400180000000000000000000000, 0x20000000000000000000045049fe804004000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x316b15ed76253a3e269052e3d6d4be142ba970d398f0098a8aa970f04a3da1dd4296041e635d0da5b1aae712b893a1b434498d5c6d79c6dcbc6a36d572a4dd16f3e0c667691e272abbdb97b374a7c31589a14e2fb4e5e1443189cc32935063cd6b15061b294d96de2b4e40ed389bcf9642bb173b72f5212f8129831398a9b382663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x800601000180000000000000000000000, 0x20000000000000000000045049fec04004000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x10c100dcaedcec8d62452d124785a3ccc62a5c74cb7b223fd6336e3addfb315d17a5b4d0a1efb9f38d5a699e17c76e761be2f6264331ad76368f5a19b85d6210fef5e056842ae16d700e74a4d171a0aa131ad130b78056471e0934a708cd0395623993c869a291cf23cf4baaf16d1e940359690dbb98d0230fa720f5552e8bd2df6d248f79b01ac5f291d2998db6a9fe35280c1e7f5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x800201000580000000000000000000000, 0x2000000000000000000004504dfec04004000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x2140b95f9921b6dace96252b832fbe4a07867c929c1663219ed69adcc8fb340b890e9a969cc43a35fa2ac90ace1306bf7c3c0cd8a5981385d4d169de720dd8a7375f03d89c012f4b1ce5fc94a40e0fc0ee2e81ac581f0b9781129d672f524ae43e4ade0cd3998c79b6d6da0ddbba5296e9765b71aeb648f6458ed19bb5a1f03170a744a63cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x800201000180000000000000000000000, 0x2000000000000000000004504dfec04404000000000000000000000) :=
  ⟨k 4 6 4 5 8 0x39b6365bba68b14a77318d3a9a87f0078a4c68a8783f096604cb6b8df6370b6bf3255e293021a732da1c05524e63cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x800201000c80000000000000000000000, 0x20000000000000000000041049fe804104000000000000000000000) :=
  ⟨k 4 7 3 5 11 0x7b6268959304f0af757db5d92b5098703132b54806c139a295e27af1ee6c4e00d11e9019ad345abe4d3aa185c640e9cf0226ced2334c00d3b95f402776a0338db6cd96a522f0095f2d03d16ecf96c2a578ae56a7279dacad26ff112b426181643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0xc002010008a0000000000000000000000, 0x20000000000000000000041049fe804504000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x2ffa37af09215cf6b562bc322e121c84f0ed2d5816e96a4bd0692f4c8c4d06b569790c2b04a879fa60b0eb3c20564cbb1325ea50531ac97a6b1b6f9986e77b7d8dde8ba104639b6e750545b649bfd22786d96ad2b21eaa5f0a2df23cd5c05e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0xc00201000880000000000000000000000, 0x20000000000000000000041049fe804524000000000000000000000) :=
  ⟨k 4 7 2 4 12 0x11eb6da3c425325cf0a0094ecfb6e774a50040005af395a219ad4b1a4d1693fc4f1931ad56fbf31eba235957455572e529c019164385a1a65db6956a6e9414e11c80de98d60b774a448b21b2886007e4b11a9eb6c64df2835a261680e13159d10e8be1c35df4b51fb9a0dddebde5ebd17671aff20d100c8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x800601000881000000000000000000000, 0x20000000000000000000045049fe804504000000000000000000000) :=
  ⟨k 4 6 3 4 12 0x4653ba2d30888c783580d4542b4d171972c26b736ad79a314d7d973c8f129ce48f01e37caf74276e6180b9cad3dcc71bb81fc7d0d62443ea⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x8006010008a0000000000000000000000, 0x20000000000000000000045049fe804505000000000000000000000) :=
  ⟨k 4 6 3 4 10 0x66d2de5bc35aa222e72078735555aee43d192c6d9ee05b760a6c56992af31ceb0d1144dcae6430180d558aed2fc62fc1bbf669b9164cfe895db98d26e04a305eaf5c2180c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x800601000880000000000000000000000, 0x20000000000000000000045049fe804525000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x1d903a122b4c1ba28e46312e26635c24962f015cc86037b2145a679306cfda4dc078118f3e86b19b892fe12dcd8990fd596ad341bddd8b90d0613676c802c1bca937fa1aeb26340e155dc28356c62643a2d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x800201000880000000000000000000000, 0x2000000000000000000004504dfe804504000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x6225f433d6a5a255e76b50b43024ab75202fa6d52f321a730bed3f4dde893bc6dc6d39340b23a73a2f860b06ee4ba8b02775adcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x8002014000a0180000000000000000000, 0x20000000000000000000041049fe804904000000000000000000000) :=
  ⟨k 4 5 2 4 8 0x12a4793740a898f726ee72566889da3ad726099917aa6348a898900bc2e169ad930e353⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x8002014000a0100000000000000000000, 0x20000000000000000000041049fe804904080000000000000000000) :=
  ⟨k 4 7 3 5 14 0x25633b5239215704d5f2a4595724e7713e578d139164fb6aff2476bf818c72ddd08498e4abf29ba2af8099d133cb530d31a10d768b891b9817a9d48137354937e8bee58bb7325c2315ca0241e526a232b5acc63cef3552a4ac5c9ff1de47242a63363b805cd1e297845b567b63bb2cf78ee0485c65b9d131aef50ab829e24d1958ee273a01356abc331b53b4b5f03eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x8002010000a0100000000000000000000, 0x20000000000000000000041049fec04904000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x9ce1e47b2e1e6c26ff57341baea14f1985f649b88c8b1a6044dadc3a1109078896ee7475a6e458f22b19abcc219aea34cc63c95a31fa63773a31752cf2a7a109666b730236714aaa1a4d36eeb85a93f32660340f3a1292e16ebbcf394e5fc57e3c267f99e357292aceb16ecf087e35daf23feb6a73368bfae674c684d26897c034c97b744a7926684d722b449b3069e1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x1008002014000a0000000000000000000000, 0x20000000000000000000041049fe804904100000000000000000000) :=
  ⟨k 4 6 3 5 9 0x524c6b5f7454e569b009d0d62eb44b8498cf48f6d58f449877a1acc1252679d56858ae240e74fc8066781ab806361a07448899ed22745a64930c34067402e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x1008002010000a0000000000000000000000, 0x20000000000000000000041049fec04904100000000000000000000) :=
  ⟨k 4 7 3 4 12 0x50d0ce1e74ff3e34ab2fc3fe8e9d0d5c8930b018d3d5138ff67ba5f87f641387cf3119d302723526d8ee8a7257c0126c35f2f5f2f4ae556945e168372f6bd3b98c12ab4972eb2b959ee1dca9b5138230ae568cd4bc940aab6ad26b13255cb5e54edc0bce24aae16dd795a3ca1b667bc56f93ad2b0ad0b852a213⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x1000008002010000a0000000000000000000000, 0x20000000000000000001041049fe804904100000000000000000000) :=
  ⟨k 4 7 2 5 10 0x1ed82ff90ad06c2c107ba16d4e26f1c0ba14d70a3c81f5c6d82003daf5d0f6a71340b929ed66fb41cd0b9ac0b24b57a1a8415cd1ed43cc41354c075ad5d3885c6d31c2813acdb7e58d4fad69aa60239798e140986d4ee55d6a68581643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x40008002010000a0000004000000000000000, 0x20000000000000001001041049fe804904100000000000000000000) :=
  ⟨k 4 7 4 4 11 0x29608290be09dc9a0da6df0bb02089cf2b31ee48a0be80485e6401a26ab7575be7b138be7217d90068cd624e1636a5667eb9a0d4a62657d9a826bb436c6d9a783e9a25d9c0f2bc2e160adff6c95a20e9c12329dc7875e56e5e039ac09badc54276982ed44ac36e1ec32aeb57aad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x40008002010000a0000000100000000000000, 0x20000000000000001001041049fe804904100004000000000000000) :=
  ⟨k 4 7 2 4 11 0xfcd3026a1f57a108beca6d31a75d5735867e938d42aed67f13ddc466ac4c2c34422572cc2c077b7ce2443cc4adb1fcb71019966276eb0b3180ef6993690f1242dbae69beb124ac2b8cc2c298f2b95b6dd3885ba528d30137e413⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x40008002010000a0000000000000000000000, 0x20000000000000001001041049fe804904100004100000000000000) :=
  ⟨k 4 7 2 5 13 0x11b67305c2a69182f340a75b3598c49f0d26797bce0d5bdd42d0af545235e0874f73dc4208ca3a3b586159530485fa3447ea95893c2d960b854d216eb53baed45a225e039ac2c09a2d5ce8499ae86d0d3a69b52b0afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x8002010000a0000000000000000000000, 0x20000000000000001041041049fe804904100000000000000000000) :=
  ⟨k 4 6 4 4 14 0x46d3646d23c7934eb5294b1263dd4ee674a0274350b5db6dd76d97f9ee6c72da1b4b8a4a0eb87392add6cd30e0b5db040095c286de1aacdefc6ad39ae6c9391b5abc4950ab42785d281feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x800201000080100000000000000000000, 0x20000000000000000000041049fe804924000000000000000000000) :=
  ⟨k 4 7 3 5 12 0xa1a40db93701f48b7eb173e18a42ccf0b2ad86298bfaa6f1c89f3bd89bc79d2d948ae7713cd72901d88a70d194d8cabc2eab01b690af9dd4912b574bc1e735d249310f66b3ae0495ada9a2658cca20929314653a7335ebd8e073346bb30abc2e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x100000800201000080000000000000000000000, 0x20000000000000000000041049fe804924100000000000000000000) :=
  ⟨k 4 6 4 4 12 0x3453d92ae6b10d489ae7800c955168ad61b7ef99a9ceab45abc6aff415f9408e2d344bbd121ed5e3699c2b54a4d2a8087d1735a26b8816f39a9deab72c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x100800201000080000000000000000000000, 0x20000000000000001000041049fe804924100000000000000000000) :=
  ⟨k 4 6 3 3 10 0x64bf30f4e35126d5ebb6c30f0f6a4f39c8770154eccaf35b87be50154f37640d16a779dad480268cfecbf2d76745c0c56ede2b5d9c6da66b5bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x800201000080000000000000000000000, 0x20000000000000001001041049fe804924100000000000000000000) :=
  ⟨k 4 7 5 5 12 0x2cfaf404d11560ab5c6daae96071b672c2aaf37678afa581d9395a8b46768b429a824c091b5a89b60f85bd361a0461a04b3d95e8e1f2b42b81d9395a6e952b5878c9cc23a18216b586436e174af4ecf4ad2ac92b5d1631dbafdb7a62778db07f1f0baae96736f8e83335e174a1912e04039d4d61779b9cb0d43ceda2fe9aed30dbd38181643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x1004002010008a0000000000000000000000, 0x20000000000000000000049049fe804000000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x16a7993a8cc69240b18ea0b51a79397c88f6ecd36a1e05a5615f281eeab4e1247f2a203cd78e94b4c5b70a79849166bc7a204a56434e0170b8d0fa6c8bad69fb3b5855af0a5cd4679f2c8f603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x100600201000880000000000000000000000, 0x20000000000000000000049049fe804020000000000000000000000) :=
  ⟨k 4 7 3 5 15 0x317a1864243a0d0bec3d6ab5147681d39fad52764c5c32bedbf707ccfab554bfbba2656fffecee684b1d646f9c8172a5415e2fb4274abffa4d42c6b15a9dc769173926f6ff21817d4c92271a429718a8f1005a27c77db01e285ecbbd401b97758ade6b2437ca93e1a4d1bcafa4702c0e85a6dc6f14b3d9743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x1100400201000880000000000000000000000, 0x2000000000000000000004b049fe804020000000000000000000000) :=
  ⟨k 4 6 3 4 10 0xa51da89776e7c342a1adde10ab6e5cbcb6d7666340ba67892eedcf86848339b7915b25d8de6856f34b96c75c004b6e5c02c800e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x100400201000880080000000000000000000, 0x2000000000000000001004b049fe804020000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb53ac6ec9f15e5dad8db5bb44b1724bad12bed90ebe498db3d6ff71fadc034e96817334c9f5689b2e9b70983baf926404bf78a79a03b014e3f2e29c3cce85126ef0d006f344b4517677992ceb65f1aba442767e5de7c680f4fb0986f48ece100c24beaf8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x100400201000880000000000000000000000, 0x2000000000000000001004b049fe804020080000000000000000000) :=
  ⟨k 4 7 3 4 12 0xf958fde9612f19a17a174a57d02fc6e91337fbf5b1da28de1ca668b6ffe4786f0e12ec4723409164b999cfe9e346a4f79a5780bb1a5657df1be12b4e0105e010b6ac57550f8cd4807b7755b8fa4d82c467340f926a6c9e3e9971f45a9ce082b8db9930d81eea1f86b15a97c96c2c66926e814e334aff60b9e7007c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x1000006010008a0000000000000000000000, 0x2000000000000000000004d049fe804000000000000000000000000) :=
  ⟨k 4 6 3 4 9 0x621469aebe0f48f1e733b6ebb7208c8edba2353e7e2eb25df89aba18963b78bd919f3bd096a08f1e1b364dbf5abacf16dded2c481ece56231f65c59169913c87c3cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x100000601000880000000000000000000000, 0x2000000000000000000004d049fe804020000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x55d82adc02c0e88107339a4dce68166c32c5515eb8b8a10f920a3b4c93d71139824720ebb75a21dcb6bd1e4a0f8bfaf1f522dc82689c10125f16ab0312c66a2ede48ce20cb8b2563f46b1e8301144be3e1f5755f24cf694e7e78e46bd6efac66a9793a2d84916a4c1ea2e52936e715c309a6452e4354bb7381f56cb78fc4a9781b7712e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x1000002010008c0000000000000000000000, 0x2000000000000000000004d04dfe804000000000000000000000000) :=
  ⟨k 4 7 4 5 11 0x1138c75dbf1788960a643dd39c7f5769c78bf2ed3f4037871b5d365cd9f4136b760eadd9f1745daf5e27e49049a4bbe203ca99fa90627fad36ff10e6cebecfa87360963cdb6a26441aa1068368baac03358623c4cff9bac869cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x100000201000880000000000000000000000, 0x2000000000000000000004d04dfe804040000000000000000000000) :=
  ⟨k 4 7 4 5 13 0x3352833401a7d6989f5502294c66d56595cf1efca2e4b156e0169cc97af5bd2827fafcbac57c1c59e49bb777576e45e378a20d0e2dfe4ddc0b49a47e0c469933dd09ff3c5e5fd10d39997ebf9b3a17562b56fecf1659fab5a8783ad7570c0e69943adee34d9a16658f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x20400201000980000000000000000000000, 0x20000000000000000001049049fe804000000000000000000000000) :=
  ⟨k 4 7 3 5 10 0x1930a57c9f063648aca6c6959aa1cc6d5d66ca95a8c4e2698b3800a64246a73e182076ef61b363bdcc9e19c34cc9effb6bb31d92d6fb5d3600b61ab916d2723fd31e9826b74618c981695b0db1ebb34bd87a60962f800b31c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x20400201000880100000000000000000000, 0x20000000000000000001049049fe804100000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x84ef1c93701a2d4a1ba4e16a1936af120ab81d9a573aa55a14ec679ca7d73c8dec067cc56c9c38335cbbeec5f7360b6da47f83de9de698612829ba68914823e10c06034c311eaef55db6bbc5029d8c92440747375fe72c46b59a90024c931b9e0f70945e4e75c705b20c6aa234a01a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x20400201000880000000000000000000000, 0x20000000000000000001049049fe804100100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x627516db31beb1edb9a9d417c3ddb65824479360ba170b4efe1840095b27eb7c9e456c174ad0a469cef6d04a213c9ad784d3184d91d2fde6bf79d11ed8b2bed51f3c68bd5b793dd25374b115f7c755e340e1494d3259e097c5704c66f248ff04f499a793e219a2d5bf845e59fae4623fcb104b1bec9c8fe073e6ecc67a0962eec0395ed6f3649dc698dd6bd70503a53b67c9beee34c7747581643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x4020010201000880000000000000000000000, 0x2000000000000000000104d049fe804000000000000000000000000) :=
  ⟨k 4 7 3 5 11 0xb484d25f89e06833de39bd216036aedb62bd267b13b96835aaebac491dd21f3b5ef3a763281695c1306d98af5d286b74fc669e3f72acc5fb942adbaf534506e94b6639ba6f5bac37adb77c1675a6633a06ff123faccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x20010201000884000000000000000000000, 0x2000000000000000004104d049fe804000000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x12ba7c5c662724e89101561ecd4d96bd34f5b67bbd7c67590669a3aca10374a7530aeb6837f591cd1a9f168bedf1c0dc6c9cfac2a126bf5c0d0675b46f6262372cd6ea56d9848638dfac9943c3eeadd691daa0fc639b271a8791bd6ab68e6cdf6a15b1e8758f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x20010201000880000000000000000000000, 0x2000000000000000004104d049fe804004000000000000000000000) :=
  ⟨k 4 7 3 5 9 0x29478197bdb6cf38267b636b53657e41309a27a1b088ccf6c9a66e5a2d20eb93f70adb6b5302c199240587ef8a4c03c79b5765b15c7051e78a0343b6c99e77902f13e933da3b20674b6b9a77a62372c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x4020000601000880000000000000000000000, 0x2000000000000000000104d149fe804000000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x39d2afc93de64b5ecacad5ebfcc5b55d33190dbaed377fbaa2f0c21a397e7ddc19b926eddd8b80d26f55c569ceda879832826f4eefb45eefb63a19c1723bbed5724ce22d77c975a8340665a129c8d8241d5726aa4b1abe7e5e357d724f81d85b0923eab5ae062c2daaefba5331fd70b41befe5badbac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x20000601000980000000000000000000000, 0x2000000000000000004104d149fe804000000000000000000000000) :=
  ⟨k 4 5 3 5 8 0xd6186a8732cd62f3188d09a070232919e5eba738279364e871ef696ee9ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x20000601000880000000000000000000000, 0x2000000000000000004104d149fe804100000000000000000000000) :=
  ⟨k 4 7 3 5 12 0x8db1b7cb45e39b305fadd4d44f36253c56becc138dbe7895a50f10b5c03543db904c0b0665921a6713f932d1e7918366037c84b62cb2e36086cc448d86d50a472f4c1b8cb78330196646adfe555c0f1fa5eb4e78c9e86320c66a25fd665ced63e413732633de5245f6718e59a8f3ae6ea27365aad18f262f726c1291a537cadfe424598bc7923aac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x20000201000880000000000000000000000, 0x2000000000000000000104d14dfe804000000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xb9b2713c3701a43b13b7cccf71d6bc46c1375b65dd3ad91897f5b2d82eeb5c62352b9af93e6f9a13ed7a32e098966cdd492216bbbed5e7af27a9b75ced7e09d4a4afbad7c021f967942367f504dc6c8dc6e233dafc10cbc5c1371b038886ea47f1e420b9b3fa4cbad2175a6696ddff2f7b70a513acc5391ad665f8de3fcf820267ad6e5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x201000880000000000000000000000, 0x20000000000000000001249049fe804000000000000000000000000) :=
  ⟨k 4 7 4 5 14 0xad6bc86fd66a67fd517e91a0a3213fde3c550bd18e0e40b72f1557a9837457557c465a73a0b58e4d36833e066378f31bf7d731e04d8665693d081a716f6a6f3636800ae1a2a209aa4e66c7005f8d6ee6703b524b4da076a0d7098a11ad74a6ab7a033a100e06390be66ad704c05a02c0745e17097533ce59668e74659f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x1004002010200a0000000000000000000000, 0x20000000000000000000049049fe804800000000000000000000000) :=
  ⟨k 4 6 3 4 8 0x4b09a3f3bcd64b29ce709ae674d86bcd1270e882b14ddea9a9b75e2d6e48f872b779e4aba2c06c36ebcb0b9e64623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x180400201020080000000000000000000000, 0x20000000000000000000049049fe804820000000000000000000000) :=
  ⟨k 4 7 3 5 14 0x871274c02112476e0aac769d7b0c39e74b55600653b344a1d802dcf8f9b7859516e4b5c8942eb34b3c0e62325f5b074d08065424926d92f429bb304b738ee442d1a1c11cf3bcdae448c7c50804f3248876724b9762e6e3f25d178bbf1aed35b83a4989d39ac1b63c406c345fb8a81d73bcfc8472555cabcdf074da9a377963a2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x100600201020080000000000000000000000, 0x20000000000000000000849049fe804820000000000000000000000) :=
  ⟨k 4 6 4 4 9 0xbfefa6ffe35c284f5e0683f6b7635a2c9addc5613b9a497a6356fbe1e670340451afbb6e7ee307dceb2c489615c1aff6f8c0775a2cae5116a26c7e3bda35f5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x100400201020080080000000000000000000, 0x2000000000000000000084b049fe804820000000000000000000000) :=
  ⟨k 4 6 3 4 9 0xb9ec9eec31aecb1813afa59201893ac33621257e5b3a4e731afabc4f24686762b5f80008aceebe1d0d1bedba697a724f139b4eb7187f91d0d151a353b980025d703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x100400201020080000000000000000000000, 0x2000000000000000000084b049fe804820080000000000000000000) :=
  ⟨k 4 7 3 5 13 0xf55cf26799d70e537e1baf54b33da85925894507596e848304c1e9c2e66b72bf9c65ba905ce36c3579c93cd10ee9c7667b4d6cf70e771af369371cad8e4b9e718bf180d89a073abad26f96f4d954ef35f90c15c6cedd658bce635f0d17ee8b3dce9c3258540eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x100200201020080000000000000000000000, 0x2000000000000000000004d049fe804800000000000000000000000) :=
  ⟨k 4 7 3 5 13 0xcad13b9b026a77361966b7a9c0e5069901d59872325dd471f0b0c29d527354b836735ca8dfca736eb67358be06394a922bafa18f381a8b46ff441cd403bb58b5608d0e6a3eb39a14b9ffa46f0e66cc47eae3af34cde62d247a57c60e1d8beafeb05af3cb1655fb6ebc67bc979d881863709cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x1000002010200a0000000000000000000000, 0x2000000000000000000004f049fe804800000000000000000000000) :=
  ⟨k 4 6 2 5 10 0x667893bdade21188d33cb3c4f2d5d426d15c79ee7ec9bcc723bae9d2d8648c92d056997358ada3f0119566cd7690d1261788362324c364b925ab51b0d4e6d4fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x180000201020080000000000000000000000, 0x2000000000000000000004f049fe804820000000000000000000000) :=
  ⟨k 4 7 4 5 10 0x453ce17025006e8b7c7d596d42a48d6046e055164341bd2f8ea9822df383259c0db2ecb6f35d3024de8a15f569cf111b3590d11ae5b579a0661b5a8ede4bc683468e8279a619cd23db989927037877fd11a2cd7459b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x100000201020080080000000000000000000, 0x2000000000000000000084f049fe804820000000000000000000000) :=
  ⟨k 4 7 3 5 13 0x39a034e8c49e59b962f5cb197ab70e357eaf872996e899bfeba1b2decf43686ab3caed21cfab051a271a88a1b5b99462e486cce6fd723e2c06f666b33a24ebb6dcbea1c683ccd93590d65aa4e58d4fab8198d32ebc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x100000201020080000000000000000000000, 0x2000000000000000000084f049fe804820080000000000000000000) :=
  ⟨k 4 7 4 5 10 0x39b4c429bd15dab4ce6cf36a61b4cfe41b41bb5791a0c1e7d599614f913a24d439c5c09accadbae43249b646bc47d5a4debe6f2dbe42339a15a4da5eae7689c8796d59cde1a732da8986c9230a0e08d43e081f563ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x4000010201020084000000000000000000000, 0x20000000000000000001049049fe804800000000000000000000000) :=
  ⟨k 4 5 3 5 10 0x1d54152b754a173b4af52dc3a9d7e9b6e830d49ff0c9e64c2ae87b9cad57dd1a93eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0x4000010201020080000004000000000000000, 0x20000000000000000001049049fe804804000000000000000000000) :=
  ⟨k 4 7 4 5 9 0x32d1e2b17295c266379272bb054d1637cd61b40be16a8e77cac97bb9ccb045b6cab9cc8ce9cadc3edb7d8ae6df228d5a8c938d9e1a56659c2cab04bf78aec96ff878911f97eb569c28c243c448dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0x4000010201020080000000000000000000000, 0x20000000000000000001049049fe804804000004000000000000000) :=
  ⟨k 4 7 3 4 13 0x1c6e77ae55e44e34afc70b3a66b59ae6a7dcf41bbaa7311b97bb406f1cd72ab9a93c8e8314b25ed774dbab81be3e736023bdedef4ab7a91ef84228a996db4da4dd810f49bb02a7bcc7878e8a4781d13f9674d5287aa52bcef2b706956a5a926b3cd12509395e79ce52839b13292a68674f76b12267bed657a21cdfa54e9b499e0abc4d916d4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0x4000400201020080100000000000000000000, 0x20000000000000000001049149fe804800000000000000000000000) :=
  ⟨k 4 7 3 4 11 0x110db137cb8a646ab44fc00f860a0b2344cd40c15d646238694f66a25448c0fcae186b95db5bf31c84a655d9f4b701eef86e9b4ebfe66bf48892d592119cf28066304ed3cd63d72d9fa689c309b8d842ed6a3930a7235af76897de6770265f3c91d379ad4e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x4000400201020180000000000000000000000, 0x20000000000000000001049149fe804800100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x2e6f160de3d5654c356bda6a62f779fce9a95d6a5397adebb4abe2df6ad00854aafe9964c37058cde481ccf64b5a2674a7f5ecd3601e6ab20b23f2ec3473674e07496c953ddb0b4cf2c4afb4158cf40f3a624d8783da2091896fc1ab9020ace81340663550bc5203cbc4975b2589bc2ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x4000400201020080000004000000000000000, 0x20000000000000000001049149fe804900100000000000000000000) :=
  ⟨k 4 7 3 5 13 0x18bc789af403b965fa18994751a2f93ca1dadb63791e4dbad6b5db6df1b81e68ab4e7597230df281c4b9538f4950e0ab31a25c0f45e4d8294c9e6a87d344a8856fba233cb5b0cb6ab2dba55e585b7b9b0ed29ceabc49d7ccadf4523457e45036f9893ecff76085966eb6c624d9fff9b0b66035da8e56845deb375d0e94cf7df987586584d703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x4000400201020080000000000000000000000, 0x20000000000000000001049149fe804900100004000000000000000) :=
  ⟨k 4 7 3 5 13 0xb6e82fad6a1d740e9dd76af0aff3892ad68c370790ddcd966cc5ef9e525c4a655d0952e580ee68d8f68473cf8a94ca9aa515adcb82d861b71395736d99d73600d39964a3ac343905763d33827bbc8c47f5867c250326cc0f436339780ce9aa641571205703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x4000001201020080000000000000000000000, 0x2000000000000000000104d149fe804800000000000000000000000) :=
  ⟨k 4 7 2 5 12 0xf36e7f07e2a3eef84d01262d9f707729138d7b9b3fe0fccb929186d721a92866b5a2dbdb2786f35e2c2d8fc472dc2be50a1265ba532da878374a2d71b668368b6e06c432c369644635c906d1e45663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x4000000601020080000000000000000000000, 0x2000000000000000000104d159fe804800000000000000000000000) :=
  ⟨k 4 5 2 4 10 0x1c6aa72fa3fc80ba739cda746a97e7d01bd6569ebfcfe90301ce46b4a43d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x4001000201020080000000000000000000000, 0x2000000000000000000104d15dfe804800000000000000000000000) :=
  ⟨k 4 6 3 5 10 0x14cde5b486c6da2e4ee371b37883189335a3cd4cf818138593ee636a9399238619685964c84e35bedb3cadd47ac8dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x4000000201020080000000000000000000000, 0x2000000000000000000105d15dfe804800000000000000000000000) :=
  ⟨k 4 7 3 4 15 0x1e6c52a713b1599c36d0cb699e85b85ad52ab030cdd033747e036ff22bb03c919621e690d33a90930ad140f63d53961b40fa592d533402bbe832d865e670da0d101ccb42e33940dd63ee80b5511c077e196e5d52d6a97cc833c40130490df5a55893fca50cf1004cc7eb466ff75a30df22f94955b97b5e5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x201020084000000000000000000000, 0x20000000000000000041049049fe804800000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x6e706c82afd3c7e244615e7a77aae36f9f4366a4e6cd29e2d1230d86eacd86a17d91e50d6bec98d16ab771d9e3c2969d950a784cc7b90af48f31055d4157d6ac4e55d86e3ceca79fa43263f48f7060d735d0e11a7286f4765a1420c6759f3f57ae27c5cf2206789d1e6c43ef2745ba1b83df732dc6682d7a7a31198feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x201020180000000000000000000000, 0x20000000000000000041049049fe804804000000000000000000000) :=
  ⟨k 4 6 4 5 12 0x3b33782ad0f38daf5c29c7adb2c05b9adcf6f7fb8723ba4a61900198a6078cd94c1e63419a9b35ac115ac5e99f1eb6b732af0b19a7943e163439d6e71f0f52f24a60f1e5855b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x601020080100000000000000000000, 0x20000000000000000041049049fe804904000000000000000000000) :=
  ⟨k 4 6 3 4 11 0x64df1f52b6e8aa87935534365a75fd06d3a1e5cb3a1e62740685279baed645e8faca67cf9385d4a8bb5129572ad86b3066a551391a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x400201020080100000000000000000000, 0x2000000000000000004104904dfe804904000000000000000000000) :=
  ⟨k 4 7 3 4 10 0x2186dbed2d7ea6157448eeacb8679f2e6b436cf3f248f26cd1568a74749a5480d4a19a6d3ef540b4e9986d89f0d3392fd0a566fe39f305953399ed76d8726b59a96d019d129dc76db88d1b6599fd142cb3474272655853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x201020080100000000000000000000, 0x2000000000000000004104d04dfe804904000000000000000000000) :=
  ⟨k 4 6 3 5 13 0xbedf15e9fa95f140a68a673ef0c1e6aa7dd68f20368fd4ae6c3a6e87a66a0ccfb88d49cb00592481ea9cae9405819255394f16a5306614cf9fa4fbad310183ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x100000000201020080000000000000000000000, 0x20000000000000000041049049fe804904100000000000000000000) :=
  ⟨k 4 6 2 4 10 0x48d3ee9c138cd71a031c9e4f9964ab72da9c291e0b4772cfbea5a9857d91e66b0c4dae7e0cfbc27dfeaab04f86c2ae6b24a4d7e0108b6e35745e07dc2949cb45a3cd53835cf3e6949ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x201020080000000000000000000000, 0x20000000000000001041049049fe804904100000000000000000000) :=
  ⟨k 4 7 3 5 12 0x2185f22da633a67de14c028873c0b85a9a63ba20f1ad789d74aa501a335e24eb80b27e0d69d701eae7a12565093418e800605ae51127e3c5d9578a77fa1e76d09a4bf319577bbef1c9e175582fd6ed9aef681c129c3a785a1253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x400201000480000000000000000000000, 0x20000000000000000000049049fe824800000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1b9cbca91b6cb9aa53127534d4af714b1ae626c2c5ae61977b918b769bdd767d5cc3790f4f86ef17377a465447b74f6dde60597316ec9e883f929a5669a3b52e78fa9ad5dd72cc5fa4987ba95b5d6707db703126c0cbb5c1e39fae99c4dda12317f9de56706058cf4566af9dff709c1f0b234a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x4002010000a0000000000000000000000, 0x20000000000000000000049049fe824c00000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x372937c6190bc080596d6bc36f0ca9d2d9ed51b709fd54de3dab176ab2ca986d12f1956990242d0da23b02e05b5352335ef1201056d43a13ee17806d02da9e37c970477ae0f4477ea17a9373b2c36f0ca9c8c121c000985fa7530e5c764615a13b2d7d4de1cd639eaf07fd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x80400201000080000000000000000000000, 0x20000000000000000000049049fe824c20000000000000000000000) :=
  ⟨k 4 6 5 4 10 0xadac52b359fc56b31ad66b3df8c5ba4b9545bf678b9df34af2bbe93a7836c614241de93306817e0d7176db686db32167b418ad7e557c304eedbc8b7c9750c29a96a42874f06fd58c56b170aecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x400201000080000000000000000000000, 0x20000000000000000000849049fe824c20000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x1ac1f64c9626c9b1c97af331b0de441f8bf9a21c297853fa0db899a2a78989b07d93127ea1b579c2c370a763451d27299ac6be1a249beb98683d2939651b42bd9c09c6d23857c5b2780edbe70bd47be85d7c9a4857c3509d1e17ae470917c49836b15d016aac3d5aac333483fa318916b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x601000080000000000000000000000, 0x2000000000000000000004d049fe824800000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x6dabdc6d0757cf9ef4dc6d0be695da6ea82f259faaf0cb7adc6d0f4af35212779b5aaed337d1d6b1aed6ea41a9527752827f586d8bd55160ff4b1361bc5d7340432dbe48a24b015cd556c37e909099ad29c4d85ea2531ee91cc9d979d239b0b9e565b52b893fa82663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x1201000080000000000000000000000, 0x2000000000000000000004d04dfe824800000000000000000000000) :=
  ⟨k 4 4 4 4 7 0x16a2ab5a770bc94ca0f128da15aa628a5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x40000201000080000000000000000000000, 0x2000000000000000000004d05dfe824800000000000000000000000) :=
  ⟨k 4 6 4 4 12 0x46c304a4f05dc685ecb446b13bed63d4cc1e15cca077574e09891b2598aa1def1a83cd94b0433a2c338ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x201000080000000000000000000000, 0x2000000000000000000044d05dfe824800000000000000000000000) :=
  ⟨k 4 7 4 5 12 0x96d26321b8df031e6cec32ac7baf58dd29d8d7bd6b9bd9688d2e251e9520ddc7c5b0d33f8297a921da5c6f1f2ce68c704eb2e303e2aa58ce0bc9c86da55ba9fa906735956236f9378a99f7c6055ca91eab95da33d2a09b0d82253f2c54afe1ad795209a11c2f25988d93a1f04abde245e6b5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x4000601000880000000000000000000000, 0x20000000000000000000000001fe000000000000000000000000000) :=
  (s 137 c0.h (s 149 (s 92 c1.h (s 80 c2.h c3.h)) (s 135 (s 146 c4.h (s 92 c5.h c6.h)) (s 155 c7.h (s 147 (s 79 c8.h (s 86 c9.h c10.h)) (s 131 c11.h c12.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x14000201000880000000000000000000000, 0x20000000000000000000000005fe000000000000000000000000000) :=
  (s 90 (s 86 c13.h (s 79 c14.h (s 128 c15.h c16.h))) (s 86 (s 146 c17.h (s 76 c18.h (s 83 c19.h c20.h))) (s 146 (s 94 c21.h c22.h) (s 97 c23.h (s 83 (s 88 c24.h (s 94 c25.h c26.h)) (s 153 c27.h (s 167 c28.h c29.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x4000201000880000000000000000000000, 0x20000000000000000000100005fe000000000000000000000000000) :=
  (s 130 (s 76 (s 191 (s 88 c30.h c31.h) (s 178 (s 128 c32.h (s 149 c33.h (s 137 c34.h c35.h))) c36.h)) (s 146 (s 96 c37.h (s 80 c38.h (s 92 c39.h (s 72 c40.h c41.h)))) (s 96 c42.h (s 72 (s 153 c43.h (s 97 c44.h c45.h)) (s 88 c46.h (s 80 c47.h (s 64 (s 90 c48.h c49.h) c50.h))))))) (s 124 (s 146 (s 120 c51.h (s 86 c52.h c53.h)) (s 90 (s 86 c54.h (s 128 c55.h (s 79 c56.h (s 133 c57.h (s 149 c58.h c59.h))))) (s 97 c60.h (s 132 c61.h (s 83 c62.h (s 62 c63.h (s 76 c64.h c65.h))))))) (s 133 (s 146 (s 150 c66.h (s 94 c67.h c68.h)) (s 97 c69.h (s 90 c70.h (s 76 (s 128 c71.h (s 137 c72.h (s 81 c73.h c74.h))) (s 62 c75.h c76.h))))) (s 127 (s 88 c77.h (s 94 c78.h (s 76 c79.h (s 148 c80.h c81.h)))) (s 97 (s 88 c82.h c83.h) (s 148 c84.h (s 142 (s 146 c85.h (s 132 c86.h c87.h)) c88.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x4400201800080000000000000000000000, 0x20000000000000000000000001fe000800000000000000000000000) :=
  (s 88 c89.h (s 76 (s 70 c90.h c91.h) (s 90 (s 79 c92.h (s 133 c93.h c94.h)) (s 70 c95.h (s 78 (s 146 c96.h (s 118 c97.h c98.h)) (s 94 c99.h c100.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4400201000080000000000000000000000, 0x20000000000000000000000001fe800800000000000000000000000) :=
  (s 89 (s 135 (s 97 c101.h (s 88 c102.h c103.h)) (s 79 (s 139 c104.h (s 131 c105.h c106.h)) (s 128 c107.h (s 72 (s 139 c108.h c109.h) (s 142 (s 58 c110.h c111.h) (s 58 c112.h c113.h)))))) (s 101 (s 79 (s 105 c114.h c115.h) (s 80 c116.h (s 76 c117.h (s 84 c118.h (s 88 c119.h c120.h))))) (s 83 (s 79 (s 122 c121.h c122.h) (s 128 (s 97 c123.h (s 137 c124.h (s 149 c125.h c126.h))) (s 92 (s 135 c127.h c128.h) (s 122 (s 93 c129.h c130.h) c131.h)))) (s 92 (s 77 c132.h (s 131 (s 79 c133.h c134.h) (s 137 c135.h c136.h))) (s 98 (s 137 c137.h (s 77 c138.h (s 71 c139.h c140.h))) c141.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x40002010000c0000000000000000000000, 0x20000000000000000000004001fe000800000000000000000000000) :=
  (s 107 (s 133 c142.h (s 136 c143.h c144.h)) (s 101 (s 88 (s 135 c145.h (s 93 c146.h (s 142 c147.h c148.h))) (s 136 c149.h (s 128 c150.h (s 120 c151.h (s 64 c152.h (s 80 c153.h (s 56 c154.h c155.h))))))) (s 119 (s 136 c156.h (s 88 c157.h (s 142 c158.h (s 106 c159.h c160.h)))) (s 88 c161.h (s 106 c162.h (s 94 c163.h (s 83 c164.h (s 98 (s 137 c165.h c166.h) c167.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x4000201000080100000000000000000000, 0x20000000000000000000004001fe000840000000000000000000000) :=
  (s 106 (s 89 c168.h (s 119 c169.h (s 83 c170.h (s 137 c171.h (s 101 c172.h c173.h))))) (s 118 (s 89 c174.h c175.h) (s 124 (s 98 c176.h c177.h) (s 88 c178.h (s 76 c179.h (s 142 c180.h c181.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x4000201000080000000000000000000000, 0x20000000000000000000004001fe000840100000000000000000000) :=
  (s 120 (s 98 c182.h (s 86 (s 139 c183.h c184.h) (s 94 (s 83 c185.h c186.h) (s 118 c187.h (s 122 c188.h (s 78 c189.h c190.h)))))) (s 105 (s 86 (s 88 c191.h (s 136 c192.h c193.h)) (s 88 c194.h (s 92 c195.h (s 94 c196.h (s 78 c197.h c198.h))))) (s 85 (s 89 (s 106 c199.h c200.h) (s 107 c201.h (s 83 (s 102 c202.h (s 106 c203.h c204.h)) (s 77 c205.h (s 92 c206.h (s 86 c207.h c208.h)))))) (s 75 (s 89 (s 140 c209.h (s 135 c210.h c211.h)) (s 101 c212.h (s 77 c213.h (s 98 c214.h (s 86 c215.h c216.h))))) (s 70 (s 145 (s 119 c217.h (s 107 c218.h (s 101 c219.h c220.h))) (s 135 (s 97 c221.h (s 137 c222.h (s 129 c223.h (s 161 c224.h (s 73 c225.h c226.h))))) (s 98 c227.h c228.h))) (s 118 c229.h (s 106 c230.h (s 146 c231.h (s 94 c232.h c233.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x10000a01000080000000000000000000000, 0x20000000000000000000040001fe000000000000000000000000000) :=
  (s 86 (s 146 (s 95 c234.h (s 120 c235.h (s 85 c236.h c237.h))) (s 90 c238.h (s 138 c239.h (s 106 (s 139 c240.h (s 83 c241.h c242.h)) (s 142 (s 132 c243.h c244.h) c245.h))))) (s 90 (s 62 (s 146 c246.h c247.h) (s 128 c248.h (s 140 c249.h (s 68 (s 146 c250.h c251.h) c252.h)))) (s 106 (s 62 c253.h c254.h) (s 138 c255.h (s 94 (s 146 c256.h c257.h) c258.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0xa01400080000000000000000000000, 0x20000000000000000000140001fe000000000000000000000000000) :=
  (s 140 (s 138 c259.h (s 122 c260.h c261.h)) (s 138 (s 80 c262.h (s 86 (s 88 c263.h (s 120 c264.h c265.h)) c266.h)) (s 124 (s 135 c267.h (s 137 c268.h c269.h)) (s 122 (s 139 c270.h (s 135 c271.h (s 133 c272.h c273.h))) (s 86 c274.h c275.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x400000a01000080000000000000000000000, 0x20000000000000000000140001fe400000000000000000000000000) :=
  (s 120 (s 146 c276.h (s 86 c277.h (s 94 c278.h (s 122 c279.h c280.h)))) (s 140 c281.h (s 80 (s 122 c282.h (s 90 c283.h (s 82 c284.h (s 78 c285.h (s 86 c286.h c287.h))))) (s 128 (s 85 c288.h (s 95 (s 89 c289.h (s 86 c290.h c291.h)) (s 100 (s 89 c292.h (s 86 c293.h c294.h)) (s 145 c295.h c296.h)))) (s 122 (s 100 c297.h c298.h) (s 132 (s 88 c299.h c300.h) (s 138 c301.h c302.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0xa01000080000000000000000000000, 0x20000000000000000004140001fe400000000000000000000000000) :=
  (s 124 (s 146 (s 120 c303.h (s 85 c304.h (s 95 c305.h (s 90 c306.h c307.h)))) (s 122 (s 141 c308.h (s 137 c309.h c310.h)) (s 138 (s 86 c311.h (s 80 c312.h c313.h)) (s 80 c314.h (s 98 (s 158 c315.h (s 154 c316.h c317.h)) c318.h))))) (s 94 (s 120 c319.h (s 128 c320.h (s 138 c321.h c322.h))) (s 127 (s 138 (s 86 c323.h c324.h) c325.h) (s 100 (s 122 (s 139 c326.h (s 148 c327.h c328.h)) (s 132 c329.h c330.h)) (s 133 (s 146 (s 148 c331.h (s 154 c332.h c333.h)) (s 138 (s 86 c334.h (s 102 c335.h c336.h)) (s 122 (s 148 c337.h (s 88 c338.h (s 154 c339.h c340.h))) (s 90 c341.h c342.h)))) (s 148 c343.h (s 139 c344.h c345.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x42010000a0000000000000000000000, 0x20000000000000000000040009fe000000000000000000000000000) :=
  (s 139 (s 120 c346.h (s 85 (s 137 c347.h (s 102 c348.h c349.h)) (s 75 (s 92 c350.h c351.h) (s 80 c352.h (s 100 (s 72 c353.h c354.h) c355.h))))) (s 135 (s 120 c356.h (s 106 (s 83 c357.h c358.h) (s 92 c359.h (s 85 (s 83 c360.h (s 118 c361.h c362.h)) (s 78 c363.h (s 141 c364.h c365.h)))))) (s 120 c366.h (s 95 (s 124 c367.h (s 118 c368.h (s 142 c369.h (s 130 c370.h c371.h)))) (s 85 (s 123 c372.h (s 151 c373.h c374.h)) (s 105 (s 133 c375.h (s 124 c376.h (s 130 c377.h c378.h))) (s 75 (s 123 c379.h (s 147 c380.h c381.h)) (s 80 c382.h (s 100 (s 123 c383.h (s 147 c384.h c385.h)) (s 147 c386.h c387.h))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x80004201000080000000000000000000000, 0x20000000000000000000040009fe000020000000000000000000000) :=
  (s 107 (s 85 c388.h (s 120 c389.h (s 80 c390.h (s 144 c391.h (s 70 c392.h (s 90 c393.h c394.h)))))) (s 101 (s 75 c395.h (s 100 c396.h (s 90 c397.h c398.h))) (s 83 (s 79 c399.h (s 69 c400.h (s 64 c401.h (s 84 c402.h c403.h)))) (s 71 (s 137 c404.h (s 149 c405.h c406.h)) (s 137 (s 98 c407.h (s 86 c408.h c409.h)) (s 131 (s 92 c410.h c411.h) c412.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x14201000080000000000000000000000, 0x20000000000000000000840009fe000020000000000000000000000) :=
  (s 135 (s 83 (s 85 c413.h (s 141 c414.h c415.h)) (s 101 c416.h (s 107 (s 85 c417.h c418.h) (s 95 (s 85 c419.h (s 141 c420.h c421.h)) (s 77 (s 155 c422.h c423.h) (s 80 c424.h c425.h)))))) (s 137 (s 95 (s 86 c426.h c427.h) (s 151 (s 86 c428.h (s 80 c429.h c430.h)) (s 147 c431.h c432.h))) (s 141 (s 95 c433.h c434.h) (s 147 (s 83 c435.h (s 95 c436.h (s 71 c437.h c438.h))) (s 133 (s 95 c439.h c440.h) (s 145 (s 151 c441.h c442.h) (s 129 c443.h c444.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x4201000080000000000000000000000, 0x20000000000000000000840109fe000020000000000000000000000) :=
  (s 129 (s 95 (s 133 c445.h (s 118 c446.h (s 142 c447.h (s 145 c448.h c449.h)))) (s 107 (s 130 c450.h c451.h) (s 83 c452.h (s 131 c453.h (s 71 (s 155 c454.h (s 133 c455.h (s 135 c456.h c457.h))) (s 101 (s 135 c458.h c459.h) (s 137 c460.h (s 77 c461.h c462.h)))))))) (s 79 (s 149 (s 135 c463.h (s 130 (s 92 c464.h c465.h) c466.h)) (s 154 (s 135 c467.h c468.h) (s 144 (s 131 c469.h c470.h) c471.h))) (s 84 (s 149 (s 130 c472.h c473.h) (s 154 (s 107 c474.h (s 83 c475.h (s 95 c476.h c477.h))) (s 144 (s 118 c478.h (s 107 c479.h (s 121 c480.h (s 130 c481.h c482.h)))) (s 130 c483.h (s 148 c484.h (s 121 c485.h (s 133 c486.h c487.h))))))) (s 107 c488.h (s 121 c489.h (s 86 c490.h (s 118 c491.h (s 137 c492.h (s 131 c493.h (s 142 c494.h c495.h))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x100201000480000000000000000000000, 0x20000000000000000000040049fe000000000000000000000000000) :=
  (s 95 (s 146 (s 92 c496.h (s 141 c497.h (s 85 c498.h (s 64 c499.h c500.h)))) (s 132 c501.h (s 90 c502.h (s 76 (s 138 c503.h c504.h) (s 83 c505.h (s 153 c506.h (s 69 c507.h c508.h))))))) (s 89 (s 120 c509.h (s 130 c510.h (s 135 c511.h c512.h))) (s 107 (s 130 (s 85 c513.h c514.h) (s 85 c515.h (s 105 c516.h (s 90 c517.h c518.h)))) (s 83 (s 85 c519.h (s 120 c520.h (s 90 c521.h c522.h))) (s 86 (s 137 c523.h c524.h) (s 98 (s 131 c525.h (s 137 c526.h c527.h)) (s 131 c528.h (s 137 c529.h c530.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x100201000080000000000000000000000, 0x20000000000000000000040049fe000400000000000000000000000) :=
  (s 89 (s 130 (s 62 (s 105 c531.h c532.h) (s 78 (s 35 c533.h (s 191 c534.h c535.h)) (s 82 c536.h c537.h))) (s 102 c538.h (s 82 c539.h (s 86 c540.h c541.h)))) (s 124 (s 86 (s 95 c542.h (s 85 c543.h (s 155 c544.h c545.h))) (s 98 (s 95 c546.h (s 135 c547.h (s 130 c548.h c549.h))) (s 95 c550.h (s 107 c551.h (s 83 (s 102 c552.h c553.h) c554.h))))) (s 129 (s 142 (s 95 c555.h c556.h) (s 137 c557.h (s 136 c558.h c559.h))) (s 79 (s 130 (s 107 c560.h (s 95 c561.h (s 83 c562.h (s 92 c563.h c564.h)))) (s 102 c565.h (s 90 c566.h c567.h))) (s 84 (s 130 (s 83 (s 70 c568.h c569.h) (s 95 c570.h (s 92 c571.h c572.h))) (s 102 c573.h (s 138 c574.h (s 142 (s 82 c575.h (s 86 c576.h c577.h)) c578.h)))) (s 86 c579.h (s 98 c580.h c581.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x201004080000000000000000000000, 0x20000000000000000000041049fe000000000000000000000000000) :=
  (s 124 (s 146 (s 107 (s 95 c582.h (s 120 c583.h c584.h)) (s 137 c585.h c586.h)) (s 137 (s 95 (s 76 c587.h c588.h) (s 86 (s 120 c589.h c590.h) (s 158 (s 120 c591.h (s 80 c592.h (s 96 c593.h c594.h))) (s 142 c595.h (s 154 c596.h c597.h))))) (s 149 c598.h c599.h))) (s 94 (s 131 (s 120 c600.h (s 130 c601.h c602.h)) (s 137 (s 120 c603.h (s 130 c604.h c605.h)) c606.h)) (s 89 (s 130 (s 72 c607.h (s 76 c608.h (s 100 c609.h (s 64 c610.h c611.h)))) (s 120 c612.h c613.h)) (s 129 (s 130 (s 137 c614.h (s 140 (s 95 c615.h c616.h) c617.h)) (s 132 c618.h (s 120 c619.h c620.h))) (s 69 (s 139 (s 120 c621.h c622.h) c623.h) (s 138 c624.h (s 130 c625.h c626.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x201800080000000000000000000000, 0x20000000000000000000041049fe004000000000000000000000000) :=
  (s 130 (s 92 (s 94 (s 79 c627.h (s 70 c628.h (s 78 c629.h c630.h))) (s 70 c631.h (s 79 c632.h (s 129 c633.h (s 69 c634.h c635.h))))) (s 146 (s 80 c636.h (s 62 (s 78 c637.h (s 90 c638.h c639.h)) (s 56 (s 94 c640.h c641.h) c642.h))) (s 140 (s 89 c643.h (s 79 c644.h (s 144 c645.h (s 139 c646.h c647.h)))) (s 80 (s 131 c648.h (s 149 c649.h c650.h)) (s 131 c651.h c652.h))))) (s 124 (s 146 (s 86 c653.h (s 62 c654.h c655.h)) (s 152 c656.h (s 137 (s 86 c657.h c658.h) c659.h))) (s 118 (s 131 (s 94 c660.h (s 84 c661.h c662.h)) (s 133 (s 144 c663.h (s 136 c664.h (s 146 c665.h c666.h))) (s 132 c667.h c668.h))) (s 94 (s 132 (s 92 c669.h c670.h) c671.h) (s 132 (s 90 c672.h c673.h) (s 136 (s 90 c674.h (s 82 c675.h (s 86 c676.h c677.h))) (s 138 c678.h c679.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x800201000080000000000000000000000, 0x20000000000000000000041049fe804000000000000000000000000) :=
  (s 86 (s 94 (s 120 c680.h c681.h) (s 89 (s 118 c682.h (s 106 c683.h c684.h)) (s 129 (s 95 c685.h (s 100 c686.h c687.h)) (s 84 (s 118 c688.h (s 136 c689.h c690.h)) (s 69 (s 139 c691.h c692.h) (s 139 c693.h c694.h)))))) (s 92 (s 130 (s 94 (s 89 c695.h c696.h) (s 89 (s 79 c697.h (s 135 c698.h c699.h)) (s 79 (s 144 c700.h c701.h) (s 139 c702.h (s 84 c703.h c704.h))))) (s 106 c705.h (s 118 c706.h (s 94 c707.h c708.h)))) (s 95 (s 94 c709.h (s 130 (s 89 c710.h c711.h) (s 118 (s 84 c712.h (s 89 c713.h c714.h)) c715.h))) (s 89 (s 80 (s 106 (s 79 c716.h c717.h) c718.h) (s 140 (s 106 c719.h c720.h) (s 152 c721.h (s 146 (s 62 c722.h (s 56 c723.h c724.h)) c725.h)))) (s 80 c726.h (s 152 c727.h (s 140 c728.h c729.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x201000880000000000000000000000, 0x20000000000000000000049049fe804000000000000000000000000) :=
  (s 140 (s 130 (s 89 c730.h (s 129 c731.h (s 144 c732.h (s 79 c733.h c734.h)))) (s 118 (s 89 c735.h c736.h) (s 90 c737.h c738.h))) (s 137 (s 130 (s 92 c739.h (s 80 c740.h c741.h)) (s 124 (s 146 c742.h (s 86 c743.h c744.h)) (s 118 (s 146 c745.h (s 92 c746.h c747.h)) c748.h))) c749.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x201000080000000000000000000000, 0x20000000000000000000049049fe804800000000000000000000000) :=
  (s 101 (s 140 (s 130 (s 89 c750.h (s 139 c751.h (s 129 c752.h (s 79 c753.h c754.h)))) (s 129 c755.h (s 89 c756.h (s 139 c757.h (s 79 c758.h c759.h))))) (s 146 (s 124 (s 86 c760.h (s 62 c761.h c762.h)) (s 130 (s 80 c763.h (s 92 c764.h (s 62 c765.h c766.h))) (s 120 c767.h (s 118 c768.h (s 132 c769.h c770.h))))) (s 86 c771.h (s 92 c772.h (s 80 (s 118 c773.h (s 130 c774.h c775.h)) (s 152 c776.h c777.h)))))) (s 130 (s 94 c778.h (s 89 c779.h (s 139 c780.h c781.h))) (s 118 c782.h (s 120 c783.h (s 138 c784.h c785.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 95 (s 118 u0 (s 136 u1 u2)) (s 130 (s 107 u3 u4) (s 90 u5 (s 80 u6 u7)))) (s 119 (s 136 u8 (s 106 u9 (s 142 u10 u11))) (s 122 (s 89 u12 (s 139 u13 (s 124 u14 u15))) (s 128 (s 94 u16 u17) (s 98 u18 (s 107 u19 (s 131 u20 (s 95 u21 u22))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
