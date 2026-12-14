import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H3_R1

/-!
The case with positions 134 and 210 red on residue board 52286.
The binary search tree is checked by propagation of blue sites from red pairs and
red sites from blue nineteen-term progressions. A leaf closes if some site must
have both colours. The packed checker is adapted from the verifier in #255874, based on
@n1stal (#175617) and @nijv (#8395). The original companion proof is
proofs/Green14.W_3_19.R3.H4.R1.H2.R1.H4.R1.H2.lean. The search tree was independently
computed for the initial assignments of H1.
-/

namespace OMA.Green14Case210

private def Goal (c : Nat → Bool) :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 18)*d < 349 ∧
    ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → c (a+t.val*d) = b

private def Bit (m i : Nat) := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_and {a b i} : Bit (a &&& b) i ↔ Bit a i ∧ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_down {a k i} : Bit (a >>> k) i ↔ Bit a (i+k) := by
  simp [Bit, Nat.add_comm]
private lemma bit_up {a k i} : Bit (a <<< k) i ↔ k ≤ i ∧ Bit a (i-k) := by
  simp [Bit]
private def low (n : Nat) := (1 <<< n) - 1
@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  simp [Bit, low, Nat.shiftLeft_eq]

private def joinBits (k a b : Nat) := (a &&& low k) ||| (b <<< k)
private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  simp [joinBits, bit_up, hi, Nat.not_le_of_gt hi]
private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i-k) := by
  simp [joinBits, bit_up, hi, Nat.not_lt_of_ge hi]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := tiles n m
    v ||| (v <<< (512 * 2^n))

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2^512) : tiles n m < 2^(512*2^n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512*(2^n*2) = 512*2^n+512*2^n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2^512) (hj : j < 2^n) (hx : x < 512) :
    Bit (tiles n m) (512*j+x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, bit_or, bit_up]
    by_cases h : j < 2^n
    · have hlt : 512*j+x < 512*2^n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2^n < 2^n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512*2^n ≤ 512*j+x := by omega
      have hzero : ¬ Bit (tiles n m) (512*j+x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512*j+x - 512*2^n = 512*(j-2^n)+x by omega]
      exact ih hh

private def AtBit (j m x : Nat) := Bit m (512*j+x)
private def Fact (c : Nat → Bool) (b : Bool) (j m : Nat) :=
  ∀ x, x < 349 → AtBit j m x → c x = b

private lemma fact_or {c b j a d} (fa : Fact c b j a) (fd : Fact c b j d) :
    Fact c b j (a ||| d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {c b j a d} (fa : Fact c b j a) : Fact c b j (a &&& d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (g m : Nat) := ∀ j x, j < 2^g → 349 ≤ x → x < 512 → ¬ AtBit j m x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma masked_M (g : Nat) : Masked g (tiles g (low 349)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hhi).mp h)
  omega

private lemma masked_and_M {g m : Nat} : Masked g (m &&& tiles g (low 349)) :=
  fun j x hj hlo hhi h => masked_M g j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {g a b : Nat} (ha : Masked g a) : Masked g (a &&& b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {g a b : Nat} (ha : Masked g a) (hb : Masked g b) : Masked g (a ||| b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := (m >>> k) &&& M
private def shL1 (M k m : Nat) : Nat := (m <<< k) &&& M
private def shR (M k m : Nat) : Nat :=
  if k ≤ 163 then shR1 M k m else shR1 M (k - 163) (shR1 M 163 m)
private def shL (M k m : Nat) : Nat :=
  if k ≤ 163 then shL1 M k m else shL1 M (k - 163) (shL1 M 163 m)

private lemma masked_shR1 {g k m : Nat} : Masked g (shR1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shL1 {g k m : Nat} : Masked g (shL1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shR {g k m : Nat} : Masked g (shR (tiles g (low 349)) k m) := by
  unfold shR; split_ifs <;> exact masked_and_M
private lemma masked_shL {g k m : Nat} : Masked g (shL (tiles g (low 349)) k m) := by
  unfold shL; split_ifs <;> exact masked_and_M

private lemma shR1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shR1 (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512*j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < 349
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shL1 (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512*j + x - k = 512*j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private lemma shR_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shR (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  unfold shR at h
  split_ifs at h with h74
  · exact shR1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shR1_at hj hx (by omega) masked_shR1 h
    obtain ⟨h2, hb2⟩ := shR1_at hj h1 (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x + (k - 163) + 163 = x + k by omega] using hb2⟩

private lemma shL_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shL (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  unfold shL at h
  split_ifs at h with h74
  · exact shL1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shL1_at hj hx (by omega) masked_shL1 h
    obtain ⟨h2, hb2⟩ := shL1_at hj (by omega) (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x - (k - 163) - 163 = x - k by omega] using hb2⟩

private def force3 (M d r : Nat) : Nat :=
  let r1 := shR M d r
  let r2 := shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))

private lemma force3_sound {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 174)
    (hm : Masked g r) (fr : Fact c true j r) :
    Fact c false j (force3 (tiles g (low 349)) d r) := by
  intro x hx hh
  unfold force3 at hh
  have no3 (a : Nat) (hb : a + 2*d < 349) (h0 : c a = true) (h1 : c (a+d) = true) (h2 : c (a+2*d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := shR_at hj hx (by omega) hm h1
      obtain ⟨hx1', br1'⟩ := shR_at hj hx (by omega) masked_shR h2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1' (by omega) hm br1'
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x (by omega) hc c1 (by simpa [show x + d + d = x + 2*d by omega] using c2))
    · obtain ⟨hdx, h'⟩ := shL_at hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) masked_shR b2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1 (by omega) hm br1
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        exact False.elim (no3 (x - d) (by omega) c0
          (by simpa [show x - d + d = x by omega] using hc)
          (by simpa [show x - d + 2*d = x - d + d + d by omega] using c2))
  · obtain ⟨hdx1, h1⟩ := shL_at hj hx (by omega) masked_shL h
    obtain ⟨hdx2, h2⟩ := shL_at hj (by omega) (by omega) (masked_and_left hm) h1
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      exact False.elim (no3 (x - d - d) (by omega) c0 c1
        (by simpa [show x - d - d + 2*d = x by omega] using hc))

private def Need (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∃ t < n, c (a + t * d) = true

private def Run (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {c j d b} (fb : Fact c false j b) : Run c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {c j g d p q m1 m2}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hm2 : Masked g m2)
    (h1 : Run c j d p m1) (h2 : Run c j d q m2) :
    Run c j d (p + q) (m1 &&& shR1 (tiles g (low 349)) (p * d) m2) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := shR1_at hj ha hpd hm2 b2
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

private lemma st19_need {c j g d} (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19) :
    Need c j d 19
      (shR1 (tiles g (low 349)) (6*d)
        (shR1 (tiles g (low 349)) (6*d)
          (shR1 (tiles g (low 349)) (6*d) (tiles g (low 349))))) := by
  intro a ha h
  obtain ⟨h1, b1⟩ := shR1_at hj ha (by omega) masked_shR1 h
  obtain ⟨h2, b2⟩ := shR1_at hj h1 (by omega) masked_shR1 b1
  obtain ⟨h3, _⟩ := shR1_at hj h2 (by omega) (masked_M g) b2
  have hbound : a + 18 * d < 349 := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

private lemma need_or {c j d n m1 m2} (h1 : Need c j d n m1) (h2 : Need c j d n m2) :
    Need c j d n (m1 ||| m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR (tiles g (low 349)) (p * d) r) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := shR_at hj ha hpd hmr b2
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

private lemma need_right {c j g d p q st r}
    (hj : j < 2^g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL (tiles g (low 349)) (p * d) (st &&& r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL_at hj ha hpd (masked_and_left hmst) h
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

private lemma need_left1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR1 (tiles g (low 349)) (p * d) r) := by
  have h := need_left hj hp hq (by omega) hmr hs hr
  simpa [shR, hpd] using h

private lemma need_right1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL1 (tiles g (low 349)) (p * d) (st &&& r)) := by
  have h := need_right hj hp hq (by omega) hmst hs hr
  simpa [shL, hpd] using h

private lemma force2_ok {c j g d st b}
    (hj : j < 2^g) (hd : d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 2 st) (fb : Fact c false j b) :
    Fact c true j
      ((st &&& shR1 (tiles g (low 349)) d b) ||| shL1 (tiles g (low 349)) d (st &&& b)) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {c j g d st b}
    (hj : j < 2^g) (hd : 2 * d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 3 st) (fb : Fact c false j b) :
    Fact c true j
      (((st &&& shR1 (tiles g (low 349)) d b &&& shR1 (tiles g (low 349)) (2 * d) b) |||
        shL1 (tiles g (low 349)) d (st &&& b &&& shR1 (tiles g (low 349)) (2 * d) b)) |||
       shL1 (tiles g (low 349)) (2 * d) (st &&& b &&& shR1 (tiles g (low 349)) d b)) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force19 (M d b : Nat) : Nat :=
  let b1 := b
  let b2 := b1 &&& shR1 M (1*d) b1
  let b3 := b2 &&& shR1 M (2*d) b1
  let b4 := b2 &&& shR1 M (2*d) b2
  let b5 := b3 &&& shR1 M (3*d) b2
  let b9 := b5 &&& shR1 M (5*d) b4
  let b10 := b5 &&& shR1 M (5*d) b5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  let l19 := st19 &&& shR M (10*d) b9
  let r19 := shL M (10*d) (st19 &&& b10)
  let st10 := l19
  let l10 := st10 &&& shR1 M (5*d) b5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  let st9 := r19
  let l9 := st9 &&& shR1 M (5*d) b4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  let st5 := l10 ||| r10 ||| l9
  let l5 := st5 &&& shR1 M (3*d) b2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  let st4 := r9
  let l4 := st4 &&& shR1 M (2*d) b2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  let st2 := r5 ||| l4 ||| r4
  let st3 := l5
  let f2 := (st2 &&& shR1 M d b) ||| shL1 M d (st2 &&& b)
  let f3 := (st3 &&& shR1 M d b &&& shR1 M (2*d) b) |||
            shL1 M d (st3 &&& b &&& shR1 M (2*d) b) |||
            shL1 M (2*d) (st3 &&& b &&& shR1 M d b)
  f2 ||| f3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma force19_sound {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19)
    (hmb : Masked g b) (fb : Fact c false j b) :
    Fact c true j (force19 (tiles g (low 349)) d b) := by
  let M := tiles g (low 349)
  let b1 := b
  have hr1 : Run c j d 1 b1 := run1_ok fb
  have hm1 : Masked g b1 := hmb
  let b2 := b1 &&& shR1 M (1*d) b1
  have hr2 : Run c j d 2 b2 := run_join (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2 : Masked g b2 := masked_and_left hm1
  let b3 := b2 &&& shR1 M (2*d) b1
  have hr3 : Run c j d 3 b3 := run_join (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3 : Masked g b3 := masked_and_left hm2
  let b4 := b2 &&& shR1 M (2*d) b2
  have hr4 : Run c j d 4 b4 := run_join (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4 : Masked g b4 := masked_and_left hm2
  let b5 := b3 &&& shR1 M (3*d) b2
  have hr5 : Run c j d 5 b5 := run_join (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5 : Masked g b5 := masked_and_left hm3
  let b9 := b5 &&& shR1 M (5*d) b4
  have hr9 : Run c j d 9 b9 := run_join (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9 : Masked g b9 := masked_and_left hm5
  let b10 := b5 &&& shR1 M (5*d) b5
  have hr10 : Run c j d 10 b10 := run_join (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have hm10 : Masked g b10 := masked_and_left hm5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  have h19 : Need c j d 19 st19 := st19_need hj hn hd hd'
  have ms19 : Masked g st19 := masked_shR1
  let l19 := st19 &&& shR M (10*d) b9
  have hl19 : Need c j d 10 l19 := need_left (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19 := shL M (10*d) (st19 &&& b10)
  have hr19 : Need c j d 9 r19 := need_right (p:=10) (q:=9) hj (by decide) (by decide) (by omega) ms19 h19 hr10
  let st10 := l19
  have h10 : Need c j d 10 st10 := hl19
  have ms10 : Masked g st10 := (masked_and_left ms19)
  let l10 := st10 &&& shR1 M (5*d) b5
  have hl10 : Need c j d 5 l10 := need_left1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  have hr10 : Need c j d 5 r10 := need_right1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) ms10 h10 hr5
  let st9 := r19
  have h9 : Need c j d 9 st9 := hr19
  have ms9 : Masked g st9 := masked_shL
  let l9 := st9 &&& shR1 M (5*d) b4
  have hl9 : Need c j d 5 l9 := need_left1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  have hr9 : Need c j d 4 r9 := need_right1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5 := l10 ||| r10 ||| l9
  have h5 : Need c j d 5 st5 := need_or (need_or hl10 hr10) hl9
  have ms5 : Masked g st5 := masked_or (masked_or (masked_and_left ms10) masked_shL1) (masked_and_left ms9)
  let l5 := st5 &&& shR1 M (3*d) b2
  have hl5 : Need c j d 3 l5 := need_left1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  have hr5 : Need c j d 2 r5 := need_right1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4 := r9
  have h4 : Need c j d 4 st4 := hr9
  have ms4 : Masked g st4 := masked_shL1
  let l4 := st4 &&& shR1 M (2*d) b2
  have hl4 : Need c j d 2 l4 := need_left1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  have hr4 : Need c j d 2 r4 := need_right1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2 := r5 ||| l4 ||| r4
  have h2 : Need c j d 2 st2 := (need_or (need_or hr5 hl4) hr4)
  have ms2 : Masked g st2 := (masked_or (masked_or masked_shL1 (masked_and_left ms4)) masked_shL1)
  let st3 := l5
  have h3 : Need c j d 3 st3 := hl5
  have ms3 : Masked g st3 := (masked_and_left ms5)
  exact fact_or (force2_ok hj (by omega) ms2 hmb h2 fb) (force3_need_ok hj (by omega) ms3 hmb h3 fb)

private def gather (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| f (n+1)

private lemma gather_ok {c b j n f} (h : ∀ d, 0 < d → d ≤ n → Fact c b j (f d)) :
    Fact c b j (gather f n) := by
  induction n with
  | zero => intro x _ hh; simp [gather, AtBit, Bit] at hh
  | succ n ih =>
    exact fact_or (ih (fun d hd hb => h d hd (by omega))) (h (n+1) (by omega) (by omega))

private def State := Nat × Nat
private def Valid (c : Nat → Bool) (j : Nat) (s : State) :=
  Fact c true j s.1 ∧ Fact c false j s.2

private def ValidM (c : Nat → Bool) (g j : Nat) (s : State) :=
  Valid c j s ∧ Masked g s.1 ∧ Masked g s.2

private def step (M : Nat) (s : State) : State :=
  let b := (s.2 ||| gather (fun d => force3 M d s.1) 174) &&& M
  ((s.1 ||| gather (fun d => force19 M d b) 19) &&& M, b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma step_sound {c j g s} (hj : j < 2^g) (hn : ¬ Goal c) (hs : ValidM c g j s) :
    ValidM c g j (step (tiles g (low 349)) s) := by
  unfold step
  let b := (s.2 ||| gather (fun d => force3 (tiles g (low 349)) d s.1) 174) &&& tiles g (low 349)
  have fb : Fact c false j b :=
    fact_and_left (fact_or hs.1.2 (gather_ok (n := 174) fun d hd hb => force3_sound hj hn hd hb hs.2.1 hs.1.1))
  have fr : Fact c true j ((s.1 ||| gather (fun d => force19 (tiles g (low 349)) d b) 19) &&& tiles g (low 349)) :=
    fact_and_left (fact_or hs.1.1 (gather_ok (n := 19) fun d hd hb => force19_sound hj hn hd hb masked_and_M fb))
  exact ⟨⟨fr, fb⟩, masked_and_M, masked_and_M⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n+1, s => advance M n (step M s)

private lemma advance_sound {c j g} (hj : j < 2^g) (hn : ¬ Goal c) (n : Nat) (s : State)
    (hs : ValidM c g j s) : ValidM c g j (advance (tiles g (low 349)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (step_sound hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := diffuse n m
    v ||| (v >>> (2^n))

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2^n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2^n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := s.1 &&& s.2 &&& M
  let roots := tiles g 1 &&& low (512 * size)
  (diffuse 9 clashes &&& roots) == roots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma closed_false {c j g n s} (hj : j < 2^g) (hj' : j < n) (hs : Valid c j s) :
    closed g n (tiles g (low 349)) s ≠ true := by
  intro h
  have hh := beq_iff_eq.mp h
  have hroot : Bit (tiles g 1 &&& low (512 * n)) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by omega)⟩
    exact (tile_bit g (m := 1) (x := 0) (by decide) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h+1, code, s =>
    if code % 2 = 0 then leaf s (code >>> 1) else
    let p := (code >>> 1) % 512
    let bit := 1 <<< p
    let l := collect h (code >>> 10) (s.1 ||| bit, s.2)
    let r := collect h l.tailCode (s.1, s.2 ||| bit)
    ⟨l.size + r.size, joinBits (512 * l.size) l.red r.red,
      joinBits (512 * l.size) l.blue r.blue, r.tailCode⟩

private lemma set_color {c b p m} (h : Fact c b 0 m) (hp : c p = b) :
    Fact c b 0 (m ||| (1 <<< p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by simpa [AtBit, Bit, Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma join_left {c b j n a d} (hj : j < n) (h : Fact c b j a) :
    Fact c b j (joinBits (512 * n) a d) :=
  fun x hx hb => h x hx ((join_lo (by omega : 512 * j + x < 512 * n)).mp hb)

private lemma join_right {c b j n a d} (h : Fact c b j d) :
    Fact c b (n + j) (joinBits (512 * n) a d) := by
  intro x hx hb
  have he := (join_hi (by omega : 512 * n ≤ 512 * (n + j) + x)).mp hb
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma collect_cover {c} (h code s) (hs : Valid c 0 s) :
    let z := collect h code s
    ∃ j < z.size, Valid c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    simp only [collect]
    split
    · exact ⟨0, Nat.zero_lt_succ _, hs⟩
    · let p := (code >>> 1) % 512
      let l := collect h (code >>> 10) (s.1 ||| (1 <<< p), s.2)
      cases hp : c p with
      | true =>
        obtain ⟨j, hj, hv⟩ := ih (code >>> 10) (s.1 ||| (1 <<< p), s.2) ⟨set_color hs.1 hp, hs.2⟩
        exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left hj hv.1, join_left hj hv.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, s.2 ||| (1 <<< p)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right hv.1, join_right hv.2⟩

private def reject (g rounds height code : Nat) (s : State) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low 349)
  decide (z.size ≤ 2^g) && closed g z.size M (advance M rounds (z.red &&& M, z.blue &&& M))

private def Impossible (s : State) := ∀ c, ¬ Goal c → Valid c 0 s → False

private lemma of_check {g rounds height code : Nat} {s} (h : reject g rounds height code s = true) :
    Impossible s := by
  intro c hn hs
  obtain ⟨j, hj, hv⟩ := collect_cover (height + 1) code s hs
  simp only [reject, Bool.and_eq_true, decide_eq_true_eq] at h
  have hj' := lt_of_lt_of_le hj h.1
  have hvm : ValidM c g j ( (collect (height + 1) code s).red &&& tiles g (low 349),
                            (collect (height + 1) code s).blue &&& tiles g (low 349) ) :=
    ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M, masked_and_M⟩
  exact closed_false hj' hj (advance_sound hj' hn rounds _ hvm).1 h.2

private lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (r ||| (1 <<< p), b)) (hr : Impossible (r, b ||| (1 <<< p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

private theorem replay (g rounds height code : ℕ) {s : State}
    (ok : reject g rounds height code s = true) : Impossible s := of_check ok


set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet0 : Impossible (0x1000000000000000010000000000000000040000000100000000004000400000004000002000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 11 0x28a1368986302424da1e6083bd032452061b64e84e8609993249b43cc323c28e9c88980ef44cc323c9d09d3ac13ca347ce706113b79447c534d599274811f39ce91844f1451b90e70e730ce94ec3729086e5e71ce74a9a57839c8f039c8f4ecaf314101515470f9064b9a10136d4551c63073a8a43c3562899223e7ca9a21e14f1a427851c7399230ab60c20445737cd1f3a429a87864a421d9de9d9366381f26482d57f06d93a2262aa8a0f8908f903257f4843ed4f1b939a2d67d5ad515a718d4719914f0154af29ecca8a90853cc0b3240b14a66a68ee8e88eb144795f509d1ce2ea1d6288e8a9b448348d6aea080bce18702a1e99c86319110bf8c989e0b513c64ab690848489534fb4ecb7 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet1 : Impossible (0x1000000000000000010000000000000000040000000100000000004000400000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e67a3ccf0799e0f33c0) :=
  (replay 9 9 17 0xb43243249b18c324087986b9992308a21f228a1f24d8b718c1dd44d731453322dcc908aa9e22aa288a84549b53c24260915515a718d470dc9333a40f90f9355ad0610738aaadbba9cb023721ced6a8aaf83ecc11921f20aaa2b321f2192609d29d8d237216ea681f21d8ad98a4781d26398633213c2d2dc51022b0e9754e5b909d0db13c0c92dd4709d031c738aa47b4e16a5b85a8c90275455cc1b65b86261ad6af8d6288308a31d20b71544f00fb23d5b31c31ce930c628e08f283725a9b6ad9d227216acc9f65b8d69d8d2009d144c343cdb23c0eb4ed39013ebfbba9cb0273839c8f09f15429ec08e908a9010ac4ec3e49d28a26616a39d5b2021d8aa479866386d8551ce30227c4544e4e70748510ac2742743b154c723cc33bc39c6641ce28a2a61844c638908739d2618aa0cc98612136c0eeb326d80e1788f8e70546910c30c550e70999b627844c4f154fb1acb5099a2a0c91d2818aa4e96e319120349b64789c828a4eae68f9ce0a20c91849f01858182c1f6e68dc8f3cb30dafe478fc8fc835a80c069cc861159943543a51590d7f0a31f90795a73ecc8c861159948a44566590d7f23c3b95c08f1ab325213541f6dca2b0b98e0e7144186638fb0a3181224e718c09d2249f324550890d522a13e1d28ac861212254718c18c29a7487a0c62a95e0748aaa2834a2a4e96e0c608a18182c635cc182202d5b4e051185733244ec308515736ac14290b822762762761924e96edb864a8e898145ad1395cc304e94046926c7d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet2 : Impossible (0x1000000000000000010000000000000000040000000100000000004000000000004000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 15 0x14f09c9d6e881a527090b9ac08af83cae8b9ac0a261d11d29c81817455f3e5155fdb70bfb9a27227227be21121b95fcb508909151f6e4f896ac09d2d68144242e6874a665a835439d13535f108fa4211505107cab6348f722922c821cb2d4774cc05a9b6ad86da767ca720adabefb9159f785c26639a9d8c8c869043be73cd722c1651c0ac0b321813e47d41b736c9f4b74cc0f2ab644bba6186b4ee912939f2af83021b6f29121813ca448604e9484b577410590f604893543261121f4e90448c21dd82c224f900c6642d242c09aa6d87da22d6a76df8a68a68fa1aa2e635a9c9923f240ae086a8b98d6a7264be23d83e5bf1b9705157940815ad4061d6e4355390fc85cdad74dcd03246e4559de5917f14d7344e6519f6051b71cd6b5dd02d680c3adc86aa72f88f61aa13961db71397051574547 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet3 : Impossible (0x1000000000000000010000000000000000040000000100000000004000000010000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f37c1e6783ccf0799e0f33c0) :=
  (replay 8 7 13 0x32632606ac5113dcd3b55f16d00aa6ab9a5b6594a4326326afb5a16d3b4d6b021810ba82a9463d8a2ad83ed470775472255f6b6294e5d114d14d2eadb8c086054d028a727cb6f4482da76a7240aa38c093308906087d3b55f4e4d51e51811e52dabfc8a3e2081afe60ada7d96ad6b7211157c15b774b57c4fa86dce914d6b448413322421f77c144b730ced4e5ad09162b4cc18748489b9651a9ae681ab4e5cd56c2b61541ad26528dcd85cc37754d7c5811f51b910eb726384ccb51f53546fd2174df15b599 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet4 : Impossible (0x1000000000000000010000000000000000040000000100000000004100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799f0f37c1e6783ccf0799e0f33c0) :=
  (replay 7 7 10 0x6aa9a9481dae6982252c0ba2079535b907db721f6146bf8d20fb3047907e4ed1a4896dc16d3154d09488a0aa0aa5191215e2d6948154d569c225b93b443c454f910287cb0e3cb72a6b6f4485b4d502d4c11441d35b4225d1302349aa4ae5b4f98a42da76902a8e2421f6609aa3ca1813b42daf2aff228b68354793047c4893ecb56e5ad (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet5 : Impossible (0x1000000000000000010000000000000000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783dcf0799f0f37c1e6783ccf0799e0f33c0) :=
  (replay 9 11 16 0xd69db228205665ad3b4693a40c10faaf9da2244444442d416aa6a3e76a8a0355bf7c51f4ece927c7448a56d1b91b91cd6de897744a48a56d05fcb544c0c896ac0b326dbba03d85a774734b68c091f6fc51ddd144896b4f90c508a1f20a80551ee297444a44a4035b5470f935a0b5184c30308f228e3ea6ad2900d6d36c6b47c4dc862a763483eba235ac087a036f02d1adc91217f4ec6901124d8d23d83ad13455d10f90735b74a5dd03103a43e59928c5543dad6040c1225ad0309860a79d2448c621d0e974dc172d2903a4694a40e91a52974c0949d2f29421e9f20a81f11a47b8a4022469d2744cc38d23dc52e88965d135ab6a8e35a01dcb51848930c060ba63a22d6fa9ba3c88a0a118415f1ce3183b9861ce4d85a4496ab683057f04d8f2e881ba5088a6b58101ba5088a6b5810e99811edd173426c1f109e219364496a349b6179aa0315472bc6b06098a0c339c62ab61d15d40b77354f30cdd26c1750eb484dd15401441726cb56b413b7958174429e5b4dd02bcc739c744dd16d0d58760dd305291eceb3141de1548f0c7028c6910c5726c0e90e71ac3b23c744454a306298e3095e1ce15f103704571a44a423e3098e0c998e618d60e936cd86d85108fb26609d65a8061e8115744fb37410f15f4543e63a2f3986bf96e519aa2061b97c46e490bce1f63741ce3dada7587a628748d69b62061820f8b823050369c6351c326e0826cc716d51e0b0e8b020c11d2e0b72cda521332bcb68087be6b6982a384a4304692bcb753c604206c09ba73abe5a85e4482da289460ba8b6946639361aa6b4fb16d229744dd3047d3b539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet6 : Impossible (0x1000000000000000000040000400000000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 15 0x1f166c6a469dc13e234a2216b44447c1aaa39121140a6be320b324e8f8836d7f08f1de8898e3094264b0e0f92294a4452948449f2999148f93b53b09d4440f3b830d8e985ad031e71e7664745cf4cd9b1991e71d174dc164db95fc9442dafbba60dca66cd8e892964e055d47440f2a5274ba7149f16441f16b53b074d9b6a46a455444dd2d55f05ad11184222e58dbab64526b56b1e40f39dae0a2903ca424a51186c5b4276e8a72f89ba1a964cd385fd931f369d4f03c8d536c48456c73c30dd35fcdb3229dad61d31397c54f0cc928a72dcafe1938cc9daeacd88f8908d48b5a8e75a4e3e2cc86461b09659b6a5b94a40c944d4f093ab6a680ad3adcb44c72d5b1c13e21130f898676b822690618d27696abfb72cda8e31b0e509ce11f00c2af9d6ad8a293b0f86a486cdb64c1e76a59340d47099dcb51d87090c0a09c95aaf8c564428a4e887c611e4db5ace700af3ad474cc9a46a5b75ad291910454a439c0a1115395ad473e4063b5250a4288851dc116b1c151c7b1a94540cdbced4a424ec1395b40d21e98a448cc93a9998e769ba0f2b37338112afb32073c2f33b9e818ef886d7f51c77c87c86d7f51c8915b09dc3e8f8945339ce6a5471ed9306e5c11cb1394a2e08f6e8919b5225974413a898cc87a1993ac55444770afa8e5b45144a5474043caefc3efba6620b128c86e590fa670816691c164dd393c0a28c676a7328b4ea3b0e3ce101a26dcb9e0dcadae7b5a37239e6d81b6dcceb20b32094ccee08705e774e1b1293a63a62232882a8db966050e9adad68814db1d31b98fdf9665f3076a726a4744352e8bba1a78fdcf0e8b223ce3cf1fb26afc161c179c1cec984e52947dd393c3828f9cf0dca292415b51f61e4372d6b2d573 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet7 : Impossible (0x1000000000000000000000000400000000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf4799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 6 7 9 0xe8c3e3a2f884ec6456b3b40374ed484e97e51186c1ad9954501995ce0b6b41456ddad1992861f9d5b99046fc3e6b5a4e6dc69c182e99b6b68f885fcc89d2f28266b985ccb56fdb91296456d6b629 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet8 : Impossible (0x1000000000000000000080000000400000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf0799e4f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 14 0x13b5cd291131915cdf990514819151c4a4c8bf320a295cc050bfa264521b744db95341b9875210c08d221e2fedc98605acee8989488a4db7e2228a4875157456b27c1f31ecb53e24a23a23a2284db079547284f90359ba1f41f48f3b4458146e43a26a8768c61d11da5a920a2a94a8e2521911d29488a9d93e21e6a4f88948326afae66d8898c207696a478e88478fba8e0ed13c7d56cb71993157f0f90f91736e5e51916a44531f8304ed945d10b5ba2d69f70e8322d4c821d31485a82d55b0cc8d2b99b67c8e89aa2b613b1a41ce619d2bf92884d8ad9126d9f676c0a17a720b5914d48d6be21f1484745130b56a4514d6899e4103142745122949f05abe6183cb20b32a38f66d8d48514e71546e44ce51061db9794d498e619d2bfc3a302060c82dc8155b91b92bd813a26a824e608d6a9a6d833320b72372c0914ba2ad849c891b926c794d49d28996b029920904f904cc552d5111991823bc7e30e1d1814ed7dd730455f969c2417e59953c3ac2905351579426674b5a3521d3794d4c0a322875f966474414d604e90ed1120d25bb325a844a2a149b6bf8758e8a450e8863ad69dc3a76827609d325276e45fc37ebfa7634bca1f994430cf90612420613b4af0612d4c9604e901e4578309864487616b5344548f0140e93b5b90d690ea425a9923e80610d59125aabed6b0245222931d3b0892295fd1f794093c3ae8864876982fb96a908af9274546936d5b0ed04e98604e9867682adb83e5330dc9da0acea12718430205123cb717f184c70c0a4224e3095edb83b4af6b4d513930e914326af89cae70e87e4f28a33a8d4857cc0b5228e24182d277e42b72c1d151d39074b261f164dd1139605b96b4b544cad (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet9 : Impossible (0x1000000000000000000000000000400000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf8799e4f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 17 0x114a260bfae70ea2902bcdb2747b31c1b6a68099ae62a9d25a81b64ea667ca26079484dd32415f0bfb0f0db022be47d272d405cd9b3b54d44d212b491408a5d356cdb12b864a8b1fb3689c3a34e665912291a96657f1149148452d696a66cad049dab56df11edd11996a57351c7e46441396666366e41251105d1a322d4c8210282b66366e759048147442456fcf9664ad645f986c1d2ad85358114f64cf8b5b1489386a55f4cc6a47395a0f2b72cca8e057c553a64f9ba0349da0451a53927c2741131a43a2d3a3e3d9da5696a0bfb364a20ed1159b4e49f121128b524a2e89da569f6b98a28322a3b4ee88a288897f6a59b61c133a3f2887e6519d47b0b9861914ab66dafedb86446e47b745ad1a91f95fc74c3723ce35b32bfa8e1e5352898d4a8ab9b36b5c3b2184e8948e894f4ccb503742f15f0f9144db2743a529324020514f3a581275132d54d4ccad0b5040a29e7495a375812d43254527435264a5229e11353c9b14f0875a953d2909b1132575fcb70b99363f2115796052dd0f4cd4d14f199203114bca39d732dd7f1a714f4cc53c6b57f14f26ce97dd3b08a8a222a22a356332dfd125a8324af0c943ce906dd330e91549d31c610af1f76042dd13229222bf886db708a84068988a749ce3094222a4e8d222645227328afe18139c44dbf40ab99120bf8d53a629094b0f0e8faaf9db2180dbabe60a730e8444ad332fc889843dd33a40eb27513115062b4f3aafe3d8e886a9d31f91f99d5cd95d5b074afef384cd7f0c11b93a5396b47c43a6a6b720afa4e99a22ccbee094a1e7488984cd135fc7b04e57f7441f9485cd95d5b0fcbe637274bce099a9a7487cd3b2b5ad06e55b222bf84cd1106a815422abf8d227244c8276bcadcabeccae6b583b4c9a7209dca2e8914920a298144cc8a4797dda907cb221f256bf21d13269cbe23d8f88644f97e5990d4c3a0a1874745394a47e47e5733e51551e2b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet10 : Impossible (0x1000000000000000000040000000010000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf0799e4f37c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 15 0xbf8795b95cc7b05cc57a8e3dcae0a3a720552d47b5cc51c32249c7b5cc2e63d82429d8aacdafe7dcb2128b824a24a59b11482dc6b79ddf0dca26f8b4e05169cd551c3e44a2e9a42a6b0e1f14e46ac1ad6447b076be2b6c7e4f8fc8d692ca52f392b85cc55966055fc4e47c418a60a02b684850116d0db355391ec6483154d0e79b621861d21272769ce8fad60c90c94edf114d20b1033b45344e4819da47b6e17f6dd6b102ca20fb4edf16b6290bfa9a1c11df7c60b06dc2fe90bcef2861d6d7c60b8fc2fe325e51397063396480c24e7d8c93040c179ced07dad69da7328b734887c47c4894e428f14a522052593f2814433e4259485014a54d064a72034ab644c0faaf818abfabe99a76579aa096533404f95341ad8162903ca021111ec2e657dcd6dcd5077df3222e6b5b2ca520b5c0a9d82265ba6611544c5a866e4316af3afe7788980aa3dad607d285e59641934ed397c43f328827235ada088a429489da723dcb2f3a8e76d3a29a2521b99660513b39d7f131a054ec242dca9aa792c94d06ad3b39c272bfa9e76829ef3b5a053de73553911fc5227328b5af98f9822661cb2f3b6e2bad61924a44a447f3bbe623f7cd93026694b56e9b9714a8f48c5645217364df1114bbf02839b028bf90319177e298fd2916d1153e21f2fc82a1214048aa52a683723d839c7c5135d4b732440a3d9f21ad3e4455a95344e42293e4099abee9c529c85a579aa01df51e3f95e058a437239a22944c2a9aa3dc0a0735ad1ee0577c735028e686ac0a57890a058cde7965291130d4b720b9b9a898ba890a269d8f677e59064860ca2dc83747d91f4ed397c44847c50281a98cd471ec5b55b7cc39b1fb360612bc28e64d213051396427208fb9b1fad63d8dc8efa72f8ca2f39db4e92c92c9f21133bf2c890877c7d91f4ed397c425290844e516e5e73b4452949148354568f2899216e54da461f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet11 : Impossible (0x1000000000000000000000000000010000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf4799e4f37c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 9 12 0x13922a61d198d4d230f83829d825969e055d42d6a382d0404a34ec183029ab48ab604ee630afa0305c0aba83053b15f3255b13dad4e453453469c94b5b489018df83b53b7c6590a693a0d556c8154d23c0fb98d016b69125714d28e1031013ad7fa466303b539704356c981dab58eb64c6b6b6598ac14d5fdd302d66dba65363f14da466387de55b629 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet12 : Impossible (0x1000000000000000000000000000000000040000000100000000004000000000000000000000000000000001, 0x799e0f33c1e6783dcf0799e4f37d1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 15 0x3823e20664b54e5812292da88c0adf86fde51818141ad606051288faf281e45ac3a22a1c14557f44c6a430c8f0b511e649b6a38e081e5f94452953439f0288a56d6fc5b427428a4e8d20f89b63962da13b4cc6b31d751c100e93a1922a83e748d2448794633e21de062a8e758a395e7385a3522421473ecc17dd3b09cb824823ce4eaf2ca202aa8e9dbe23481828985127451c1c12bd4707c69114c31ee1d66c1453047b1451f42058a5e53e244840b14bca7c4696b4ed1d30bab3227250ada3ce0c10a2318d68f6779f71ad056b830ead6f28e08706451c1241131c8a34ae628ad66a43b5148f28e96b58181413304a2a39821e79469d1a59b7940c179c3ce60b36f2ada7686fc129305e711212130444b370ebca252606055361fa45b9 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet13 : Impossible (0x1000000000000000000000000000000000140000004000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 14 0x79c30e76be20dc914914ba70f93e1da8a40db98e4fb7f2cd3b3e8404c52221934569d7c453c3047b1d31997c56b11109f2fe94c3e07b0dd224c509d9ce1ce2770fb721ce0a30ee61c3e5fd1f4040ef9b61823ce94879d2913a3ba2222cb21ba1ba518374890229825082a9cf8ac7b04367c56b154c11e4ed27e9d82dd10818bfc56e88225d1664484304704dd1e4ed01e45505539c0314a139c69444457c43324e83ec7c9da1da0fb0e79f7219dacc88a608336a3873b56cc89443ec5ae9d965f13b4c57457513949e060ba328c3a37203ed217cd99746590744ed2243047d17549e1d19461d1df03ed21665d19667d30c6ac6d8d5ad606aced4ddd172c7440c9484553b59b64d1501b64f920a513a41da9ca432787449987c6512529093e37e14217836ca12bc2bedf84a54f7dcc14e61d70424277ca961b0f9b3610da532cb561ce7dc3367d866d13224c779d7f7447cc6ac482cd890b56bfc3ae0b325ac1a035677d7f0cd8b981a49d1ede73b5117048a5919a41d68881ba51c6944445034a2249e4661b9a961b965df08fc36a3412cae6f3b8328ba276866cb58a17047041da3493e9096af8c3a3a222948635607982df7944ed6dc7c4744c1b561bf9a5f30ef9f39a4944485f12d61d7040fbcd289ba23e247f2c91f8dfa4f8ce6987599835f5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet14 : Impossible (0x1000000000000000000000000000000000040000024000400000004000000010000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf4799f4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 5 5 7 0x88918a5235a48a37e80918a72f89228274ed4ea145e56e581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet15 : Impossible (0x1000000000000000000000000000000000040000024000400000004100000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf4799f4f33c5e6783ccf0799f0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 14 0x4da3e8a54ea22e884d222214214288a5281ba2c8bbe25172c41adf89c89486090f47d6b814834835bf73df30142d3bea3eb02a72f384e5f504e43ea6da5262ad62521f4e98144e45fdb90142e8a1e7c8c0b723d85784a4a398e7d86385098a738f276bee1e741afa89c836cc73a60519109487736cc7028e219de26c4e8fa28a1e09c84e9d302a9e13a13928e8184e98e3d86383d8a1314793b4e777dc11750908d24d89d8276e09ab1ec6900fae093622847c51d3b704dd304790a385d5f544469285f11b91b902bc90bbe9cb56f887688a87a22a1393048a9aa3e84e5f540a13a12931cdd0d539ced155c12247046d9151390835c140c704db0e928c9d04d9aa4440aa0f22293e6d9426386e87481d23e8a62a86a8909da03b545834e91aa6d95e1ba1b66a91528ca114507c8f66e93a61818c9d827c791c14a4c73b418c4f86e8fb03bcc369c0f22293ec38ee21e18344c3d894822a723183c93ea78145155c11291dd4f57cc736c0fa3221da284796dc3ac40c18e3d82a93e3c9360dd44c63705391754a5473041d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet16 : Impossible (0x1000000000000000000000000000000000040000024000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf4799f4f33c5e6783dcf0799f0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 16 0x1e56e44443ca50b724f888a590c88744c3c3adcceae591887c60d231044be2e8aeb2c81f23c98a40a50d12060b22e883e860a1e3ca50b733ab6e06444a4db114dd284374304a101469d8a27683b4c13ac7b1f40d50b51e43b43c83a15e0ed795371810d21b618a2d47b8a4090ec3e418240de57441827683ac4de1b3050307429374550c107d8e766c7b0610c51291848f0c51291847b2844543ac4dd933b44a4b50b522a508f2228355471da3e93e0a38eb6fc11551ced30c7d0a383a49b3b469147096521145f30e907698290b364496a08a3e23acb5034a8e3e9421e83160504544531415f1883d1cf06093f1884627c8758f66088a3c9da1917dc7c96b068308738f20c539ced0f92d43e6df88ad75874102bbe76c6240a9963f076a2328d1a6ebea11585cf283b4c1c624161f218a88c370ebea1820289f302b0228d90422b31c0f5037c43266dc2bd9b7c5df8746974659060df70f97cc1f25ac3a1450f92d5f30891293b4d569e0d0794d5082e052d4512227c86283b47903c88a3d9aa23347c25306a061da2896a60ba31481b674906bcac083ce76bca076c16f29f55d57f6e42f70539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet17 : Impossible (0x1000000000000000000000000000000000040000004000c00000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf47b9f4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 14 0x1ab07cd0f35a27c6b503405391e73ee6b5b90e8bca3ca664e906e4c945443a6ddb91d1664a1945d30889da0ed6e40b53b4a120d6649f3a40e911ec181b6509d2f98e89189d30296a0eb16a222bf9421da445930e70b50e71113ec2f1e439d3b11104516a949426dc3a1aa41a106a2a6a982a3807a7d840d150c993628a1e609da3ea7221e2531f873b962521292850f1b93ec744745bf73df312ca050e77d53979c272fa83e84e56b4a6050fb2520c51e4242949427384a59307a094b260f4fb0a4c73b5f706286a8fa0f2355293ec4a42526d8484c33b47d0605b93b60d0d5a522521297446ae5166ce7874a1795017040af4e50f0c96040fa37228ed58649e549c894e5ad0629ce139314dd1392d43569c912cc843d990484ed2d40793b4c50c9aea08a3b9aa0c53ec444a111164cdb8741d160d47018c4543d3ecc13b47d4e5c17c4444cc844469024e618ef744c105096a6d8e884798276912f881069d3029b6099b36349da5a86d83a2445931e43726d9112853708926e031cdb64c7598a28e6a94273c3a46217f1d66a982064c9b43cc13b47d704354354db040cc7704ed09d07a738769290948948ee6d8fa0eb6e4444444556fc908dc818e999aa3eb8306874dc11d12eb02cfa1aa28e7684e5b909cb823152936d0f1f51297442526da4221e3ca6d8dc8db2229c84e4dc98a94b82739422336ac8a40ed8a5035fde50cd98e1ab36d2106384e463b56909da41a744142d58632bcdb30d81375011112314a44841850298e12731c8c4c38df8dfbe63ea4244b321996e435b18835b188fadcbca19991460e317c581325df (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet18 : Impossible (0x1000000000000000000000000000800000040000004000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6793ccf47b9f4fb3c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 16 0x1228db0dcc6250920906c0a0791f53709b93e32633693abe0ef87d470e9027c21a526d911285f74cc1daf28a16fdc106107396a1da6e83b4d50d50b4452e89ba178f2c8821e3e84f93b1e41ba0d2446053b5bf1148f2c89821111a4a17c41867680860eb27c2f231114dd3b47906b0fa9aa8a9420e86ad870372f3bcad583c8739420f21aa50cae2be81645704ed0dc8147744dd1e44a439ced285e56ac43c90933704db076c2e1da0ed133815c10998eed59b60fa28a1e07982c07982dc136c28d3b075876b7e3db0673a3e22228a13a0c1a52af95e09d30dbf39ced051d0f31d3344c1ba76844cdd1e413344469285f118732228e6e8356afb224446ac10f4a43a23ea3ed59b6c386a8272a3a266ea661293046e5451aa769420dd0af3b47b018e878f6769820326879f23d8ae6193a0ea022022d43e23eb0e2420c2814c76646e436e1ad8c47d6e5e506fc7d6ac8c4a17c5813240b5044dbf28cc37c5d105a87450361cd53bc0cd9de6a8bab7ee094213366c618999de3062888f83ca0604f66cb548406343d3b087b7203d2d587048451dbf43dd10632d42bedc8f30d830cdfb821d14dc794a503304ed015e93b260c10b49f01549b18d0366c2d42d40b479304d5051093a421442d4d57dd33031c9b05109b1ed9b0f58736c0c342ee89aa18e308704d54a4063b8209998e4a5c1274dd15431c1428798204d860b7ee09ba2a9aa7683a21297049d3745508798e6a88a82fe51d0f31df74cc454604d561cdb40440424e638faa311ab1bf7cc7d485991b90915cb8c42842fe4e84e8fa80b72f286663f19991460e317c58132489 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet19 : Impossible (0x1000000000000000000000000000000000040000004000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f3bc1e6793ccf47b9f4fb3c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 9 12 0x484192c08dcb5a808444d69814e43a250851cfb088a73349baccc0a0ef304225990c9484b5087b321d10a113b60d7551c56c3a2c984ddd10f4c108f9ce809da1213743b479444372b587cc8c593304745213b50f00c109f2bdf70e79f69dba3148f20517441462a85096a6a9126da72e086b46b4094e591 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet20 : Impossible (0x1000000000000000000000000000000000040000040000400000004000000000000000004000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 16 0xb988a882d5b050986b9a526a8404949aa6d89d81737350f4a47c5ad604c9047ed395e1932249b7041b91544da429d894bea02a9863961f12bc558ac7b6046e437290818157db7a25737941864edd16460d1991e572c1ba288374511396dc9b745cd3b4404452013e318f22bc1a5ba7210126c8a429e6a86a60d452b59ce5b8d2e888364108f1d116a0b57e42dc6643d8362b30d811f51a90c0a06af8a293a521374544e4272a7a023f2d6ab63ea648ccb060f2322456b984ce2b2dcc31911cb735274a6311dc4530d826cbfba211506dad66396e618fca2957e0d04dd6b20d39c69106c8294c560c120d1826a8648d60a115b87c704c1a02d593614210695a76a0275839cad0d52842b46e4a10a11ad0f27d1d10f26a98257a720ccad6e8808943c9cba3289011cd021b6fd0331dd19457f83421f7c5b99146e44e4d50f8b3264c6290a9e0ed0879da8a9824620c96e5bf28408943cc1139354d482b6509da7586e4ed1735fc35456c87c8f206768348e8864c1af99125b8664ed02e676cee47c3e4d95e90a7627d3043720d553cc17c4891a94a43e2705991911cb37ee6bca4a2d4a4293a8e1014e4c88405397c4332101355397047c5912bc4a46649495efa846315b724620ef354617446e41126aba25ab021814843a21d1965b95cc6e46e4372c083a705b72afafedbd12f287c4fcae62527c5996460d0dbbca332332d383f2c0a52dfc1a115843cd59460d1a44043053b4e41aa80a52e8b9a0f8c629087c4332ad97f47e0b0eb1f640514a31815d100c2808b98d302b8210174460e3104a40d5224632d50f36e1f735816b513 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet21 : Impossible (0x1000000000000000000000000000000000040000040000400000004000000000000000000010000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4f33c5e6783ccf0799e0f33c1e67c3ccf0799e0f33c0) :=
  (replay 9 9 17 0x3b5c117f77c139355f148430407db3689be290a76dc860c0fb60d13113182448dca42efa722421211210b744d0177c37260890be2b9a72f284f9110ed0f890ec1a1db15ab66395a076b7e4541da8fb326083b4c17c40896ac56cbf8f71487d8f285693e3c82b46ab3657a2680a72e684441f70e95acc8314304af44c49c43de51cead896415eb9bbf0ea9e2e615edc80a7cfad39db21bbe436436b5880844dbf51c416a3a9e3ea6e4436dfbbeb9c861da37e1cf56e330875016fe2951e2b7c45cc1d6a3b720a7c8676875a8eefafe3d92086fe1b0eb5cc5ccbf93e9112bddf87514b062b639a8f8f8c820fb53c47dcd0448af354076a9e3d96a75bbf0eb329cb82e8819b1378fdbf7c46ac2d6768cc876bbebfb7e37e7cb830e853c11f6dceb6ac568faa231489454f0b55fc26c222d583b9864f890bca0dd44c74e3f060a725fc1ced58d59da56c9e1376ac57db75cd1f1130a79d6b587391187c1ba9b820275847d6b3b47b5ce9d09bbe294447c3cf19be2d59297d45382e1d7440c501d6808f6619da09d17f2be7e41d680863a6e228f2094982818b9946449db0fd3a05cd7f6dced1e709a5013b57f705f5875b9044d733041d11011ee1d53c6182fe7c98a3a4242242af95a0af8f28098a15a2269098676b6f4481da889d60759f62228998e094bee6083b4fa98f478569b90d88fa2611f1544a47b3ac4441933add173d4f5fd99835a9088c0a1e594479479502a1f146916e43744668a5f987c9950fbca1211154055b0315ab05a9d6efb82888905c120238229e0dbab609d23c4f8aeb5c3ee6d2276c0ae881cd5fd9b0f930c7344b2b9a420f91dcbf8e8ae6af9aa17f09c98ee8b9a5a819b31dd10746598ad14ab6e68e6b533e87a0e6ab6938406414a42263a44a41f2cdafe51b9a27d735a96649d83581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet22 : Impossible (0x1000000000000000000000000000000000040000040000400000004000000000000000000000040000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4f33c5e6783ccf0799e0f33c1e67c3dcf0799e0f33c0) :=
  (replay 9 9 14 0x66420244851d931835cc5cd148f26ea72028c4d9aa6086e8224c19ba178f29c82246aa421424e4f92b53b03e25fd9b3b45fc374d5304452182449ba0cdab64483754f60c2f1e5390448d54841364e55b0fb272e69f256a4e03e24ebbe888f883a5e706e8a23da227681df39ccd849e4f3acc79a423f7dc9647c63f665bf47cb58744fa39b05c524662232883c85083d8f2759148f89da5688884a4893148a4f927e0b875d104554726e1d19d40ee88b82c98fa825123df71e5ab01033048f1e5ab336df8e096abfc3adc83066dcc5744944088ca276c3aa78202e89da0f29b8744b7090912251484af8f276afedbd1226e26ea7813a88a6ecd81290f91ec513045093a75b3306b520b5137375ab0ccbce1734e464c3ef889c89cc623220c187c89e93a720f2224d5704b514f015e44880a3e9ca9e19b9a42bead9151011da62c3e10196419b7dcb59f63126dd17341295cdcd0074db184d507487c8c90a30fb9a1f2355c10f40648c21920fbad6fca263b912e68224373188e8b066d9aae0ab6d6c0a3362024a4815149149469cba2f281b62d47709c98605fc7b2becdb9a5a9121920b71cd56cf90ad0d51b60db2b67c852478ee50815ae69da3366a4f92267d0f419b3e4c70af8f61f244856dcd1376a59b6649d83581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet23 : Impossible (0x1000000000000000000000000000000000040000040000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4f33c5e6783ccf0799e0f33c1e67c3dcf4799e0f33c0) :=
  (replay 8 10 15 0x2424ec890890f8a0d4dd9b49c4447d4c3a0226e222a7a761d14dc41a9091153c46689888c1acda4e4d8cc937030b322229b84dc454051305fc7b7446491153caf03527c96a0ed2d43b42b91241a106a7256a2a036ca11ed832d67d1840ed1451f15e06391f1dcef13605144c3e4af15b26d9b2d45ac2bcb5ab609b56cb5064936448908f90c716ae7843e050944fb7ccf8c1a105a5931e3173d390af094a425a86a8db31c4489c95a8fcfa308861e83241e8df98e1e5ad1010c50734f9814b503be0b453028f29cba26e86e818e315012743742d4570b43e21bf5fce944c3b4c513318a1d3734f8946ad88886493731501184af05a816e6293a2285686e8d6168f20dd1e437ead8d6835a99a3e2720834e923dab2850f44d7366c3a4324770793140ad23c2298e0f21ecc544d011849b01581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet24 : Impossible (0x1000000000000000000000000000000000040001000020400000004000000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 15 0x3a20f89920f9324512242520ad66430e94a72519420ed7443243e68fb0e06eba234918b5b3b8e89ad2e60fb92766c6fc3d3b4d6a3e8aca219211f61c0dd66c690db32677665f1225217341da448dc9d23560afc6266d4f82c33215f82dcb73d831b907683b4d56ae516fc8a48a81d314cd24542f74df30e90e93e418339a169120893a43d36c1291a489060ce69f21cb39b15a53189421da1cd6b4f9144b78141dae8be29c8074824eef9d27398ef9c1a5b83e810f3a6e7c526da4ec188141a43095e7483e4639d24e9da56b820f9082e0d3e42be7c9bf6ad7f19973cad036c611dd114a1269079284f94e591 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet25 : Impossible (0x1000000000000000000000000000000000040001000020400000004000000400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4f33c5e6783ccf0799e0f73c1e6783ccf0799e0f33c0) :=
  (replay 9 9 14 0x1f306942228795d10313a47d07d06395a80b5a0c90ae348324a31b61da192d6c0a1b611f2b4e9664af0c507936c769d617360c11f1de61b0e322cc84f8509de322186c39462523cb7e2184a4791b69b8768f89923e2349d2638c21370c908650c1a023c612b47b43c0613b60b0af044cb739ce96ac39ac886b4ad1baf8864429e30b5a8f8dd8159907948c4a182e650a10f60893a5ab0e96660d40ca31542523a4a1075b320d274830650abe0b7115731e43369499917330c19927c43c4a5732de3173c5531c324324b70ad139374a101292ddab31d7303e96e142cca1e2a8bf8db05b9427586e81a50f32416e7782dd013a4a131c4328c7440ad285d11010a1746518341920a14a46131c202e092901da8f98e5699251c8adf83d8c901b69c942228748c93bcdd118a52202648568dd0c931c36c7c4c902a19234886748c23a20404b7285d106de337c44e5d19460d053d9b2840fa649d20638478ae748c221813e648c21ba3c8f7188aa57a421c12b43972c8284349d2cc86487492ca4e1b9794c38347343249f3720e91f46b4892de310dcc62e78e6877db92dc186db86b5b74cd1f1cd03a4b7835c173d99154c71ab050b2253d7f039de529ebfa720f21330e930c7d0ad0ad30ced285c10e70949ce508309b62424cc1363d8aa1427357f325732bc43c0fa8f9ce39a3a4e786d8e7064b7e74a3edb80e8649425787e5f31ce0691f130ca101a4e91d13bc612b5b706d8c26b41a436c324324ad3a461664af0f46fc226dba1e1920c91e56e6518345fc0c336dad6dc705b90225cd6dc324284fb30cb78c4c715f37e082d136fddf1cd10f15f4cd1f0c92dcc76dc4841923a56b7c423e0b9158efc3ebfc0a93b320ed3243243e8c21925095e2a8938e697304f9b63e4ad6b42bc5688f1f47928d15 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet26 : Impossible (0x1000000000000000000000000000000000040001000020400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4f33c5e6783ccf079de0f73c1e6783ccf0799e0f33c0) :=
  (replay 9 9 15 0x114ba21ad8a5e51f93220796437462960cc50c901d12bd03964325f185de51d1129704252e0b060705f766d2c8cda5982d397960d1212178c431435a569928f8322336578b59468fc622a81465687a19147c61665f91d119177491448a56b56fc8776430ccba23bb22a421ad3a32186e6458adf95ac07d8a1484ed7443a6f2b7219b9dcc1c821cd664050a4276ba23cadcca22516e44caefbca1991a5459162b1290f92dc3ec6e5273b46e4946451e5905b70ed3e222b40dcd1f13a59986e0d0b59df3b47747ce0d3e42bc665031ab7e431c3e64f805515c89774b71f32fe07d18dd30c30cdcca7cd036dd5f2bd397dc28a4e890669060ddd9a5cd74c66c2414e69d814206cd906a411f36e605a3460cf8ccadbb9f18cae1923a4325391ad372f2915860e653e6e08e88e8be6f88cd8f9b72f2c1a1c1794775910e8bbe372b9b5a0f2c163ca6282dd0f1cf18c3e4512b5dd129066c36c7782d331549d57c4a40f8912c395e0fbbe6998758c263a720f9b320efb33188aa63877c5520d2bc1556b49ca30b715a19b2dd5f0769421f1224c930e0b4860508ce316ac29e4e8b9a3107cb6e39adfad656864466dbf90c47e39b27a8a22702a317ccb782c90c734af8e8c0a27d6de317cc6446fdad11f1b78c40ed326517355f015f7cdcd6dc7498e482dcafeef946fcc3e0e904a5f766cc33b44049398303727c9f66d83e453c1b9795451ec3d834ed66c7e59177c11895ad59d235adc99105698e3ee6db82b987e4007d83599155032241216dd6b28cad31ced07787c87a1f2639f61017e4c936dcd72d15 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet27 : Impossible (0x1000000000000000000000000000002000040001000080400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf6f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 12 0x1877dd83114b0630e74d6b030dd1074a4e99a72063b8250a023bb9a20d775a90d39de34ed5836cef30c3ecdc8808e096b3bcc73ac074c1adf9da27322815e748735031d115ed59b66182d66393675a021863ac2dc0ed6fda7704af3bd1f0d4c1a19251803a62880a52739d61f90999927487db5adb87592973c9d20525239e0c930673a2a7d81d280a52075b06739b61a94a43365a83365aa0661876929354e92ddc12bd135cc15e34e51a4e1b93a50f0909da0ed3a4d50e927440ac19b61121d36e4e943cad060e0d665a90eb0e6b6e1d64a5cf2744ea749cd0d491548430c26ced18336ce9704af5cc0f3ad6639a95cc79416e1422195e6a8273069aac191570501074894b9a22a3a4e695eb98fc9188c19b68786d8795a70c77ccb74cdc13bd4f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet28 : Impossible (0x1000000000000000000000000008000000040001000080400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6783ccf47ddf6f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 12 0x1f98c50686460d20d20d4e4e95fd3a8d48949a960c1911ecfb090a2702afe3323222664ec833a98a2a8f2a0504495ad68e09188b584dcc73edad96428c53ce9664610c50648a136d0f0dcb320c91426d95e0f2c1a462f89121450328c5517f2e60e8c62e094241a1872840fa509d21921f42d6cc942518c215a0e8c62e09423c8863ba191774744776455ae050c7025251a2676c5706b7e0ad5fc3143aced5cc1d18c5c128466c4a4db076c6218736cc90c91a4e918474423f2ddd11d19460d0610b726c184430648c20f25b83ca063dc622a95e909aa3e6487188d58bf987994dc8621d1816751d109660b746310f88efc0ae8b9ae08c8844861066ddf28df93a44e4c8be2d686ac73d391cd1df6ad1f64474460da953c03a306a0715b7ee680dd284909f706b5609b9f6f99a966d7f664b5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet29 : Impossible (0x1000000000000000000080000000000000040001000080400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c3e6783ccf47ddf6f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 15 0x1ad0f41b90f4ed28460c16e8a95a4e8d23061832dc9d1f46ac03498a8a96e8082787c86ada72dc6301a713d3303144f405ab284b71a4ad1e42728783ac5cca16aced0d5b52226b999208089b47d91074ca31423eafe39a39acc8112e69aa949926d88341aa3185e13a8094208f3550f06387782cf91dd39c3a45ccc19121b977c1014854f5ac3e5830b9b6e356dc8a796b26d338ac184288dc912cd9da0ed1014a4a1057a021f21f4611dc1870b57357f0c735477224039a8aafe7c8ee448a26d83567c8d6b32e69a907dbca20673ae6649861331ac1870d52b4b50bc0ef31d0119118e3540eb3e4b514416a0b6691a4ad7341ab145033249b040445154101252359f63481ab4cd1f64418e80889b52a7873ae64d8ee0114f92845514f0573a461c33719b9ec18f247818e80889b52a78d69c10f99dacdafe206113794266878d6cd8739833ed73224b710c1731143e860c516b4b70890c90c97c4a10e99463a657a1e308136638569d65b82841f40a7986318fa509463080b4b71e44300eb4e4451de6e96e07d03ac7d074a13a4612bd210c71ab35a5fc90532bca578e8914bcb3a89c8eeb060af4e41930bb06f298a10f0b726caf0308c60fa29e509360a126c43484d51540b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet30 : Impossible (0x1000000000000000000000000000000000040001000080400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf8799e0fb3c3e6783ccf47ddf6f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 13 0x1d26d89f1841d2bf83b46166c39a8a93a3480e92dcdb2747d013e9996e6d8d50568d608088ab98769cd0b4b71aa2e62021a4e931cf9026c4cd130c1c1a0f96e3498a3c85a9a91f96447e4815d11a96e46e430f2cc0a1e540a1ab4eba22e63144eb6e03e4511dd33145405ad8a56b8ac7347dd0f0e68fba1eeec8a1d33e2d586dd9940c4663a67c51540c2d6e689cbe2d5ba21f1322eec8b0b90b8d5b3616b4e40db4cd0f5fd878163105fcb76fce986fd7f7041995adbf6441f12d444c7970443666ce96658323108f8e99de39e899d20a11df66dbf53df3352102b82a786a4815f3704e9795b91271831b6a78455b70509aa9483321d8c219b6dde53244a40fabf8b50f4b72bc11222b4483e4c328db701acb73065686a9461f166cb57044a418591093a9ec1b3213323e30834866db7794c9044ccd8d23588a84559b794890691030e6a2a53de5225012dcaf1550f8347b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet31 : Impossible (0x1000000000000000000000000000002000040001002000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddfef33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 7 10 0x28d8728439da90b7077a66c38d58779910a120d2d5c13a426c8c46fdcd3bc1f47e6456458747d731290c539c60ccca1e2297740a261c1a1ce1d26188ad48df86ddbf20d0ed26cd68aad584a5bf1296a49d5cc3066d831c28a638aa18e14531c5526c7d6ac4549d4041aa948665c160c2436dcfb21e0e73a47cd997e5bf3bd4f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet32 : Impossible (0x1000000000000000000000000008000000040001002000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c3e6783ccf47ddfef33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 8 12 0x1ad86c771371d361d1f01f2e8942c887d82067d8c3a3ef9819b43d1f2dcb57dd210dfa1e28a9b89b8dfc6674cb73a57f7344a418e7482051549f8c460c51902b3261a7206dd273b6052311833edcd2b513074d0f1aa4da023e616a44905a5225262afea7869e592fe087b4e27262ba30581393741bb0296a26e16e618aad5ba2e68a2829e1f4dd3542dc43e76903133484a3155ab6dd73 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet33 : Impossible (0x1000000000000000000080000000000000040001002000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c3e6783ccf47ddfef33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 7 13 0x13e1f427c770ad1ab0e72b4690309aa0612841f693b9a6b4b527c790db09cbe628c4449d30c3548188aa8a3b88a8e794628a4e8aa0748bf9da638768c184793a19986ca314cc34543b42b5913542b02a9d22521d66d8fa24e2e6d6817f3b4c3455b71290eb36dcf2740fb8346a4f96fc2ff02ba6105b9a1927dbe6462f8b06cc9de1e55fc64599115191665d10896b40d6908909121dd8acd6b066e827c6903252922440d1f1549d3147cc1f2cc8e68d3bee35276a3ec88d58dc87735a314fcb4e043ced3bae6b7ed4a9e1861d6514770518fb30d8706dd0f30c74828d0f324e75cc9b10c18a6e9ad03e98e1d30ed3aca302d31c431843744e4a103e83e81f4c31ce509463086e89c9423c8862260c7814c96fd2101849f3a41cf36c9f1e420d27ce9063866e0d3a29393e3cb9a205061d33815733e5ad10d94f30c057224c31914ecc504e499a3ec889b906b52a7936cc96a1b617320264b5605185693a6191e103274ef60c20615cdb0d69924e839cc30c30c715c9b6ace91910c30fb136272478aee6886e0d6a5991540b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet34 : Impossible (0x1000000000000000000000000000000000040001002000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf8799e0fb3c3e6783ccf47ddfef33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 14 0x1014a4202348a10e71badf8fa0d20d24f8ee0749ba9c84d8ef35606126c7793e0fa5696a0c39deb980455ccdd4e5c11830c515ad585fce796e15ceadb88081b69ba66a287cc0a3ba2e70d83a57f8ae0b6b4790835f725973d211e5062986909463a23a20f9744745cd3b6050bfa422e639c224514611dce9834b506d8628939f12d42f4e43550108098e055404c56ac7920d0e798a63893893b9e24e24ee793e5a93a101136035a0206b405b91dc7d080936482e7864a590f93a4891a4550db2760e95fcc330e51822a47cea050ae62281a4c7154dd1e41cef287383253331ce90c90c1bca62a520b9ba69998336c9d6dc39a60d730c197f7345fcf8837e8fbf2e6ae6c381f94547760b7357f1f93827c573515ad05a9460fb35237ea7be61929484cd7f13ec893a0e906b47d49c1de8f84eb6e89afee6866c445dd835a90d48bf83bcad40c2fe639032d41036fd1328c8948415ce953c556647b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet35 : Impossible (0x1000000000000000000000000000000000040001000000400000004000000000000020000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47dffef33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 14 0x1d10e8a72c8c0a3523228f9d23ba0645398a5d1113322eec0a7684523ee744af6ae65063b9b058648775f71dd82d02b066280c344c15acd8c89f26d8f6ee8618e9a76e5a2a099a2ad384ccb70c947c5508ab6e05095ee0853c6b5cf66c4cc4dd1569dab154db3563113313361c3bc7e47e4c3b9a37ef3a9e2727347c5d1118be23f2d39d23ee3541a728c55053cd57dd216ade76de891370309b60692b49d1dc3061b6308a23ee089a9e76be629ec188a3c877c1d36ae297dcdb0a28879cf8cce91451bac896e14f3ac3b47ccc1a9efb86dced1372ddbf39c2d4c88c88a7a4262828a309b60808808d6748d25b8ee638f60dfb4e0f20c760c770d5915010f99a76fc8a880873a72c1a26a7b96e0c1a16e37e809a9187075b6ed3a721e54dc7949484a54f3ada710126e16a202d5a3ec3b060e735474c759b61a9276738d4830cd510d01325150738b72bc3b4b507959b69c73922a0d4051f1cb01bf39d13325f11b972dab0ed7053906da1e05a862578705a73ad134a408f28d0f4ec1bad584541925a91e8f8404c961c7719b08a21ec3843db71ab3ca648dc9ad2bda72dd333a61f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet36 : Impossible (0x1000000000000000000000000000000000040001000000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47dffef33c5e6783ccf0799e0f33c3e6783ccf0799e0f33c0) :=
  (replay 9 8 14 0xad16a1392766dce703a53330c30cc19333ec1ec16a749869d98e7683089c88f2841d64e86a8a28aa0738f67691226e5fc336508c1894a6e879ba3095e618f99451335fc768d4b065a9b613940c60d3b061a760ae6d874da73067da666484a4a106127c2d53b0738ae64840c27289992f28739116b46905aa722525086db5a06d9d650872c705a74e48aa1ecd87685fdd345416a9cb069d830cdb4ddcf0998d4b066e8648759b64e9de628909a903826eb4e0dd4cc3b51f7cd213229c866e311211068d224280912e8bce2026a413720d73dd1404029e3c9b6d5b4e9a4dd1031d179de54cd3913c486e882756ad3940c18e9b833706a6681890e299d4c515483447c8346da1e28c55081a72909aa1ad774272c887c6454860d1c1252322111835c14e6052d583037ee0c1a0f224200f676c1a34a0257912d5a7515408a6e847847a1e0db6ac284c328c550022b82efc1a6e9420c31ec4302b4af6e411e0dd834a11ec433b52135466c6addd3721f9915290790ed1f90eb4cc9d1a511114b9640adc8e582517cdb99dc25144df31294de4f7060d284b53a4b7 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet37 : Impossible (0x1000000000000000000000000000000000040100000000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf57ddf4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 15 0x8a5391f21f21f27d83e8c18c19b6878eee68113355d140c44486d2703e293be68184e5276ade54dc3561997752736c28a808062c36eea4e222899b6d48ee28a0938f29c87051377c25280b9ae890d84a418a3ac3b0bd390ed0c13ac9f49c7c5116a49b47c226e781f293b56f2831d031ad13928a1f5276ac4a40a130dd149ca28eee682d5bf075ba29481df834a3665931ab1f51d1315b70874f91d6e8b32c1b52bfabe38223ed4874874815a76a723c9368881da60a7213944d291f4272e88735d12b4356482eecea3eadba261d23523520b51e438314bbe8fba29c89c9a91d13527589d036ca13e4af4cd3b0c111f2fed482743b4ad3a460d3913918309b1ec619d2dfa22a28aab985a80f21d96a0b52851f26c4e44e49b1730b99f33495a2720a209b887aff188ee07c9423b986f284dd3b13947c9b73527121ba243a0f22888a5bf1f5775139d40f92745103088aa4e4e8f6222144144eb1dd996a4550ed2be0404d5305391e427220275ba26a5291f56b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet38 : Impossible (0x1000000000000000000000000000000000040000000000400000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783cdf57ddf4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 15 0x10683251f032463834b5484205118a060ed45651835d1484a104a5033b4276e89f63a42b40d228437416a34b3644a42e8a261bf1f614700d32887b3486fe5140a5ac1ae8a2690b9a1291ce748349b90db1832765b8fa2522520a8693ed2153dc1040b0695a908044a0656a4ee889385a8f88dfc1a81a42e0ab60e69ba073bbf06a26c98fa8904444875219a4dd120b82375132d42b129089c1a74a6ed484544a2e89422263ce8181b689a51744a12d521066df944ce90eb048539225349ba35aa287e43eca296a3a5211f5ab1450dc95a89825220544cb535690ba2e681bf40ddf2b660ce909996a1033ec2b5ab77c4a2e8860cb506291e81bbf0da4237e20d485d173c91464e7d0f3b270eb72a7b82241834944945834843eb2181d16fd9b7d4eea222420e095a47a22d58fa84a6411c14cc9096b06c3ad4afeaf812711f774891030896b5a7484090ba28fa4e4dab60ad444227069d20c106a98275a421dd41a35622675abedfb52a780878d256a4e27223e0dfbe702c1a2051bf7ce0d7347345abe290b82e8ab6c184d20ed2b5b91e720b20d73df304caf9c1a6e67d7dcc7485d108f840a90be62726e843e0b23144d1f06ddf3075abea3a4319ba2d584452701f42d43d3b5d10f983498e063be68aca2e89423060d593b7460504465757c7d82250e9da4a4636fdf370521043c8fbf2899d306b9a0e8bba3a2fac3a0eeba23a2fac3ad58d58d596a07dbe6e88735d1454182f9876cd2dfa422412d4e9835a95fd6b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet39 : Impossible (0x1000000000000000000000000000000000040000000000040000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4f73c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 18 0x16a30423c60a8e19369c2025aa7613647e0d1f57451104e5150e922a482d5b821ab56c22539352ee866423d150f997f3241152dc79023cc743c40c6d8a79013ecb7224b5016ef9c62448568bf9928ac2e21a720b55ac10308198e87ad6b988602d4c9996310db16e1e59b454e96b41ba3243746491e20d2b42423bcdb5cc454b9abe3a20b7484c90242405d177c1bf4860d5cde506b65140c1ad944995997460d043d0341b289b6e696aad9129c8382ada2a0f2b368a87055b6e5ad3a53b3b41c12d5ad1831131ec8340509b6d58d681425b8f66d8865a87ab58998b9b5635a1017460d05ab5b189b6afbca0c30f20bfbca6393ad68a104e85a8616b56b1730405ad2246b57373416a4d314a0208a5f31865aa02d69148275016b5e57055f8c4e93e42025a87ccdb17373483462bf203cb7274abe7ca22c087c40b544d010dd057cb55ac7b03496a6080c38f2a38b9869305d12d5b97d451c80b5a7c82b8374550891e49f02d09d9ba2a8d68fa0c6018c11f0bc4514de731c1930bc532bcdb1a47926c18a6d83066095e0f25ab5a0dd0f26da8e0629b6dca7618a021a9f188db6b41ba1f23c9b6a3815e6d85ab5a0db6e5877c40ae372b995e1b63e68a936dfa76d3836c510db6e47ccada7615f484b50909820b54050306939c9f5ac8f0db0314db1e4e71f50d4a027c880861c61caf60c034b564d8a2b99826da8e182057b8204da2a63b32ad85ab5a90a763d9da9c8101705733ea5a873c7cb020f9049cc32d4a16056b03e49b0f930d0106fcfa89dbcab9b8260a727683021928096a7c893864c274db23c66c7047c81f26188647a724d83224d82b61128f93a80cd2df86081ab7063130c0e0c62c9ab681a72f3b4e118992b98808304dcc62a7b82b5abe1bf0226312d53969c2d41b76fdf5405734eced6b4e909c9f60693b4c5064b321f51d110e90eb3289beb2ca022284f87387c8c1285013b49d4456d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet40 : Impossible (0x1000000000000000000000000000000000440000004000081000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4f77c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 7 11 0x1e56ac2667680dd31c2f3043cefb8f3c36809aa9d864a1e02026a81d2d4dd1e43b43ce9d9aa1820ad986609470f8fa074d5b374790d516a0e9ab687c3e3e91e087ab66383d8bfbe63ca1aafb8c39f23e2dfc1604da267c8738f2146758065a83ceaf906a1ef984b2e89ba1aa49d0f61c79456c7043753b57e1d6fcc1225df1011f757c3be3ed011291c17cd135fc1f77443bcc32d41d60948fae098e7d8f8a29374c14ec2d407a5d41f766c2f23c890891f116b664dd0f998e3e264828c7b3555b1f4c143d4f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet41 : Impossible (0x1000000000000000000000000000000000040000004000081000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799f4f77c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 14 0xd3b0ee0ae67c486c0b53e6594a2b99f182c2297ddbf1915cc1018a67d1915ccf97945ac222f38df886de7705df15b047ddf79c0e747d2cb0e3e6dfab69dbe30588a67d27d5cc16aad89da29304cc861cc10b520b27737f0e88acdfc3b3e9369d85af8bca060b530f826c7cd6b04d8f71891e120bceef8ad8305c14edf15d5d101f23a23d8a330c892d469c37e3e81735ade7121bcecd86db7f0e96b4e982f2b727681f38fe650e096a322c38c8ae6f29f23562e64a30e85710118d1f27d35208936c2d40d2b598e61824e61a3e0d28191e07d28c19b1ad7330d3b664510ad856df186c79d0f40c72c56d0f60c15b95c9b1ba2eacd81367dbcf44a76169da05abe65fc22599304436608f3911080ad63ce61bcae8b062020809823e83a287ae6404896657507cc72c1cb86c7966d830808facc9da608ba85aa261c161da901e53b3142be1a5d12d5733e4456e4202c181f51509f4c160c3e43e573644b57041d12e6f2aea075982449b6cc837ef9b821cf704bfbca322202e88306ad90ea2987df70dfab6f9b82ef8e887dc2d5bf20b665cb118c3a1463222a80a24dc3a5ac52adb82b99aa94c1a0f2abf208945d1a24444cdcca452452b98888222768cca176fe3166e650964c136c5fc705734a4094cd320a66c8c1b4e8284c10c20c207b4ec509121e83142bc18a3591e639821273746a51118457c40450850ceadb86aa220a78f626647a02034d16b9982094a666e942e08f2228405d115f49c1837c4ed0b9ba20a330c26c791a91a71275ad73304ed6e4069ddf8363199529704b5875f5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet42 : Impossible (0x1000000000000000000000000000000000040000004000801000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4f7fc5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 15 0x1ce36d011730db35462843cc55ac1a785cc70f2c1a2eacca1f189820d236c1aa4f95e1f343c34e6083ea1e0cd936288f8b3207059b2d43d0519aa3ea1e34c6221b5a0dfa1e3240f8aeadfb32608202cc96afa8404db6b4d504da1e0d56e55f04da1e56c0c56e4c357c8f12105a828cb53ad010404b57452110ce706fc8f07d1aa518c61d14840fa0fa3495e608745210f8b3211f69c3742d0a2e88c18c1ae6dc9830b886028c696e4c1314c73b53b018cc74ec15f49c7714607d28c1d17955b0a17d443664c30a115e022beb0298a4823ead48738305c13a43a415144284144891c17d6312d4db0f29213a4c90c70b59820db2bc36c348565aa4e03adbf8363108916a6d8c600f62a95e2d47923c15e6d8eb224531e50cc9ba61837e87c3d8fa578d53047943bf068c9c3ae096a0fb09d8a20db31c79c2f404d530410139c6313e0d547c1d24d8326179363c82788f84d8c617826c6957c8960cdb2d61710c0dd11436c31c79d83404691c105ce1d115d123c7902ac0a0f67580f4db0f26a4c1224c53b5290e086930409498b0288afa8202e89ba029354451e511 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet43 : Impossible (0x1000000000000000000000000000000000040000024020001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4fffc5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 7 15 0x6da020c505ab83148f2228043e0b1b65ab82448a20dba4e2d6e0a3e0897041468788628a7676831cdb0404db224510a10ed36c2245123c175224e707c527834c913306dced47c8936c7041da7d81da449d35ad993043145a94247a7637e202382142808c51010a25a88a7c83e5e50f881e5f5704d540401e4458759b7946fc7c41d2e0ad6ccc1a609daafb72114b825a86de293ce05ab8260b72f28af81c1224db26d6b0c122a314382af9f24f8dc8808ef857dc172c16a74b727cc560c1c82e0ba30580df946748aaf281d7188aa8ab6f068c8862912202452c896afa86486103c9da322f28e08dfa292d41468080dfb02639d21b728e1710c893b464c1a3e9148c89bf3a20f2ad6d582bd0f030c9f225b76fc3a46ae0b1d336c23c3ead65ab830682023dc1afa8aa6a83cf20b8202d5bf3b4f9c526a8c88704c16e49f4c89aaf28285910a16e5f511529 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet44 : Impossible (0x1000000000000000000000000000000000040000004020001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47b9f4fffc5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x1e730e7c937043c0b5705a70563488718816ac99867cb5a0e730c0f647b0e16a15e05b5a16a3e270411e519aad69ba9d8608cd8f6182182578c327c7447483d89f01f4a3354e90c30519864cc632d5c13746b43cef2b7322a521d10d51152d5c16fc3ce61cf926e1460dd28c516b4ed06291e202d3861d5f1ba1876e430ee89bad39da24e3041ce178066aa76037430ce7155017943321bae8c820c508f66ced0c31e5604d520d20d02bcb557df36659303542f2d41d6629013b5a78c40af9aadf9da43a16adfbea1bf3749040c3375d157cb56666500aa7955f3560d20518203060b2d49dd1a6eba314b82949b60a17dc374142dca76f899210f30416a0c16fcc78c41e76e5c1795ad064a691c1332509f505a9b6d69aa0879827799110385c19b225bf322057cdd305ad69c182e08e8b5b0bbee76a7621e4dc0e71460b0560c30bc551058449f2c9849cc369c080b82c9c621d67c9aa21b5a1820c51ad87039cd510dad1d164460c34a2913322995c90c6616a202047912179aa21b5a6ea76040cc71d60631e4d557c9f073a3e3562021f2396fb92083ecd3199aadf8d6839e0d69e050d6b82f2abe0518779ba6ab820af0739ba179aafba7705830dc10dd0eb081b4e1ecc1074791b9102b026e8dcc8a44b3694831c3228a96adf8879370510c88dd0bc550b504f14418209f154eb79c7910dad3b440457c809da0a316a7385a839c2f3b55f3553b07d59b70416a485f5284106b82c996a04cd5f645d137479018e99abef283b4c506e8ae13c3369b85e5ab824489b8e89ba114b8260893861c1ce7482f47cc366c7b2d41d07596a15ec387c8608f96fc39c2d49d9bac99dad383c80e728cdd15418e7384485e3c9da0f2031c8979ced0c7089089374556fc2f2d4d54a4db0a106eb5a0a16e53b7c4c977c9b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet45 : Impossible (0x1000000000000000000000000000000000040000004000001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f6fffc5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x318f947c3a41822198e15caf0dca3e51815ecd85ab263e51f13b40c4fb4e0c602b95edfa0627c28c28ceb354531290631bf05107ca2a17831a028f8ee618d69010a207b2d4f908095e15e09f30462a06d39da35914828c1a3e42d42d4405874a416a739da0ee77873827dbf3b50369c23c146768c63a246203cd1a8fb26086e598c68d7d5c112912198147e29795bf0b50479d6027d2722a2ab7e61cc33742d3545336c354d38d681aced05df10d68e8b26f89de648224445933b444408893ec9a6e7686b4790889d61ad3ac097dd9147c05a9b6df9aa1ba0d531c79445d312906e9929980eb40cb50c34542244a475942999b60c18d3b7e819820d510c533b537040cb52666d83544301e4c11ac2b3b416a80ced0e70d5284db027cb51e42666d94319a0216a18e61864ced4cc1376aced40cef47ddf26c06d986809f21f22293e4db04a51f315110836592293e4db0b5f5088bea0fb2d41f662aeadc9dad48df85acb50e90b51e5ab0b51a5c100c5706312240aa4f8f3069117d449c8888abe212928c758938705a74a4f979c39c155b7222df83e83a41f25a8a216a349121f43d5adb9030276886318611150b540c4a4c919138237e0c11e474c62dc9da3e86280c974e0b834fb0455b97c4382948f287d6e5e73b41464481f1224b536c304c185a9ce76b82df851afa8835d18a5c11e70893b5990c137241a5a8fab58aa6a88886083496ab58645297941e48a87c4c1794ed01e5013e42ea649831333b43e434eef8e7b96e0b7e20607d664ed5adb98340c5304db01f2359826d8f60af0c24534e831d33444dd28409493e7687384a47727cdb2d47441294b2ef93624e2844a4b527c49c0eb47cb539c2f7043b44a5836dcdd1e5f511573 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet46 : Impossible (0x1000000000000000000000000000000000040000040000801000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4f77c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 14 0xf885a875ba219911577c2246dccc8aab9bcb068093a3eafa02e6914b8215a10f1d6609129db5a6a8998308fa2663e26e8792dc834835bf09095ac0b721b90e0c0a1cd38228ba244a4217322a14621e4d8d2e89829d87042242d3541737c5f50c14ec11f30469875b93144825fdf510dbbed482e6f8cfa2021f14867d6fe0d35a12709bc1a7c5152242fe6d8fac1a0f2056cc31b70ebea568c60dd154375ab018ec98d24d90ebea5681ba4d96a064d739960d154891450109bcb210db72bf8d21921f1325211e59960d040adc9f6e0b5a60ba2a39da04d8c53047b0874b57d4a10b506ebe22a9811e511 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet47 : Impossible (0x1000000000000000000000000000000000040000040020001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df4ff7c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 15 0x738ccb6e478d210f890b3660890bea3495e242115485bf8341d290a5233220d6fdb949c0d5224c103559909491205a9127d96ed6982348608f89921aa112648ee0608c639a5fd473b4305ad2b41f12d48906ea3e21e23eccb9a3e26a83730eb82382355f16b4c11a4af07c47c60d0ed1df028f8a0d51c3e26b5a70c90ed83429664894848c469df12051a77c4d506e5c1147089355f1815ad1912052e623ee69f12260d304550a39da1db06804eced224db30e9d0276f89b6449360c13b43b5f103b5031ed0107690f4049b47dcd1ad10f08f0fb874c10f8b5a1862e62e63c9d64da8e06095a22a7676860c790609464481998c44485e60828e39e0b3063da024d9aae08645e512ba513b5f10332b9bca4484a244bca12ba3151ced7c67d0f46dc36e2787952151d3b06109dbe248228f2891f83441a1ba609466a912ccb9a1cb1f1664890ed38228e1da1aae0912f8982d68aa93818280a52060a8e6a84499257835aa381f26eb4e8fb9a10f0d530431c5ccc151cf97040c19472b5013e4949d60809f2318648355ad3053b1cd4a4af1a5137447c494899489047df361c43db71a437ef286fde523d295ac229796652631e509fe574528fc3e1e59dc7de630ccb6f2bc632cc0a6a839a644325f13b49448a6596e53b12c89a5b77356b4a42764048912928409a5cd8c5290e89132cc169089483a2e6a52448fa0648e69f1224ed0945739ddb94ec4b22336ddcd5ad299f4c302d5bf4046642310a2449daef82889f4d5285736e43325a8df9cd1a46643a5731bf3a2c8808940db76fc28dd122ae69aa94abf06876879d058769d17cc41a4ec4628fba33bc0a44b320f960c2b49db9a0c3a3ec1880e313b48c53b77dc10c91bf7043a43a4d54edf16b581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet48 : Impossible (0x1000000000000000000000000000000000040000040000001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf479df6ff7c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 14 0x3ea1d14a4eb0739d60e88facca3ec881da3583b5cd43c356e0831dcd43e3310107d8e7404456a4690d50608ae768136e7b8209b36c0faa264d96acc98e1da4f8405a904f96e0c16648893628c1a35227637e8f827c798cdd1734693ac3a26a850810d0f66432235289b325a864e571b76a44572292c8cd99930c665938fde528c3d1913523264ec10f47cc8946ccba2e68aab98fa8834b544425276a8e20d6043ea948769829383e5bf21d1d6fa803e936c984eca387dcd3ea834797451f6443b46d8405b91d16660d3223a26441de9d8404ccb7306bca1214ec1b966527080b72101744d50a430c37328a7677c1a3a2276f2b8244bbe332322d3813b22599815ad0f90f947c49c80c3ec81a768a8835bf03ecb779c2253b2d599355d17344527c85a914a0d7d41a45a860db7835b93b5a95fc17f6fcd49da01ab18b7290afe26e0a3bbe3d837302b82bf8ef851ddf70527355d10ad0b54dc3147047c5997d4ed6a46908a874a76779911d16a4202645270dcb028a83b47d2593540fa608e89aaa384a41d314eb6dc6044d2dcbca1813ac22a908778dca4276bca18e18a302229d6d4b6f4482fef283488ae884ecef21b6a5cb04a5d12d41def2b727d84a47396e0d2fa843c7c8758fa26e1f2c89f177cc36043525081e54a4e7224ed09b8e8b22f38a3be2efa4efb879dab0d483498aa388a35616afb8f8a02e78d480d26288ae8b96b5b330684046641bf604890f4553e4664d50405993e41f22229082027cb83148f62020fa57b324a21b71ec1df4ecb56651f834d5745cd5cd5f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet49 : Impossible (0x1000000000000000000000000000000000040000000000801000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4f77c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 14 0x8fba2118bca2e6356b5a3e9d9da35a11f7ddc1035659665e54a41da5a80b5291e40f296a948768d681d1794e70e8bca8796b06886f38c2cc8224d503cad6bce5ab32289d60449de0c92246130c10f2b473d7f2243a43a5c16e44302dc7d02265bbbecc818a87992b9bba0c18faadb8201125bab687ad6d69aa3ca1b939a74c062665b83827d96e1d12d48782d5b93a44356ced4ec1cd8c40ed706316fc57c07460b225e543ca305aee82855f0a130c3a4745cd11888c55f56cb7704d51f60d1a9076b822d620d7ccef72e0b1d134f0f83a5b935201e9d31881d3189aaad85a9dae0d1b02a528a8e88e8b9a3ba06dbcb0681ad36cc37356b1d2bfabe1990e896a3a23a2e69aa94c1a3a23a2e69a977573057d0166432420306a52e68744202e896a76be2ad8e88744b503a57f224e8886768e881738addd3a4e8b9a6a529454dd (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet50 : Impossible (0x1000000000000000000000000000000000040000000020001010004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4ff7c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 16 0x3e660d5f2296b41dd1dcdb06b4dd2bc790d50796b460c550d52296b457c5523c1d6443362053a706b0ee0b9e0749aa6b50124137e03a43ac698c4b52dc17f374e907909a62b37203ac8f6fdab796313a4b70551e50664a3155bf374db3555f0ed10f1542418a5d12d5ad704890b588c48096a3ca81c161f75ac31d0321b0f2ad6fb83a305ad689bcf01920934ba60bfabee0c168ac1a8a5cd07442be448d22410f9145c1026cdd4059190c15f72e2b241306e8c165a92c8df89647d9f4c306de41704dd1d11d1705cf0a32311f41c16fca10745e52247d02b9462338c47d9f4c312cb064628a41463ac7796edbb7e6ead619222a3c8cc8c3452186768c910c3a414290b9a0769d28a47d0db9460f2b57329861da5787ae08d21120e930c430e70284db0f4f91330c36fcdd2bc1125087d85a876a4e738c2518aaaf9ab068749cd050c620e5c56509d157d9177573 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet51 : Impossible (0x1000000000000000000000000000000000040000000020001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf4ff7c5f6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 14 0x1c1076bcab998305787d8518c2639aa3ba5cc0c26d9d25a81148f26d96ad68080b8274c1a5b82853303d0f25a9b61913bed680b580d156fd330b6313ac36c16a5fd332dc2665a9363bab981424796a191834e7921ad64865ac0b0180aa5b8184a318c890b50d68c2518ee3ca191106bcf32b32ee8448999363a6e6b5a35cb20c1902b72e0b5a6442e7028745998343bb0fb06f282668a96a036e0347d8731c9b82cc319104fa6d912ef874ae61d2ee83e45fcb76fc3e482dbf30c1cf1889050f9447db32e0b721013ac18e99820345533224b730c3067581546908aa66449867c83247d0878b502d443ca380e51325cd2241a4734893e599011228cb730e310f89912065abe70bb5a76abe064bba3ba569f20374a3794e70ee9c16e431d6b01443246110cc726c20644840c891d6322ee857c2e18e288865b95a7684481f4224908d2b59da0f2912df828c8912c9df60d0308915ab59da3320fb3b5df0890ed1f573074857d0f11377cb71f47cb82dcc1a19219977c39cdf8ccc06b9b721d17946441d306afecc9f2ee83a5150fb03191eaf82bd0110cf9061cdd1012dca307c9d26380793b41e4db2b4c71153321ba1f608f80cf94ccdb02be56b0ee0810c6d91ebfbbe5180644b5a6a88c43e234ad6768cc8e5836c356cda4244986374ed0332f3abeef8af9058afa1e3dae6dcc1a24e72c37e8790f99101f23b9b7018d59915fd1f30c3a22ff02890b9af38bf87c8f991221b0eafb32ee8665cd06191e0c323d913e23e64043e64490157dcd1d10519362be5fc8901ea4217f4845500c60c5fc80ba30b8865b9da18728c1da146d5a02448c18f964422a56814647b2246235721851b22ef8cc8225998c5cd00d7f355ad2d53b (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet52 : Impossible (0x1000000000000000000000000000000000040000000000001000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf47ddf6ff7c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 11 14 0x3e5e7665dd18311540c3e43a49b0790e99877356b79c45461df73521333e445422a3e87af2874cf907ca66f29deefb968fb221da3a6f28e98e88fae687686a8ed2b4c881ab6b53381451894ba2e68834372f29d266441af28f2ba61d20eb3a5e53bd3b30c16b61c7743a315bcad585ad87191259795aba344b2e8be706a294ccf980c3e66a4794d48f284a2f2ba2e6be67d823e5acc73747343748c4c3745f30f2c1632243680ad699c070684628f8485cd0ee0fb0225d14a47b0fb7dc2d315333760507c841a809f2e68761da4ca1336660d3e43547340e780d99834f90ecb53a5e75fc3e41bf1de76a2a1d27c83a4f903e9de36d157043e5a96e416a8080f26e96a3487481126d86e5b70518aa749f301808aa4318b4e77b96e0866443cf39ba2ab226aa52075a06948322948644dd85cd53b41e76dc3e2e8b32f29a905a8630ed1e7074db7957f06d87486d9f2178948af30de53529b8d217f43c1f2206e7b326e84cd7f1371914a4c31df1a9184f9073d9980c6646659107cb32d4bce6e95e199322bf8749372526181e5911a91ecf90ccc061bf6441ede579cdd28c5577422a1cf120b9edb9cb704d56fc35715872c18e1276acd58c59905e051a91a93e479c37ebf90f8cc9aa30bca748f38f3a6e90b6eee84a4c888fd1891137521665d173573 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet53 : Impossible (0x1000000000000000000000000000000000040000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799f4f77d5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x9399220d6a464a9e0c0c62748326310e92029db32d69da13e0c50f24fa9e8883e5d10305ab1069823e63aced31c41a60ba69bb523a207963381520ba27683ee76b528087cc482e8bee48220549e69795a98346a46a80ed49d991993ac89199127274f9745cd5cc7dc6dcfca064827d47d4458ac1d6b986a8c95fc3487447d4ed8740b490657835a944c2d41a95ac9d664332808649917341ab64d996a57f00d573501155d1039c76c3a22b52b9a4e02d71593ee88ed87432275c1a1a96641d1605cd4543a4d48e8b9ab99929dabe1736440d5834897343486461d1997343322be43ab9b220fb8343ed9106a9422bec8936e68aae8a4e0d52241421213547730c73439cc1877ce71dd5f0e95ac6443548f077315d32dc43ccd850860c7359b7449b314ed49d370cc8fa1bf49c6e53b0d55ce0d03b51574448244dd1405cd3255b106c82075c3afa93e11127d4f0745b9041b20ba260cd2baa8e05cc759ba60a4e0759ba60812757cc306643757f39d133b4b53a6650d501da6a93e3c81d13edc13b5873062903acdd1c18a4c11bf30664439660c3612772c3566fe3356d99118b721aac883a21e154cc9121d16e4106c82e898334b520836419a5d104eba2c88dcc8ab9aeaa389994f0a3049cc305fd817e4ed2d4e99942b67487493a060ca3355c1306294ed010835996e46040ba9ceefab633260a021f5664606291991b96053b3a5e514722228e3ea88c3a1473b6416a4c95b529 (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : Impossible (0x1000000000000000000000000000000000040000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
(branch 176
(branch 280
(branch 86
(branch 118
(branch 61
packet0
packet1)
packet2)
(branch 100
packet3
(branch 128
packet4
packet5)))
(branch 250
(branch 270
packet6
packet7)
(branch 238
(branch 271
packet8
packet9)
(branch 232
(branch 270
packet10
packet11)
packet12))))
(branch 166
(branch 182
(branch 212
packet13
(branch 185
(branch 100
packet14
(branch 128
packet15
packet16))
(branch 167
packet17
(branch 239
packet18
packet19))))
(branch 186
(branch 62
packet20
(branch 52
packet21
(branch 42
packet22
packet23)))
(branch 192
(branch 173
(branch 90
packet24
(branch 106
packet25
packet26))
(branch 175
(branch 229
packet27
(branch 243
packet28
(branch 271
packet29
packet30)))
(branch 181
(branch 229
packet31
(branch 243
packet32
(branch 271
packet33
packet34)))
(branch 77
packet35
packet36))))
(branch 200
packet37
packet38))))
(branch 162
packet39
(branch 156
(branch 182
(branch 163
(branch 214
packet40
packet41)
(branch 167
packet42
(branch 173
(branch 185
packet43
packet44)
packet45)))
(branch 186
(branch 167
packet46
(branch 173
packet47
packet48))
(branch 167
packet49
(branch 173
(branch 148
packet50
packet51)
packet52))))
packet53))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H1 := by
  intro w first last support red134 blue154 blue194 red210
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000040000000000000000004000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000040000000000000000004000000000000000000000000000000001 : ℕ).testBit i.val = true →
          i.val = 0 ∨ i.val = 348 ∨ i.val = 134 ∨ i.val = 210 := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e | e | e
      · simpa [show x = 0 from e] using first
      · simpa [show x = 348 from e] using last
      · simpa [show x = 134 from e] using red134
      · simpa [show x = 210 from e] using red210
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6783ccf4799e4f33c5e6783ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
          i.val = 174 ∨ i.val = 154 ∨ i.val = 194 ∨
          (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e | e | ⟨pos, lt, off⟩
      · change x = 174 at e
        subst x
        cases hm : w 174 with
        | false => rfl
        | true =>
          apply False.elim (avoid ?_)
          refine ⟨true, 0, 174, by decide, by decide, ?_⟩
          intro t ht
          have ct : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by change t.val ≤ 2 at ht; omega
          rcases ct with et | et | et
          · simpa [et] using first
          · simpa [et] using hm
          · simpa [et] using last
      · simpa [show x = 154 from e] using blue154
      · simpa [show x = 194 from e] using blue194
      · cases hw : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt hw).symm.trans off)
  exact certificate w avoid hv

end OMA.Green14Case210

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H3_R1.H1 := OMA.Green14Case210.checked
