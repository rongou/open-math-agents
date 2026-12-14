import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1

/-!
The case with positions 144 and 204 blue on residue board 52286.
The binary search tree is checked by propagation of blue sites from red pairs and
red sites from blue nineteen-term progressions. A leaf closes if some site must
have both colours. The packed checker is adapted from the verifier in #255874, based on
@n1stal (#175617) and @nijv (#8395). The original companion proof is
proofs/Green14.W_3_19.R3.H4.R1.H2.R1.H4.R1.H2.lean. The search tree was independently
computed for the initial assignments of H2.
-/

namespace OMA.Green14Case204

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
private theorem packet0 : Impossible (0x1000000000000000000000000000000008000000004000040000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x3edbf4e4b982bd392e615f1295adbf1bf2c209cb9a3ca065cdab5fda50c5050ad62028193922a4789c8d5ad60c33ed0304a4fb40d2722a6ab021a743c31d810c10808f645413aa78d3a76031d0f6fc305394ec7b10caf03050f2bc34a578fb31c69c31d8114cdb5cc26e51c302488aa314af022b228fc9cf375811ab07da5234ae7b7ebf95e63a060fb3bc0578a28a9221152bcef31c4dc1ac3cedca027d8889b693822429ac086e9aa488aa819861475cc6acb98af822501182d3afe020693a023c95e28b4a0a149c0f257a7213a4e49104e8a7b36578996417d50104e84895e93840d4f2842bc6e44ca94a4e8089946ae0d82c2bd392447935581794e91470c14a41013052949c27448a06037e375a55fc64c5fe657e54d4a47907d56b49c08a98648a4ea68d4880857cc340c874a48887d46e532bf294c3a00aa278d28798206ad4d6050330c49c25949d8164c2448083c9aa09f30c890d503d2843044f9f612221e3583ed2740445015a702846358421edca5230234e18622a7db02dca4ea795e74be602a9d29b85fd010df9276954d4a41ba53c8f09114f093936a38a65082842795e628336ef905b723c823d4d1bf73c9d09945ac81a02a6a5229e11e4a4d50d5048863155033a5272bcc3605e544c0e88d5073d5b86c39ea6986af8af888ab6b98d228e1b6b58478c5305874e45ac14d11321eefbcab5b721b957c30c31cdd0dcbce115ab0dcb560c3284451e50897d411e62b72e8a1ea3ae618a0dfab6a69861dd57c13943d6b56d730b588c4916fc15e488354911e49f4e5cd64c062a8ed5817ad61f60fb30c793add161d8149d75 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet1 : Impossible (0x1000000000000000000000000000000008000000000000040000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf479de4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 11 18 0x3ca7d82dc4f9aa50827260837261942578224579f663a4ebab9a24e4e4057a72a6b9a089bcaee893b9a819aa04e5a707458131d5b49dcd5d4dd00c16e4fb7346ea4e1134ec30479da5222b08202ad8a38e68a3b72808904dd0dd4e5df0405a7565ab5cc02f9446eba2c3a4eba8f70e8f38faaea0ba98ed398a1a75cc22611366e315cc2264eb721393742243cb2095ed5b4ac0c1a3ea61c18aa68cd9ba37206eb56b9ab2fa844cdd044a721275344cc2854d44c37402bd0349d5b23d0f4e491794d56040c9a1e9c864d5b2e617356c5cc029c62c9ab630a726ab0293aeaee8405470b996e48824e5096e0a1794d52bc0f4488354b72749f04f848a7261853d4d06d93a1aa202489f65b84dc899ba13a5095e0e8c6091041ab9abe6e83caa7b72302302a7aea7da02938604ba9f68898e2ea15949d13305cd06957f58410177c374915cc5cc122b99bac98695ab0c31591841b97360d4057302026393a41a1599a63195cdd02b2fba4eee96169d9322418a57a72c0835622619379d47735730372605f75cddd56d275d4534ac813e509b60d3beeee82befbae62e6e6b7e0afa4e1229cb7e202120be6f2ab6dcc1a372fca060f221e21e57837eada4e819ba63b020eeab606e55f815810afb723baa3b9ab9a4eba9ab198608609115840dd5640dd69cafab21829cbce1a957d4d30e93aeb0e9d22260db3ec890c386ae1d69561064c898dc9b728840a13a2ab361aa89b72a6bbac09d20a12244dc0c14cd610c303d3558144ce973515 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet2 : Impossible (0x1000000000000000000000000000000008000000000000400000000010400000000000000000040000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f37c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 15 0x15a1ab1ab6957f7e5334540d511553d730c55b445609491e3150f2bc7444553b735730c55b5936447d50c9ab03d1e5432432d5bce7588084a50156c2524495e1911d4c143c0c522460c3be4488fa06d59466ec82d2a720f2a1e3c83a4b709105cd1f244532b429eb59861912bc30c56c690db11f5cc03c922569b62995ef294604891e031bcab98f2a9e34a1e699aa0a222415b354890ad00d52243583e61c3616a063560a22250f2bca36940793ec8f04320e943287c2e21f20bcaeea064482dae887483c9f66a9220d517339a6dbca0d597336c7787ac8843c39c6344c0f20b87360b483069f6818a256a2a09398e6e851b2099114431c11f30cc737469a026a8794694e90f41737cde509a59b905a539c3a4d34549d60434c32693a1e40416e23e27d15016e44b7ec9a4e87a72120beac88c182befab72c8adb158b990c8eea1ec09010964eeb7f02847cc1bce3ea1b98ac48314a056fdcd30c6043028786d86da068f9bab6cca9cbca2760122c9b9aad9bab584520ad5b5b9994fb40c4ec1df036c4327e7749d6d1d68185ba028f84ec3ed0322515016d604fb2b51503eca7b2656862a229398ee8843e4798e03cadfae6087ae6749a6c8b72028ada4d805691305ada6aa1ec0a2a0896042bce91d60eb27c186519d20b853d0f3065b86443a4af21c113058ef605154e43ca8786e5dd5b43267d8b58b5b2629e7da1e1e53ec75a06ef83adf70dca3e0fb56dd1132847d0f7de295b5937340af73453dd164c1b964cfb064ddf3550f6051514f0c57443749d4452769d75 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet3 : Impossible (0x1000000000000000000000000000000008000000000000400000000010404000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f37c5e7787ccf0799e0f33c1e6783ccf4799e0f33c0) :=
  (replay 8 7 12 0x47d2731c1d27352711f08fab606198eadb9a47a026a856c63a4eba836d1f03bec0ab69395a02894606d8ea27d031914cc444445278745acc18cd816c160289b63a88f9aaf3a065798e3cb4a352091030a0644a1e048ba2c990373464c7d56b02290b56d735817441d164c6140cc756c063354ad05698e06331caf404224112579463080ada4e48b261e52b43d1f560c57c57d5b0af8afab65691207dadac9b9a118ada288790ad0f57369cd53a51f5d539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet4 : Impossible (0x1000000000000000000000000000000008000000000000400000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f37c5e7787ccf07d9e0f33c1e6783ccf4799e0f33c0) :=
  (replay 9 10 16 0x2e6dc93a1ab794c15d40c24483263557577479044575776410818d37345acfa8d28d5744af015e404451e4c515a7586a87342d0ad144750c19ce0c88f39f6e8be6e686a8815a7306adae65788ab260568f2758dcbca3721916e451c8a9a6d39aa1ce0ad1e4db0939a644ba2ba98f0ea721115d43263be93aeb208644d503a2b9b4ac8c32445395647943a23ca994276e8c0aada2adc834eb6942ac840ac8a2a21e3a23ca1010f2c0a3db723191e34caf0dc80af53d936e5e52b43cac881a657bcad39aa15a0c98d52b5b9225d131d754e4910144ad1aaba86946a98a3088149494215a6381d21e8752840d55b5dd02bd132062887a56a1e8a81f6568a20453146100a17cdb9815cd040a0ea57a26b694205101ac632bcc35b4044d0f6e4512bc3d2b5dd45428d45428e75ada5081a664dcd34a99a021d61334042d01e5b94540a210140c31c40d152dd5f15b0795b4c318cd53ec5d40a2dc81e84cc89145f7454e72b49d90415a2da61a2a22a0431ec21e40a5b4fb145152b4c7035693abedc823e7491e2743a43c86e4e93ec05a3ca1e8ab3604ebca2d66e593404049d5b2ddb93ec44d6d09993a80912e881017dc6322a568f29dd5b40774284af7dd7510f454c35b424e23e1b94551343c57c2ff19a027d8c656bbe04cc871391e58ccb718cad0a3a2a21e0451e5154e56d5cda7354916041824f856a720f21835fcc131449c49c451d122227d8743a2445e71f560da71f56051f31d750d287586c2440f9a26c09a6509d61d234e0d2c1b20ae61cd7cc0adb4ec9b72f29f61617946e4905a56fce72b451455a9 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet5 : Impossible (0x1000000000000000000000000000000008000000004000000010000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f77c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 10 11 0xc188f09d9aac090c83555f5fc1d210f2b421e569cd0ad3ed031d2a3b02b0a2a0791822a8628628f2d28ee8225a56e41de56c328a8568748518c1316050629bad2c8206e5277cda50c506306356caf352322c99d61b94544825182024798a0c18d626960c793147530431489694c787539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet6 : Impossible (0x1000000000000000000000000000000008000000004000000000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f77c5f7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 19 0x8f073c9d8d215b23cc1848a7720a4eba85d43540a1244d2b4e74a76aca2a2d63260f2a02dc95a3268f9a95d439a306dc8c18c98c187da02229d2f3aea454870af9df2b319b4a1ba09b304304eb3144dc8140d247e59060a226a55908c4c1a3eadc523ab4a112112168314fb21d40a4fac090e0af4043744048940c31511060e0b874815f55ac2f1d4302694404696e460da91140eb69c04895a7dae6a7a7613e8f23ba181244fb036c5cc0bcdb3eda7244c3114ad0fb0fb3062998aa3818334a86e1d1d54740d1f5d40779ce4495a8a98ee8839cad01ce2a8a247807d95ebab72288ea60821e288638e70608a23aa8e56a2ab083040c51d55f18361cc7047a0647c5cd4708098e1b6b9b727d857cf3a1e2880938c61791e34857c793560af1550f28c1592be206c8a0210351caca3e19151d111e4c7375a506e50126c1ab34db93140af1dd56c5103a4876acd36e48f0244c71a44d83756b04d88a3c98a3721474ec875f55ac8f744112322ad8aa27d86410f6e451043cad0911842d11110c5518c9f50e856843c56d3b154e918c7986c1f661dab0219f6a381dd3ed0f6ac3ec3ec2b51d4f60409b19131d0134c0743145343c4503ca220ef4049116b20208728cfb43c37e8184ed9134c51ddd043cfb51c3be80ab66e98e17b4e09140628813b31c2f69c64451dd1144fb1011d26e8308e90244ad77464412256ba27d8308e9374510fa9ba32605ccaf31cdd695a710ea7628e81ba23cc3608a0afb4eee828e2a95a818a208a0d39223ba18e64cdb0bcad144fb060e65744749bac0a3eba8244e90790c70553a5032251535539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet7 : Impossible (0x1000000000000000000000000000000008000000000000000000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf479de4f77c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 16 0x2b25fd611a92b5068568605295841d287ab2e683ba749cd0eb39e0604911a5a73a473445487a9e9da22ac8dc86e48fbca6a8dc80f29b66eb4f0c9aa080ab61a4865b9795d1a74432ac8564d519334a2c27390cab28fbca2c2432ac85ccdfab2f280c3bbeadad7468758639bad283ed010ad0ad58482cb09ce2036fd0347c27656a2af2ba34e9861aa0c747c1ba6aa230d85ade503498a69b72fa83a26ab723020744ad1451f01468a2b0b268f83ec610894ec45445422ad39f6318a243bca74b72ad847d73069ae6c980819d2f29aaaf8604e95cc87375dd0c9b7213b5cd5916b27616b40451c6ea3e455a756c64ddd0289f61472b5155840e9605dd114b02dc8dc8819dd875d10dc8dcc32f285ad01ab617377cf29dd875d169c2763761d0afa4e744326939ba0e98fd3b6fc0e89f705c3a14749c6e877ce94ec99c1f6e8c3ad39b70c8326f2b4e1a71bb0eba315a3e2c21f6d2a2a6a869856a2afa80b5b724795ef2810124475ab719b023722021f6644911d70eba23a208091e488eb56c1de8081f677a02488eb875a71a90808eec66c08c880a37e6e815b23c91795a73546e42d63ca80da74055b0f285adb94055b3bb0eba2638404c0abe1a928e808745730c3ae6a38f63761d06a5930d51e5b91ba74a3e056cfb51cad0fb6951530dcd4e575 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet8 : Impossible (0x1000000000000000000000000000004008000000000000400000000010004002000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 8 18 0x694d531c644d3056a26445271275d401224e91e9389398e3dc3a0b5a2694ada10351c2024789d1e416d23d130c08b6ae64793a4893e13a089a524ec9d5b451c488302a398a2456d03da8e18a4f89389106054749d6d23c9d40c18124421c5d4144db23d6d0604d543a48825224466d4744c2061446336c8f5b4152742020863c91e244302565d1095e0b8cc1ab05a517e59b17520d1012dc2025b8918cc6a41d2949b6b6b02c9c56129404488d29758741d294adad38aa63912a283be4a20915cd1360593051d1340494b22df81aac8851408fa26508c21e9aa1df1dd206999ab14b02b9b361732028985d4d528c302114d50ba9423098e080a52226118a264dd7343c21e146bca87866d13775df5cc6fc99ab7208b9863874ae68987a6ab0218e17351c03c93e81a8e8788c5a70149aa4498e89aea69879449e0b09ba1e0c8a4ead93744cd3069a02015e3ba8e809a68987ac0840441af2a062aa8a2b60b9bbe74a3e0744605df35430263ab6a39a680aea48c660355a55cd9108f95f64c23e23efb8e8ad657d9336cc8aeb0e8694d511f6ac48851cc50db19b1b6a388092289a8a10131419151cfa8322a3ae629a26ba81275d5133549134c1a46fc49da713eba840445022a2607dc8f66d732eaa38514206438898c4a136c610224db14740c87145102c1ad38808c9834ef2a2651d9b8c56b1010809b66aa06508115130cdae65d5470898a2828e8190f1891e509b6308aa5781e5290808c60c21470c0a8e80c16ba8a66a8ba82d616b5d4d579c5ac5ad7564ddf14c23e5ac08f9b6318aa17aea81c825185d51f06056b44c51c8190e809228780afbbe749126a864d751d415f1448920d02d2bc05a322e8b0205085210140c2d224db5d4750226c0a02a288a3c85158110f4041d16fc34a3a8355a58a4514e966d8151c0ea4882ea3559369c205774696296059b284db184c75b539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet9 : Impossible (0x1000000000000000000000000000004008000000000000400000000010000006000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47d9e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 12 0x522522b43ac2bc36c699429c8ea0455841d4517741d044d450d31dd13c1b95d45d5a75b6298c539043ca14e428a7db521450c0a2a2893e3b91228a142ac88aac20e9604074b0257a8ab0bba0e8c21aa1a728cdb0290517751511505d428cdb5b539056b0228bba16810c790ad1917e5151610898db43c3a40d6a3a1e5785082850f454a3605dd074550288f20a33ec7b02f02896e5691e0808c2087a763085a5090e11511510e518348938348c2519a62893e24e0af7e5150a303c9d6a7b022662b410f4047914cdb1149d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet10 : Impossible (0x1000000000000000000000000000004008000000000000400000000010000402000000000000040000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47d9e4f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 18 0x129404d32241362b818e6d9121784a475115093aea69a9e229420c740427249ca10bc27228a4788624e40c53c3a51f23c2f09d3062528f89c845306a2674d5b04f1150114c0a64f83d8ee4480ba9a68091e448a29392842951c44c10e29c1627210f44d010252638c22993e7d8c0880aea302202ba88a698308750478c243a3a85e14557c772bc34c50806309f31d1343ca114c05123cd310f2842f2241ab6e575043ca1515291754e42936c2d0a3a2a09160c1a747cdb13ab689c93e0db5b40b440cdb2c2898f2878808c081e85d5d11a41551c2244e50110f1228a9b60c72849f0c704555b31c8908a98e0f81228187a1d41702455b64443a8a822a644636049d794202372e8b02112245395d42f144fb2b44e447c136508d357c322ad874902a656e41d26995eafc66c08405810405034ec604d34320939a64dcb250ab219121c1f72c8bac523225b60d44c2193ee590b6a73148c896d8348f09cc521758a5d10e93a3188774e99648146956d0ad9a56443a6291390adc0ac98224b69d2eeb369469d83441a8c65711499b83513010d5b7943a5937766560547023e9cbba0ef028245751454a61d053c308ee28ce905b8c893a4895a1e9f604e49144c44a021391dc449d2698c1889991043a2705ada2da02eafbc9eb6b26a78d5810efbadaadb360605ab5b59b51c372c08938b6c569ca763362da19b14540cc71845327cfb1750adb0216d69d754e4d3205029e318a3605330699d222a02ac84e84042d11e30827269a023b82721918344a47ce0b6e4455b5130d310f23e02914db9115011d4af284db07410f16e0910f5934e5910462509b60a2ba21ea029c8448794fb05e0ada2a44c62d389c8455d101d34c31d03127049de72448f0bc89285915d405 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet11 : Impossible (0x1000000000000000000000000000004008000000000000400000000010000402000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47d9e4f33c1e6783ccf4799e0f33c0) :=
  (replay 9 9 15 0x5cd5b31cdb09c8139244db6e61d31c1d24787a3d9f610f04493a0f8a63c841a289f609f2748f1d20a60f21ab7941e5751442ea1d451774fb2b417501849f23c2903091e168863c86d8ba88ab027d82ea7d87531cd31448940c1d243c3a4d323caf06042d066d81564605751ec0db1ec3d3a46102722998e3a93602250313905d53947d5f24475094ada21e252af98e439b61913ec3227757366c22666ce905313719abe5b8c608f031a261398a4af018c431e4291d45643bc4e6291d4615b4404336438c08ae2d627a8e2da1010c78ace908093a34e10e8085ab6cd26d9f69d80c21485d4610778c21de609b60b6b4e80820244adaa2922168ea28e1d43d27c6e422a0e93a28e1d293aea3721933ca80b4e10351c18445454206898202a38c27485d61d045575184e953c3d4e4d328410121c41af287963336c228f61133a417547d39965dd1750f2ada0f54527ca10808c082dd9336d390225814e4a31840404e931d934e43a5910dca2a0b598e6d83cb0cb4e19331cdb645398749101bf16b7445164d3931c1d21810eeb026da725098e3083e06904a4318ea6d83a509822024541229c8b586390309c98e12281886289120808ae4888a168f27d803723ac3a5ad9356cc704883aa3a0249c09ca06a38c20dc8c25088a8a81069812ea2295e9c9d214724425249d1322ac0880aea5085d4a10143d34c77 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet12 : Impossible (0x1000000000000000000000000000004008000000000000400000000010000002000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47dde4f33c1e6783ccf0799e0f33c0) :=
  (replay 6 7 11 0xd344c478a1007acd9d2a3814c13a168d60873ac8f36d0f1b90445bf64c1ac4487a58428e63a527482748085a03b87b404890f44a43ca94b021d17e4244e920d15b5d416d16d7451f64d39874c7144db3ecad (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet13 : Impossible (0x1000000000000000000000000000004008000000000000400000000030002000000000000000010000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf4799e2f33c1e6783ccf0799e0f33c0) :=
  (replay 7 8 12 0xd511f49c0aa0c71dd818153906451320d49c74447d6d4e59304a2fc84fa4fafbc62e8b7302b2228e30623ecdb260448c534db93f2afbcac0a2a21927c3bac9ada1dd27424f0f993814089122d5a062bc6e40dd4e6171b983437318a52cdb26f2b02a28147644ad05ad13406294e4514f9b520b5c9e6460560449c30293a8ae989c8d4847d398a4c71270c9a0213979c5cc64d397dcd531da70d518149d455b575 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet14 : Impossible (0x1000000000000000000000000000004008000000000000400000000030002400000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf4799e2f33c1e6783ccf1799e0f33c0) :=
  (replay 9 9 15 0x514a10404a114c9d1e42240ee318f21686e57501e93e1d17e5470cda663f2a396e08a4ec1149dba256b022ea0f2b4e514a11142022dd131821e8645751910c88eb349421810809423b83a0645a7404a11131a63b87a5ba8e3261e44495a9c9220c60c21e80f451c938a6569ba09f49c02446356c1848953c1d44c40cdd032306b4e19169e2b07966c14566c57c206b9a8f19b0299a260612660a2b02cda8e9ca4e40a34a9c84ea8a948206ad8ba85b5918ac40c77ddd66d134e434cb98515471455cce94a4dd9a4a104dd5b0779a6afba21814561298a5d19a4a107492240a40ac8881913114a061912dd1314d5f7443021814e4910bac52e8cd250a8e1910ad5b42d13bc0a0d28a6a39738ac4e44a4ad840e5751c6102b5dd40dd166c4042b42d6e5810b6a72322ba8c090101a663a7218ea2a26948568af856ada94882d811297454749e69286310c8ada0c88a62b4b9c56064c2d4a55f6e45cc081c172b8efccef2ab64663f34da8ecdb03068ee438452e8b261d1694142c9aeab6805a4fb4a9481223a693b72ba8dc8432d39d1814910790509464388a850aea48a1e9cb220e92ea645b909055f6e62b0a3127bbe95ca2c9bc5214587df96ac089ae7029d240a2b610334e6515b21740a43b27188ad869bee48333a29835e57742da748698f216d3a434c798340f285a4f86389c9a615a3c90f18a52dcb3623e1e447ca10dc8c8880b7244a2931c29e8096e4884e84895a2025b8938938a2a53349420cdb7225281a4e4dc2b44043d4547721dd160455 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet15 : Impossible (0x1000000000000000000000000000004008000000000000400000000030002000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf479de2f33c1e6783ccf1799e0f33c0) :=
  (replay 8 8 13 0x8ccb685685082856d050a529385a9c98a0f20890f4ad0a282b605604056c632dc2d10c314451dc791a50611d16443a2c08aafc87a4ea2a1a55b415a8ab223a83569cb020c5605370515395d42529c869821cc71451ac452841e415a2995e88ada0c88c8993795395b60d69c41a1126395a0308125080741332dc7b2749b07721c793142da8784d98a28e47d750245130455b5391d4dd7441451454e451409314a10b715a0c883a09996e3d93a4d815443c2b16d0be690b71dc87314796e501 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet16 : Impossible (0x1000000000000000000000000000004008000000000000400000000030000000080000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47b9e2f33c1e6783ccf0799e0f33c0) :=
  (replay 8 9 14 0x13917f49c29e2260522a48866d732720dca027498a18e1d256829ecdb7262856ab68a8c88e88275b92318cd9195c7446fc1a56fe6913b19b2231808fbe6515135cce90a2ae609394557ce915447c27591057d3928ab99d319b7ecd86e84a55b1391bf154dd306f285cd131b9029e16a0306b7e4f9d2b58815d11290cd93a8194f1069068aaad9ba89811e795398140245ab9a5134e54529e7487e4314fcb3706853cb9abe66c66c40cd37ddd164547355810454b58ef795810c0a5203366a93a56b02a385688ab0222ad48f28983cb0cb4e3ba2221424e86aa0656b0222a28a28b5274ac21731d10dfc16c0a8e18c2194054f1b96056b4e4272ad81baadb026454749d75 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet17 : Impossible (0x1000000000000000000000000000004008000000000000400000000030000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf47b9e2fb3c1e6783ccf0799e0f33c0) :=
  (replay 9 11 15 0x27262c0ac089caea093a263b811e9398e818a203156d1e55b10126e89a7617556c0c55b4b0829a72ad84dd3910f1df043e0d154dd0d3225390b50144c9f044de70c18ea518604910baa9e0a215912322f382982d1e41ba2c230605681ab6938ee518f60d206913c790e903cb026a8745270d5b22b6aea2886982ea6e86956d2703555b19198c8f0699aa2ea2a9ba8994614501545344d0123c1d427226c2d14cd509985a454ad2849f00ad733a4122c09e70894a43d2b6106b0241a5d5df3546904a49d1a427c790e8a2a488c0857de53568a93286ad915b5751450303a9ba05505a1843db026a82b55b03aa2a8781df3550356d2709dbce08f40d5b44c7704529cba2c084e59b8342ea448aa3494609c8ea14549c8f13b15b18160c6059166cd504e4753740862a86e991306299aa56a0607744fb02efc3e18357c6463179ce92848731c07543ca30eb00b55f1441dc47c9b28cc71ec1d26981d4611a42d6c083bb062ea26c31c1440c229ab644814cd31ed130b45527c4e4c18c1abe14618157d911454edb900b4c728a8a8dc8b087589ba76ad946878ee09ca2613966ca360466e0d1a487315470af9473eeba84e8404c707701c791bf13c5117519103748f275751442b04ea2a0ba98e6e8ea1e88a86e8374756ac51ceb1331470ad4cd7311560d0131c144c521d11 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet18 : Impossible (0x1000000000000000000000000000004008000000000000400200000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787cef4799e2f33c1e6783ccf0799e0f33c0) :=
  (replay 7 8 11 0x2862b3ad450e7c323f28ab4ab08155a51f91f7074631052fbab6bf86949d5cd15644314336a783ac5698e15a628d65084f82441eb3615a15a6ab4a12760c9f0c5644c73740c71140b43ac66a2826e75bba8a827c879aa0ada1e6a89d9466d882cb70a153c21c9446fd932dc3749f8cc04dc0a6a9428a98e2ab560a793a2722294211e0894e4a12dc3371989d31416e2021b6628ee445b90808c56e59135216e0c51dca37e51534d81 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet19 : Impossible (0x1000000000000000000000000000004008000000000000c00000000010000000000000000000000400000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c7e7787cef4799e2f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 15 0x3ac2da6da4e8988a83d810b8d5c1718cd23a94203c95e3d9aab6a268785d547159644142ad857a8e20262815ea394203093622626c55284c51d4db093849d5f36cd52dcd30eb0eb82c315370c0cca1d631d4707b064cc736c870b5b269d8c89d30638d5a0d21cdb64e0b064410e6db26639423cada8786059b036e69226c8abe74c8fc9380f295e50827487314db5b50f1bf3be0e96fc605df14710f994fa905bbe28e7d46addf9ae3f44cc764cd3075875a4e89844c1de57a8e3d887022a7490e40a5853b051431c5307d3901b6438d657a5305a26021cdb31ca11e56d43c24e2be638b682d66aba2c0a1e18a18a8081d121e89a02ba8dc810f4a50131c53604d50559306d98e0356bab4ec99b6564e9644d398c4313b1d619b0c993b51c87284c705b9a6608ad0878d32bc44c0ea29a1e05addf56c18136cc74a5130afa1e779a6508a286457543c4a4d383a0db036cb5a726382756d43cd32850113b23e1452ea8095e2be3360245936ad9b2bcdb050a3e5b83a74813b4049d021e6d95e6980a509de0b6887a02122899b613a9d942568ee21e1b602745344cdb43c17536d6d4eca10488488ee7488088a91fb562185d4db01707514e0b0173bc023db921d0f36d0156ca134c5535463 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet20 : Impossible (0x1000000000000000000000000000004008000000000000c00000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c7e7787cef4799e2f33c1e6783ccf07d9e0f33c0) :=
  (replay 9 9 16 0x1751d628e284c703d0b5b02ac856c8708988985d43d7ce6993d7336c2317957504e56b115ad6dcbea08f19b1b643836d6d1dc2b64d8110c23c142899a6034e1d64d39047da736ce95d4b70790809a64881e434c913a48f00e92de317957503ba261e539e6d96b11328a3bafa9d2b9803369c9a6fbc62eea2613a20247810e10e6391e6d86d8862a85e01ab515e566cdb5b47764d81284af35409b1e50f04f02aa72349a60f228a0db5b50f28474c4e448a6a9b6c989c9591a4d3115036d933bc0c75acd39a61b62d68794289ab731886027cc744c27c13e698a2a383544313909c98e4d93e6db268198a0749aa4e81540e8ba85d4610db6a42f2756d43c7745d4eecb21812744f95a1d616e1d66387918c0d5604eb66d1505698e051d275142d67484163aa3e6d98e0fcb218e0753146b1e56d0cd98e0c60550ba93a1b966ddd2bcd509f09d1d64046b314db0ad1112d681864c44c326cd95eee889823eeeaea3a93e6a84e4610d58864046b314db31d6d43ca106105bb2628e6382a2b26083089109d04a4c7404488ee5786d88092213a2ea252638809223b95eaf849d750baabe06060d82cdb64c57c1a75d55f2bd470b401ea72b9b2624e4e8252579b658466c6d9133a5dd074a10b0816912b685b46385216e448ba84e95e2062dc8951d0109393a142069e1b40d47274af0c993a091275f318174c1d3a48f35421c7945d49d5b444c11e509b67581842d22a27209d5b50f4a41f766d9109f16b206a38304a11033a4db64d2731cc534c53 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet21 : Impossible (0x1000000000000000000000000000004008000000000000400000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4fb3c7e7787cef4799e2f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 14 0xadb369395e0949429c8ea63836c14766cdb31d45127274b70691751545b87795f15e0cd9a65782745504ea265b9126e8ee02b6579d60274772bd5b49d0f3bc18c4f83755b13a2b6ba8a293e5b89c8ba93a0b6a8a878ad8a3919ab6b6a5205cc34df710d474e4454044a4129374fa90696d43d39404532bd132840c693913048a722264ec6303d27ca105d44e44e57531cd344c24ead80d343d2916149de564c49d75014b717516d03be87a2669a021750baa1eada8e48a725791e6a80db5b55b4e481827c285595140745a5604453753944cc5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet22 : Impossible (0x1000000000000000000000000000004008000000004000000000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f73c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 12 16 0x1b65683365098a6ea720ad0ad0cd84a4a18742ab4a6e9869c91222a19115f372f9a727da2204fa154c5375d14e4375451141424e81131ed9b51c28e15e639a629863857c276af98ea39a643869c864ef26e4443f28795a1457e4c1274c34543529c89ca520e88ea9c8488f28a11ec74a8a0808c895e9c91e10f1150c975175274a30e904e4897954713aa298a619bafa828811e509b61d21429c85a1e8a392096109f36c289121f64440f2122289f66d95a0f2b4e6a5451a940ac093a8a84e494911074a8a272ba9b62882a82a9d213a03dbca578949d22a9b62291451458131411f0bc14523ed589c9b6af85a28aea619baee858494a8a18a34e15e629461a52bd2905d5dd28410f51c6100bda511479314fb0871d10891dd1d575184016906a4e4498e30228e6d8d3a26ba8ea145284451e456441a5088f82850343dab28c3020a39d2d39228981f6c0a8e1472be80a06023e519126da061427d85e87aea20218a58407b51cc540caf5145530d3907e4791474a51506e8b5914914abea3c1604322916b61c24ea390e2898644aea1ab0afb266d816b64cdb31c693ec4047d8298520514042d031dd161d130e990351c30ea3a266d90e08885a87a2a1bad28f20bab2206446457530ca303d98657a1ec0a8e1016946e46e5a70062b0314cca519f6081a3e619bae8aea6d8aa9c95a2ea34a0ea9b9594541863a5012514ec2d6dfb7215f1f64ec75585451450905815ac6056151c7e4302d2c521812b56136d29274d5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet23 : Impossible (0x1000000000000000000000000000004008000000000000000000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf479de4f73c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 17 0x99888a7650ab22230693a1a9604354354fb34a2c23ba7d9b69c86a43ecdb604ac93a1aa0d52753b051d6174c302a3bba10f0ada0644a8e0f29593555f4047743baa38ac9dd875a744cc30e881613cadfa2647c75145dd047a8e3022255b14709144c3155f09187457c62ba60888db4edd10568c0a8e93abeee9f615915979dbf2c228e28e89959024456de58a44068791293869c915655f023ed58e889b36d8157ddd8cc3223229395f40464c1b6c9ab604fb2bb26adc530c87490e63844da70488d202264792234b266dba230c3a619aa17a726eaea0baa02448d495f26656413e44858480aea129355a5286313a41b61b689a7208949cc702c21698a449010c09292243bac0894b4a50c627495e04ecc304e5a730d752bd270c09aa09ba4e2023ba81c6661a722a9220e7a667756115914777575026e6db72c08c09ba48864c51d7502a9b608630829e80b021293ec4a443184b72249d9423ba0fb01510e0b09b67d93b354a131c5acb087752704a4c7356315ccb7224dd0309ba2023c98a74830ea38ac8b9abed2ac20629d228e64de56e40809d2c9a8e01d0aa6a91250836cd503d0c9bba0e9d21aa1dd51d61794fb6051527545 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet24 : Impossible (0x1000000000000000000000040000000008000000020000400000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67c3dcf4799e4f33c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 8 14 0x758fb050a8e14234a6d9f66387d847d7509105bb3623ef39427d823ebaa9e11f11f30cdb0a1087a9e8f96e7d8aa29e9b826e9c9a613915b66cdb0874a164d7553c27218134cc336c4a4774225754e4b73ed133a4d50a28a29b622a22a6dab2808ee847c6e4e964d7504f8619b68a8baa0220214534a74b02899f60e98a06fd4760451c911750cd9b67d8514db0f216b36d751372ea69a2663a720b6b365d5470f298610114557c30274a6e44a26b586051f18118147c890354eebca2a823ed3a266941eaea2ea336115d3ac08244d566d470a282312851334cd5604147515a75d4db3a41d4e4fb43cdd (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet25 : Impossible (0x1000000000000000000000040000000008000000020000400000000010000000000000002000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67c3dcf4799e4f33c5e7787ccf4799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 9 14 0x1d230211209d8ac573a4d52195b422a1157dc514041445141b68085222a1154cd591147908a88a8a28093a0e98a0d50fb454791a5022b364ec08a74a26eec8218e36d0c83c9153156d0e91b6057bca0b7605dd18cd5244ad026c0d26a9f63c96e15913344c5d5dd60c5d45d5455b4c303496e16ecd8c52ea0809aa1ea7269813615a660ea0ea278a288fa8e0e847c2ea34986288560d543c1861aa8f83a3187a4882ea115010889362221484507c5d41d10c08a7489e3c98e6e83a83aa721452bc1f68a9121451830ad331a49d04544f0698a7a222190e2da1e8568c51447504e5a560c1d10d5285395d5931a4c11150dd0a363399c1459a6338c5930a29b628a5083ec4e4db354dd77581087851cdd04495a5ba269c82b26a8c61125ba3eba89c9450644fb275155b4911dc1d415a4dc7513c2723482b84884886e9461825689e3a8a23b84e4690c703743749db260e95e3a8f229830c910ada1e1755acfb34c112063b261a6f3a66d39d2278b69110c0a5227862830c1dca343cd54e4ad051c6b1449d139091089828bcac9c66c0864539099c663eaeeb02ac82022022783e6e8252374ad39c790372eea72f388a822a74922a285696d304c31394b222a2727dd3a0e9245450ad2da6088a28a8e0e8860a31d43c83c98204e982b6a2a18a06a95a112699ba808074793045b437260a8e4451510c3746286a91200e80ea8e6286a9152b50105683a608f227852089133272218d2133274c10618e72b428e5684e9aa74851cad5b426e9c89ba1e3224b213a11e6ad1ac0a6616e1a636d6d1dd09d51c6041ab068c08274d58340736c3baba84ebcaa3be6749f66e83a2d611420d644e93ec1865686041224e9b6191274b73ec13a6a9a67483a1f630410cb22749f656ada0db2d60a2779860891469c96e09d354d3133099a1e17543cd3244c7374170f455 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet26 : Impossible (0x1000000000000000000000040000000008000000020000400000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67c3dcf4799e4f33c5e7787ccf4799e0f33c1e67a3cdf0799e0f33c0) :=
  (replay 9 9 15 0x158f214f315931a5053c3743cb267498e094c1664ddd09489b8dd7ccc9bba1593ac0a661452445142da16e6aa8ac087a094b56638374404e931d9304785b9aac0975244514c113d0f17514f0d547c5d4c131c1298a4fb37e05b593244c700e9d6d5848746c626e4d386469cdc8a2848b72ee86e8774db4a56d8ac9f421e6982b50f0444d30d31e60b77cc7a34155b90c70d52451f7465700511d47944c609291130c53ac7440c569ce9604303348315813a5135d4d52b40e8aeac983154f091644c1a270e81d6a28354d31542889160418a748a7aeac9bba0ea8e9c85688a94218a0eb454ad1440c65687a12216d404791541aa3c83c9420db1d415a15a159b68784549d34c5106993e0d508f9aa3185e6d8aa0f83369c96e19109d3a4d536c35421e4398a698ee0c50742da8795a06e41d1450f0c534c55018c8734c2da878d336c21c18c9b0749aa6d8aa0f84558107a1752da8795a0d35d401a66ab268998e9cb2206db722ea122c0a8e74bba14543c69c5b54745443dd12741d1dc4500f4c727c1834a44e44f31418aa7aea5b828ad3a022b60ea6095a11f4e4272ba856d135150f374db3ec18a0dd29e6a98e06ab7ea386a9221453742dcd50489aa6998e89a72145244514515810f4314314ad0d505156d404631451e4dd06956d7940db5b5f76443544dd831375b51f04a5470ad094a8e6e87ab586e9f729e9ba262aa728782756d0c53a444c2b4e9089a524e434c55047ce95b4e7932bca0d31ac5507c44c1d6508639a6298eea7a8e11314443cef0adb4e6e49d36d1530caf (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet27 : Impossible (0x1000000000000000000000040000000008000000000000400000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67c3dcf47b9e4f33c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 16 0x16d745930c9c52146ba2c9be6f388fdf30515818362b16d16d4faa3ba2181115aea14744d8169ce977434ef98c88c8b36302dcc5616d2bc5b53ea8ee886044a5a73a5dd1ec66c5d5b91b913b372578f9a8ee8c9e1f35ac6ad9104e42885a6288fe1d354069ab6d383baadb7327c572b8644dcc561dd69c1913155b5b63f90d9379df70dcb02e98c0851443a1a7794e94e4fb10ea7210131c4e5453a55f64c7dc0354fb2b4917dda76457506d8d3aea508795f76456d1dc3223bac0aea0a2c6228a4dcadbba455811811d16446e41816e513774a15d5e50ba9421f3314454e91d11390835a7794e9315f76456d15460c2dafa862c3216d9f42b2a78315e501b687b26ad95adcbba8a89f5470999ba1f7776190dd06e87b0ca8e074a4eaf80513542d64c4556d0517e55b2b4db275811a50224ad45428a28a3b9b64eb0352ac21115b41374cd5909ca2a03c98a9ca9eb6b22219028e945149d27da72eeab61e5354750e90a28af8cc3ca9c81a6f29d27dbbaad8515e55b6311f306eab30c8af80dd3156b87c5ad833a56d7d409d57cfb028e9cb3734c62127274c51110ad3e609d30d1105691531cc553d6d644336ad888ada48215b4cc8352283ed272bcad275f9695810c999153c432c89f61ab64cb68af8fb64416ba356d1ab644eeb7ef289a4c30fb314404d50c8a761910874898fd1356cfb37403761d0a46049d64d275add15d5df (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet28 : Impossible (0x1000000000000000000000040000000008000000000000000000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e67c3dcf4799e4f73c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 8 10 14 0xa3ac21b9585130244892e631430e584c521d3915b1753528cd0f0e91e516ec9843cadc62272326af83543ecaf43c57c43d9356e318cd738354537415a061e1d0a1184c7694dd4e44542411914633ebe69c9f688815a8090eb9e3530da721396946eab22280c24798e2744ec3a5470142a398e698a62b22760e8b4e63a8e6990e1d62243a24a43a263b0e7395a2220eb584ad088a7660888a6e4e9868a8404d4a72139139514c74a414521f3bd36122a7306cd222220d47c2c29caea18e2523d8e9514db11103a8454e4565370a298e749b6c384a4515616044a425287ac22695144de4373d395ae8d30cdd7d40c547c34ce93a28a80f6898899b67585684e89b8618604c753c9d51c45454a1061d751755ccd48a209d44c1d2d3894a1e6d8a36190ea28a1d4fb31415f18777c2d1457530cdd7756d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet29 : Impossible (0x1000000000000000000000000000000008000000000000000000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf079de0f33c5e67c3dcf4799e4f33c5e7787ccf4799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 16 0x2b600baa1e9cb26adb02afa8a3ea2ea1d140c34bca12736db93541473561958402a912d38089604d569d7351c7747747b09135411f36c8c4faad62a830e5ce19794eec5251ba2050a8eee8ee9ba1ea72b687d821936de56056117503ee197941bab6beac0bbe0916043030cc6642e7d40baadac0bbe302b0c3293a1e1f52b2ee83155906d841681975284794690afaea47a8eb6b030ca26074837e61ae66e9126a86e8375df0b437428a0e8aa3c879c0758c7355f736c2eac0a8eeec620336a3a26eea9eef85b42f18105b45569e315ccdd284c54e4604e884e51f13af28c09d1028aba9b70ebca628133275810075d131419331d75081986449aa9ca3e18115f1cf0d2a72ba936628a786d8d5bce6189cc3ab6bea0d2a72ba8a750f0994356196054710f53d1f5b5e544ddf01b6bfa26f98c08d596b14f23eba98a0555ac306a385794f36e1d15910f53d1f5b5f55cd0153443c266faae62da8885649d0879d2374604405b95b4d551410f79469487ae6a6b221e57441aa0c7694569ba61bea16d18e6a82ea6382ea8f8698ef0ea266a8ad93315a6e936056936f9843cad15b2662b4dd7d5735341ba6a831da51e53ec5d56b063b4a0a3bca6a9f615ab5ae6a698a2ea0c544d870a10551d42ea23e899864dab618a43a6d98106a987315755cddd4e445 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet30 : Impossible (0x1000000000000000000000000000000000000000040000000000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 16 0xaf85184496aee8d30eea8e0629b69ca023be61ce7b5237249c51d6d16d077cb55b48913330662880880adae7a721612851569ced02d6b9b4ec0811f69d9357cd5844e652761aaaf830ef2a8e15b2bd5f4062916b28e61c452b08f2920beab6b4ec0a726e82db188604b5145e50e91e51e51cd6060b995ab02022dd0f28c64c16d605a7074ada0e93ec449aaf9b5615b585472d4ed6e40a3a4eef8c0a8a1cd0fb5154723c2027d8735811930c99f343c73573069dcd404fb4e5472d4890a389396d2bd930b08ea8a9427688658106fc734c39121f55b5a703ed6d6046a8d2a396a9c9bae890e044df557c1f95ccd551d6d07e5475cc404879d209f3a44cc11336c879d2a3ac22b280a4e39e2b293880adae8b260fb0d382896ee6a26a38181744a169d594549d0c9a6614604f2bc0d3b9a479ba2a98a9c90e95f053caf00f2c32d398a89a02a2b26036ddd23ed3b260f9b4e4321f77cd455cc3567dd733eaefb261cf3eb0cb9af2c629c9420d5b720a7bcadc81e54e57317317353c4e61f5b5b97cddd1d307ccdb16b86d39266b983f2b9c1608fd189130c9dd5b66b16b2597cce5c36afbead384057315f49c43c998dfa8e3e64fa0b55ccdd10131d476add106a95f16b1f93eeafab69387ddb90a7b72fc8795ab8c4e95140a3a72899148795395cdb977429f05847c4cb22abeb6cd611f5cc2e6a2be6173865f986df569d936054d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet31 : Impossible (0x1000000000000000000000000004000000000001004000000000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf47d9e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 10 15 0xfac169c80f4b544c374374e9534024edfb36c99aa1a737e639d20dfb366a8e973d4527407d619354d33748a8454584b5a74374af0d52192241731edf509d30c793142be945209f97d420b34d396e43743750f0a2ad61455cd0f57c11534c34d396e453429ae8a724498b2c80ea62a7207d5274a56b02c250a524e95e6a96a898836310eea9e0a7cb2eea2afa8a280b56e54f57cfb6fce969c28a47850a523eae783555b2521aa4543ead390ca8a6e8f2d581866a9124ca3e72085ad390dd7cdab735011f31f616b0dd7354d6ace905aa5258407e49f30d15535cd13961d8366d470229354874e4b522a11508a98615e6291ea680949a6af83182a91e57a1e61c87057d2923ed38e7816a87a5269815410e9496a3150f05d9b51c29a948fc82254f5354549cd544c1a76fdb90a110110151c0f4a121dab0a11068fac869c99b10151c07a5794243a1e0404c75154d022539905f3028e6aa72d592086ad3964d4579e3103568360b515270dd06b0d343c10f3ecd51456e5470374af5143d21d39244e93b40b5beb3389483f2749daa78a28d50d50d543c872d55f04a5730f3abf05a1e0e5b9aa6afe638a3937051cd57750f22ac3b560f3bba4328a8a2ae718920920bf204a50157c890a69128a823e9c96a14fa3414f6ad3914f436a6abe2accb0cbea035451d292d4d379c22a16b3154d0b5c164a2df9d2a383541f61d2439db14bce2d6a29154e5f30449aa29e12753c1d25a886513224873b5dd0ed0e9044d3905aa9e748762abba1eb56dcb4e12cbbe0835cd4e5477760b118c320d549c2b6a693b20a8a3eae783147506fd273ec55073489315151370629f6137374628f69c84a4a11ba1f6519aa5ab56082e654e4b508c5393a47e4864d53151560c22a0af15451c87a52a291208751c4f834df335603b43d51dab82c897350166cdb (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet32 : Impossible (0x1000000000000000000000000000000000000001004000000000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e6fc3dcf47d9e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 7 8 12 0xdb4541f97d50114d3b41125783b4a127c809b6a283573a89c8faa6e61e45063a9a139534d53b51503eadcae6ee8768d48e7a72a6b26a284eaa2c82105a26dc9153ea1f54e45154d244894041392448c464c11fc3ecd90e21787cdb0fc98630e1f98acc366d4791641455f560ce9 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet33 : Impossible (0x1000000000000000000000000000000000000000004000000000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf57d9e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 6 8 11 0x9c822b21c7967d2d43e68f87a047857a3e4396a0f47d5cf66d3961c9444dcc39f945421d23d13161074bea2c23a2272744768b99ab5ac691e61d44d93515a9 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet34 : Impossible (0x1000000000000000000000000000000000000000000000000000000010000000000000000001000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf47dde4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 9 9 17 0x5fc7e47342d43bab9ca2a69390e6a9a0c539aa6ca2fcb26a2829ee68c508fb564a6652d4f28864fabee0e97cc0c9be680c1afc81a64dc73d83274336ef9831dd8c4c53a4965597d5cd01b964c9d00e9d228caf1f72592590cda26dc95e99c2f20857c0efc670c829e619ab28bef05ccad5bba41a16e3a486ce7b0720814f64c9d15e28e4ce179040e8ca305ccad5bbae6bca8a85acd50d50b9a8e1a75349d49cdd10f1010d544c0ec2b6449aa939ba6d8e6ab239a073d4d405cd5645840eeb9a449f67682025b9aa2b2416965ab1dd274c5535e5454372d586e66925273cd5c823ea1f553436c3ca899daa785cc3b8cc1b6a792bc6666c1b6a7a3364c9d90479416a629b604e5b90d50ed4d794ed07959b0b416a628794b53b43523ca1a723cdf95e1da726e8aa7387685cd390ee336addd0e982be99be62b2d582755974d135fc3ea9c84e40f46acb75341d224463069cf565731b93ea16a53417f3b55f044d5f26f22a8e0e826ea680b529edc9f99160d1b97d55f07501224534535f50dc96151c27453427c99a266d81d83552744ced57c1d044d7f1b90796acc557d0179593734e951581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet35 : Impossible (0x1000000000000000000000000004000000000001000000040000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 9 15 0x1a97d593034d9b35474b7e024e899b6a3a330e90749b6a3bcec9bba1013a42be0f457c5fc15f1ce178c6939b62290e76ad930d58a3c52b9893b268990e489d206e5e75cc372b990e8981d216e899ce0eb26173245bf8cddd0a100318aa48a4e89abe7485090101444c5080c689abe7480a172d473ec139224d3404050f43267742f315cd3b4056dbf66c4d22695655b355d17355f0939da24e2e64e9222e61da11322491051c8957cd502e676922749cec9c66ee9ba0b5b56d38d594721c1bafa869ddd1f503ecd369ddd0f54744c0ed0f5010b58b5cce26c511e451c8706ebea19b7741d6a786ead621ed28ee8c51dd1cf43caf66c3d51d1302524387b1885cd470a166c910769ba289b63d9218376430f4252168f21da51c09e13a2aa4edc81e50108a9ce0f207a5ad29406430ed28e09d0aa93b7328c62508336d39da34ea3817353da73b45cd474e411487ad3a8e17351c5ad0109d66d276e4913a44dc66c44ced23c374284895cc57c2b6939423ec09393a47a2680ad6043a4e226809121f557d9353c51c7d8a3a9e2522522527d8d38b9a8ea790eee869c44821e43a8e04890f51c5149c34ea393710d13744dd01a734d6b51d2902256b66c04a48f0ec7b1422e60e91b714b36488aa0158948790ed1323c5151d27275f73556d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet36 : Impossible (0x1000000000000000000000000000000000000001000000040000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f73c1e6fc3dcf4799e4f33c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 9 14 0xe78e88d5d1a93ada2e6089adadca4e7d5dd1f53ba3ba7383547b1dd39c69051afa9cf57c1f57e5471a5272745ac3f2e687e5f569d2710f39e2417d47d5dd49cd37441dd95d0f1f573c7d4fca661ab5b437f21bba15f73c372fa8a68e89bafcb56e6a4f15b261ce3eaee918b9a0fc9da74dab1010e793aaf86ad0129a02b3604d9d2af85355b2ea14d4e441aaf89645539c7d67531ce91f534a34ad3c66938a6975080a721a5834a698e748b99a51a569e3344cdd05355b73c0d274afe62c56ac8698535393143568082e6ada4e12906aa4e7691214d4e457d018cd9334c535157344a449cd50d5922013e69ad680ab66a9da2521da093ab6489426a9b6b6851a93ada28d44ddd053c0dd36d4d51cd35cc3ba1017d5a757c77451c202b6abefa9a693b26ba87e49a466c9d57d010769f61398350131469c5d47d4d3c66698d38ba8ee9a78ccd344cdd5640a39da93b722d71881ab5cdb949c905f52446281155cd4d44c356a6862a229b86281226da26535471b92da2261dd4e56d354ed49d93002243d91573275b903364ec82dcadafa82db2884a5939de2916d2517e6450b684eca3148dc9f99141f6df82dc891bf3b4d5694628aa129094c5234f20843b56359da1cd1cd6ac9119b1293f210f209ab1293f234f2085b4876ac6b3b4891543d8350120d14585868b36c9d77483428e0cdcd3459b64ebba89827c69314e73a5f3 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet37 : Impossible (0x1000000000000000000000000000000000000000000000040000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf5799e4f33c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 10 16 0x20d57ced3a4734355d12841a73b4e91cd2853915f09d050a263a93969d6104e48f44c3ba9cac21cd0531aae89421f551c748e69429c813344d5b1e5616959b5fc1da4481a4e912936ca10b6bba0ed6a451c7695e28ac23723728082be7d9ba44469050bca112dc8404ed51c0ed37469744870d4942a6aea3ba5b436c16d225011590d2289d21b602da9398644a021861a4513a4af6945ac4040d26eb56698998809dd51c1a5d121c35250a9aba8aa43a488534c5050a266e8405474545cce887354d039d33535731444cc226e8abe06e8d5ab299a9ab9b4ab08b08b583ea5082a02854d27c157cd7344c06a93a93a2602be1d986809aa114bca05cda78a439d138342be6383a28a02749da24e226226e89426db4ab682b6a38878a6a8eb99ba0b09b61016fd7373c51d111012220b093ae6888a9a879d299806eba2a3bbab0851e19173080abed5ab32c816b69ddf4046e80e69360ec368087350f0e939ed59ba4386a4a15353949d751e593 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet38 : Impossible (0x1000000000000000000000000000000000000000000000400000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f37c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 9 17 0xf44ca1292b60b0b445606fe8b2be670644ad2bd3385e410e90c52bc99c3153385e0d7cd811810b69f964c7e58153dcd1911590db0e998b06ada9c8fc94f1d11f9734c510d8dfb9a1d21d294b262197e4517208e6bf30b82883d14642ee6a6657be60a23a5cf0356898a21683a54700a2a3a269495e4e8f204e8f22898a8a83a42d03a207dd9353cc19ab15a1e8f85ad580b53937400ec150a276a3ed5847c514a4120b72d5bba3a266d5931455995817d4064c5b5a753d81774745f50ed3a2f9b560d3a3e03751f605a78adf5914914456d39420d521982c4173ea1ea78314354a143d1310c3541a747df51458104828fbeac081f569e190b4c573cc70c09d230206e45334d1374527062afe0753142664e89c827c6b23cc569d1331d115d41bf5fcba9820d20f3ad6629829c82ea19b0b46331cdd11f18a608272b9c3210e982628c094289a52b682b56d1cd0c5565814542725d4ed1d1087573285f531c2befa81819f5137d57339ae784670ccfa7347450c90eb568a4c1022964cc17461d1ab4b26a44d2c8ae6fa9428fb061cf4dcd481443a26e8a662851cad98e302b095a898dc8ad84dafe04e8d21eae643ad4822256888959284eb1ae0d3ec8641b9905ab8341442722da629829b84a5731a92ea60850b0289bea7684e4374375f515b2b4c73b41291da89adadc82843a4515b473c2227698e6eb521593a40f4a109b13a6e831c39e6396e9995ab9b7e089ae6e882c293869d73315134456b39da5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet39 : Impossible (0x1000000000000000000000000000000000000000004000000000040010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f77c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 6 8 12 0x794a53701e85151c3140e90f4087bba568f21f6e68a2b0a8e94b0204dc6339ec39a51d405a748c381123181f60ed18cd5145dd0bde560436c35547694ad1e539 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet40 : Impossible (0x1000000000000000000000000000000000000000004000000010000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f77c5e77c7ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 8 10 13 0x28e2653a43a40cd8d3188568569b65ac517956143d810c9c3a1912650fb0fb01ceafb7ed3b573290e28b02f281e8a38c891f0318aa74abe6186447b01ecc70b61d1e405a1a49b0c9983315d130408f31c890dcbeac182022a87a3ee69c23c63002f69d2726d011e41d1a70d217308f05347cc34048956ce9145a54e41148618b090f32bca161275a510cac2432eea1ea3b021d20af9d2448448d2a8e3ea3a46443eac3b7243abf0ea0243a06d866cdcc7f3eb02288453058c9b7e43219b0ed6e5d18a67d60487794ad4e4d5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet41 : Impossible (0x1000000000000000000000000000000000000000004000000000000010000400040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f77c5f77c7ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 10 16 0x21d812445130c175795811d48a4ba800ebcac08a23a217ae69381b6d390e018e28b0293bca488ba8618baa2615b30c60513245e523c3ea2651461934d832254708f95f2240f28995f00eed38735e52452730c604c1821c8fa4eaf86ae0d11f01e4c347d7557dcd23c8951c6940f2d2abe019b47dbf8c5a557c39b1887342d21da72855940406185d42f05c29b022890e1756042eac08a23a84f83cf1497560451053de530cba831c1466191e28830cba8aa3ce186d580bc770c8b9a47811ec0b56bac162890e93912a380ee0a30bc8f30dd10ba98311f08f936618863c83c8ba82982a8ee9398601d8aa6191e44a8e8095a07959b51c0c71e487031c5cd8151c870ecf3b4e178c180bc57d8169d0126c122a78348809a70bc9b06941e5e71a507979da726cc7224e919b0b5a0237234ab5b223be57cdd1477755b0afae6c18c895f18164c1836e55f695e71750489d22b82022790e14f1540913a48090e1d98644b56478416d2b4e1932eaad80aa438c62b2372c89361a566cacb4e80abe0af9f6f9821d1e5918355b51c2242be7dd2712230626c20b3221861d656bbadc912438a2318306bab723a8ba834a4d9dd23c1910c88c745b7e809dd69db9080b4a1a55902d0c12ea3a8af8e7aea2a8ba880ab22eaee936a38f30d8306d585682b48936da77940dd0ec6ad5b7942b5e71445d4224244202448a2438c601b6f3bca2ab4e0d388918c66c05e6db4e0495a28bbadc836c0f60bc60c2d7952769c6ac34e56bce28834e878698c42eab986e9750d243c3201ba4391216834e6e912289b61ab145758a40f28a2568891f73e936e8a8ec081d40aae6584694ba81547923c18610f82d751d12e643da523c890bd6b47ced (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet42 : Impossible (0x1000000000000000000000000000000000000000004000000000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f77c5f77c7ccf079de0f33c1e6783cdf0799e0f33c0) :=
  (replay 9 10 16 0x738d615f23c7956c734fb0a7b021f723c5d54f1750c9ab6a79d237236c0478f27481ac512b5e553cfb01c870c514ea8e0ee8f2a39f618323c7dad60e79f6d394f073da756d5964c6040db3ed4718164de52432b21b97ce65695e731dd11830f28cd856d753edb951c3a43270dab61a566caca02af90e08f3142eb0d8ac8ba98308918c43030256bcab98695731e712211e2ea1226d95a2e656c1f1e508923c2f18c439f4c351c05479cfb031b7e7d43d0c504895a34843c8f2242f5acc77441a401751ec8710c0546918cc72b414f10dabe06357dab30c876e4349d228ac28f851de520d5642eaee8768a2b08ad82b25798344c430c098344c290ba831b4a21906852878b585acc314c1471ed1f074f3810e13c0adb4ea390e89bca479a61e810e47b4e18344c431e72ea878d28645a557c77caf8fa860d473b4896042d1e42be9644045cc5ad0151cd5ccac0922044a8eb088a547057d811a447cad8c08d30c8c086057351e2901732bcdb60449c865cf5d5470baa8e07d5751ad470c8c16ad9124785e30239b14b3663bca2be7d415b40489056c894046b028e56b7e79cc7079d730ba8ba98644a02638c68f87d58160ced69451744dd (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet43 : Impossible (0x1000000000000000000000000000000000000000000000000000000010000000040000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf479de4f77c5e7787ccf0799e0f33c1e6783cdf0799e0f33c0) :=
  (replay 8 8 14 0x1593549d02c2e8b9ac081d299b9aac9da1816ac7743749d0d2b9ae79da34e28e405a51a531439a348c18f26ea661b939a30228edc9f69387d9872413bac1a3e3cae78405590c89122021d263a66938b0880ab23be0692b43a42f31c7d41835ac7b82dcf06450131d3349c030b9ba2e6b4a0690dfc364051f2b407449f61b6ac517955b77453c2b55b15915986c3a305b020c0a8e4cdbf31d017348711f11136c43643834b4a1a51bf57cc8a026385cda71116953349c47c794fb11115ad58c885cdd1173794fb049c2848918e651bf82dab21ddd0898f28f2a26698a218756412721e6aab2638d29a71810d3225d10e8be64562b23b4fb21cc757d01734dd4e575 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet44 : Impossible (0x1000000000000000000000000000000000000000000000040000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787ccf0799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 10 17 0x3521cf6fd730e68452a68ea50a522e6142dfb9ed58f25845849b82524e86db9e3c8a68df9cd40424e57a723eae7b56585a566d7f055089c3a4886ac6ad375343153922a06ae1d49c5355f5640aa24e4d98a9caea1d218aba83ca74a4e18a7383a5011ce50a523ce3a2e7b52b68f2c98e78535ab5b40a6bee37eafada3cbba39a3bad383f2e6824e62b72fa8f2a687d4e7a4e4e81cf535ab7d41e5dd8ad930405f54e4142d5839f34b7ecd818e74abe15f30d131732ea1068afb9a44ab6e7a4e6e85cc793162b56431449c154315936e46fc49c8973c8f2220af02dc8920b222c9b9a6984ccc31b616e1ba6ac8f1549149cd506ae8d5b428e89bba1dd39e3ba372fa9a693b26ba869466dcf4044e4c51a70e6a02698b98d3039b2b9a6939aa899baac80db244c72747d49c8c50b69f522a9cb266a823f77d9b03ed2949da505b59b0794449d7e429a27d9b904905ab83466c30c1e749ca7c8220b23f66e411274e55f34db97d50109118644c20d1a49b314e73a5f3049d4f06aa9e1120374af16e1d912e887aa393a13a1aa3a8f20793a41472bd133360e756dab15b2dc2723a5733753300bcd51e402dcf38cdc1636cd3274553a41b61aa4e81393a57339caf154dd0f40f25b83551303c9aa0aa739d205566c0aacd9ce6e95e02b63a9426aa26089b7227243d93354154e73a406aa26b6b3603c936cd9ce6e8c616a4e4884e83a98a06a9229386a8a38c52241b693844893a722748f3ecaf3745101a749d3924449c24e7498e44856d3918c1aa578698a68a6a26488c64f8aa0d385bb7e579d2069d475b4d5051c890cda8ee6adaa6a520c70892522a9d21931bf15e89ada1932516fdcd017518ca130d5f5b403191e448af0553a56d4a5f73552727456c02756d49d6b6e42843be9393ac9a9e0a381f67493a2a8f61d849ce9069851c7b49ce9274c716e3ac890f50179581 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet45 : Impossible (0x1000000000000000000000000000000000000000040000400000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f37c5e7787ccf0799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 10 14 0x181266d5a9e15a35660a4e11210f454792021f77d5a551c47ca789cae627211514422a878f251b2221e05bcca87b9a30216d0c53ad1f4e57369447c1e4fb0374fb1e489182938994891821b9305f322215a404d4843dcd30621b60c7d45cd816fd7f695f70d295a1f68a8dc8105afe7da72dc95a6086ea2206290f2bc791cf43221829edcc3a3be87a6680a8e63ba23061461f61733751f1e42da8f97305b51f2e6518f244801e45514cad43c16e879468fa0211e0551e4c5305390519f6142050986879123ba08995a8791243ada14274a2a115087a3e10d012b42223c82b4791d4c10290dd14f4540c18db3ec3750f1d51f404ad03a9f6016d7cdf73ed396e4ad1b90f996d6e4fb0b9b0699a0260ba203ec3751f9056d2b43ed1507930453c3ca2d618a6e95e9ca3e809aa63837ec8a1e142112c89f6142748c0831d813ec284e94cc3f251d9316d8643ec564dd7451106442dcaf44dbf0608d56fce90b98445732de4160d01275a7 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet46 : Impossible (0x1000000000000000000000000000000000000000000000400000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf47d9e4f37c5e7787ccf0799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 10 15 0x2720e895a322b682bec8afefcb260749ce568748568e925205b87ae68e74cc1d2fc874a590e97e6171910fb735332bdf31cd1d2e7818616bbe252e6869815a28a8e948e78f98f997336ddd69d6d1e64503a87a00aaa385a3c9aa1f628e0d58c60639041d2bc5fcd496ed39d2999221b913292cc16ee8f987cddd17f2da3598673a261b613966d470d516139a6db720afc16ee8f9839e1905cd297cc9d72e45644fb2b4517958145464413744d113041121e8836690ad87498e22293b7f1483a8512220a214275a2ae793ac0819385de579c41b14b7e37e4d2f2b9a0b598203a98e80ab68f860a5215a0795b41590896451f28dab404314c1355730ac860cdb03cab6a02569aa314c70809aa2b651b562b2101355ab0691128784051f28c553764101b65680ea14a3e628315594cd01031559041a5acdd47caf0c5564c705641d314eb405cf1e40a23a89482b4756fc052298e77cc15a3a80e98a0ad1d4074c50ac15a3a8bf9bf86c433ac3143a2445830c55647531c793061d4e5a5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet47 : Impossible (0x1000000000000000000000000000000000000000000000000000000010400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f77c5e7787ccf0799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 9 17 0x1b9356b08d495a834356b09837340fb05144d4773457cc103d03a942ee84484323a942898695133a5cd0d298a18aee81816fc9d1a773d27122a197e5337351156401bb20876f28a2d382b4dd21b794276e883743750dba228bcaf990e079436438ee82b643bbb14c161016fcd49a520b15b86c0dd144ad51c3bac088095a6955f21e4173449c45464460a4e6381917761969c49d6b61c795cf080ba222939ef2b4e22a1aa352e898e352c39cf86c8709395a15a6e823e608d21cf23ed3ad70c8758579ba0af99149cad0750568d21e849cad39cc131dbf6961d4e5751cf0694759a41f5745cf3057506085087d8f2baab28a86442b5878748a429e7db7203ec8f69d270d3b2663a3e21e43211e7db721b986419331da77742bc7583747931e4147c430fb454432f2b9e20214728c405271540d5995811a7087879355ab6e4ad06e5f515405795b058aa4480aa8098601542d23c79061d5b69d1f0d58c1c36436c0b4e2881a4fb4ecad182f2ba243aea01ba478a33550f15418a18a758d582028f88f9ba6a8a2518aa448356b9c3279c2be5784485a21979cc7354790288c085a23e1915cc7d65901c05ad38bf9b677c17351caca028faea3ea23ec3bce63808885e479aa34862912181224f39462a9bb208738315271ba3c86081827d9aa3c9d60479ce18a1447530414710cad11f64c2b205a60886da70ad0c53066e9b618a60a3e15a888eae88cd95f32218a6086d80c6149b615a169ba18a60a3e15a889aa3c98f0eb4a9c8a38a393e0f28a8b0886474ac24e83548a93a9db021878741e46282a81e4c51d4c1695394a56d (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet48 : Impossible (0x1000000000000000000000000000000000000000000000400000000110000002000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787ccf4799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 9 15 0x5694f0f4ba843d470374916053706aa2613a4f9814a5450336bf93764df30babe64828ab7e32223e3230b8af8ac86dada1913557521d0f82c1d3835f743619b0dd1adbf7cc23c69847d7321c18a2be564af6044a4eb13e171911917cc82c4d315aeafa93394eceef2a1ea3b5608c4a2e41375457941d17cda5875e74e44540513149d69418a4eb0202b4435d49d1aa8781d23146b2b47dc6960d0db11553c51c2b4db1ac9d07460c2dc36c62a9e226b99aa8794226e43c22b31cdb08f1aa3ca2aab21750d52449f44c28ec1a1eaf823c518f2274c5375330302d493a8a86e98a8880b73ecdb2b417344d6d07453931d75033628b020488d25781bf604912bc7b06054764c2eac9b4e0a3a1eb6863869a8ec0b36478aa89a8a6e8c081ba3ce2444318c2d02b85a2da0c774575374751e428a2ea252168f30e82442455f47c05b60d8a59b24421e2456d051c8703ca8a4fa1e69a72899ba2a8834fb34a1a623eb98aa0d3284137515f766c39f06b4a0cd91edf8bfbce28c336416f398e6d86996e288c6069a26cd8835d169469181244047876c092217514423c0f621cdb18c570b70a42d1e49d35489 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet49 : Impossible (0x1000000000000000000000000000000000000000000000000000000110000002000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f73c5e7787ccf4799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 8 10 15 0x51451422a56ada9c8a28a288c5f35d5390dd115252b686e8b69d204e98ae8aeaa285afa89483757510eaeaa3818eb6c3aaf92947c22979e190c0c533a8c083230ccfa3ce13957c5d65186423f44cadc533a8b689491492947c8f874c7225470a2b7e43e4530ec164d28743cea386052928c1bac08f38949464fab71498f32bca0dd2733485d45fd452840878aa274292242ea1753753944c690570ba81ea72898d2a3b4e02ab4eb684ea2a8fc3202ab4a08957d750938d387af2a8a6e8889810d3bcb0d93ae8ab22b23020578aad282bda507931cad4e56d01b6f2934ab2af83f2cdab2049c8944d5f03a0f5bf27581113056d934a46fcf2864d814a5132756d5160d1150905b90dd4dc1ba748f3bcac9b02a28ac851705a72134abe34e9a60b6ae31745757d4d5 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet50 : Impossible (0x1000000000000000000000000000000000000000000000000000000010000002000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787dcf4799e0f73c1e6783cdf0799e0f33c0) :=
  (replay 9 10 15 0x1e4513141baba8c51391811393144e5915b529051051d6d43cad4551f048a1e087ada629420ad43c16151c515295b40f5150c0856a52b681ea2a879426a88890f04a42441d5b41e8c553443c0a66aa8e302948d3894b720561812443b82c2ead3ac221e62a4e4e9426981d479058499a8a4ec32034ea3ae6568ea18a888604604db2743025098aa2bba6ea262da08996411377e195d4272baa3e1395d42ea6ea8af28302569454a42ea568fcb028acca08ab56272445a55b47cc18a938c0a1951cdd5160d3542840a26284e89c9aa56a520244d551c64c8344d2fcba6d59b65690e86982a0aa1e9428a88a8628d28885680ed1514509d34c2d1e41814559124422ac0863aea0605e556c6051337460561514512254d0455130f9a2a6db0207ce0d455815346443024370cbbe03228abbef288a90ca7217c17018a390ec06f9b56ba821d6ad9b0585e71157cd1364e6509d0d597551c5844f84e91213a6e9b66a89382a8f23022898af2a8aee9f6302043cd544d331f50e89aafc80d5054ad154791751f91a618a2b4796045104dc26f22bcac0a9a48a8e2ea1f91f926e3ca9a05193e628ad1458136d151a510f5d40ad454796451160c0a1584d51111a956469c27cc55149d13928e27209d2b4698e951c3a5114540c713b43c5d4db0c71d4874e4175454a2b4e4e9aab680914e43a82eac88754e5a70b6b020911541a744c891d53936ddd354514b68d493a0d549c355390a23c98a3521916ada71750795a75d539118bea1d306b022720d56458100aa44b226a82a86a95a74abe488c89811a74ca0604ad4ecc76acfb0c0a6e04e9aa4498e698a2a38314e9445155354f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet51 : Impossible (0x1000000000000000000000000000000000000000000000400000000130000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787ccf4799e2f73c1e6783cdf0799e0f33c0) :=
  (replay 9 9 16 0x181009f9a69d51dab82c2b2a285d62982df90baa3f0e90e8796690ba9a618e0c518e89a8e23e0d52723c9814a4db5b69d8a61f21d0f3c3b488b689d87db90f38a2a52f986ad7f21d4822178ac604605d179e517dde58c4604605450c999b47c2b2cdb9ed289c9810e7b4e3025bb26df818ab68fb853d9379581514514f29f308fbee2fe9b815a2196e12228e5657f4dc4f85c99c37f1988f99174c604c8915bcb05bee069695f343d396ae0d02a82a9aa4f84895e0f39426382bcdd15427cc500c1831e45659b01d228a2aa784161e8a28d543d4f2855f03d93e6298ea3805a638f204895e35403c8f66e95ea28ba8c1a1ea798e028b4eba9e53055f09f03c83c8ea6386093e4d98a6d8245391a5091874550d50a2c1a2a87a0f60c744cad0a28570b49d1e42ea2e656a720ba86047b2755f3159105d4c70db2bd1f0ad1750c08f64e98a15a9cabe272a2c16288568144770ad1e4db01e4ba8a225256c2d44cd527cb74cc3147446946040f2d2a66d5c1a6387dcba8fc8b9a755172bc3b0c8ac8ac8eb06b9e1452ea4e8289450488a20d315a748f28a85adca220dd03a0f21782d14708f8aaacb366385d46a80b98f66d9ba57a8a22a1b62a836d810754f31d5f075056d456052918304dc55514dd2bcd3181047c51099b0219b605450c08d202a8e898b98c086060d181145450a104e5755141d01513154d5018cc736c5d441a2b6e892927581354ad2dc89 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet52 : Impossible (0x1000000000000000000000000000000000000000000000400000000030000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787dcf4799e2f73c1e6783cdf0799e0f33c0) :=
  (replay 8 10 11 0xd595a6dc1a8ab0215a18a348c094206d95a9c982d28445930c102a942879aa0c5304147604510c1285151330c56e51131d7505849d31c5d42da3a93e302091274dd2243025096e6a81445505b8aa144793154508a888aea17587469619745f9060b4a3f243a10c9aa9982a1cf51c3d28515137134a2ac8a22fbb061ab0c736c05b5f769cd5284c509d44575024e8984e49f36cc50ba8b0ba26da66c9a8a1d14ec322d5b4e09f3146ac462c8b0263a8e0c53a5114554f (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet53 : Impossible (0x1000000000000000000000000000000000000000000000000000000030000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f73c5e7787ccf4799e2f73c1e6783cdf0799e0f33c0) :=
  (replay 8 10 15 0x515135b44a4302bac52044ddf865750f9a1f5b42da69d395d51f8744e4a2849e2940409d44d452245d41e757c1275b5bf56e2916d4370c8aa04a42743d44d0f5157336c8a49c8a2922079e0b4670ccfb0d934a1d11fa0b5b412947e030551391dd5b4062914501683b3155f4cc272ba8c086059b17569c9d5148931d477943062ea2ea17349d5f514a103ca720f2e898a6eab22b227203cba2809296944e44ea2a2b21590b5a54456d01ab744c557c15f3a4db0e931419b34c489120b5b3680815b905134049f2ddbf2758104e9117dc30289826d1336c1e5ab22262adaa2c1a6a89c8b08dd6ac60464c35623d1504e60d454db605e5009f354c54e48a88a90ed5aeab6818158451cb72841e4c527431427c4e4ba98e302181284c536cd537426e43c34e6a90ea666d9472754f515dd (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet54 : Impossible (0x1000000000000000000000000000000000000000000000000000000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6fc3dcf4799e4f33c5e7787cef4799e2f73c1e6783cdf0799e0f33c0) :=
  (replay 9 12 16 0x274c7027cc72746917518a1150f4ad05698e0d2628535753049d0d513a1a58344e831d395154d43c274dd2842741ba9c860cdd564274274dd7d57501aa43d5f404c70628864ea8a0358864e831581060d590d504f3160d405a5066c432744e4c179537028a145794a15d4432750f0baa023141832861905085518a5788789b8c544c9b404c73754d1e43ac69c60430230257836cd3101144c564d275149d06049d49c14431c13a74a8e698564d321d151150790eb2228aa1e0baa2a515a7274d55b40e93549d0ba93a0aa1b64383a87869c354eb0888c618ee5a2a9c83a41b6639d6ba8604c509d3a54549c5b40c751d1560460c6a4fab263e6e78a38a28ee86093e6a9b615a35432689869c356b5beec9ada60cdb31e0b5d50f2842743024e457a8e30608f6ada709d0644d5b4e21943058894051301d4db31c0f228836d0f4e451ce949cc50c706ad812bc11230228a9c94257a1e13a4e4c751d1534d4d06a93a06a8524e819157d9b2dc6a85d50101d154db5350f1a50c99d21d234e4ecd54549d0bac3228a4e629114a1f22b21995d2951c8c43bb148d2c1b45cd3208628c09013549f0e59d618a6d8d6a6856813e3d96e6a812280c662eb0f81d63318a4664ea8a6da1e50851d810136a3b0280a8a15f40469c9d5d428a0d23c93a6283027d4695cc74539060431487a2680aea122091173354af0c544d014e54d089c3a2b205cd81564d50d2c6687abe18a04563495eaf80f62b4e63343d4d4054531cdd4cc53 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packet55 : Impossible (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787cdf0799e0f33c1e6783ccf0799e0f33c0) :=
  (replay 0 2 0 0x0 (by decide +kernel))


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : Impossible (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
(branch 124
(branch 219
(branch 118
(branch 162
(branch 182
packet0
packet1)
(branch 166
(branch 42
packet2
(branch 110
packet3
packet4))
(branch 182
(branch 148
packet5
packet6)
packet7)))
(branch 230
(branch 166
(branch 97
(branch 110
packet8
(branch 98
packet9
(branch 106
(branch 42
packet10
packet11)
packet12)))
(branch 125
(branch 109
(branch 40
packet13
(branch 106
packet14
packet15))
(branch 91
packet16
packet17))
(branch 153
packet18
(branch 167
(branch 34
packet19
packet20)
packet21))))
(branch 182
packet22
packet23))
(branch 258
(branch 166
(branch 185
(branch 48
packet24
(branch 61
packet25
packet26))
packet27)
packet28)
packet29)))
(branch 48
(branch 186
packet30
(branch 182
(branch 192
(branch 242
packet31
packet32)
packet33)
packet34))
(branch 90
(branch 162
(branch 192
(branch 242
packet35
packet36)
packet37)
(branch 166
packet38
(branch 182
(branch 138
packet39
(branch 148
packet40
(branch 106
packet41
packet42)))
packet43)))
(branch 118
(branch 162
packet44
(branch 166
(branch 186
packet45
packet46)
packet47))
(branch 97
(branch 128
(branch 166
packet48
packet49)
packet50)
(branch 125
(branch 166
(branch 128
packet51
packet52)
packet53)
packet54))))))
packet55)

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1.H2 := by
  intro w first last support blue154 blue194 blue134 blue214 blue144 blue204
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 : ℕ).testBit i.val = true →
          i.val = 0 ∨ i.val = 348 := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e
      · simpa [show x = 0 from e] using first
      · simpa [show x = 348 from e] using last
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf4799e4f33c5e7787ccf0799e0f33c1e6783ccf0799e0f33c0 : ℕ).testBit i.val = true →
          i.val = 174 ∨ i.val = 154 ∨ i.val = 194 ∨ i.val = 134 ∨ i.val = 214 ∨ i.val = 144 ∨ i.val = 204 ∨
          (0 < i.val ∧ i.val < 348 ∧ (52286 : ℕ).testBit (i.val % 19) = false) := by decide +kernel
      rcases shape ⟨x, hx⟩ (by simpa [AtBit, Bit] using h) with e | e | e | e | e | e | e | ⟨pos, lt, off⟩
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
      · simpa [show x = 134 from e] using blue134
      · simpa [show x = 214 from e] using blue214
      · simpa [show x = 144 from e] using blue144
      · simpa [show x = 204 from e] using blue204
      · cases hw : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt hw).symm.trans off)
  exact certificate w avoid hv

end OMA.Green14Case204

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1.H2 := OMA.Green14Case204.checked
